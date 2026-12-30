// Included in namespace lean by the patched type_checker.cpp. Owns every
// buffer of the abstract machine in kernel/machine.blood, compiles constants
// when the machine first needs them and performs superlinear arithmetic.
namespace machine {
using blooded::stats;
using blooded::count;
static name * bool_false = nullptr;
static name * of_nat = nullptr;
static expr * unknown_type = nullptr;

#include "compile.inc"

// 1 explains declined terms, 2 also prints them.
static int parse_debug() { char const * s = std::getenv("BLOODED_DEBUG"); return s ? std::max(1, std::atoi(s)) : 0; }
static const int debug = parse_debug();

// Long numbers live outside the moving heap, in address space that is reserved
// once and filled from the bottom. A collection leaves gaps between live blocks
// and later allocations fill the gaps in order.
struct Arena {
    static constexpr size_t reserved = 1ULL << 29, wide = 256, least_budget = 1 << 19;
    struct Block { size_t header, offset, size; }; // heap index of the WIDE object
    Word * data = nullptr;
    size_t top = 0, budget = least_budget, live = 0;
    size_t touched = 0; // end of the memory in use by the process
    std::vector<Block> blocks;
    std::vector<std::pair<size_t, size_t>> gaps; // offset and size, last one first
    ~Arena() { if (data) munmap(data, reserved * sizeof(Word)); }
    static constexpr size_t none = -1;
    // Space for n words, or none. The caller trims the result with commit.
    size_t allocate(size_t n) {
        if (!data) {
            void * p = mmap(nullptr, reserved * sizeof(Word), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
            if (p == MAP_FAILED) return none;
            data = static_cast<Word *>(p);
            madvise(p, reserved * sizeof(Word), MADV_HUGEPAGE);
        }
        while (!gaps.empty() && gaps.back().second < n) gaps.pop_back();
        if (!gaps.empty()) return gaps.back().first;
        return top + n <= reserved ? top : none;
    }
    void commit(size_t header, size_t offset, size_t n) {
        blocks.push_back({header, offset, n});
        budget -= std::min(budget, n);
        if (offset == top) top += n;
        else { gaps.back().first += n; gaps.back().second -= n; }
    }
    // Keep the blocks whose header was moved out of the old heap.
    void sweep(Word const * old, size_t work) {
        size_t kept = 0;
        for (Block & b : blocks) if ((old[b.header] & 15) == 9) blocks[kept++] = {old[b.header + 1] >> 3, b.offset, b.size};
        blocks.resize(kept);
        std::sort(blocks.begin(), blocks.end(), [](Block const & a, Block const & b) { return a.offset < b.offset; });
        gaps.clear();
        size_t at = live = 0;
        for (Block const & b : blocks) {
            if (b.offset - at >= wide) gaps.push_back({at, b.offset - at});
            at = b.offset + b.size;
            live += b.size;
        }
        std::reverse(gaps.begin(), gaps.end());
        touched = std::max(touched, top);
        top = at;
        // Allocation should outweigh the work of the collections it causes.
        budget = std::max({least_budget, live, work}) + std::min<size_t>(7 * work, 1 << 23);
        // Return memory only if the next round will not need it.
        size_t page = (at + budget + 511) / 512 * 512;
        if (touched > page + (1 << 22)) {
            madvise(data + page, (touched - page) * sizeof(Word), MADV_DONTNEED);
            touched = page;
        }
    }
    void clear() {
        blocks.clear(); gaps.clear();
        touched = std::max(touched, top);
        if (touched > least_budget) madvise(data, touched * sizeof(Word), MADV_DONTNEED);
        top = live = touched = 0;
        budget = least_budget;
    }
};

// A buffer that grows without copying. New memory is zero, and the system
// provides it on first use.
class Space {
    Word * at = nullptr;
    size_t words = 0, mapped = 0;
public:
    Space() {}
    Space(Space const &) = delete;
    ~Space() { release(); }
    Word * data() { return at; }
    Word const * data() const { return at; }
    size_t size() const { return words; }
    bool empty() const { return !words; }
    Word & operator[](size_t i) { return at[i]; }
    Word const & operator[](size_t i) const { return at[i]; }
    void release() {
        if (at) munmap(at, mapped * sizeof(Word));
        at = nullptr;
        words = mapped = 0;
    }
    void resize(size_t n) {
        if (n > mapped) {
            size_t bytes = (n * sizeof(Word) + 4095) / 4096 * 4096;
            void * p = at ? mremap(at, mapped * sizeof(Word), bytes, MREMAP_MAYMOVE)
                          : mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) throw std::bad_alloc();
            at = static_cast<Word *>(p);
            mapped = bytes / sizeof(Word);
            if (bytes >= 1 << 22) madvise(at, bytes, MADV_HUGEPAGE);
        }
        words = n;
    }
    void clear(size_t n) { // n zeros
        std::fill(at, at + std::min(n, mapped), 0);
        resize(n);
    }
    void swap(Space & o) { std::swap(at, o.at); std::swap(words, o.words); std::swap(mapped, o.mapped); }
};

// Buffers survive between checks. Lean starts a new thread whenever a task has
// to wait for another one, so they do not belong to a thread.
struct Buffers { Space heap, spare, stack, memo; std::vector<Word> code, glob; };
struct Machine;
struct Idle {
    std::mutex lock;
    std::vector<Machine *> machines; // see Machine::retire
    std::vector<std::unique_ptr<Buffers>> buffers; // of other machines
    size_t borrowed = 0;             // machines of earlier checkers in use
    std::unordered_map<lean_object *, std::atomic<unsigned>> held; // constants, by how many machines
    std::vector<lean_object *> regions; // to free after them
};
static Idle & idle = *new Idle(); // threads may still run when the process ends
constexpr size_t max_idle = 32;

// Lean can unmap an imported file as soon as its user holds no reference to its
// objects. Machines keep names, constants and terms of earlier environments, so
// they go first. If some of them are in use, the last one frees the file. Until
// then no machine becomes idle, so this does not take longer than the checkers
// that run now.
extern "C" lean_object * blooded_free_region(lean_object * region, lean_object * world); // Lean's function
struct Borrowed {
    bool on = false;
    void leave(std::vector<lean_object *> & regions) { // under the lock
        on = false;
        if (--idle.borrowed == 0) regions.swap(idle.regions);
    }
    ~Borrowed() {
        if (!on) return;
        std::vector<lean_object *> regions;
        { std::lock_guard<std::mutex> guard(idle.lock); leave(regions); }
        for (lean_object * r : regions) lean_dec(blooded_free_region(r, lean_box(0)));
    }
};

constexpr size_t first_heap = 1 << 17, max_heap = 1 << 26, first_stack = 1 << 13, max_stack = 1 << 24;
constexpr size_t retained = 1 << 20, state_words = 32;
// Table of shared calls, see machine.blood: counters, then entries of four words.
constexpr size_t memo_sites = 3 * 4096, first_memo = 4 << 12, max_memo = 4 << 18;
constexpr Word chunk = 1 << 16, max_time = 1ULL << 38, cast_time = 1 << 24;
constexpr Word steps_per_heartbeat = 16; // Lean charges at least one per reduction
constexpr size_t max_products = 1 << 21; // words of recent results
// Limits for translations that are kept for the next checker.
constexpr size_t max_code = 1 << 20, max_globals = 1 << 15, max_sites = 3000;
constexpr size_t small_term = 64, max_waiting = 1 << 18, max_constants = 1 << 20, large_constant = 1 << 12; // nodes
constexpr size_t max_terms = 1 << 20; // to keep for terms with let variables
// Trials of Lean's reduction, see Machine::trial. Each gets 2% of the time so
// far, in seconds of processor time, which makes 4% together.
constexpr double first_trial = 0.1, last_trial = 80, trial_share = 0.02;
constexpr double heartbeats_per_second = 2.4e6; // of Lean's reduction
constexpr Word steps_per_node = 128;     // of translation, by time
constexpr Word search_time = 256;        // of an object that a lookup visits, see `advance`

// Lean only exports a function that adds one heartbeat. A scope_heartbeat saves
// the counter and sets a new value, which stays if the scope never ends.
template<size_t flet<size_t>::* field> struct Saved { friend size_t saved(flet<size_t> const & f) { return f.*field; } };
size_t saved(flet<size_t> const & f);
template struct Saved<&flet<size_t>::m_old_value>;
static size_t heartbeats() {
    scope_heartbeat probe(0);
    return saved((flet<size_t> const &) probe); // the base is private
}
static void charge(size_t n) {
    alignas(scope_heartbeat) char lasting[sizeof(scope_heartbeat)];
    new (lasting) scope_heartbeat(heartbeats() + n);
}
// The kernel counts steps, and the elaborator counts allocations on its thread.
// Work in this scope counts for neither, because it depends on the time.
struct Uncounted {
    scope_heartbeat steps{0};
    uint64_t allocations = get_num_heartbeats();
    ~Uncounted() { set_heartbeats(allocations); }
};

static thread_local unsigned disabled = 0;
static bool is_atom(expr const & e);
static double processor_time() {
    timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static thread_local double deadline = 0; // of the current trial in processor time
struct Disable { Disable() { ++disabled; } ~Disable() { --disabled; } };

// The equations of Nat that the translation applies to variables. Lean computes
// with numerals by the names of the operations, but variables follow the
// definitions, and a file without the prelude could define them differently.
static bool check_arithmetic(environment const & env) {
    Disable guard;
    Uncounted scope;
    expr nat_type = mk_constant("Nat"), x = mk_bvar(nat(0)), y = mk_bvar(nat(1)), zero = mk_lit(literal(nat(0)));
    auto fun = [&](expr const & e) { return mk_lambda("n", nat_type, e); };
    auto succ = [&](expr const & e) { return mk_app(*g_nat_succ, e); };
    auto same = [&](expr const & f, expr const & a, expr const & b) {
        if (!env.find(const_name(f))) return true;
        return type_checker(env).is_def_eq(fun(fun(a)), fun(fun(b)));
    };
    try {
        return same(*g_nat_add, mk_app(*g_nat_add, y, succ(x)), succ(mk_app(*g_nat_add, y, x))) &&
            same(*g_nat_add, mk_app(*g_nat_add, y, zero), y) && same(*g_nat_sub, mk_app(*g_nat_sub, y, zero), y) &&
            same(*g_nat_mod, mk_app(*g_nat_mod, zero, x), zero);
    } catch (throwable &) { return false; } // also at a limit
}
// Imported constants refer only to imported ones, and Lean looks among those
// first. So the answer holds for all environments with the same table of
// imports, if this has the operations. Lean marks the one of a file as
// persistent. Such an object never changes, and its address is only used again if
// it was part of a file.
static std::atomic<object *> usual_imports{nullptr};
static bool usual_arithmetic(environment const & env) {
    object * constants = cnstr_get(env.raw(), 0), * imports = cnstr_get(constants, 0);
    if (imports == usual_imports.load(std::memory_order_relaxed)) return true;
    if (!check_arithmetic(env)) return false;
    if (!lean_is_persistent(imports)) return true;
    // The same environment in the stage before the first constant of its own.
    object * early = alloc_cnstr(cnstr_tag(constants), 2, 1);
    for (unsigned i = 0; i < 2; ++i) { inc(cnstr_get(constants, i)); cnstr_set(early, i, cnstr_get(constants, i)); }
    cnstr_set_uint8(early, 2 * sizeof(object *), 1);
    environment before = env.set_diag(env.get_diag()); // a copy
    dec(cnstr_get(before.raw(), 0));
    cnstr_set(before.raw(), 0, early);
    for (expr const * e : {g_nat_add, g_nat_sub, g_nat_mod}) if (!before.find(const_name(*e))) return true;
    usual_imports.store(imports, std::memory_order_relaxed);
    return true;
}

// What the environment says about a name, and what the translation made of it.
struct Fact {
    name id;
    optional<constant_info> info;
    unsigned seen;                   // last checker that found the same constant
    std::optional<bool> prop;        // see Machine::is_prop_valued
    std::unique_ptr<Constant_> about;
    std::vector<Fact *> behind;      // facts that `about` depends on
    unsigned settled = 0;            // last checker that found the same for all of them
    size_t noted = 0;                // last recording with this fact
};
// A name that stands for something else than it did for an earlier checker.
struct Stale {};

struct Machine {
    Borrowed borrowed;               // first, so it ends after everything else
    std::optional<environment> env;  // none between checkers
    bool quotients = false;          // initialized in env
    std::vector<Word> code, glob, regs;
    Space heap, spare, stack, memo;
    Arena arena;
    unsigned sites = 0;              // calls that may use the memo table
    size_t kept = 0;                 // live words after the last collection
    bool full = false;               // the heap or the stack reached its limit
    bool broken = false;             // not usable for another checker
    size_t room[3] = {max_code, max_globals, max_sites}; // see retire
    Word st[state_words];
    std::vector<expr> sources;       // expression behind a pending global
    enum Origin : char { Term, Part, Name };
    std::vector<Origin> origin;      // global is part of a term, part of a constant or a constant
    Origin inner = Term;             // for new globals
    std::unordered_map<name, unsigned, NameHash> names;
    std::unordered_map<expr, unsigned, ExprHash> terms;
    std::unordered_map<name, Fact, NameHash> facts;
    // Translations outlive a type checker. The next one may have another
    // environment, so their globals are pending again until all facts they
    // depend on are found to be the same.
    struct Unit {
        Word kind = Pending, address = 0, arity = 0;
        std::vector<Fact *> facts;
        std::vector<unsigned> blocks; // globals of closed blocks in the code
    };
    std::vector<Unit> units;         // for each global
    std::vector<unsigned> confirmed; // globals that this checker can use, beside those of their closed blocks
    unsigned checker = 1;
    std::vector<Fact *> * record = nullptr; // facts used by the current translation
    size_t recording = 0, recordings = 0;
    std::vector<object_ref> fresh;   // objects kept since the last checker
    std::vector<unsigned> closed;    // globals of terms since the last checker
    std::vector<expr> instances;     // of constants since the last checker
    // Constants without the imported ones: found since the last checker, small
    // and large ones in use elsewhere, and those that only machines keep.
    std::vector<lean_object *> found, live[2], dead;
    size_t due[2] = {};              // see release_constants
    size_t waiting = 0, constants = 0; // size of the terms and constants that are kept, see weigh
    std::vector<std::pair<expr, Word>> literals;
    std::unordered_multimap<Word, Word> blocks; // hash of a finished block, its address
    std::unordered_map<Word, unsigned> anonymous; // address of a closed block, its global
    std::vector<std::pair<Word, Word>> finished; // new blocks of the current translation, like `blocks`
    std::vector<unsigned> parts;     // and globals of the closed blocks that it uses
    std::unordered_set<expr, ExprHash> tedious; // closed terms with no constructor in sight, see Compiler::look
    static constexpr long first_credit = 1L << 26, first_cast_credit = 1L << 29;
    long credit = first_credit;      // steps that declined runs may still waste
    long cast_credit = first_cast_credit; // steps that runs may spend mostly on comparisons
    size_t trial_cost = 0;           // heartbeats of a successful trial
    uint64_t trial_allocations = 0;
    Word work = 0;                   // steps charged for translation
    static constexpr unsigned long first_leisure = 1000000;
    unsigned long leisure = first_leisure; // nodes to translate in terms before the limits get low
    // Nodes to translate in terms that expand large definitions. Terms run once, so
    // a call is better, unless the definition casts.
    static constexpr unsigned long first_effort = 20000;
    unsigned long effort = first_effort;
    Word aside = 0;                  // part of st[6] for translation, collections and GMP
    Word since = 0, lost = 0;        // time of the last loss of values, steps to repeat after it

    explicit Machine(environment const & e): env(e), quotients(e.is_quot_initialized()), regs(512, 1) {
        {
            std::lock_guard<std::mutex> guard(idle.lock);
            if (!idle.buffers.empty()) { exchange(*idle.buffers.back()); idle.buffers.pop_back(); }
        }
        if (heap.size() < first_heap) heap.resize(first_heap);
        if (stack.size() < first_stack) stack.resize(first_stack);
        code.clear(); glob.clear(); memo.resize(0);
        code.push_back(0);
        std::fill(st, st + state_words, 0);
        st[4] = 1;
        for (int i = 0; i < 2; ++i) add_global(Unavailable, 0, 0, 0, expr(), false);
        if (!standard(e) || !usual_arithmetic(e)) { credit = 0; broken = true; }
    }
    // Keep only translations and constants for the next checker, which may run
    // on another thread. Lean counts references to an object atomically if it is
    // marked for that.
    bool retire() {
        report();
        size_t const size[] = {code.size(), sources.size(), sites};
        if (broken || code.empty()) return false;
        // A single proof can exceed the usual limits, but memory stays bounded.
        if (checker == 1 && size[0] <= 4 * max_code && size[1] <= 4 * max_globals)
            for (int i = 0; i < 3; ++i) room[i] = std::max(room[i], size[i] + size[i] / 2);
        for (int i = 0; i < 3; ++i) if (size[i] > room[i]) return false;
        env.reset();
        forget();
        // Atoms depend on the environment as much as the globals in the code.
        for (unsigned g : confirmed) {
            for (unsigned b : units[g].blocks) unset(b);
            std::fill_n(glob.data() + 4 * static_cast<size_t>(g), 4, 0);
        }
        confirmed.clear();
        if (!release_terms()) return false;
        for (Space * p : {&heap, &spare, &stack, &memo}) if (p->size() > retained) p->release();
        if (heap.size() < first_heap) heap.resize(first_heap);
        if (stack.size() < first_stack) stack.resize(first_stack);
        memo.resize(0);
        tedious.clear();
        for (object_ref const & o : fresh) lean_mark_mt(o.raw());
        fresh.clear();
        return release_constants();
    }
    // The number of nodes of e, or of its distinct ones if `seen` is given, plus
    // the size of literals. Stops beyond the limit. Objects of imported files and
    // others without a reference count do not depend on the machine.
    static size_t weigh(expr const & e, size_t limit, std::unordered_set<lean_object *> * seen) {
        std::vector<expr const *> todo{&e};
        size_t n = 0;
        while (!todo.empty() && n <= limit) {
            expr const & t = *todo.back();
            todo.pop_back();
            if (seen) {
                int references = lean_internal_get_rc(t.raw()); // with one, there is no other way here
                if (!references || (std::abs(references) != 1 && !seen->insert(t.raw()).second)) continue;
            }
            ++n;
            auto visit = [&](std::initializer_list<expr const *> parts) { todo.insert(todo.end(), parts); };
            switch (t.kind()) {
            case expr_kind::App: visit({&app_fn(t), &app_arg(t)}); break;
            case expr_kind::Lambda: case expr_kind::Pi: visit({&binding_domain(t), &binding_body(t)}); break;
            case expr_kind::Let: visit({&let_type(t), &let_value(t), &let_body(t)}); break;
            case expr_kind::MData: visit({&mdata_expr(t)}); break;
            case expr_kind::Proj: visit({&proj_expr(t)}); break;
            case expr_kind::Lit:
                n += (lit_value(t).kind() == literal_kind::Nat ? lean_nat_size_in_bytes(lit_value(t).get_nat().raw())
                    : lit_value(t).get_string().num_bytes()) / 64;
                break;
            default: break;
            }
        }
        return n;
    }
    // Terms can be large, and usually only one checker meets them. Keep those
    // that are part of the code but were not needed yet, and small ones, up to
    // a limit.
    bool release_terms() {
        std::unordered_set<lean_object *> seen;
        for (unsigned g : closed) {
            size_t size;
            if (units[g].kind == Pending) size = weigh(sources[g], max_waiting, &seen);
            else if ((size = weigh(sources[g], small_term, nullptr)) > small_term || waiting > max_waiting / 2) {
                terms.erase(sources[g]);
                sources[g] = expr();
                continue;
            }
            fresh.push_back(sources[g]);
            if ((waiting += size) > max_waiting) return false;
        }
        closed.clear();
        return true;
    }
    static size_t weigh(lean_object * constant, size_t limit, std::unordered_set<lean_object *> * seen) {
        constant_info const info(constant, true);
        size_t n = weigh(info.get_type(), limit, seen);
        if (info.has_value(true)) n += weigh(info.get_value(true), limit, seen);
        if (info.is_recursor())
            for (recursor_rule const & rule : info.to_recursor_val().get_rules()) if (n <= limit) n += weigh(rule.get_rhs(), limit, seen);
        return n;
    }
    // Constants usually stay in use, so their size does not matter. Limit those
    // of environments that are gone. The references to such a constant are those
    // of the machines. Asking for each of them takes time, so that waits until
    // enough other work is done, separately for the few large ones.
    bool release_constants() {
        std::unordered_set<lean_object *> seen;
        for (expr const & e : instances) if ((constants += weigh(e, max_constants, &seen)) > max_constants) return false;
        instances.clear();
        size_t added[2] = {}, before = dead.size();
        std::vector<char> large;
        for (lean_object * o : found) { large.push_back(weigh(o, large_constant, nullptr) > large_constant); ++added[large.back()]; }
        for (int k = 0; k < 2; ++k) live[k].reserve(live[k].size() + added[k]);
        dead.reserve(before + live[0].size() + live[1].size() + found.size()); // no exceptions below
        {
            std::lock_guard<std::mutex> guard(idle.lock);
            for (size_t i = 0; i < found.size(); ++i) { ++idle.held[found[i]]; live[large[i]].push_back(found[i]); }
            found.clear();
            for (int k = 0; k < 2; ++k) {
                due[k] += 64 + added[k];
                if (due[k] < live[k].size()) continue;
                due[k] = 0;
                size_t remaining = 0;
                for (lean_object * o : live[k]) {
                    int references = std::abs(lean_internal_get_rc(o)); // 0 if nobody counts
                    if (references && static_cast<unsigned>(references) <= idle.held.find(o)->second) dead.push_back(o);
                    else live[k][remaining++] = o;
                }
                live[k].resize(remaining);
            }
        }
        for (size_t i = before; i < dead.size(); ++i) if ((constants += weigh(dead[i], max_constants, &seen)) > max_constants) return false;
        return true;
    }
    // Start over with another environment.
    bool renew(environment const & e) {
        if (e.is_quot_initialized() != quotients || !standard(e) || !usual_arithmetic(e)) return false;
        env = e;
        ++checker;
        std::fill(st, st + state_words, 0);
        st[4] = 1;
        std::fill(regs.begin(), regs.end(), 1);
        kept = trial_cost = 0;
        leisure = first_leisure; effort = first_effort;
        credit = first_credit; cast_credit = first_cast_credit;
        work = aside = since = lost = 0;
        return true;
    }
    void report() const {
        if (debug) for (size_t i = 0; i < std::min(sites, 4096u) && i < memo.size(); ++i)
            if (memo[i]) std::cerr << "machine: site " << i << " lookups=" << (memo[i] & 0xffffffff) / 16 << " hits=" << (memo[i] >> 36) << "\n";
    }
    ~Machine() {
        for (Space * p : {&heap, &spare, &stack, &memo}) if (p->size() > retained) p->release();
        if (code.capacity() > retained) std::vector<Word>().swap(code);
        if (glob.capacity() > retained) std::vector<Word>().swap(glob);
        std::unique_ptr<Buffers> b(new Buffers());
        exchange(*b);
        std::lock_guard<std::mutex> guard(idle.lock);
        for (auto * list : {&live[0], &live[1], &dead}) for (lean_object * o : *list) {
            auto it = idle.held.find(o);
            if (!--it->second) idle.held.erase(it);
        }
        if (idle.buffers.size() < max_idle) idle.buffers.push_back(std::move(b));
    }
    Machine(Machine const &) = delete;
    void exchange(Buffers & b) {
        heap.swap(b.heap); spare.swap(b.spare); stack.swap(b.stack); memo.swap(b.memo);
        code.swap(b.code); glob.swap(b.glob);
    }

    unsigned add_global(Word kind, Word a, Word b, Word c, expr const & source, bool constant) {
        unsigned g = sources.size();
        if (g >= (1u << 26)) throw Unsupported();
        glob.insert(glob.end(), {kind, a, b, c});
        sources.push_back(source);
        origin.push_back(constant ? Name : inner);
        if (kind == Pending && origin[g] == Term) closed.push_back(g); else if (kind == Pending || constant) fresh.push_back(source);
        units.emplace_back();
        return g;
    }

    // Constants. Every question about the environment goes through `fact`.
    struct Recording {
        Machine & m;
        std::vector<Fact *> * outer;
        size_t number;
        Recording(Machine & m, std::vector<Fact *> & to): m(m), outer(m.record), number(m.recording) {
            to.clear();
            m.record = &to;
            m.recording = ++m.recordings;
        }
        ~Recording() { m.record = outer; m.recording = number; }
    };
    // The same object means the same constant, because `info` keeps it alive.
    void confirm(Fact & f) {
        if (f.seen == checker) return;
        auto info = env->find(f.id);
        if (bool(info) != bool(f.info) || (info && info->raw() != f.info->raw())) throw Stale();
        f.seen = checker;
    }
    void settle(Fact & f) {
        if (f.settled == checker) return;
        confirm(f);
        for (Fact * b : f.behind) confirm(*b);
        f.settled = checker;
    }
    Fact & fact(name const & n) {
        auto it = facts.find(n);
        if (it == facts.end()) {
            it = facts.emplace(n, Fact{n, env->find(n), checker}).first;
            fresh.push_back(n);
            if (auto const & info = it->second.info) {
                fresh.push_back(*info);
                if (!lean_is_persistent(info->raw())) found.push_back(info->raw());
            }
        } else confirm(it->second);
        Fact & f = it->second;
        if (record && f.noted != recording) { record->push_back(&f); f.noted = recording; }
        return f;
    }
    static expr const & codomain(expr const & t) {
        expr const * p = &t;
        while (is_pi(*p) || is_mdata(*p)) p = is_pi(*p) ? &binding_body(*p) : &mdata_expr(*p);
        return *p;
    }
    bool is_prop_valued(name const & n) {
        Fact & f = fact(n);
        if (!f.prop) {
            f.prop = false;
            if (f.info) {
                expr const & c = codomain(f.info->get_type());
                f.prop = is_sort(c) && is_zero(sort_level(c));
            }
        }
        return *f.prop;
    }
    // Arguments that are types, type families or proofs cannot influence the
    // value. If one is demanded anyway, for instance by Acc.rec, the run declines.
    std::vector<char> irrelevant(expr const & type) {
        std::vector<char> r;
        std::vector<expr const *> context;
        for (expr const * t = &type; is_pi(*t); t = &binding_body(*t)) {
            expr const & domain = binding_domain(*t);
            unsigned depth = 0;
            expr const * c = &domain;
            while (is_pi(*c)) { ++depth; c = &binding_body(*c); }
            char use = is_sort(*c) ? Constant_::Type : Constant_::Needed;
            expr const & h = get_app_fn(*c);
            if (is_constant(h) && is_prop_valued(const_name(h))) use = Constant_::Proof;
            else if (is_bvar(h) && bvar_idx(h).is_small()) {
                size_t i = bvar_idx(h).get_small_value();
                if (i >= depth && i - depth < context.size()) {
                    expr const & s = codomain(*context[context.size() - 1 - (i - depth)]);
                    if (is_sort(s) && is_zero(sort_level(s))) use = Constant_::Proof;
                }
            }
            r.push_back(use);
            context.push_back(&domain);
        }
        return r;
    }
    // Small definitions are translated in place. Which ones does not affect
    // the result, only the shape and size of the code.
    struct Scan {
        bool casts = false;  // a recursor with rule K
        bool sorts = false;  // a sort as an argument, as in the recursor for A = B
        bool types = false;  // a definition with both
    } scan; // by `small`
    unsigned nested = 0; // definitions around the one that `small` looks at
    bool small(expr const & e, unsigned & budget, bool recursion) {
        if (budget == 0) return false;
        --budget;
        switch (e.kind()) {
        case expr_kind::Const: {
            name const & n = const_name(e);
            if (auto const & info = fact(n).info; !(scan.casts && scan.types) && info && info->is_definition()) {
                auto const & hints = info->get_hints();
                if (nested < 500 && (hints.is_abbrev() || (hints.is_regular() && hints.get_height() <= Constant_::low))) {
                    check_system("blooded: compile", true);
                    flet<unsigned> deeper(nested, nested + 1);
                    Scan before = scan;
                    Constant_ const & inner = constant(n); // changes `scan`
                    scan = {before.casts || inner.casts_inside, before.sorts, before.types || inner.retypes};
                }
            } else if (info && info->is_recursor()) scan.casts |= info->to_recursor_val().is_k();
            if (recursion) return true;
            if (n.is_string() && n.get_string() == "brecOn") return false;
            auto const & info = fact(n).info;
            // Casts are resolved where their types are known.
            return !info || !info->is_recursor() || info->to_recursor_val().is_k();
        }
        case expr_kind::App:
            scan.sorts |= is_sort(app_arg(e));
            return small(app_fn(e), budget, recursion) && small(app_arg(e), budget, recursion);
        case expr_kind::Lambda: return small(binding_body(e), budget, recursion);
        case expr_kind::Let: return small(let_value(e), budget, recursion) && small(let_body(e), budget, recursion);
        case expr_kind::MData: return small(mdata_expr(e), budget, recursion);
        case expr_kind::Proj: return small(proj_expr(e), budget, recursion);
        default: return true;
        }
    }
    static unsigned lambdas(expr const & e) {
        unsigned n = 0;
        for (expr const * p = &e; is_lambda(*p) && n < 200; p = &binding_body(*p)) ++n;
        return n;
    }
    std::unique_ptr<Recursor> recursor(recursor_val const & v, expr const & whole) {
        std::unique_ptr<Recursor> r(new Recursor());
        r->params = v.get_nparams(); r->motives = v.get_nmotives(); r->minors = v.get_nminors();
        r->indices = v.get_nindices(); r->major = v.get_major_idx(); r->k = v.is_k();
        r->nat = v.get_major_induct() == name("Nat");
        // The result type is the motive for the major premise.
        expr const * type = &whole;
        unsigned binders = 0;
        for (; is_pi(*type); type = &binding_body(*type)) ++binders;
        expr const & motive = get_app_fn(*type);
        if (!is_bvar(motive) || !bvar_idx(motive).is_small()) return nullptr;
        r->motive = binders - 1 - bvar_idx(motive).get_small_value() - r->params;
        if (binders != r->major + 1 || r->motive >= r->motives) return nullptr;
        if (r->major > 200) return nullptr;
        if (r->k) {
            // Not all inductive propositions with rule K are equalities.
            if (r->motives != 1 || r->minors != 1 || length(v.get_rules()) != 1) return nullptr;
            auto const & c = fact(head(v.get_rules()).get_cnstr()).info;
            if (!c || !c->is_constructor() || c->to_constructor_val().get_nfields() != 0) return nullptr;
            expr const * t = &c->get_type();
            for (unsigned i = 0; i < r->params; ++i, t = &binding_body(*t)) if (!is_pi(*t)) return nullptr;
            if (get_app_num_args(*t) != r->params + r->indices) return nullptr;
            r->targets.resize(r->indices);
            r->lparams = c->get_lparams();
            for (unsigned i = r->indices; i-- > 0; t = &app_fn(*t)) r->targets[i] = app_arg(*t);
            // Often the type of an index is itself a parameter or index.
            auto const & induct = fact(v.get_major_induct()).info;
            if (!induct || induct->get_lparams() != r->lparams) return nullptr;
            std::vector<expr const *> context;
            for (expr const * p = &induct->get_type(); is_pi(*p); p = &binding_body(*p)) {
                expr const & domain = binding_domain(*p);
                optional<level> sort;
                if (is_bvar(domain) && bvar_idx(domain) < nat(context.size())) {
                    expr const & type = *context[context.size() - 1 - bvar_idx(domain).get_small_value()];
                    if (is_sort(type)) sort = some_level(sort_level(type));
                }
                if (context.size() >= r->params) r->sorts.push_back(sort);
                context.push_back(&domain);
            }
            if (r->sorts.size() != r->indices) return nullptr;
        }
        for (recursor_rule const & rule : v.get_rules()) {
            auto const & c = fact(rule.get_cnstr()).info;
            if (!c || !c->is_constructor() || c->to_constructor_val().get_cidx() != r->rules.size()) return nullptr;
            unsigned fields = rule.get_nfields();
            if (fields > 100) return nullptr;
            expr const * body = &rule.get_rhs();
            for (unsigned i = 0; i < r->params + r->motives + r->minors + fields; ++i) {
                if (!is_lambda(*body)) return nullptr;
                body = &binding_body(*body);
            }
            unsigned n = get_app_num_args(*body);
            // fun params motives minors fields => minor fields recursive_results
            expr const & h = get_app_fn(*body);
            if (n < fields || !is_bvar(h) || !bvar_idx(h).is_small()) return nullptr;
            size_t i = bvar_idx(h).get_small_value();
            if (i < fields || i - fields >= r->minors) return nullptr;
            r->rules.push_back({fields, n - fields, static_cast<unsigned>(r->minors - 1 - (i - fields)), rule.get_rhs()});
        }
        if (r->nat && r->rules.size() != 2) return nullptr;
        return r;
    }
    Constant_ const & constant(name const & n) {
        Fact & f = fact(n);
        if (f.about) { settle(f); return *f.about; }
        Recording facts(*this, f.behind);
        std::unique_ptr<Constant_> about(new Constant_());
        Constant_ & c = *about;
        auto const & info = f.info;
        // Lean runs compiled code for these two, even if they are definitions.
        bool native = n == name{"Lean", "reduceBool"} || n == name{"Lean", "reduceNat"};
        if (info && !info->is_unsafe() && !native) {
            c.universes = length(info->get_lparams());
            c.op = c.universes ? None : nat_op(n);
            c.use = irrelevant(info->get_type());
            if (info->is_definition()) {
                if (info->to_definition_val().get_safety() == definition_safety::safe) {
                    c.kind = Constant_::Definition;
                    c.value = info->to_definition_val().get_value();
                    c.lparams = info->get_lparams();
                    c.height = info->get_hints().is_regular() ? info->get_hints().get_height() : ~0u;
                    c.arity = lambdas(c.value);
                    bool abbreviation = info->get_hints().is_abbrev();
                    c.generic = std::count(c.use.begin(), c.use.end(), Constant_::Type);
                    // Code that casts between types from arguments would not know them.
                    unsigned const usual = abbreviation ? 300 : 40, most = c.generic ? 1000 : usual;
                    unsigned budget = most;
                    scan = {};
                    bool complete = small(c.value, budget, abbreviation);
                    bool types = scan.types || (scan.casts && scan.sorts);
                    c.large = complete && most - budget > usual && c.generic && types;
                    c.inlined = complete && (most - budget <= usual || c.large);
                    c.casts_inside = c.inlined && scan.casts;
                    c.retypes = c.inlined && types;
                    c.casts = c.casts_inside && c.generic;
                }
            } else if (info->is_constructor()) {
                constructor_val v = info->to_constructor_val();
                c.params = v.get_nparams(); c.fields = v.get_nfields(); c.index = v.get_cidx(); c.induct = v.get_induct();
                c.arity = c.params + c.fields;
                if (c.arity <= 200) c.kind = Constant_::Ctor;
            } else if (info->is_recursor()) {
                c.rec = recursor(info->to_recursor_val(), info->get_type());
                c.induct = info->to_recursor_val().get_major_induct();
                if (c.rec) { c.kind = Constant_::Rec; c.arity = c.rec->major + 1; }
            } else if (quotients && n == name{"Quot", "mk"}) {
                c.kind = Constant_::Ctor; c.params = 2; c.fields = 1; c.arity = 3; c.induct = name("Quot");
            } else if (quotients && n == name{"Quot", "lift"}) {
                c.kind = Constant_::Lift; c.arity = 6;
            }
        }
        fresh.push_back(c.induct); // the others are part of the constants that were looked up
        f.about = std::move(about);
        f.settled = checker;
        return *f.about;
    }
    // The constructor of a type with only one, at its own universe parameters.
    expr pattern(name const & n) {
        auto info = fact(n).info;
        if (info && info->is_inductive() && length(info->to_inductive_val().get_cnstrs()) == 1)
            info = fact(head(info->to_inductive_val().get_cnstrs())).info;
        if (!info) throw Unsupported();
        return mk_constant(info->get_name(), lparams_to_levels(info->get_lparams()));
    }
    // The machine relies on the usual Nat and Bool. A file without the prelude
    // could declare something else under these names. A smaller limit for
    // numerals than the default would need checks after every operation.
    static bool standard(environment const & env) {
        auto shape = [&](char const * type, std::initializer_list<std::pair<char const *, unsigned>> ctors) {
            auto info = env.find(name(type));
            if (!info || !info->is_inductive() || !is_nil(info->get_lparams())) return false;
            inductive_val v = info->to_inductive_val();
            if (v.get_nparams() || v.get_nindices() || v.is_unsafe() || info->get_type() != mk_Type()) return false;
            lean::names const * rest = &v.get_cnstrs();
            for (auto const & c : ctors) {
                if (is_nil(*rest) || head(*rest) != name(name(type), c.first)) return false;
                auto ctor = env.find(head(*rest)); // missing while the kernel checks the type itself
                if (!ctor) return false;
                expr const type = ctor->get_type(), result = mk_constant(name(info->get_name()));
                if (type != (c.second ? mk_arrow(result, result) : result)) return false;
                rest = &tail(*rest);
            }
            return is_nil(*rest);
        };
        return g_nat_max_size >= LEAN_NAT_MAX_SIZE_DEFAULT && shape("Nat", {{"zero", 0}, {"succ", 1}}) &&
            shape("Bool", {{"false", 0}, {"true", 0}});
    }
    // The value of a definition at the levels of this occurrence.
    expr instance(Constant_ const & c, expr const & occurrence) {
        if (is_nil(c.lparams)) return c.value;
        levels const & ls = const_levels(occurrence);
        auto & known = const_cast<Constant_ &>(c).instances;
        for (auto const & i : known) if (i.first == ls) return i.second;
        if (length(ls) != length(c.lparams)) throw Unsupported();
        if (known.size() >= 100) known.clear();
        known.push_back({ls, instantiate_lparams(c.value, c.lparams, ls)});
        fresh.push_back(ls);
        fresh.push_back(known.back().second);
        instances.push_back(known.back().second);
        return known.back().second;
    }
    unsigned global(name const & n) {
        Constant_ const & c = constant(n);
        auto it = names.find(n);
        if (it != names.end()) return it->second;
        unsigned g;
        expr e = mk_constant(n);
        if (c.op != None) g = add_global(Pending, 0, 0, 0, e, true);
        else if (c.kind == Constant_::Ctor && c.arity == 0) g = add_global(Nullary, c.index, 0, 0, e, true);
        else if (c.kind == Constant_::Ctor) {
            g = add_global(Constructor, c.index, c.arity, c.params, e, true);
            add_global(c.fields == 0 ? Nullary : Unavailable, c.index, 0, 0, expr(), false);
        } else g = add_global(c.kind == Constant_::Other ? Unavailable : Pending, 0, 0, 0, e, true);
        names.emplace(n, g);
        return g;
    }
    unsigned global(expr const & e) {
        if (is_constant(e)) return global(const_name(e));
        auto it = terms.find(e);
        if (it != terms.end()) return it->second;
        unsigned g = add_global(Pending, 0, 0, 0, e, false);
        terms.emplace(e, g);
        return g;
    }
    Word literal(expr const & e) {
        nat const & n = lit_value(e).get_nat();
        if (n.is_small()) return immediate(n.get_small_value());
        for (auto const & l : literals) if (is_eqp(l.first, e)) return l.second;
        size_t at = code.size();
        size_t len = nat_size_in_bytes(n) / sizeof(Word);
        code.push_back(len);
        code.resize(at + 1 + len);
        export_limbs(n, code.data() + at + 1, len);
        Word w = (static_cast<Word>(at) << 3) | 6;
        if (literals.size() < 256) { literals.push_back({e, w}); fresh.push_back(e); }
        return w;
    }
    static void export_limbs(nat const & n, Word * out, size_t len) {
        static_assert(GMP_NUMB_BITS == 64 && sizeof(mp_limb_t) == sizeof(Word));
        mpz_t tmp;
        mpz_init(tmp);
        n.get_big_value().set(tmp);
        size_t count = 0;
        if (mpz_size(tmp) == len) mpz_export(out, &count, -1, sizeof(Word), 0, 0, tmp);
        mpz_clear(tmp);
        if (count != len) throw Unsupported();
    }

    Word kind(Word w) const { return (w & 7) == 0 ? heap[w >> 3] & 15 : 0; }
    bool is_nat(Word w) const {
        Word k = kind(w);
        return (w & 1) || (w & 7) == 6 || k == 6 || k == 10 || k == 11;
    }
    // The pointers refer to `small`, the literal pool, the heap or the arena.
    // A shifted number has the limbs of the original, see blooded_linear.
    struct Limbs {
        Word small, shift;
        Word const * data;
        size_t size, length;
        Limbs() {}
        Limbs(Limbs const &) = delete;
    };
    void limbs(Word w, Limbs & l) const {
        l.shift = 0;
        Word k = kind(w);
        Word const * p = heap.data() + (w >> 3);
        if (w & 1) { l.small = w >> 1; l.data = &l.small; l.size = l.small != 0; }
        else if (k == 11) { limbs(p[1], l); l.shift = p[2]; l.length = p[3]; return; }
        else if (k == 10) { l.data = arena.data + p[1]; l.size = p[2]; }
        else if (k == 6) { l.data = p + 1; l.size = *p >> 32; }
        else { l.data = code.data() + (w >> 3) + 1; l.size = l.data[-1]; }
        l.length = l.size;
    }
    // Returns the number of limbs, or -1.
    static long linear(Word * out, size_t n, int op, Limbs const & x, Limbs const & y) {
        return static_cast<long>(blooded_linear(out, n, op, x.data, x.size, x.shift, y.data, y.size, y.shift)) - 1;
    }
    nat number(Word w) const {
        if (w & 1) return nat::of_size_t(w >> 1);
        Limbs l;
        limbs(w, l);
        std::vector<Word> copy;
        if (l.shift) {
            copy.resize(l.length);
            if (linear(copy.data(), l.length, Shl, l, l) != static_cast<long>(l.length)) throw Unsupported();
            l.data = copy.data();
        }
        mpz_t tmp;
        mpz_init(tmp);
        mpz_import(tmp, l.length, -1, sizeof(Word), 0, 0, l.data);
        nat r{mpz(tmp)};
        mpz_clear(tmp);
        return r;
    }
    // Room for `size` more words on the heap and `wide` in the arena. Moves
    // everything if there is not enough.
    bool reserve(size_t size, size_t wide, bool & intact) {
        if (st[4] + size <= heap.size() && wide <= arena.budget) return true;
        st[11] = size;
        return collect(intact);
    }
    // Write out the numbers that the current instruction needs in memory.
    bool materialize(std::initializer_list<unsigned> operands, bool & intact) {
        size_t total = 0;
        Limbs l;
        for (unsigned i : operands) if (kind(operand(i)) == 11) { limbs(operand(i), l); total += l.length; }
        if (!reserve(0, total, intact)) return false;
        for (unsigned i : operands) {
            Word w = operand(i);
            if (kind(w) != 11) continue;
            limbs(w, l);
            size_t offset = arena.allocate(l.length);
            if (offset == Arena::none || linear(arena.data + offset, l.length, Shl, l, l) != static_cast<long>(l.length)) return false;
            arena.commit(w >> 3, offset, l.length);
            Word * p = heap.data() + (w >> 3);
            p[0] = 10 | (3ULL << 32);
            p[1] = offset;
            p[2] = l.length;
            p[3] = 0;
            st[6] += l.length / 4;
        }
        return true;
    }
    // Operand i of the current instruction.
    Word operand(unsigned i) const {
        Word w = code[st[1] + i];
        return (w & 7) == 4 ? regs[w >> 3] : w;
    }
    // Signed distance of a shift, and back.
    static long distance(Word shift) { return shift & 1 ? -static_cast<long>(shift >> 1) : static_cast<long>(shift >> 1); }
    static Word shift_word(long d) { return d < 0 ? 2 * static_cast<Word>(-d) + 1 : 2 * static_cast<Word>(d); }
    static size_t bits(Limbs const & l) { return l.size ? 64 * l.size - __builtin_clzll(l.data[l.size - 1]) : 0; }
    // k if x = 2^k, otherwise -1.
    static long exponent(Limbs const & x) {
        long e = static_cast<long>(blooded_exponent(x.data, x.size));
        return e ? e - 1 + distance(x.shift) : -1;
    }

    // Recent results of slow operations. Lean keeps the normal form of a term
    // that occurs in every iteration of a loop.
    struct Product {
        int op = None;
        std::vector<Word> x, y, value;
        size_t size() const { return x.size() + y.size() + value.size(); }
    };
    std::vector<Product> products; // by hash
    size_t product_words = 0;
    static bool slow(int op, Limbs const & x, Limbs const & y) {
        size_t n = std::min(x.size, y.size), m = std::max(x.size, y.size);
        return op == Pow ? y.size == 1 && *y.data >= 64 : op == Gcd ? m >= 12 : (op == Mul || op == Div || op == Mod) && n >= 12;
    }
    Product & product(int op, Limbs const & x, Limbs const & y) {
        if (products.empty()) products.resize(256);
        Word h = op;
        for (Limbs const * l : {&x, &y}) {
            h = (h ^ l->size) * 0x9e3779b97f4a7c15;
            if (l->size) h = ((h ^ l->data[0]) * 0x9e3779b97f4a7c15 ^ l->data[l->size - 1]) * 0x9e3779b97f4a7c15;
        }
        return products[h >> 56];
    }
    static bool matches(Product const & p, int op, Limbs const & x, Limbs const & y) {
        auto same = [](std::vector<Word> const & v, Limbs const & l) { return v.size() == l.size && std::equal(v.begin(), v.end(), l.data); };
        return p.op == op && same(p.x, x) && same(p.y, y);
    }
    void keep(Product & p, int op, Limbs const & x, Limbs const & y, Word const * out, size_t n) {
        size_t size = x.size + y.size + n;
        if (size > max_products) return;
        product_words -= p.size();
        if (product_words + size > max_products) {
            for (Product & q : products) q = Product();
            product_words = 0;
        }
        product_words += size;
        p.op = op;
        p.x.assign(x.data, x.data + x.size);
        p.y.assign(y.data, y.data + y.size);
        p.value.assign(out, out + n);
    }

    // Finish an OP instruction whose operands are too long for the machine's
    // own loops. The limits are the kernel's. Exceeding one declines, and the
    // ordinary path then reports the error.
    bool large_operation(bool & intact) {
        static_assert(GMP_NUMB_BITS == 64 && sizeof(mp_limb_t) == sizeof(Word));
        count(stats.host_ops, 1);
        int op = st[10];
        Limbs x, y;
        limbs(operand(3), x);
        limbs(operand(4), y);
        size_t need, max = g_nat_max_size / sizeof(Word);
        unsigned moved = 3; // operand of a shift
        long by = 0, mask = -1;
        nat other;
        Product * place = nullptr;
        std::vector<Word> const * known = nullptr;
        if (op == Mul || op == Div || op == Mod) {
            // Powers of two only move or drop bits.
            long e = exponent(y);
            if (e < 0 && op == Mul && (e = exponent(x)) >= 0) {
                moved = 4;
                limbs(operand(4), x);
                limbs(operand(3), y);
            }
            if (e >= 0) {
                if (op == Mod) mask = e; else { by = op == Mul ? e : -e; op = Shl; }
            }
        } else if (op == Shl || op == Shr) {
            if (!x.size || (op == Shr && y.length > 1)) { st[7] = immediate(0); return true; }
            Word k = y.size ? *y.data : 0;
            if (op == Shr) k = std::min<Word>(k, 1ULL << 40);
            else if (y.length > 1 || k > UINT_MAX || x.length * sizeof(Word) + k / 8 + 1 > g_nat_max_size) return false; // as Lean
            by = op == Shl ? static_cast<long>(k) : -static_cast<long>(k);
            op = Shl;
        }
        if (op == Shl) {
            // Shifts add up, unless the first one dropped bits that the second would need.
            long before = distance(x.shift), size = static_cast<long>(bits(x)) + before + by;
            if (before < 0 && by > 0) { st[0] = 0; return materialize({moved}, intact); }
            if (!x.size || size <= 0) { st[7] = immediate(0); return true; }
            need = (size + 63) / 64;
            x.shift = shift_word(before + by);
            if (need > max) return false;
            // Leave a long result to the operation that uses it, but do not keep
            // a much longer number alive for it.
            if (need >= Arena::wide && 2 * need > x.size) {
                if (!reserve(4, 0, intact)) return false;
                Word base = operand(moved);
                if (kind(base) == 11) base = heap[(base >> 3) + 1];
                Word * p = heap.data() + st[4];
                p[0] = 11 | (3ULL << 32);
                p[1] = base;
                p[2] = x.shift;
                p[3] = need;
                st[7] = st[4] << 3;
                st[4] += 4;
                st[6] += 2;
                return true;
            }
        } else if (mask >= 0) {
            need = std::min<size_t>(x.length, (mask + 63) / 64);
            if (!need) { st[7] = immediate(0); return true; }
        } else {
            bool pass = op == Add || op == Sub || op == Land || op == Lor || op == Xor;
            if (!pass && (x.shift || y.shift)) { st[0] = 0; return materialize({3, 4}, intact); }
            if (slow(op, x, y)) {
                place = &product(op, x, y);
                if (matches(*place, op, x, y)) known = &place->value;
            }
            if (known && known->empty()) { st[7] = immediate(0); return true; }
            if (known) need = known->size(); else switch (op) {
            case Add: case Lor: case Xor: need = std::max(x.length, y.length) + 1; break;
            case Sub: need = x.length; break;
            case Land: need = std::min(x.length, y.length); break;
            case Div: case Mod: need = x.size + 1; break;
            case Mul: need = x.size + y.size; break;
            case Pow: case Gcd: {
                if (op == Pow) { // the limits of Lean, before anything is copied
                    Word k = y.size ? *y.data : 0;
                    if (y.size > 1 || k > UINT_MAX) return false;
                    if ((x.size > 1 || (x.size && *x.data > 1)) && k && x.size * sizeof(Word) > g_nat_max_size / k) return false;
                }
                nat a = number(operand(3)), b = number(operand(4));
                other = nat(op == Pow ? nat_pow(a.raw(), b.raw()) : nat_gcd(a.raw(), b.raw()));
                if (other.is_small()) {
                    Word small = other.get_small_value();
                    if (place) keep(*place, op, x, y, &small, small != 0);
                    st[7] = immediate(small);
                    return true;
                }
                need = nat_size_in_bytes(other) / sizeof(Word);
                break;
            }
            default: return false;
            }
        }
        if (need > max + 2) return false;
        bool costly = !known && (op == Mul || op == Div || op == Gcd || op == Pow || (op == Mod && mask < 0));
        st[6] += need / 4;
        if (costly) st[6] += std::min<size_t>(64, op == Pow ? need : std::min(x.size, y.size)) * need / 16;
        size_t offset = Arena::none;
        Word shift = x.shift;
        if (!reserve(need >= Arena::wide ? Arena::wide + 1 : need + 2, need >= Arena::wide ? need : 0, intact)) return false;
        // A collection moves the operands.
        limbs(operand(moved), x);
        limbs(operand(moved == 3 ? 4 : 3), y);
        x.shift = shift;
        Word * out = heap.data() + st[4] + 1;
        if (need >= Arena::wide) {
            offset = arena.allocate(need);
            if (offset == Arena::none) return false;
            out = arena.data + offset;
        }
        size_t n = 0;
        auto copy = [&] { std::copy(x.data, x.data + x.size, out); n = x.size; };
        Limbs const & a = x.size >= y.size ? x : y;
        Limbs const & b = x.size >= y.size ? y : x;
        if (known) { std::copy(known->begin(), known->end(), out); n = need; }
        else switch (op) {
        case Mul: if (b.size) { n = need; mpn_mul(out, a.data, a.size, b.data, b.size); } break;
        case Div: case Mod: {
            if (mask >= 0) {
                if (linear(out, need, Shl, x, x) < 0) return false;
                if (mask / 64 < static_cast<long>(need)) out[mask / 64] &= (1ULL << mask % 64) - 1;
                n = need;
                break;
            }
            if (!y.size || x.size < y.size) { if (op == Mod) copy(); break; }
            std::vector<Word> rest(op == Div ? y.size : x.size - y.size + 1);
            if (op == Div) { n = x.size - y.size + 1; mpn_tdiv_qr(out, rest.data(), 0, x.data, x.size, y.data, y.size); }
            else { n = y.size; mpn_tdiv_qr(rest.data(), out, 0, x.data, x.size, y.data, y.size); }
            break;
        }
        case Pow: case Gcd: n = need; export_limbs(other, out, n); break;
        default: {
            long r = linear(out, need, op, x, y);
            if (r < 0) return false;
            n = r;
        }
        }
        while (n && !out[n - 1]) --n;
        if (n > max) return false;
        if (place && !known) keep(*place, op, x, y, out, n);
        if (n == 0) st[7] = immediate(0);
        else if (n == 1 && out[0] < (1ULL << 63)) st[7] = immediate(out[0]);
        else {
            Word * object = heap.data() + st[4];
            st[7] = st[4] << 3;
            if (n >= Arena::wide) {
                arena.commit(st[4], offset, n);
                object[0] = 10 | (2ULL << 32);
                object[1] = offset;
                object[2] = n;
                st[4] += 3;
            } else {
                if (offset != Arena::none) std::copy(out, out + n, object + 1);
                object[0] = 6 | (static_cast<Word>(n) << 32);
                st[4] += n + 1;
            }
        }
        return true;
    }

    // Nothing refers to the blocks and literals of an unfinished unit.
    void truncate(size_t size) {
        for (auto const & b : finished) {
            anonymous.erase(b.second);
            auto range = blocks.equal_range(b.first);
            for (auto it = range.first; it != range.second; ++it) if (it->second == b.second) { blocks.erase(it); break; }
        }
        while (!literals.empty() && (literals.back().second >> 3) >= size) literals.pop_back();
        code.resize(size);
    }
    // Make a pending global usable.
    void compile(unsigned g) {
        if (units.at(g).kind == Pending) translate(g);
        else {
            for (Fact * f : units[g].facts) settle(*f);
            count(stats.reused, 1);
        }
        Unit const & u = units[g];
        Word * p = glob.data() + 4 * static_cast<size_t>(g);
        p[0] = u.kind; p[1] = u.address; p[2] = u.arity; p[3] = u.kind == Constant ? u.address : 0;
        confirmed.push_back(g);
    }
    void translate(unsigned g) {
        std::vector<Fact *> used;
        Recording recording(*this, used);
        expr e = sources.at(g);
        flet<Origin> from(inner, origin[g] == Term ? Term : Part);
        unsigned arity = 0;
        Word address = 0;
        size_t before = code.size();
        // Expand less if the code gets too large.
        enum { Large, Small, Nothing };
        for (int expand = Large; expand <= Nothing; ++expand) {
            Compiler c(*this);
            struct Charge { Machine & m; Compiler & c; bool term; ~Charge() {
                m.work += steps_per_node * c.spent;
                if (term) m.leisure -= std::min(m.leisure, c.spent);
                if (term && c.enlarged) m.effort -= std::min(m.effort, c.spent);
            } } charge{*this, c, origin[g] == Term};
            // Lean unrolls loops into thousands of terms that contain each other.
            c.hurried = charge.term && !leisure;
            c.large = expand == Large && (!charge.term || effort);
            if (expand == Nothing) { c.inlines = c.copies = 0; c.fuel = 400000; }
            finished.clear();
            parts.clear();
            try {
                if (origin[g] == Name) {
                    Constant_ const & info = constant(const_name(e));
                    address = info.op != None || info.kind != Constant_::Definition
                        ? c.wrapper(const_name(e), info, arity) : c.compile(info.value, arity);
                } else address = c.compile(e, arity);
                // Large definitions must not use up what the rest needs.
                if (c.enlarged && c.exhausted()) throw Unsupported();
                break;
            } catch (Unsupported &) {
                address = 0;
                truncate(before);
                if (!c.enlarged) expand = std::max<int>(expand, Small);
                if (debug) { std::cerr << "machine: cannot compile "; print(e); std::cerr << "\n"; }
            }
        }
        count(stats.units, 1);
        count(stats.code_words, code.size() - before);
        if (!address || code.size() > (1u << 27)) units[g] = {Unavailable, 0, 0, std::move(used), {}};
        else {
            std::sort(parts.begin(), parts.end());
            parts.erase(std::unique(parts.begin(), parts.end()), parts.end());
            units[g] = {arity ? Function : Constant, address, arity, std::move(used), parts};
        }
    }

    Word const * wide() const { static const Word nothing = 0; return arena.data ? arena.data : &nothing; }
    bool collect(bool & intact) {
        size_t used = st[4], need = st[11];
        // Shared results must not dominate memory.
        size_t weight = kept + arena.live / 4;
        st[14] = weight > (1u << 24) ? 2 : weight > (1u << 21) ? 1 : 0;
        if (spare.size() < heap.size()) spare.resize(heap.size());
        Word live = blooded_collect(code.data(), code.size(), glob.data(), glob.size(), heap.data(), heap.size(),
            spare.data(), spare.size(), stack.data(), stack.size(), regs.data(), regs.size(), st, state_words, memo.data(), memo.size(), wide(), arena.top);
        if (blood_last_trap_code() || !live) {
            if (debug) std::cerr << "machine: collection failed: " << blood_last_trap_msg() << "\n";
            intact = false;
            return false;
        }
        if (!arena.blocks.empty()) arena.sweep(heap.data(), live + memo.size() / 8);
        heap.swap(spare);
        count(stats.collections, 1);
        count(stats.copied_words, live);
        kept = live;
        pass(live / 4);
        if (blooded::profile) {
            unsigned long seen = stats.peak_words.load();
            while (seen < used && !stats.peak_words.compare_exchange_weak(seen, used)) {}
        }
        size_t size = heap.size();
        while (live + need > size / 4) size *= 2;
        if (size > heap.size()) {
            if (size > max_heap) {
                size = max_heap;
                if (live + need + size / 16 > size) return false; // or collections would dominate
            }
            if (size > heap.size()) heap.resize(size);
        }
        return true;
    }

    void clear_memo() { memo.clear(memo.size()); }
    // Every entry of a larger table comes from the old set with the same hash.
    void grow_memo() {
        size_t entries = memo.size() - memo_sites;
        st[13] = 0;
        if (entries >= max_memo) return;
        Space next;
        next.resize(memo_sites + 4 * entries);
        std::copy(memo.data(), memo.data() + memo_sites, next.data());
        for (size_t i = memo_sites; i < memo.size(); i += 4) {
            if (!memo[i]) continue;
            size_t at = memo_sites + ((memo[i] >> 3) % (4 * entries / 8)) * 8;
            if (next[at]) at += 4;
            std::copy(memo.data() + i, memo.data() + i + 4, next.data() + at);
        }
        memo.swap(next);
    }
    // Leave an unfinished run. Usually everything evaluated so far stays valid.
    void abandon(bool intact) {
        if (intact && blooded_unwind(code.data(), code.size(), glob.data(), glob.size(), heap.data(), heap.size(),
                stack.data(), stack.size(), st, state_words) && !blood_last_trap_code()) return;
        lost += st[6] - since;
        since = st[6];
        forget();
    }
    // Forget all values but atoms. The others may refer to suspensions that
    // were interrupted.
    void forget() {
        st[3] = 0; st[4] = 1; st[5] = 0; st[13] = 0; st[16] = 0; st[30] = 0;
        if (!arena.blocks.empty()) arena.clear();
        clear_memo();
        auto drop = [&](unsigned g) {
            Word kind = glob[4 * static_cast<size_t>(g)], v = glob[4 * static_cast<size_t>(g) + 1];
            auto atom = [&] { return (v & 1) || (v & 7) == 6 || ((v & 7) == 2 && glob[4 * (v >> 3)] == Nullary); };
            if (kind == Busy || (kind == Evaluated && !atom())) unset(g);
        };
        for (unsigned g : confirmed) { drop(g); for (unsigned b : units[g].blocks) drop(b); }
    }
    void unset(unsigned g) {
        Word * p = glob.data() + 4 * static_cast<size_t>(g);
        if (p[0] == Busy || p[0] == Evaluated) { p[0] = Constant; p[1] = p[3]; }
    }

    // Lean's own reduction starts over after a run that exceeded a limit, and
    // may need the memory.
    void shrink() {
        forget();
        std::vector<Product>().swap(products);
        product_words = 0;
        kept = 0;
        for (Space * p : {&heap, &spare, &stack}) p->release();
        heap.resize(first_heap);
        stack.resize(first_stack);
        if (memo.size() > memo_sites + first_memo) { memo.release(); memo.resize(memo_sites + first_memo); }
        if (credit <= 0 && code.size() > max_code) { std::vector<Word>().swap(code); std::vector<Word>().swap(glob); }
    }

    optional<expr> result() {
        Word v = st[2];
        if (is_nat(v)) return some_expr(mk_lit(lean::literal(number(v))));
        if ((v & 7) != 2) return none_expr();
        size_t g = v >> 3;
        if (glob[4 * g] != Nullary || origin[g] != Name) return none_expr();
        auto info = env->find(const_name(sources[g]));
        if (!info || length(info->get_lparams()) != 0) return none_expr();
        // The name in `sources` can come from a file that an earlier user of the
        // machine imported and unmaps while the result is still in use.
        for (name const * b : {g_bool_true, bool_false})
            if (info->get_name() == *b) return some_expr(mk_constant(*b));
        return some_expr(mk_constant(info->get_name()));
    }

    // Whole terms can be exponentially large in print.
    void print(expr const & e) const {
        if (debug > 1 || is_constant(get_app_fn(e))) std::cerr << (debug > 1 ? e : get_app_fn(e));
        else std::cerr << "<term>";
    }
    // Print where a run got stuck.
    void describe(Word w) const {
        if ((w & 7) == 4) w = regs[w >> 3];
        for (int i = 0; i < 100 && (w & 7) == 0 && (heap[w >> 3] & 15) == 7; ++i) w = heap[(w >> 3) + 1];
        if (w & 1) std::cerr << (w >> 1);
        else if (w == proof || w == erased) std::cerr << (w == proof ? "<proof>" : "<type>");
        else if ((w & 7) == 0) std::cerr << "<object " << (heap[w >> 3] & 0xffffffff) << ">";
        else if ((w & 7) == 2) {
            expr const & e = sources[w >> 3];
            if (e.raw() == expr().raw()) std::cerr << "<anonymous>"; else print(e);
            std::cerr << " (kind " << glob[4 * (w >> 3)] << ")";
        }
        else std::cerr << "<literal>";
    }
    void explain() const {
        std::cerr << "machine: stuck ";
        if (st[0] == 1) { std::cerr << "on "; describe(st[2]); }
        else if (st[0] == 0 && code[st[1]] == Same) {
            std::cerr << "at a cast from "; describe(code[st[1] + 1]); std::cerr << " to "; describe(code[st[1] + 2]);
        } else if (st[0] == 0 && code[st[1]] == Stuck) std::cerr << "at unsupported code";
        std::cerr << "\n";
    }

    // Lean counts reductions. It does no work for long numbers, translation and
    // collections, and it may see that two terms agree without computing them.
    Word comparing() const { return st[9] + (st[28] && st[6] > st[28] ? st[6] - st[28] : 0); }
    Word free() const { return aside + st[8] + comparing(); }
    void pass(Word time) {
        st[6] += time;
        if (!st[28]) aside += time;
    }
    // Time for comparisons beyond half of the other time.
    static Word excess(Word all, Word compared) { return compared - std::min(compared, (all - compared) / 2); }

    // Lean's own reduction with a small budget. It ends early on some programs
    // that take long here, for example if it recognizes more repeated calls.
    // Fresh caches keep the memory of a failed trial from staying around. Long
    // numbers take more time than the heartbeats suggest.
    optional<expr> trial(expr const & e, double seconds, std::optional<size_t> limit) {
        Disable guard;
        flet<double> stop(deadline, processor_time() + seconds);
        size_t budget = static_cast<size_t>(seconds * heartbeats_per_second);
        if (limit) budget = std::min(budget, *limit);
        if (!budget) return none_expr(); // would mean no limit
        scope_heartbeat used(0);
        scope_max_heartbeat most(budget);
        uint64_t before = get_num_heartbeats();
        try {
            expr r = type_checker(*env).whnf(e);
            trial_cost = heartbeats();
            trial_allocations = get_num_heartbeats() - before;
            if (is_atom(r)) return some_expr(r);
        } catch (throwable &) {}
        return none_expr();
    }

    // Evaluate e, or explain why not. The steps so far are st[6]. An intact
    // state can be unwound.
    // The heartbeats left are `limit`, if there is a limit. If Lean's own
    // reduction was faster, the run is not finished but there is a result.
    optional<expr> attempt(expr const & e, char const * & reason, bool & intact, bool & finished, std::optional<size_t> limit) {
        Word begin = st[6];
        auto heartbeats = [&, start = free()] { return (st[6] - begin - (free() - start)) / steps_per_heartbeat; };
        unsigned g;
        try { g = global(e); } catch (Unsupported &) { return none_expr(); }
        st[0] = 1; st[2] = global_word(g); st[3] = 0; st[5] = 0;
        Word compared = comparing();
        double started = processor_time(), next_trial = first_trial;
        unsigned turns = 0;
        while (true) {
            intact = false;
            check_system("blooded: machine", true);
            if (st[13] > (memo.size() - memo_sites) / 8 && !memo.empty()) grow_memo();
            Word status = blooded_run(code.data(), code.size(), glob.data(), glob.size(), heap.data(), heap.size(),
                stack.data(), stack.size(), regs.data(), regs.size(), st, state_words, memo.data(), memo.size(), wide(), arena.top, chunk);
            if (blood_last_trap_code()) { count(stats.traps); reason = blood_last_trap_msg(); return none_expr(); }
            pass((st[27] >> 5) * search_time);
            st[27] = 0;
            if (status == 0) { reason = "malformed code"; return none_expr(); }
            intact = true;
            if (status == 1) {
                auto r = result();
                if (r) finished = true; else reason = "result is not a literal";
                return r;
            }
            if (st[6] - begin > max_time) { reason = "step limit"; return none_expr(); }
            // Lean may see that two terms agree without computing them.
            if (excess(st[6] - begin, comparing() - compared) > cast_time) { reason = "long comparison"; return none_expr(); }
            if (limit && heartbeats() > *limit) { reason = "heartbeats"; return none_expr(); }
            if ((status == 2 || ++turns % 64 == 0) && next_trial <= last_trial) {
                double spent = processor_time() - started;
                if (spent > next_trial) {
                    if (auto r = trial(e, spent * trial_share, limit)) return r;
                    next_trial = 2 * (processor_time() - started);
                }
            }
            if (status == 2) continue;
            if (status == 3) {
                compile(st[7]);
                if (sites && memo.empty()) memo.clear(memo_sites + first_memo);
                pass(256 + work);
                work = 0;
            } else if (status == 4) {
                if (!collect(intact)) { reason = "heap limit"; full = true; return none_expr(); }
            } else if (status == 5) {
                if (stack.size() >= max_stack) { reason = "stack limit"; full = true; return none_expr(); }
                stack.resize(stack.size() * 2);
            } else if (status == 6) {
                // This can include collections.
                Word before = st[6], earlier = aside;
                bool done = large_operation(intact);
                Word cost = st[6] - before;
                st[6] = before;
                aside = earlier;
                pass(cost);
                if (!done) {
                    // Lean will usually refuse it too, and ask about every part before.
                    credit -= first_credit / 8;
                    reason = "large operation";
                    if (blood_last_trap_code()) { count(stats.traps); reason = blood_last_trap_msg(); }
                    return none_expr();
                }
            } else {
                if (debug) explain();
                return none_expr();
            }
        }
    }

    optional<expr> run(expr const & e) {
        if (credit <= 0) return none_expr();
        if (!blooded::ready()) { count(stats.traps); return none_expr(); }
        st[28] = 0;
        Word begin = st[6], start = free(), compared = comparing();
        std::optional<size_t> limit;
        if (size_t max = get_max_heartbeat()) limit = max - std::min(max, heartbeats());
        optional<expr> r;
        char const * reason = "unsupported";
        struct Restore { // also on interruption
            Machine & m; bool ok = false, intact = false;
            ~Restore() {
                if (ok) return;
                m.abandon(intact);
                if (m.credit <= 0 || m.full) m.shrink();
                m.full = false;
            }
        } restore{*this};
        {
            // Lean's own reduction must find the counter unchanged if it has to
            // start over. Every limit except cancellation declines.
            Uncounted scope;
            auto give_up = [&] { restore.ok = restore.intact = false; credit = 0; broken = true; reason = "resource limit"; };
            try { r = attempt(e, reason, restore.intact, restore.ok, limit); }
            catch (throwable &) { give_up(); }
            catch (std::bad_alloc &) { give_up(); }
            catch (std::length_error &) { give_up(); }
        }
        Word spent = st[6] - begin;
        count(stats.steps, spent);
        if (r && restore.ok) {
            Word again = std::min(spent, lost);
            lost -= again;
            credit -= static_cast<long>(again);
            if (limit && blooded::mode == blooded::Mode::blood) charge((spent - std::min(spent, free() - start)) / steps_per_heartbeat);
            // Many short comparisons take as much time as a long one.
            cast_credit -= static_cast<long>(excess(spent, comparing() - compared));
            if (cast_credit <= 0) credit = 0;
        } else if (r) {
            // The next terms are probably of the same kind.
            credit = 0;
            count(stats.outrun, 1);
            if (blooded::mode == blooded::Mode::blood) {
                if (limit) charge(trial_cost);
                add_heartbeats(trial_allocations);
            }
        } else {
            credit -= static_cast<long>(spent) + 1000;
            count(stats.declined, 1);
            if (debug) {
                std::cerr << "machine: declined (" << reason << ") ";
                print(e);
                std::cerr << "\n";
            }
        }
        return r;
    }
};

#include "translate.inc"

// What belongs to one type checker state, which owns the caches. It dies with
// that state, so an address can never refer to a stale environment.
struct Session {
    void * key;
    std::unique_ptr<Machine> machine;
    // The closed values of let variables, or none if a value depends on a
    // variable without one. The names are unique in the state.
    std::unordered_map<name, optional<expr>, NameHash> values;
    // The same for terms with such variables. Lean asks about many terms that
    // share most of their parts. The keys are addresses.
    struct Address {
        size_t operator()(expr const & e) const { return (reinterpret_cast<size_t>(e.raw()) >> 3) * 0x9e3779b97f4a7c15; }
        bool operator()(expr const & a, expr const & b) const { return is_eqp(a, b); }
    };
    std::unordered_map<expr, optional<expr>, Address, Address> terms;

    // Replace let variables by their values, as Lean does when it reduces e.
    // Certificates often keep their data in such variables.
    optional<expr> close(local_ctx const & lctx, expr const & e) {
        if (!has_fvar(e)) return some_expr(e);
        if (terms.size() > max_terms) terms.clear();
        std::vector<expr> todo{e};
        // The closed term, or null if it is not known yet and comes first.
        auto part = [&](expr const & t) -> optional<expr> const * {
            auto it = terms.find(t);
            if (it != terms.end()) return &it->second;
            todo.push_back(t);
            return nullptr;
        };
        while (!todo.empty()) {
            if (todo.size() > max_terms) return none_expr(); // the context may have a cycle
            expr const t = todo.back();
            if (is_fvar(t)) {
                auto known = values.find(fvar_name(t));
                if (known == values.end()) {
                    optional<expr> v;
                    if (auto d = lctx.find_local_decl(t)) v = d->get_value();
                    if (v && has_fvar(*v)) {
                        auto closed = part(*v);
                        if (!closed) continue;
                        v = optional<expr>(*closed);
                    }
                    known = values.emplace(fvar_name(t), v).first;
                }
                terms.emplace(t, known->second);
                todo.pop_back();
                continue;
            }
            expr const * parts[3];
            unsigned n = 0;
            switch (t.kind()) {
            case expr_kind::App: parts[n++] = &app_arg(t); parts[n++] = &app_fn(t); break;
            case expr_kind::Lambda: case expr_kind::Pi: parts[n++] = &binding_domain(t); parts[n++] = &binding_body(t); break;
            case expr_kind::Let: parts[n++] = &let_type(t); parts[n++] = &let_value(t); parts[n++] = &let_body(t); break;
            case expr_kind::MData: parts[n++] = &mdata_expr(t); break;
            case expr_kind::Proj: parts[n++] = &proj_expr(t); break;
            default: lean_unreachable();
            }
            expr closed[3];
            bool wait = false, open = false;
            for (unsigned i = 0; i < n && !wait && !open; ++i) {
                if (!has_fvar(*parts[i])) { closed[i] = *parts[i]; continue; }
                auto p = part(*parts[i]);
                if (!p) wait = true; else if (!*p) open = true; else closed[i] = **p;
            }
            if (wait) continue;
            optional<expr> r;
            if (!open) switch (t.kind()) {
            case expr_kind::App: r = mk_app(closed[1], closed[0]); break;
            case expr_kind::Lambda: case expr_kind::Pi: r = update_binding(t, closed[0], closed[1]); break;
            case expr_kind::Let: r = update_let(t, closed[0], closed[1], closed[2]); break;
            case expr_kind::MData: r = update_mdata(t, closed[0]); break;
            default: r = update_proj(t, closed[0]); break;
            }
            terms.emplace(t, r);
            todo.pop_back();
        }
        return terms.find(e)->second;
    }
};
static thread_local std::vector<Session> sessions;

static Session & session(void * key) {
    for (Session & s : sessions) if (s.key == key) return s;
    sessions.push_back({key, nullptr, {}, {}});
    return sessions.back();
}
static std::unique_ptr<Machine> machine(environment const & env) {
    std::unique_ptr<Machine> m;
    {
        std::lock_guard<std::mutex> guard(idle.lock);
        if (!idle.machines.empty()) {
            m.reset(idle.machines.back());
            idle.machines.pop_back();
            m->borrowed.on = true;
            ++idle.borrowed;
        }
    }
    if (!m || !m->renew(env)) { m.reset(); m.reset(new Machine(env)); }
    return m;
}
static void release(void * key) {
    std::vector<std::unique_ptr<Machine>> late; // to destroy without the lock
    for (size_t i = sessions.size(); i-- > 0;) {
        if (sessions[i].key != key) continue;
        std::unique_ptr<Machine> m = std::move(sessions[i].machine);
        sessions.erase(sessions.begin() + i);
        try { if (!m || !m->retire()) continue; } catch (std::bad_alloc &) { continue; }
        std::lock_guard<std::mutex> guard(idle.lock);
        if (idle.machines.size() >= max_idle || !idle.regions.empty()) { late.push_back(std::move(m)); continue; }
        if (m->borrowed.on) { m->borrowed.on = false; --idle.borrowed; }
        idle.machines.push_back(m.release());
    }
}

// The patch gives Lean's own function another name.
extern "C" LEAN_EXPORT lean_object * lean_compacted_region_free(lean_object * region, lean_object *) {
    usual_imports.store(nullptr, std::memory_order_relaxed);
    std::vector<Machine *> machines;
    Borrowed all; // the machines that end here count as in use until then
    {
        std::lock_guard<std::mutex> guard(idle.lock);
        machines.swap(idle.machines);
        all.on = true;
        ++idle.borrowed;
        lean_mark_mt(region);
        idle.regions.push_back(region);
    }
    for (Machine * m : machines) delete m;
    return lean_io_result_mk_ok(lean_box(0));
}

static bool is_atom(expr const & e) {
    return is_nat_lit_ext(e) || is_constant(e, *g_bool_true) || is_constant(e, *bool_false);
}
static bool same_atom(expr const & a, expr const & b) {
    if (is_nat_lit_ext(a) && is_nat_lit_ext(b)) return get_nat_val(a) == get_nat_val(b);
    return a == b;
}
// Numerals and constructors gain nothing from a separate evaluator. A variable
// with a value counts, because Lean would not compute with it but follow the
// definitions of Nat.add and others, and then ask for a term that counts down
// from a large number.
static bool is_computation(local_ctx const & lctx, expr const & e) {
    if (is_fvar(e)) return is_let_fvar(lctx, e);
    if (is_app(e)) return !is_constant(get_app_fn(e), *of_nat);
    return (is_constant(e) || is_proj(e) || is_let(e)) && !is_atom(e);
}
static bool arithmetic(local_ctx const & lctx, expr const & e, unsigned nargs) {
    if (nargs < 1 || nargs > 2) return false;
    expr const & f = get_app_fn(e);
    if (!is_constant(f) || !is_nil(const_levels(f)) || nat_op(const_name(f)) == None) return false;
    if (deadline && processor_time() > deadline) throw exception("trial took too long");
    return is_computation(lctx, app_arg(e)) || (nargs == 2 && is_computation(lctx, app_arg(app_fn(e))));
}

// Evaluate a term of type Nat or Bool that has a closed value. In shadow mode
// this only reports disagreements with the original computation, and the caller
// goes on as usual.
template<typename F>
static optional<expr> evaluate(environment const & env, local_ctx const & lctx, void * key, expr const & t, F const & original) {
    if (disabled || blooded::mode == blooded::Mode::original || has_loose_bvars(t) || has_mvar(t)) return none_expr();
    Session & s = session(key);
    if (s.machine && s.machine->credit <= 0) return none_expr();
    optional<expr> closed = s.close(lctx, t);
    if (!closed) return closed;
    expr const & e = *closed;
    if (!s.machine) s.machine = machine(env);
    optional<expr> r;
    try { r = s.machine->run(e); }
    catch (Stale &) {
        // Start over without the translations of earlier checkers.
        count(stats.stale, 1);
        s.machine.reset();
        s.machine.reset(new Machine(env));
        r = s.machine->run(e);
    }
    if (!r) return r;
    if (blooded::mode == blooded::Mode::blood) {
        count(stats.delegated, 1);
        return r;
    }
    Disable guard;
    expr trusted = original();
    count(stats.compared, 1);
    bool same = same_atom(trusted, *r);
    if (!same) {
        count(stats.mismatches);
        std::cerr << "blooded mismatch in abstract machine: " << e << "\n  machine: " << *r << "\n  kernel: " << trusted << "\n";
    }
    return none_expr();
}
} // namespace machine
