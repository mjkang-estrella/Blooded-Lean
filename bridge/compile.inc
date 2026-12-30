// Included in namespace lean, inside namespace machine. Translates kernel
// expressions to the instruction set of kernel/machine.blood.
//
// Beta, delta, projection and constructor reduction may happen during
// translation. They only choose which closed or captured expression to
// evaluate, so they follow Lean's conversion rules. Unsupported forms raise
// Unsupported, or become an instruction that declines if it is ever reached.
using Word = uint64_t;
struct Unsupported {};
constexpr unsigned max_locals = 250;
struct Unsplittable {}; // see Compiler::split

// Globals 0 and 1 are never evaluated. Proofs in a constructor get their own
// word because they do not matter when two values are compared.
constexpr Word proof = 2, erased = (1 << 3) | 2;
constexpr Word immediate(size_t n) { return (static_cast<Word>(n) << 1) | 1; }
constexpr Word global_word(unsigned g) { return (static_cast<Word>(g) << 3) | 2; }
enum GlobalKind : Word { Pending, Function, Constant, Evaluated, Constructor, Busy, Unavailable, Nullary };
enum Object : Word { Thunk = 1, Apply = 2, Closure = 3, Partial = 4, Data = 5 };
enum Instruction : Word { Tail, Push, Force, Make, Close, Op, Switch, NatCase, Ret, Lazy, WindowOp, Field, Compare, Same, Stuck, Share, ResidueOp };
enum NatOp : int { Add = 0, Sub, Mul, Pow, Beq, Ble, Div, Mod, Gcd, Land, Lor, Xor, Shl, Shr, Succ = 100, None = -1 };

struct NameHash { size_t operator()(name const & n) const { return n.hash(); } };
struct ExprHash { size_t operator()(expr const & e) const { return hash(e); } };

struct Recursor {
    unsigned params, motives, minors, indices, major;
    unsigned motive; // the one for the major premise
    bool k, nat;
    std::vector<expr> targets; // for rule K: indices of the constructor in terms of the parameters
    names lparams;             // and of these universe parameters
    std::vector<optional<level>> sorts; // for rule K: universe of the type of each index, if it is plain
    struct Rule { unsigned fields, recursive, minor; expr rhs; };
    std::vector<Rule> rules; // in constructor order, minor = step function index
};
// Facts about a constant, kept with the machine, see Machine::constant.
struct Constant_ {
    enum Kind { Definition, Ctor, Rec, Lift, Other } kind = Other;
    int op = None;
    unsigned arity = 0, params = 0, fields = 0, index = 0, universes = 0;
    name induct; // of a constructor or recursor
    bool inlined = false, casts = false; // a small definition, one that casts between types it takes as arguments
    bool generic = false;      // a definition that takes types as arguments
    bool casts_inside = false; // the same for any types, also in definitions that it expands
    bool retypes = false;      // and along an equation between types
    bool large = false;        // expanded only for this reason
    unsigned height = 0; // definitions with a larger one unfold first
    static constexpr unsigned low = 32;
    expr value;
    names lparams;
    std::vector<std::pair<levels, expr>> instances; // value at particular universe levels
    enum Use : char { Needed, Type, Proof };
    std::vector<char> use; // arguments that are types or proofs are erased
    char use_of(size_t i) const { return i < use.size() ? use[i] : Needed; }
    std::unique_ptr<Recursor> rec;
};

struct Block;
// An expression in a compile time environment, or a named runtime value.
struct Val {
    int bind = -1;
    expr e;
    int env = -1;
    unsigned depth = 0; // of definitions around e, see max_depth
    bool operator==(Val const & o) const {
        return bind == o.bind && (bind >= 0 || (env == o.env && (is_eqp(e, o.e) || (env < 0 && e == o.e))));
    }
};
struct Binding {
    Block * owner;
    bool delayed, once;
    Val value;
    bool data = false;    // value is a constructor applied to variables
    bool fragile = false; // mentions a recursive result of a split loop
    bool poison = false;  // a component that does not exist in a split loop
    int shape = -1;       // a value like data that holds only inside `region`
    Block const * region = nullptr;
};
struct EnvNode { Val value; int parent; bool fragile; unsigned depth; bool shared = false; };

struct Operand {
    enum Class : uint8_t { Const, Arg, Captured, Local, Self } cls = Const;
    bool evaluated = false;
    Word word = erased;
};

inline Operand erased_operand(char use) { return {Operand::Const, false, use == Constant_::Proof ? proof : erased}; }

struct Block {
    Block * parent;
    bool function;
    unsigned arity;
    unsigned next = 0, peak = 0;
    bool self = false;
    unsigned nested = 0; // inside code that returns to this block
    std::vector<Word> code;
    struct Ref { size_t pos; Operand::Class cls; Word index; bool use, tagged; };
    std::vector<Ref> refs;
    std::vector<size_t> labels; // words holding block relative addresses
    // Words that will hold the number of a call site: in the lower half for
    // SHARE, and in bits 8 to 20 of the header of a suspended call.
    struct Site { size_t at; bool object; };
    std::vector<Site> sites;
    std::vector<Operand> captured;
    std::unordered_map<int, Operand> known;
    std::vector<std::pair<int, std::optional<Operand>>> trail;
    struct Suspension { size_t pos, resume, end; unsigned dst; };
    std::vector<Suspension> suspensions;
    Block(Block * p, bool f, unsigned n): parent(p), function(f), arity(n) {}

    void emit(Word w) { code.push_back(w); }
    void operand(Operand const & o) {
        if (o.cls == Operand::Const) return emit(o.word);
        refs.push_back({code.size(), o.cls, o.word, true, true});
        emit(0);
    }
    void target(unsigned local) {
        refs.push_back({code.size(), Operand::Local, local, false, false});
        emit(0);
    }
    unsigned fresh() {
        if (next >= max_locals) throw Unsupported(); // early, because leaving deep recursion is slow
        unsigned r = next++;
        peak = std::max(peak, next);
        return r;
    }
    void label(size_t at) { labels.push_back(code.size()); emit(at); }
    void set(int id, Operand const & o) {
        auto it = known.find(id);
        trail.push_back({id, it == known.end() ? std::nullopt : std::optional<Operand>(it->second)});
        known[id] = o;
    }
    struct Mark { size_t trail; unsigned next; };
    Mark mark() const { return {trail.size(), next}; }
    void reset(Mark const & m) {
        while (trail.size() > m.trail) {
            auto & t = trail.back();
            if (t.second) known[t.first] = *t.second; else known.erase(t.first);
            trail.pop_back();
        }
        next = m.next;
    }
};
inline Operand local_operand(unsigned r, bool evaluated) { return {Operand::Local, evaluated, r}; }

static int nat_op(name const & n) {
    struct Entry { expr * e; int op; };
    static Entry const table[] = {{g_nat_add, Add}, {g_nat_sub, Sub}, {g_nat_mul, Mul}, {g_nat_pow, Pow},
        {g_nat_beq, Beq}, {g_nat_ble, Ble}, {g_nat_div, Div}, {g_nat_mod, Mod}, {g_nat_gcd, Gcd},
        {g_nat_land, Land}, {g_nat_lor, Lor}, {g_nat_xor, Xor}, {g_nat_shiftLeft, Shl},
        {g_nat_shiftRight, Shr}, {g_nat_succ, Succ}};
    for (auto const & t : table) if (const_name(*t.e) == n) return t.op;
    return None;
}

struct Machine;
struct Offset;
struct Compiler {
    Machine & m;
    std::vector<EnvNode> envs;
    std::vector<Binding> bindings;
    struct Loop { name rec; std::vector<Val> minors; Block * block; int self; };
    std::vector<Loop> loops;
    static unsigned const max_failures = 6;
    unsigned failures = 0; // split loops given up
    static unsigned const max_inlines = 1500;
    unsigned fuel = 60000, inlines = max_inlines;
    bool large = true;           // may expand definitions that are only small enough because they cast
    bool enlarged = false;       // did so
    // In a long chain each definition calls the next one, and code for each would
    // contain all others. So a definition inside too many others is a call. Most
    // have a height of 32 at most and need no limit. Others count more. The height
    // of abbreviations is unknown. A definition with types as arguments has better
    // code where these are known, so it can nest deeper, and so can the instances
    // that it uses. If it also casts, a call could not decide these casts, so there
    // is no limit.
    static unsigned const max_height = Constant_::low, max_depth = 64;
    static unsigned weight(Constant_ const & info) {
        return info.casts ? 0 : info.height <= max_height || info.height == ~0u || info.generic ? 1 : 8;
    }
    static bool too_deep(Val const & v, Constant_ const & info) {
        if (info.height <= max_height || info.casts) return false;
        bool abbreviation = info.height == ~0u, instance = abbreviation && (info.generic || !info.arity);
        return v.depth >= max_depth + max_height * (instance ? 3 : abbreviation || info.generic ? 1 : 0);
    }
    unsigned conversion = 0, conversions = 20000; // steps left for this test and for all
    unsigned long spent = 0;
    mutable unsigned walked = 0; // nodes of terms and environments passed by cheap searches
    bool hurried = false;        // follow closed terms for a shorter time
    unsigned inside = 0;         // closed terms around the one that `look` reduces
    unsigned long patience = 0;  // value of `spent` at which `look` gives up on them
    // Local functions with several uses. They are expanded until the unit has
    // grown by a number of copies, and become closures after that.
    std::map<std::pair<object *, int>, int> functions;
    unsigned copies = 64;
    unsigned branches = 0;       // of undecided matches around the code in progress
    // Whether later code of the unit had to do without something.
    bool exhausted() const { return !inlines || !copies || !conversions || failures >= max_failures; }
    static constexpr size_t large_state = 256;
    // Bindings of calls that have an operand somewhere, by term and environment.
    struct CallHash { size_t operator()(std::pair<int, expr> const & k) const { return hash(k.second) * 31 + k.first; } };
    std::unordered_map<std::pair<int, expr>, int, CallHash> calls;
    // Answers of the conversion test, and the number of variables with a known shape.
    using Question = std::tuple<object *, int, int, object *, int, int>;
    struct Answer { bool agree; expr left, right; }; // keeps the terms alive
    std::map<Question, Answer> decided;
    // Indices of casts that agreed when the code of a block got this far.
    struct Equation { Val left, right; Block const * region; };
    std::vector<Equation> equations;
    struct Open { std::vector<std::pair<Val, Val>> values; std::vector<Equation> indices; };
    unsigned refined = 0;
    explicit Compiler(Machine & m): m(m) {}

    enum class Mode { Lazy, Strict, Tail, Peek };
    enum class Kind { Variable, Literal, Lambda, Ctor, Global, Prim, Case, Lift, Proj, Junk };
    struct Head { Kind kind; Val val; Constant_ const * info = nullptr; bool stopped = false; }; // `stopped`: val is closed and has its own code

    void spend() {
        ++spent;
        unsigned cost = 1 + walked / 512;
        walked %= 512;
        if (fuel < cost) { fuel = 0; throw Unsupported(); }
        fuel -= cost;
        check_system("blooded: compile", true);
    }

    // Environments and bindings.
    int extend(int env, Val const & v, unsigned depth = 0) {
        envs.push_back({v, env, fragile(v), env < 0 ? depth : std::max(depth, envs[env].depth)});
        return envs.size() - 1;
    }
    Val const & lookup(int env, unsigned i) const {
        walked += i;
        while (env >= 0 && i) { env = envs[env].parent; --i; }
        if (env < 0) throw Unsupported();
        return envs[env].value;
    }
    static expr const & strip(expr const & e) {
        expr const * p = &e;
        while (is_mdata(*p)) p = &mdata_expr(*p);
        return *p;
    }
    // Normalize variables and closed terms so equal values compare equal.
    Val closure(expr const & e0, int env) const {
        expr const & e = strip(e0);
        if (is_bvar(e)) {
            if (!bvar_idx(e).is_small()) throw Unsupported();
            return lookup(env, bvar_idx(e).get_small_value());
        }
        return {-1, e, has_loose_bvars(e) ? env : -1, env < 0 ? 0 : envs[env].depth};
    }
    int runtime(Block & b, Operand const & o, bool permanent = false) {
        bindings.push_back({&b, false, false, {}});
        int id = bindings.size() - 1;
        if (permanent) b.known[id] = o; else b.set(id, o);
        return id;
    }
    static Val variable(int id) { return {id, expr(), -1}; }
    // A type that was forgotten. It is a sort, so it is erased like other types.
    static Val junk() { return {-1, *unknown_type, -1}; }
    static bool is_closed(Val const & v) { return v.bind < 0 && v.env < 0; }
    static bool is_junk(Val const & v) { return v.bind < 0 && is_eqp(v.e, *unknown_type); }

    // Occurrences of a variable, saturated at 2.
    unsigned occurrences(expr const & e, unsigned i, unsigned & budget) {
        if (get_loose_bvar_range(e) <= i) return 0;
        if (budget == 0) return 2;
        --budget;
        check_stack("blooded: compile");
        unsigned n = 0;
        switch (e.kind()) {
        case expr_kind::BVar: return bvar_idx(e) == nat(i) ? 1 : 0;
        case expr_kind::App: n = occurrences(app_fn(e), i, budget);
            return n >= 2 ? 2 : std::min(2u, n + occurrences(app_arg(e), i, budget));
        case expr_kind::Lambda: return occurrences(binding_body(e), i + 1, budget);
        case expr_kind::Let: n = occurrences(let_value(e), i, budget);
            return n >= 2 ? 2 : std::min(2u, n + occurrences(let_body(e), i + 1, budget));
        case expr_kind::MData: return occurrences(mdata_expr(e), i, budget);
        case expr_kind::Proj: return occurrences(proj_expr(e), i, budget);
        default: return 0;
        }
    }
    // A closure that can be translated more than once must not duplicate the
    // work of the delayed values it mentions. Each entry is visited once.
    void share(Val const & v, unsigned depth = 0) {
        spend();
        if (depth > 1000) return;
        if (v.bind >= 0) {
            if (bindings[v.bind].delayed && bindings[v.bind].once) {
                bindings[v.bind].once = false;
                if (auto data = constructor(*bindings[v.bind].owner, bindings[v.bind].value)) {
                    Binding named = bindings[data->bind];
                    bindings[v.bind] = named;
                } else share(Val(bindings[v.bind].value), depth + 1);
            }
            return;
        }
        if (v.env < 0) return;
        unsigned range = get_loose_bvar_range(v.e);
        int env = v.env;
        for (unsigned i = 0; i < range && env >= 0; ++i, env = envs[env].parent) {
            if (envs[env].shared) continue;
            envs[env].shared = true;
            share(Val(envs[env].value), depth + 1);
        }
    }
    // A local definition that only mentions closed terms is closed itself and
    // gets a global. Long list literals consist of such definitions.
    Val ground(Val const & v, bool large = true) {
        if (v.bind >= 0 || v.env < 0 || !is_app(v.e) && !is_let(v.e) && !is_proj(v.e)) return v;
        unsigned budget = large ? 100 : 1000;
        if (mentions_open(v.e, 0, v.env, budget) || (!budget && !large)) return v;
        bool open = false; // in the type of a variable, if there is budget left
        expr r = replace(v.e, [&](expr const & t, unsigned offset) {
            if (get_loose_bvar_range(t) <= offset || (open && !budget)) return some_expr(t);
            check_stack("blooded: compile"); // `replace` has no limit for the depth
            if (!is_bvar(t)) return none_expr();
            Val const & w = lookup(v.env, bvar_idx(t).get_small_value() - offset);
            if (is_closed(w) && !is_junk(w)) return some_expr(w.e);
            open = true;
            return some_expr(*unknown_type);
        });
        return open && !budget ? v : Val(-1, r, -1, v.depth);
    }
    // Quick answer for terms with a long environment. The types of variables
    // do not count, no value and no conversion test depends on them.
    bool mentions_open(expr const & e, unsigned offset, int env, unsigned & budget) const {
        if (get_loose_bvar_range(e) <= offset || budget == 0) return false;
        --budget;
        switch (e.kind()) {
        case expr_kind::BVar: {
            Val const & v = lookup(env, bvar_idx(e).get_small_value() - offset);
            return v.bind >= 0 || v.env >= 0 || is_junk(v);
        }
        case expr_kind::App: return mentions_open(app_arg(e), offset, env, budget) || mentions_open(app_fn(e), offset, env, budget);
        case expr_kind::Lambda: return mentions_open(binding_body(e), offset + 1, env, budget);
        case expr_kind::Pi: return mentions_open(binding_domain(e), offset, env, budget) || mentions_open(binding_body(e), offset + 1, env, budget);
        case expr_kind::Let: return mentions_open(let_value(e), offset, env, budget) || mentions_open(let_body(e), offset + 1, env, budget);
        case expr_kind::MData: return mentions_open(mdata_expr(e), offset, env, budget);
        case expr_kind::Proj: return mentions_open(proj_expr(e), offset, env, budget);
        default: return false;
        }
    }
    Val bind(Block & b, Val const & v, expr const & body, unsigned index = 0) {
        unsigned budget = 400, n = occurrences(body, index, budget);
        walked += 400 - budget;
        // Function types were not visited. Closed values are kept for them.
        if (n == 0) return v.bind < 0 && v.env < 0 ? v : junk();
        return delay(b, v, n == 1);
    }
    Val delay(Block & b, Val const & v, bool once) {
        if (v.bind >= 0) { if (!once) share(v); return v; }
        if (!once && is_lambda(v.e) && !fragile(v)) {
            auto known = functions.emplace(std::make_pair(v.e.raw(), v.env), bindings.size());
            if (known.second) bindings.push_back({&b, true, false, v});
        }
        if (v.env < 0) return v;
        int self;
        if (is_lambda(v.e) || partial(b, v, self)) { if (!once) share(v); return v; }
        if (auto f = waiting(b, v)) return *f;
        if (!once) if (auto data = constructor(b, v)) return *data;
        bindings.push_back({&b, true, once, v});
        bindings.back().fragile = fragile(v);
        return variable(bindings.size() - 1);
    }
    bool fragile(Val const & v) const {
        if (v.bind >= 0) return bindings[v.bind].fragile;
        unsigned range = v.env < 0 ? 0 : get_loose_bvar_range(v.e), i = 0;
        for (int env = v.env; i < range && env >= 0; ++i, env = envs[env].parent)
            if (envs[env].fragile && has_loose_bvar(v.e, i)) return true;
        return false;
    }
    // The same after an argument that is a component of such a result was
    // replaced by the variable for it.
    bool unfinished(Block & b, Val & v);
    // Whether some step function uses a recursive result. Unclear cases count.
    bool uses_recursion(Recursor const & r, Val const * minors);
    // The binding of a local function that should not be expanded again.
    std::optional<int> function(Block const & b, Val const & v) {
        auto it = functions.find({v.e.raw(), v.env});
        if (it == functions.end()) return {};
        if (copies) { --copies; return {}; }
        for (Block const * p = &b; p; p = p->parent) if (p == bindings[it->second].owner) return it->second;
        return {};
    }
    // Name the fields of a shared constructor application, so projections and
    // matches can use them without building or duplicating anything.
    std::optional<Val> constructor(Block & b, Val v);
    Val structure(Block & b, expr const & ctor, unsigned params, std::vector<Val> const & fields);

    static bool within(Block const * b, Block const * region) {
        while (b && b != region) b = b->parent;
        return b;
    }
    static bool single_entry(Block const * b, Block const * owner) {
        for (; b != owner; b = b->parent) if (!b || b->function) return false;
        return true;
    }
    bool has_operand(Block const & b, int id) const {
        for (Block const * p = &b; p; p = p->parent) {
            if (p->known.count(id)) return true;
            if (p == bindings[id].owner) return false;
        }
        return false;
    }
    Operand fetch(Block & b, int id) {
        auto it = b.known.find(id);
        if (it != b.known.end()) return it->second;
        spend();
        if (bindings[id].poison) throw Unsplittable();
        if (bindings[id].owner == &b) {
            if (!bindings[id].delayed) throw Unsupported();
            Val v = bindings[id].value;
            Operand r = atom(b, v);
            b.set(id, r);
            return r;
        }
        if (!b.parent) throw Unsupported();
        Operand outer = fetch(*b.parent, id);
        if (outer.cls == Operand::Const) return outer;
        Operand r{Operand::Captured, outer.evaluated, b.captured.size()};
        b.captured.push_back(outer);
        b.known[id] = r; // loaded on entry, valid everywhere in the block
        return r;
    }

    // Reduce the head as far as useful without evaluating at run time.
    // Pending arguments are in reverse order.
    // Stores the first closed term that v reduces to in `closed`.
    Head expose(Block & b, Val v, std::vector<Val> & args, Mode mode, std::optional<expr> * closed = nullptr);
    // The head of the major premise of a match or projection.
    Head look(Block & b, Val const & v, std::vector<Val> & args);
    bool separate(expr const & whole, unsigned projections, Mode mode);
    bool is_type(Val const & v);
    bool short_function(Block & b, Val & v, std::vector<Val> & args);
    // Conversion, see convert.inc.
    Head view(Block & b, Val v, std::vector<Val> & args);
    Offset offset(Block & b, Val v);
    bool convertible(Block & b, Val v, Val w);
    bool decide(Block & b, Val const & v, Val const & w);
    template<typename F> bool probe(F const & f);
    std::optional<int> opaque_scrutinee(Block & b, Val v, expr & maker);
    bool returns(Block & b, Recursor const & r, std::vector<Val> const & args, name const & type);
    bool obligations(Block & b, Val const & v, Val const & w, std::vector<std::pair<Val, Val>> & open);
    bool reflexive(Block & b, Recursor const & r, expr const & rec, std::vector<Val> const & args, Open * open = nullptr);

    bool match_loop(Block & b, name const & rec, std::vector<Val> const & minors, int & self) const {
        for (auto it = loops.rbegin(); it != loops.rend(); ++it) {
            if (it->rec != rec || !(it->minors == minors)) continue;
            for (Block * p = &b; p; p = p->parent)
                if (p == it->block) { self = it->self; return true; }
        }
        return false;
    }

    void tail(Block & b, Val const & v, std::vector<Val> args);
    void tail_head(Block & b, Head h, std::vector<Val> & args);
    using Rule = std::function<Val(unsigned, std::vector<Val> const &)>;
    void branch(Block & b, Recursor const & r, Rule const & rule, Val const & major, std::vector<Val> const & extra);
    std::optional<Val> split(Block & b, Head const & h, std::vector<Val> const & args, name const & s, unsigned index);
    Val loop(Block & b, name const & n, Recursor const & r, std::vector<Val> const & fixed);
    Operand strict(Block & b, Val const & v);
    Operand force(Block & b, Operand const & o);
    Operand prim(Block & b, int op, Val const & x, Val const & y);
    // Sums, products and powers of evaluated numbers.
    struct Term { int op; Operand value; std::vector<Term> parts; std::optional<Operand> exact = {}; };
    Term leaves(Block & b, Val const & v, unsigned & budget, bool powers);
    Operand exact(Block & b, Term const & t);
    Operand residue(Block & b, Term const & t, Operand const & m);
    Operand atom(Block & b, Val const & v);
    bool cheap(Block & b, Val const & v, unsigned depth);
    bool partial(Block & b, Val const & v, int & self);
    std::optional<Val> waiting(Block & b, Val const & v);
    // Equal calls in reach of each other share one object and its value.
    std::optional<int> known_call(Block const & b, Val const & v) const {
        auto it = calls.find({v.env, v.e});
        return it != calls.end() && has_operand(b, it->second) ? std::optional<int>(it->second) : std::nullopt;
    }
    void name_call(Block & b, Val const & v, Operand const & o) {
        calls[{v.env, v.e}] = runtime(b, o);
    }
    void hoist(Block & b, Val const & v, unsigned depth = 0);
    std::vector<Operand> operands(Block & b, Constant_ const * info, std::vector<Val> const & args);
    Operand close(Block & b, Block & child);
    void close_suspensions(Block & b, size_t from) {
        for (size_t i = from; i < b.suspensions.size(); ++i)
            if (!b.suspensions[i].end) b.suspensions[i].end = b.code.size();
    }
    Word finish(Block & b);
    Word compile(expr const & e, unsigned & arity);
    Word wrapper(name const & n, Constant_ const & info, unsigned & arity);
};
