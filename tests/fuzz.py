#!/usr/bin/env python3
"""Deterministic generator of closed Nat and Bool programs for the Lean kernel.

  fuzz.py --seed N --count K --out FILE [--check] [--lean PATH] [--prefix CMD] [--steps N]

Writes FILE with K well-typed programs, each in its own namespace and ending in
`example : prog = value := by decide +kernel`. The values come from one run of stock
Lean with `#eval`, plus a short second run if a program did not elaborate and had to
be replaced. A small interpreter in this script evaluates every program too. It bounds
the work, and the script stops if it disagrees with Lean on any value.
The same seed, count, steps and Lean version give the same file.

  --check    also run stock Lean on FILE and report the time
  --lean     stock Lean binary (default: LEAN_HOME or the elan v4.33.1 toolchain)
  --prefix   command prefix for Lean (default: nice and taskset to CPUs 24-27)
  --steps    interpreter step limit per program (default 1500)
"""
import argparse, json, math, os, random, shlex, subprocess, sys, tempfile, threading, time

N, B = 'N', 'B'
LN, ON, PN, FN = ('L', N), ('O', N), ('P', N, N), ('F', N, N)
MAXBITS = 9000


class Budget(Exception):
    pass


class Machine:
    left = 0

    @classmethod
    def tick(cls, n=1):
        cls.left -= n
        if cls.left < 0:
            raise Budget


def nat(v):
    if v.bit_length() > MAXBITS:
        raise Budget
    return v


def lit(n):
    return str(n) if n < 10 ** 25 else hex(n)


def leanty(t):
    if t == N: return 'Nat'
    if t == B: return 'Bool'
    if t[0] == 'L': return f'(List {leanty(t[1])})'
    if t[0] == 'O': return f'(Option {leanty(t[1])})'
    if t[0] == 'P': return f'({leanty(t[1])} × {leanty(t[2])})'
    if t[0] == 'F': return f'({leanty(t[1])} → {leanty(t[2])})'
    return t[1]


class E:
    """Lean source text plus an evaluator from an environment to a Python value."""
    __slots__ = ('src', 'fn')

    def __init__(self, src, fn):
        self.src, self.fn = src, fn

    def __call__(self, env):
        Machine.tick()
        return self.fn(env)


class Ctx:
    def __init__(self, vars=None, recs=()):
        self.vars, self.recs = dict(vars or {}), list(recs)

    def bind(self, *pairs):
        v = dict(self.vars)
        for name, ty in pairs:
            v.pop(name, None)
            v[name] = ty
        return Ctx(v, self.recs)

    def of(self, ty):
        return [n for n, t in self.vars.items() if t == ty]


def up(env, *pairs):
    e = dict(env)
    e.update(pairs)
    return e


EDGE = [0, 1, 2, 3, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**62 - 1, 2**62, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**64 + 1, 2**128]
POOL = ['a', 'b', 'c', 'x', 'y', 'z']
OPS = {
    'Nat.add': lambda a, b: a + b, 'Nat.sub': lambda a, b: max(a - b, 0), 'Nat.mul': lambda a, b: a * b,
    'Nat.div': lambda a, b: a // b if b else 0, 'Nat.mod': lambda a, b: a % b if b else a, 'Nat.gcd': math.gcd,
    'Nat.land': lambda a, b: a & b, 'Nat.lor': lambda a, b: a | b, 'Nat.xor': lambda a, b: a ^ b,
    'max': max, 'min': min}
INFIX = {'+': 'Nat.add', '-': 'Nat.sub', '*': 'Nat.mul', '/': 'Nat.div', '%': 'Nat.mod', '&&&': 'Nat.land', '|||': 'Nat.lor', '^^^': 'Nat.xor'}


class Gen:
    def __init__(self, rng):
        self.r = rng
        self.defs, self.funcs, self.types = [], [], {}
        self.tcount = self.fcount = 0

    # ---- helpers
    def chance(self, p): return self.r.random() < p
    def name(self): return self.r.choice(POOL)

    def pick(self, options):
        total = sum(w for w, _ in options)
        x = self.r.random() * total
        for w, f in options:
            x -= w
            if x < 0: return f()
        return options[-1][1]()

    def number(self):
        k = self.r.random()
        if k < 0.70: return self.r.randrange(0, 20)
        if k < 0.80: return self.r.randrange(0, 1000)
        if k < 0.93: return self.r.choice(EDGE)
        if k < 0.99: return self.r.getrandbits(self.r.choice([40, 64, 70, 130, 200]))
        return self.r.getrandbits(self.r.choice([1000, 3000]))

    def basic(self):
        return self.r.choice([N, N, N, B, LN, ON, PN, FN] + [('U', t) for t in self.types])

    # ---- expressions by type
    def gen(self, ty, c, d):
        leaf = []
        vs = c.of(ty)
        if vs: leaf.append((5, lambda: self.var(self.r.choice(vs))))
        recs = [x for x in c.recs if x[2] == ty]
        if recs: leaf.append((7, lambda: self.reccall(self.r.choice(recs), c, d)))
        if d <= 0:
            leaf.append((2, lambda: self.const(ty, c)))
            return self.pick(leaf)
        opts = leaf + [(1, lambda: self.const(ty, c)), (3, lambda: self.let(ty, c, d)), (2, lambda: self.beta(ty, c, d)),
                       (3, lambda: self.ite(ty, c, d)), (3, lambda: self.match(ty, c, d)), (0.7, lambda: self.bomb(ty, c, d)),
                       (0.7, lambda: self.cast(ty, c, d)), (0.5, lambda: self.quot(ty, c, d)), (0.8, lambda: self.natrec(ty, c, d)),
                       (0.7, lambda: self.proj(ty, c, d))]
        fs = [f for f in self.funcs if f[2] == ty]
        if fs: opts.append((6, lambda: self.call(self.r.choice(fs), c, d)))
        generic = {f for _, f in opts[len(leaf) + 1:]}
        if ty == N: opts += self.natopts(c, d)
        elif ty == B: opts += self.boolopts(c, d)
        elif ty == LN: opts += self.listopts(c, d)
        elif ty == ON: opts += self.optopts(c, d)
        elif ty == PN: opts += [(8, lambda: self.pair(c, d))]
        elif ty == FN: opts += self.funopts(c, d)
        elif ty[0] == 'U': opts += [(8, lambda: self.ctor(ty, c, d))]
        f = self.pick([(w, lambda f=f: f) for w, f in opts])
        e = f()
        return E(f'({e.src} : {leanty(ty)})', e.fn) if f in generic else e

    def var(self, n): return E(n, lambda env: env[n])

    def const(self, ty, c):
        if ty == N:
            n = self.number()
            return E(lit(n), lambda env: n)
        if ty == B:
            b = self.chance(0.5)
            return E('true' if b else 'false', lambda env: b)
        if ty == LN:
            xs = tuple(self.number() for _ in range(self.r.randrange(0, 5)))
            return E(f'([{", ".join(map(lit, xs))}] : List Nat)', lambda env: xs)
        if ty == ON:
            if self.chance(0.3): return E('(none : Option Nat)', lambda env: ())
            n = self.number()
            return E(f'(some {lit(n)})', lambda env: (n,))
        if ty == PN:
            a, b = self.number(), self.number()
            return E(f'({lit(a)}, {lit(b)})', lambda env: (a, b))
        if ty == FN:
            n = self.number() % 1000
            return self.r.choice([E('Nat.succ', lambda env: lambda x: nat(x + 1)), E('Nat.pred', lambda env: lambda x: max(x - 1, 0)),
                                  E(f'(Nat.add {n})', lambda env: lambda x: nat(x + n)), E(f'(fun (x : Nat) => x - {n})', lambda env: lambda x: max(x - n, 0)),
                                  E('Nat.log2', lambda env: lambda x: max(x.bit_length() - 1, 0)), E('(@id Nat)', lambda env: lambda x: x)])
        tname = ty[1]
        cs = [(i, fs) for i, fs in enumerate(self.types[tname]) if ty not in fs]
        i, fs = self.r.choice(cs)
        args = [self.const(f, c) for f in fs]
        return self.mkctor(tname, i, args)

    def mkctor(self, tname, i, args):
        src = f'{tname}.c{i}'
        if args: src = '(' + ' '.join([src] + [a.src for a in args]) + ')'
        return E(src, lambda env: (i, tuple(a(env) for a in args)))

    def ctor(self, ty, c, d):
        i = self.r.randrange(len(self.types[ty[1]]))
        return self.mkctor(ty[1], i, [self.gen(f, c, d - 1) for f in self.types[ty[1]][i]])

    # ---- forms available at every type
    def let(self, ty, c, d):
        t, n = self.basic(), self.name()
        v = self.gen(t, c, d - 1)
        b = self.gen(ty, c.bind((n, t)), d - 1)
        kw = 'have' if self.chance(0.25) else 'let'
        return E(f'({kw} {n} : {leanty(t)} := {v.src}; {b.src})', lambda env: b(up(env, (n, v(env)))))

    def beta(self, ty, c, d):
        k = self.r.randrange(1, 4)
        ps = [(self.name(), self.basic()) for _ in range(k)]
        args = [self.gen(t, c, d - 1) for _, t in ps]
        b = self.gen(ty, c.bind(*ps), d - 1)
        head = ' '.join(f'({n} : {leanty(t)})' for n, t in ps)
        return E(f'((fun {head} => {b.src}) {" ".join(a.src for a in args)})',
                 lambda env: b(up(env, *[(n, a(env)) for (n, _), a in zip(ps, args)])))

    def ite(self, ty, c, d):
        k = self.r.random()
        a, b = self.gen(ty, c, d - 1), self.gen(ty, c, d - 1)
        if k < 0.55:
            p = self.prop(c, d - 1)
            return E(f'(if {p.src} then {a.src} else {b.src})', lambda env: a(env) if p(env) else b(env))
        p = self.gen(B, c, d - 1)
        kw = 'bif' if k < 0.8 else 'if'
        return E(f'({kw} {p.src} then {a.src} else {b.src})', lambda env: a(env) if p(env) else b(env))

    def bomb(self, ty, c, d):
        e = self.gen(ty, c, d - 1)
        k = self.r.randrange(4)
        if k == 0: return E(f'(e, bomb).1'.replace('e,', e.src + ',', 1), e.fn)
        if k == 1: return E(f'((fun (_ : Nat) => {e.src}) bomb)', e.fn)
        if k == 2: return E(f'(konst {e.src} bomb)', e.fn)
        q = self.name()
        # The binder is unused, so nothing in the body may refer to an outer variable of that name.
        b = self.gen(ty, Ctx({n: t for n, t in c.vars.items() if n != q}, c.recs), d - 1)
        return E(f'(let {q} : Nat := bomb; {b.src})', b.fn)

    def cast(self, ty, c, d):
        e = self.gen(ty, c, d - 1)
        t = leanty(ty)
        k = self.r.randrange(4)
        if k == 0: return E(f'(cast (rfl : {t} = {t}) {e.src})', e.fn)
        if k == 1: return E(f'(@Eq.rec Nat (2 + 3) (fun _ _ => {t}) {e.src} (3 + 2) comm23)', e.fn)
        if k == 2: return E(f'(@id {t} {e.src})', e.fn)
        return E(f'(@Eq.ndrec Prop True (fun _ => {t}) {e.src} True (propext Iff.rfl))', e.fn)

    def quot(self, ty, c, d):
        n, t = self.name(), self.r.choice([N, LN])
        b, v = self.gen(ty, c.bind((n, t)), d - 1), self.gen(t, c, d - 1)
        lt = leanty(t)
        return E(f'(Quot.lift (r := fun p q : {lt} => p = q) (fun ({n} : {lt}) => {b.src}) (fun _ _ h => by cases h; rfl) (Quot.mk _ {v.src}))',
                 lambda env: b(up(env, (n, v(env)))))

    def natrec(self, ty, c, d):
        """Raw Nat.rec, with an accumulator argument after the major premise in some cases."""
        z, i, r = self.gen(ty, c, d - 1), 'i', 'r'
        cnt = self.r.randrange(0, 9)
        n = self.gen(N, c, d - 2) if self.chance(0.4) else None
        nsrc = f'({n.src} % {cnt + 1})' if n else str(cnt)
        count = (lambda env: n(env) % (cnt + 1)) if n else (lambda env: cnt)
        if self.chance(0.5):
            s = self.gen(ty, c.bind((i, N), (r, ty)), d - 1)

            def run(env):
                acc = z(env)
                for k in range(count(env)): acc = s(up(env, (i, k), (r, acc)))
                return acc
            return E(f'(@Nat.rec (fun _ => {leanty(ty)}) {z.src} (fun (i : Nat) (r : {leanty(ty)}) => {s.src}) {nsrc})', run)
        x = self.name()
        base = self.gen(ty, c.bind((x, N)), d - 1)
        nxt = self.gen(N, c.bind((i, N), (x, N)), d - 2)
        s = self.gen(ty, c.bind((x, N), (i, N), (r, ty)), d - 1)
        init = self.gen(N, c, d - 2)

        def run2(env):
            def go(k, v):
                Machine.tick()
                if k == 0: return base(up(env, (x, v)))
                e = up(env, (i, k - 1), (x, v))
                return s(up(e, (r, go(k - 1, nxt(e)))))
            return go(count(env), init(env))
        t = leanty(ty)
        return E(f'(@Nat.rec (fun _ => Nat → {t}) (fun ({x} : Nat) => {base.src}) (fun (i : Nat) (g : Nat → {t}) ({x} : Nat) => '
                 f'let r : {t} := g {nxt.src}; {s.src}) {nsrc} {init.src})', run2)

    def proj(self, ty, c, d):
        t2 = self.basic()
        a, b = self.gen(ty, c, d - 1), self.gen(t2, c, d - 2)
        k = self.r.randrange(5)
        if k == 0: return E(f'({b.src}, {a.src}).2', lambda env: (b(env), a(env))[1])
        if k == 1: return E(f'(Prod.fst ({a.src}, {b.src}))', lambda env: (a(env), b(env))[0])
        if k == 2: return E(f'(Box.mk {a.src} 5).val', lambda env: a(env))
        if k == 3: return E(f'((some {a.src}).getD {self.const(ty, c).src})', lambda env: a(env))
        return E(f'(ULift.up.{{2}} {a.src}).down', lambda env: a(env))

    def match(self, ty, c, d):
        t = self.r.choice([N, N, LN, ON, PN, B] + [('U', x) for x in self.types] * 2)
        s = self.gen(t, c, d - 1)
        n, m = self.r.sample(POOL, 2)
        g = lambda *ps: self.gen(ty, c.bind(*ps), d - 1)
        if t == N:
            k = self.r.randrange(3)
            if k == 0:
                z, e = g(), g((n, N))
                return E(f'(match {s.src} with | 0 => {z.src} | {n}+1 => {e.src})',
                         lambda env: (lambda v: z(env) if v == 0 else e(up(env, (n, v - 1))))(s(env)))
            if k == 1:
                z, o, e = g(), g(), g((n, N))
                return E(f'(match {s.src} with | 0 => {z.src} | 1 => {o.src} | {n}+2 => {e.src})',
                         lambda env: (lambda v: z(env) if v == 0 else o(env) if v == 1 else e(up(env, (n, v - 2))))(s(env)))
            p, q = self.r.sample([0, 1, 2, 3, 5, 9, 2**32, 2**64], 2)
            z, o, e = g(), g(), g((n, N))
            return E(f'(match {s.src} with | {p} => {z.src} | {q} => {o.src} | {n} => {e.src})',
                     lambda env: (lambda v: z(env) if v == p else o(env) if v == q else e(up(env, (n, v))))(s(env)))
        if t == LN:
            z, o, e = g(), g((n, N)), g((n, N), (m, LN))
            if self.chance(0.5):
                return E(f'(match {s.src} with | [] => {z.src} | [{n}] => {o.src} | {n} :: {m} => {e.src})',
                         lambda env: (lambda v: z(env) if not v else o(up(env, (n, v[0]))) if len(v) == 1 else e(up(env, (n, v[0]), (m, v[1:]))))(s(env)))
            return E(f'(match {s.src} with | {n} :: {m} => {e.src} | _ => {z.src})',
                     lambda env: (lambda v: z(env) if not v else e(up(env, (n, v[0]), (m, v[1:]))))(s(env)))
        if t == ON:
            z, e = g(), g((n, N))
            return E(f'(match {s.src} with | none => {z.src} | some {n} => {e.src})',
                     lambda env: (lambda v: z(env) if not v else e(up(env, (n, v[0]))))(s(env)))
        if t == PN:
            e = g((n, N), (m, N))
            if self.chance(0.4):
                return E(f'(let ({n}, {m}) := {s.src}; {e.src})', lambda env: (lambda v: e(up(env, (n, v[0]), (m, v[1]))))(s(env)))
            return E(f'(match {s.src} with | ({n}, {m}) => {e.src})', lambda env: (lambda v: e(up(env, (n, v[0]), (m, v[1]))))(s(env)))
        if t == B:
            a, b = g(), g()
            return E(f'(match {s.src} with | true => {a.src} | false => {b.src})', lambda env: a(env) if s(env) else b(env))
        cs = self.types[t[1]]
        alts, src = [], ''
        cut = self.r.randrange(1, len(cs)) if len(cs) > 1 and self.chance(0.4) else len(cs)
        for i, fs in enumerate(cs[:cut]):
            ns = self.r.sample(POOL, len(fs))
            e = g(*zip(ns, fs))
            alts.append((ns, e))
            src += f' | .c{i}{"".join(" " + x for x in ns)} => {e.src}'
        dflt = None
        if cut < len(cs):
            dflt = g()
            src += f' | _ => {dflt.src}'

        def run(env):
            i, args = s(env)
            if i >= cut: return dflt(env)
            ns, e = alts[i]
            return e(up(env, *zip(ns, args)))
        return E(f'(match {s.src} with{src})', run)

    # ---- calls
    def call(self, f, c, d):
        name, params, _, impl, bound = f
        args, vals = [], []
        for i, t in enumerate(params):
            a = self.gen(t, c, d - 1)
            if i == 0 and bound:
                vals.append((lambda a: lambda env: a(env) % bound)(a))
                args.append(f'({a.src} % {bound})')
            else:
                vals.append(a)
                args.append(a.src)
        return E(f'({name} {" ".join(args)})', lambda env: impl(*[v(env) for v in vals]))

    def reccall(self, rec, c, d):
        name, sub, _, params, impl = rec
        args = [self.gen(t, Ctx(c.vars), min(d - 1, 1)) for t in params]
        return E('(' + ' '.join([name, sub] + [a.src for a in args]) + ')', lambda env: impl()(env[sub], *[a(env) for a in args]))

    # ---- per type
    def natopts(self, c, d):
        g = lambda t, k=1: self.gen(t, c, d - k)

        def binop():
            a, b = g(N), g(N)
            if self.chance(0.7):
                o = self.r.choice(list(INFIX))
                f = OPS[INFIX[o]]
                return E(f'({a.src} {o} {b.src})', lambda env: nat(f(a(env), b(env))))
            o = self.r.choice(list(OPS))
            f = OPS[o]
            return E(f'({o} {a.src} {b.src})', lambda env: nat(f(a(env), b(env))))

        def shift():
            a, b, m = g(N), g(N, 2), self.r.choice([5, 33, 65, 130])
            if self.chance(0.5): return E(f'(({a.src} : Nat) <<< ({b.src} % {m} : Nat) : Nat)', lambda env: nat(a(env) << (b(env) % m)))
            return E(f'(({a.src} : Nat) >>> ({b.src} % {m} : Nat) : Nat)', lambda env: a(env) >> (b(env) % m))

        def power():
            a, b, p, q = g(N), g(N, 2), self.r.choice([3, 11, 1000]), self.r.choice([4, 9, 40])
            return E(f'(({a.src} % {p} : Nat) ^ ({b.src} % {q} : Nat) : Nat)', lambda env: nat((a(env) % p) ** (b(env) % q)))

        def unary():
            a = g(N)
            return self.r.choice([E(f'(Nat.succ {a.src})', lambda env: nat(a(env) + 1)), E(f'({a.src} + 1)', lambda env: nat(a(env) + 1)),
                                  E(f'(Nat.pred {a.src})', lambda env: max(a(env) - 1, 0)), E(f'(Nat.log2 {a.src})', lambda env: max(a(env).bit_length() - 1, 0))])

        def odd():
            a, b = g(N), g(N)
            n, m = self.r.sample(POOL, 2)
            e = self.gen(N, Ctx({n: N, m: N}), 1)
            cls, o = self.r.choice([('HAdd', 'hAdd'), ('HMul', 'hMul'), ('HSub', 'hSub')])
            return E(f'(@{cls}.{o} Nat Nat Nat ⟨fun ({n} {m} : Nat) => {e.src}⟩ {a.src} {b.src})', lambda env: e({n: a(env), m: b(env)}))

        def fold():
            xs, z, n, m = g(LN), g(N), *self.r.sample(POOL, 2)
            e = self.gen(N, c.bind((n, N), (m, N)), d - 1)
            left = self.chance(0.5)

            def run(env):
                l, acc = xs(env), z(env)
                for v in (l if left else reversed(l)):
                    acc = e(up(env, (n, acc), (m, v)) if left else up(env, (n, v), (m, acc)))
                return acc
            return E(f'(({xs.src} : List Nat).{"foldl" if left else "foldr"} (fun ({n} {m} : Nat) => {e.src}) {z.src})', run)

        def listy():
            xs = g(LN)
            i, z = self.gen(N, c, d - 2), self.number()
            return self.r.choice([E(f'({xs.src} : List Nat).length', lambda env: len(xs(env))), E(f'(({xs.src} : List Nat).headD {lit(z)})', lambda env: (xs(env) or (z,))[0]),
                                  E(f'(({xs.src} : List Nat).getD ({i.src} % 4) {lit(z)})', lambda env: (lambda l, k: l[k] if k < len(l) else z)(xs(env), i(env) % 4)),
                                  E(f'(({xs.src} : List Nat).foldl Nat.add 0)', lambda env: nat(sum(xs(env))))])

        def opt():
            o, z = g(ON), g(N)
            return E(f'(({o.src} : Option Nat).getD {z.src})', lambda env: (o(env) or (z(env),))[0])

        def app():
            f, a = g(FN), g(N)
            return E(f'({f.src} {a.src})', lambda env: f(env)(a(env)))

        def iterate():
            f, a, k = g(FN), g(N), self.r.randrange(0, 9)

            def run(env):
                h, v = f(env), a(env)
                for _ in range(k):
                    Machine.tick()
                    v = h(v)
                return v
            return E(f'(iter {f.src} {k} {a.src})', run)

        def modular():
            a, b = g(N), g(N)
            k = self.r.randrange(4)
            if k == 0:
                m = self.r.choice([1, 2, 7, 256])
                return E(f'(Fin.ofNat {m} {a.src} + Fin.ofNat {m} {b.src} : Fin {m}).val', lambda env: (a(env) + b(env)) % m)
            if k == 1:
                w = self.r.choice([1, 8, 64, 65])
                o, f = self.r.choice([('+', lambda x, y: x + y), ('-', lambda x, y: x - y), ('*', lambda x, y: x * y), ('&&&', lambda x, y: x & y)])
                return E(f'(BitVec.ofNat {w} {a.src} {o} BitVec.ofNat {w} {b.src} : BitVec {w}).toNat', lambda env: f(a(env), b(env)) % 2**w)
            if k == 2: return E(f'(Int.ofNat {a.src} - Int.ofNat {b.src} : Int).natAbs', lambda env: abs(a(env) - b(env)))
            return E(f'(Int.subNatNat {a.src} {b.src}).toNat', lambda env: max(a(env) - b(env), 0))

        def boolnum():
            b = g(B)
            return E(f'({b.src} : Bool).toNat', lambda env: int(b(env)))

        def fst():
            p, k = g(PN), self.r.randrange(2)
            return E(f'({p.src} : Nat × Nat).{k + 1}', lambda env: p(env)[k])

        def sub():
            m = self.r.randrange(2, 9)
            a = g(N)
            return E(f'(⟨{a.src} % {m}, Nat.mod_lt _ (by decide)⟩ : {{ q : Nat // q < {m} }}).val', lambda env: a(env) % m)
        return [(9, binop), (1.5, shift), (1, power), (2, unary), (1, odd), (2.5, fold), (2, listy), (1.5, opt), (2, app), (1, iterate), (1.5, modular), (1, boolnum), (1.5, fst), (0.7, sub)]

    def prop(self, c, d):
        g = lambda t: self.gen(t, c, d - 1)
        k = self.r.randrange(12) if d > 0 else self.r.randrange(4)
        if k < 6:
            a, b = g(N), g(N)
            o, f = self.r.choice([('<', lambda x, y: x < y), ('≤', lambda x, y: x <= y), ('=', lambda x, y: x == y), ('≠', lambda x, y: x != y), ('∣', lambda x, y: y % x == 0 if x else y == 0)])
            return E(f'(({a.src} : Nat) {o} {b.src})', lambda env: f(a(env), b(env)))
        if k == 6:
            a, b = g(LN), g(LN)
            return E(f'(({a.src} : List Nat) = {b.src})', lambda env: a(env) == b(env))
        if k == 7:
            p = self.prop(c, d - 1)
            return E(f'(¬ {p.src})', lambda env: not p(env))
        if k in (8, 9):
            m, every, bounded, direct = self.r.randrange(0, 6), self.chance(0.6), k == 8, self.chance(0.5)
            # Direct quantifiers stay small, because instance search fails while numerals are still being elaborated.
            xs = self.const(LN, c) if direct else g(LN)
            n = self.name()
            p = self.prop(c.bind((n, N)), 0 if direct else d - 1)
            dom = (lambda env: range(m)) if bounded else xs
            if direct:
                rel = f'{n} < {m}' if bounded else f'{n} ∈ {xs.src}'
                src = f'(∀ ({n} : Nat), {rel} → {p.src})' if every else f'(∃ ({n} : Nat), {rel} ∧ {p.src})'
            else:
                src = f'({"all" if every else "any"}{"Lt" if bounded else "In"} {m if bounded else xs.src} (fun ({n} : Nat) => decide {p.src}) = true)'
            return E(src, lambda env: (all if every else any)(p(up(env, (n, i))) for i in dom(env)))
        p, q = self.prop(c, d - 1), self.prop(c, d - 1)
        o, f = self.r.choice([('∧', lambda x, y: x and y), ('∨', lambda x, y: x or y), ('→', lambda x, y: (not x) or y), ('↔', lambda x, y: x == y)])
        return E(f'({p.src} {o} {q.src})', lambda env: f(p(env), q(env)))

    def boolopts(self, c, d):
        g = lambda t: self.gen(t, c, d - 1)

        def dec():
            p = self.prop(c, d - 1)
            return E(f'(decide {p.src})', lambda env: bool(p(env)))

        def cmp():
            a, b = g(N), g(N)
            o, f = self.r.choice([('Nat.beq', lambda x, y: x == y), ('Nat.ble', lambda x, y: x <= y), ('BEq.beq', lambda x, y: x == y), ('bne', lambda x, y: x != y)])
            return E(f'({o} ({a.src} : Nat) {b.src})', lambda env: f(a(env), b(env)))

        def conn():
            a, b = g(B), g(B)
            o, f = self.r.choice([('&&', lambda x, y: x and y), ('||', lambda x, y: x or y), ('^^', lambda x, y: x != y), ('==', lambda x, y: x == y)])
            return E(f'({a.src} {o} {b.src})', lambda env: f(a(env), b(env)))

        def neg():
            a = g(B)
            return E(f'(!{a.src})', lambda env: not a(env))

        def quant():
            xs, n = g(LN), self.name()
            p = self.gen(B, c.bind((n, N)), d - 1)
            if self.chance(0.5): return E(f'(({xs.src} : List Nat).all (fun ({n} : Nat) => {p.src}))', lambda env: all(p(up(env, (n, v))) for v in xs(env)))
            return E(f'(({xs.src} : List Nat).any (fun ({n} : Nat) => {p.src}))', lambda env: any(p(up(env, (n, v))) for v in xs(env)))

        def member():
            xs, a = g(LN), g(N)
            return E(f'(({xs.src} : List Nat).contains {a.src})', lambda env: a(env) in xs(env))

        def isSome():
            o = g(ON)
            return E(f'({o.src} : Option Nat).isSome', lambda env: bool(o(env)))
        return [(5, dec), (4, cmp), (3, conn), (2, neg), (2, quant), (1.5, member), (1, isSome)]

    def listopts(self, c, d):
        g = lambda t: self.gen(t, c, d - 1)

        def cons():
            a, xs = g(N), g(LN)
            return E(f'({a.src} :: {xs.src})', lambda env: (a(env),) + xs(env))

        def app():
            a, b = g(LN), g(LN)

            def run(env):
                r = a(env) + b(env)
                Machine.tick(len(r))
                return r
            return E(f'({a.src} ++ {b.src})', run)

        def mapped():
            xs, f = g(LN), g(FN)
            return E(f'(({xs.src} : List Nat).map {f.src})', lambda env: (lambda h: tuple(h(v) for v in xs(env)))(f(env)))

        def filt():
            xs, n = g(LN), self.name()
            p = self.gen(B, c.bind((n, N)), d - 1)
            return E(f'(({xs.src} : List Nat).filter (fun ({n} : Nat) => {p.src}))', lambda env: tuple(v for v in xs(env) if p(up(env, (n, v)))))

        def misc():
            xs, k = g(LN), self.r.randrange(0, 4)
            a = self.gen(N, c, d - 2)
            return self.r.choice([E(f'({xs.src} : List Nat).reverse', lambda env: xs(env)[::-1]), E(f'(({xs.src} : List Nat).take {k})', lambda env: xs(env)[:k]),
                                  E(f'(({xs.src} : List Nat).drop {k})', lambda env: xs(env)[k:]), E(f'({xs.src} : List Nat).tail', lambda env: xs(env)[1:]),
                                  E(f'(List.range ({a.src} % 7))', lambda env: tuple(range(a(env) % 7))), E(f'(List.replicate {k} {a.src})', lambda env: (a(env),) * k)])

        def zipw():
            xs, ys = g(LN), g(LN)
            n, m = self.r.sample(POOL, 2)
            e = self.gen(N, c.bind((n, N), (m, N)), d - 1)
            return E(f'(List.zipWith (fun ({n} {m} : Nat) => {e.src}) {xs.src} {ys.src})', lambda env: tuple(e(up(env, (n, v), (m, w))) for v, w in zip(xs(env), ys(env))))
        return [(5, cons), (2, app), (3, mapped), (2, filt), (3, misc), (1.5, zipw)]

    def optopts(self, c, d):
        g = lambda t: self.gen(t, c, d - 1)

        def some():
            a = g(N)
            return E(f'(some {a.src})', lambda env: (a(env),))

        def mapped():
            o, f = g(ON), g(FN)
            return E(f'(({o.src} : Option Nat).map {f.src})', lambda env: tuple(f(env)(v) for v in o(env)))

        def bind():
            o, n = g(ON), self.name()
            e = self.gen(ON, c.bind((n, N)), d - 1)
            return E(f'(({o.src} : Option Nat).bind (fun ({n} : Nat) => {e.src}))', lambda env: (lambda v: e(up(env, (n, v[0]))) if v else ())(o(env)))

        def head():
            xs, f = g(LN), self.r.choice([('head?', 0), ('getLast?', -1)])
            return E(f'({xs.src} : List Nat).{f[0]}', lambda env: (lambda l: (l[f[1]],) if l else ())(xs(env)))
        return [(5, some), (2, mapped), (2, bind), (2, head)]

    def pair(self, c, d):
        a, b = self.gen(N, c, d - 1), self.gen(N, c, d - 1)
        return E(f'({a.src}, {b.src})', lambda env: (a(env), b(env)))

    def funopts(self, c, d):
        def lam():
            n = self.name()
            e = self.gen(N, c.bind((n, N)), d - 1)
            return E(f'(fun ({n} : Nat) => {e.src})', lambda env: lambda v: e(up(env, (n, v))))

        def partial():
            a, o = self.gen(N, c, d - 1), self.r.choice(['Nat.add', 'Nat.mul', 'Nat.sub', 'Nat.mod', 'Nat.xor', 'max'])
            return E(f'({o} {a.src})', lambda env: (lambda v: lambda w: nat(OPS[o](v, w)))(a(env)))

        def comp():
            f, h = self.gen(FN, c, d - 1), self.gen(FN, c, d - 1)
            return E(f'({f.src} ∘ {h.src})', lambda env: (lambda p, q: lambda v: p(q(v)))(f(env), h(env)))
        return [(6, lam), (3, partial), (2, comp)]

    # ---- definitions
    def newtype(self):
        name = f'T{self.tcount}'
        self.tcount += 1
        me = ('U', name)
        k = self.r.randrange(2, 5)
        cs = [[self.r.choice([N, B, LN]) for _ in range(self.r.randrange(0, 3))]]
        for _ in range(k - 1):
            cs.append([self.r.choice([N, N, B, LN, ON, FN if self.chance(0.3) else N, me, me, me]) for _ in range(self.r.randrange(0, 4))])
        self.r.shuffle(cs)
        self.types[name] = cs
        lines = [f'inductive {name} where']
        for i, fs in enumerate(cs):
            lines.append(f'  | c{i}' + ''.join(f' (f{j} : {leanty(t) if t != me else name})' for j, t in enumerate(fs)))
        self.defs.append('\n'.join(lines))

    def newfunc(self):
        name = f'f{self.fcount}'
        self.fcount += 1
        ret = self.r.choice([N, N, N, B, LN, PN])
        extra = [self.r.choice([N, N, LN, FN, B]) for _ in range(self.r.choice([0, 1, 1, 2]))]
        cell = {}
        impl = lambda *a: cell['f'](*a)
        kind = self.r.choice(['nat', 'nat', 'list'] + ['user'] * (2 if self.types else 0))
        d = self.r.choice([2, 3])
        pn = self.r.sample(POOL, len(extra))
        params = list(zip(pn, extra))

        def body(fields, subs):
            recs = [(name, s, ret, extra, lambda: cell['f']) for s in subs]
            return self.gen(ret, Ctx(dict(list(fields) + params), recs), d)
        pats, alts = [], []
        comma = ''.join(', ' + p for p in pn)
        if kind == 'nat':
            first = N
            if self.chance(0.3):
                shapes = [('0', 0, None), ('1', 1, None), ('n+2', 2, 'n')]
            else:
                shapes = [('0', 0, None), ('n+1', 1, 'n')]
            for pat, off, sub in shapes:
                alts.append((off, sub, body([('n', N)] if sub else [], [sub] if sub else [])))
                pats.append(f'  | {pat}{comma} => {alts[-1][2].src}')
            cut = len(alts) - 1

            def f(v, *a):
                Machine.tick()
                off, sub, e = alts[min(v, cut)]
                env = dict(zip(pn, a))
                if sub: env[sub] = v - off
                return e(env)
        elif kind == 'list':
            first = LN
            z, e = body([], []), body([('h', N), ('t', LN)], ['t'])
            two = body([('h', N), ('h2', N), ('t', LN)], ['t']) if self.chance(0.3) else None
            one = body([('h', N)], []) if two else None
            pats = [f'  | []{comma} => {z.src}']
            pats += [f'  | [h]{comma} => {one.src}', f'  | h :: h2 :: t{comma} => {two.src}'] if two else [f'  | h :: t{comma} => {e.src}']

            def f(v, *a):
                Machine.tick()
                env = dict(zip(pn, a))
                if not v: return z(env)
                env['h'] = v[0]
                if two:
                    if len(v) == 1: return one(env)
                    env.update(h2=v[1], t=v[2:])
                    return two(env)
                env['t'] = v[1:]
                return e(env)
        else:
            tname = self.r.choice(list(self.types))
            first = ('U', tname)
            for i, fs in enumerate(self.types[tname]):
                ns = [f'{"s" if t == first else "p"}{j}' for j, t in enumerate(fs)]
                subs = [n for n, t in zip(ns, fs) if t == first]
                alts.append((ns, body(list(zip(ns, fs)), subs)))
                pats.append(f'  | .c{i}{"".join(" " + n for n in ns)}{comma} => {alts[-1][1].src}')

            def f(v, *a):
                Machine.tick()
                ns, e = alts[v[0]]
                return e({**dict(zip(pn, a)), **dict(zip(ns, v[1]))})
        cell['f'] = f
        sig = ' → '.join(leanty(t) for t in [first] + extra + [ret])
        tail = '\ntermination_by structural q => q' if any(f'({name} ' in p for p in pats) else ''
        self.defs.append(f'def {name} : {sig}\n' + '\n'.join(pats) + tail)
        self.funcs.append((name, [first] + extra, ret, impl, self.r.choice([5, 9, 13]) if kind == 'nat' else None))

    def nested(self):
        """A nested inductive with a mutual pair of functions."""
        g = lambda *ps: self.gen(N, Ctx(dict(ps)), 2)
        e, z, k = g(('v', N), ('r', N), ('x', N)), g(('x', N)), g(('p', N), ('q', N), ('x', N))
        nxt = g(('v', N), ('x', N))
        self.defs.append('inductive R where\n  | mk (v : Nat) (ks : List R)\nmutual\n'
                         f'def rs : R → Nat → Nat\n  | .mk v ks, x => let r : Nat := rl ks {nxt.src}; {e.src}\ntermination_by structural q => q\n'
                         f'def rl : List R → Nat → Nat\n  | [], x => {z.src}\n  | t :: ts, x => let p : Nat := rs t x; let q : Nat := rl ts x; {k.src}\ntermination_by structural q => q\nend')

        def rs(t, x):
            env = {'v': t[0], 'x': x}
            return e({**env, 'r': rl(t[1], nxt(env))})

        def rl(ts, x):
            Machine.tick()
            if not ts: return z({'x': x})
            return k({'p': rs(ts[0], x), 'q': rl(ts[1:], x), 'x': x})

        def tree(d):
            v, ks = self.number(), [tree(d - 1) for _ in range(self.r.randrange(0, 4) if d else 0)]
            return (v, tuple(t for t, _ in ks)), f'(.mk {lit(v)} [{", ".join(s for _, s in ks)}])'
        t, src = tree(2)
        self.defs.append(f'def rose : R := {src}')
        self.funcs.append(('rs rose', [N], N, lambda x: rs(t, x), None))

    def program(self):
        for _ in range(self.r.choice([0, 1, 1, 2])): self.newtype()
        for _ in range(self.r.choice([1, 1, 2, 3])): self.newfunc()
        if self.chance(0.12): self.nested()
        ty = N if self.chance(0.75) else B
        f = self.r.choice(self.funcs)
        main = self.gen(ty, Ctx(), self.r.choice([3, 4, 4, 5]))
        if f[0] not in main.src and f[2] == N and ty == N:
            call = self.call(f, Ctx(), 3)
            prev = main
            main = E(f'({prev.src} + {call.src})', lambda env: nat(prev(env) + call(env)))
        return ty, main


PRELUDE = '''set_option linter.unusedVariables false
set_option maxRecDepth 20000
def spin : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => spin n (a + 1)
%s
@[noinline] def konst {α β : Type} (a : α) (_ : β) : α := a
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iter f n (f x)
structure Box (α : Type u) where
  val : α
  pad : Nat
def allLt (n : Nat) (p : Nat → Bool) : Bool := decide (∀ x < n, p x = true)
def anyLt (n : Nat) (p : Nat → Bool) : Bool := decide (∃ x, x < n ∧ p x = true)
def allIn (l : List Nat) (p : Nat → Bool) : Bool := decide (∀ x ∈ l, p x = true)
def anyIn (l : List Nat) (p : Nat → Bool) : Bool := decide (∃ x ∈ l, p x = true)
theorem comm23 : 2 + 3 = 3 + 2 := Nat.add_comm 2 3
'''


def generate(seed, i, attempt, steps):
    """Program number i of a seed, starting at the given attempt. Returns the next attempt too."""
    while True:
        g = Gen(random.Random(f'{seed}/{i}/{attempt}'))
        attempt += 1
        Machine.left = steps
        try:
            _, main = g.program()
            if sum(map(len, g.defs)) + len(main.src) > 9000: continue
            Machine.left = steps
            value = main({})
        except (Budget, RecursionError):
            continue
        # Prefer programs that do some work and do not collapse to zero.
        if steps - Machine.left < (25 if attempt < 30 else 8) or (value == 0 and attempt % 4): continue
        return g.defs, main.src, value, attempt


def show(v):
    return ('false', 'true')[v] if isinstance(v, bool) else str(v)


def evaluate(progs, cmd, env):
    """Run Lean once. Gives the values, and the first error text of programs that fail to elaborate."""
    text, first, evals = PRELUDE % 'def bomb : Nat := 3', [], {}
    for i, (defs, src, _, _) in progs.items():
        first.append((text.count('\n') + 1, i))
        text += f'namespace P{i}\n' + ''.join(d + '\n' for d in defs)
        evals[text.count('\n') + 1] = i
        text += f'#eval {src}\nend P{i}\n'
    with tempfile.TemporaryDirectory() as tmp:
        f = os.path.join(tmp, 'eval.lean')
        with open(f, 'w') as h: h.write(text)
        p = subprocess.run(cmd + ['--json', f], capture_output=True, text=True, env=env)
    vals, failed = {}, {}
    for l in p.stdout.split('\n'):
        if not l.startswith('{'): continue
        m = json.loads(l)
        line = m['pos']['line']
        if m['severity'] == 'information' and line in evals: vals[evals[line]] = m['data'].strip()
        elif m['severity'] == 'error': failed.setdefault(max((n, i) for n, i in first if n <= line)[1], m['data'])
    if p.returncode and not failed: raise RuntimeError(f'Lean failed with exit code {p.returncode}: {p.stderr[-500:]}')
    return vals, failed


def run(a):
    cmd = shlex.split(a.prefix) + [a.lean, '-j2']
    env = dict(os.environ, LEAN_BACKTRACE='0')
    progs = {i: generate(a.seed, i, 0, a.steps) for i in range(a.count)}
    vals, todo = {}, progs
    for _ in range(6):
        got, failed = evaluate(todo, cmd, env)
        vals.update((i, v) for i, v in got.items() if i not in failed)
        if not failed: break
        # Rarely Lean elaborates a term in an order that leaves an instance undetermined. Draw another program.
        for i, e in failed.items():
            print(f'seed {a.seed}: replaced P{i}, which did not elaborate: {" ".join(e.split())[:160]}', file=sys.stderr)
            progs[i] = generate(a.seed, i, progs[i][3], a.steps)
        todo = {i: progs[i] for i in sorted(failed)}
    wrong = [i for i in range(a.count) if vals.get(i) != show(progs[i][2])]
    for i in wrong[:5]:
        print(f'seed {a.seed}: P{i}: Lean gives {vals.get(i)}, this script {show(progs[i][2])}, for {progs[i][1][:400]}', file=sys.stderr)
    if wrong: return 1
    text = f'-- fuzz.py --seed {a.seed} --count {a.count} --steps {a.steps}\n'
    text += PRELUDE % 'noncomputable def bomb : Nat := spin (2 ^ 64) 3' + 'noncomputable section\n'
    for i, (defs, src, _, _) in sorted(progs.items()):
        text += f'namespace P{i}\n' + ''.join(d + '\n' for d in defs) + f'example : {src} = {vals[i]} := by decide +kernel\nend P{i}\n'
    with open(a.out, 'w') as h: h.write(text + 'end\n')
    if not a.check: return 0
    t = time.time()
    p = subprocess.run(cmd + [a.out], capture_output=True, text=True, env=env)
    print(f'seed {a.seed}: {a.count} programs, exit code {p.returncode}, {time.time() - t:.2f} s')
    print(p.stdout[:3000], end='')
    return p.returncode


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--count', type=int, default=60)
    ap.add_argument('--out', required=True)
    ap.add_argument('--check', action='store_true')
    home = os.environ.get('LEAN_HOME') or os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.33.1')
    ap.add_argument('--lean', default=home + '/bin/lean')
    ap.add_argument('--prefix', default='nice -n 15 taskset -c 24-27' if (os.cpu_count() or 1) > 27 else '')
    ap.add_argument('--steps', type=int, default=1500)
    a = ap.parse_args()
    sys.setrecursionlimit(20000)
    threading.stack_size(512 * 1024 * 1024)
    res = []
    t = threading.Thread(target=lambda: res.append(run(a)))
    t.start()
    t.join()
    sys.exit(res[0] if res else 1)


if __name__ == '__main__':
    main()
