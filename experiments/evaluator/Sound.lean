import Eval
open Lean (Name)
namespace VE
open Term

/-! ### Terms -/

theorem getElem?_closed {s : List Term} (hs : ∀ t ∈ s, Closed t) {i : Nat} {t : Term}
    (h : s[i]? = some t) : Closed t := hs t (List.mem_of_getElem? h)

theorem Term.ClosedN.mono {t : Term} : ∀ {k k' : Nat}, ClosedN k t → k ≤ k' → ClosedN k' t := by
  induction t with
  | bvar i => intro k k' h hk; exact Nat.lt_of_lt_of_le h hk
  | sort | const | nat | str => intros; trivial
  | app f a hf ha => intro k k' h hk; exact ⟨hf h.1 hk, ha h.2 hk⟩
  | lam t b ht hb => intro k k' h hk; exact ⟨ht h.1 hk, hb h.2 (Nat.succ_le_succ hk)⟩
  | pi t b ht hb => intro k k' h hk; exact ⟨ht h.1 hk, hb h.2 (Nat.succ_le_succ hk)⟩
  | letE t v b ht hv hb => intro k k' h hk; exact ⟨ht h.1 hk, hv h.2.1 hk, hb h.2.2 (Nat.succ_le_succ hk)⟩
  | proj S i e he => intro k k' h hk; exact he (k := k) h hk

theorem sub_closed {t : Term} (s : List Term) : ∀ {k : Nat}, ClosedN k t → t.sub s k = t := by
  induction t with
  | bvar i => intro k h; simp [sub, show i < k from h]
  | sort | const | nat | str => intros; rfl
  | app f a hf ha => intro k h; simp [sub, hf h.1, ha h.2]
  | lam t b ht hb => intro k h; simp [sub, ht h.1, hb h.2]
  | pi t b ht hb => intro k h; simp [sub, ht h.1, hb h.2]
  | letE t v b ht hv hb => intro k h; simp [sub, ht h.1, hv h.2.1, hb h.2.2]
  | proj S i e he => intro k h; simp [sub, he (k := k) h]

theorem closed_sub {s : List Term} (hs : ∀ t ∈ s, Closed t) {t : Term} :
    ∀ {k : Nat}, ClosedN (k + s.length) t → ClosedN k (t.sub s k) := by
  induction t with
  | bvar i =>
    intro k h
    simp only [ClosedN] at h
    simp only [sub]
    split
    · assumption
    · have hi : i - k < s.length := by omega
      rw [List.getElem?_eq_getElem hi]
      exact (hs _ (List.getElem_mem hi)).mono (Nat.zero_le _)
  | sort | const | nat | str => intros; trivial
  | app f a hf ha => intro k h; exact ⟨hf h.1, ha h.2⟩
  | lam t b ht hb => intro k h; exact ⟨ht h.1, hb (by have := h.2; rwa [Nat.add_right_comm] at this)⟩
  | pi t b ht hb => intro k h; exact ⟨ht h.1, hb (by have := h.2; rwa [Nat.add_right_comm] at this)⟩
  | letE t v b ht hv hb =>
    intro k h; exact ⟨ht h.1, hv h.2.1, hb (by have := h.2.2; rwa [Nat.add_right_comm] at this)⟩
  | proj S i e he => intro k h; exact he (k := k) h

theorem sub_sub {s : List Term} (hs : ∀ t ∈ s, Closed t) (a : Term) {t : Term} :
    ∀ {k : Nat}, ClosedN (k + 1 + s.length) t → (t.sub s (k+1)).sub [a] k = t.sub (a :: s) k := by
  induction t with
  | bvar i =>
    intro k h
    simp only [ClosedN] at h
    simp only [sub]
    by_cases h1 : i < k
    · simp [sub, h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = k
      · subst h2; simp [sub]
      · have h3 : ¬ i < k + 1 := by omega
        have h4 : i - (k+1) < s.length := by omega
        simp only [h3, h1, if_false, List.getElem?_eq_getElem h4, Option.getD_some]
        rw [sub_closed _ ((hs _ (List.getElem_mem h4)).mono (Nat.zero_le _))]
        have h5 : i - k = (i - (k+1)) + 1 := by omega
        rw [h5, List.getElem?_cons_succ, List.getElem?_eq_getElem h4, Option.getD_some]
  | sort | const | nat | str => intros; rfl
  | app f a hf ha => intro k h; simp [sub, hf h.1, ha h.2]
  | lam t b ht hb =>
    intro k h; simp [sub, ht h.1, hb (k := k+1) (by have := h.2; rwa [Nat.add_right_comm] at this)]
  | pi t b ht hb =>
    intro k h; simp [sub, ht h.1, hb (k := k+1) (by have := h.2; rwa [Nat.add_right_comm] at this)]
  | letE t v b ht hv hb =>
    intro k h
    simp [sub, ht h.1, hv h.2.1, hb (k := k+1) (by have := h.2.2; rwa [Nat.add_right_comm] at this)]
  | proj S i e he => intro k h; simp [sub, he (k := k) h]

@[simp] theorem apps_nil (f : Term) : apps f [] = f := rfl
@[simp] theorem apps_cons (f a : Term) (as : List Term) : apps f (a :: as) = apps (.app f a) as := rfl
theorem apps_append (f : Term) (as bs : List Term) : apps f (as ++ bs) = apps (apps f as) bs := by
  simp [apps, List.foldl_append]

theorem closed_apps {f : Term} {as : List Term} : ClosedN k (apps f as) ↔ ClosedN k f ∧ ∀ a ∈ as, ClosedN k a := by
  induction as generalizing f with
  | nil => simp
  | cons a as ih => simp [ih, ClosedN, and_assoc]

/-! ### Reduction -/

variable {E : Env}

theorem Red.trans {t u v : Term} (h1 : Red E t u) (h2 : Red E u v) : Red E t v := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s
theorem Red.one {t u : Term} (h : Step E t u) : Red E t u := .tail .refl h
theorem Red.appL {f f' a : Term} (h : Red E f f') : Red E (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih (.appL s)
theorem Red.appR {f a a' : Term} (h : Red E a a') : Red E (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih (.appR s)
theorem Red.projC {S : Name} {i : Nat} {e e' : Term} (h : Red E e e') : Red E (.proj S i e) (.proj S i e') := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih (.projC s)
theorem Red.apps {f f' : Term} (h : Red E f f') (as : List Term) : Red E (Term.apps f as) (Term.apps f' as) := by
  induction as generalizing f f' with
  | nil => exact h
  | cons a as ih => exact ih h.appL
theorem Red.apps_mid {f a a' : Term} (h : Red E a a') (xs ys : List Term) :
    Red E (Term.apps f (xs ++ (a :: ys))) (Term.apps f (xs ++ (a' :: ys))) := by
  rw [apps_append, apps_append]
  exact Red.apps h.appR ys

/-! ### What a value stands for -/

mutual
/-- The value `v` is a result for the closed term `t`. -/
inductive Rep (E : Env) : Val → Term → Prop
  | err : Rep E .err t
  | nat : Red E t (.nat n) → Rep E (.nat n) t
  | ctor : Red E t (apps (.const ci.name ls) (ps ++ ts)) → E ci.name = some (.ctor ci.np ci.nf) →
      ps.length = ci.np → ts.length = ci.nf → Reps E fs ts → Rep E (.ctor ci fs) t
  | clos : Red E t (.lam ty (b.sub s 1)) → Reps E ρ s → Cd E c b → ClosedN (1 + s.length) b → Rep E (.clos c ρ) t
  | pap : Red E t (apps h ts) → HeadOk E hd h → Reps E vs ts → Rep E (.pap hd vs) t
  | delayed : Red E t t' → Rep E th.get t' → Rep E (.delayed th) t
inductive Reps (E : Env) : List Val → List Term → Prop
  | nil : Reps E [] []
  | cons : Rep E v t → Closed t → Reps E vs ts → Reps E (v :: vs) (t :: ts)
/-- The code `c` implements the term `t`, whose variables are those of the code. -/
inductive Cd (E : Env) : Code → Term → Prop
  | err : Cd E .err t
  | var : Cd E (.var i) (.bvar i)
  | lit : Cd E (.lit n) (.nat n)
  | lam : Cd E c b → Cd E (.lam c) (.lam ty b)
  | app : Cd E f t → Cd E a u → Cd E (.app f a) (.app t u)
  | letE : Cd E v t → Cd E b u → Cd E (.letE v b) (.letE ty t u)
  | proj : Cd E e t → Cd E (.proj i e) (.proj S i t)
  | glob : Rep E th.get t → Closed t → Cd E (.glob th) t
  | head : HeadOk E h t → Closed t → Cd E (.head h) t
  | bin : Cd E a t → Cd E b u → Cd E (.bin o a b) (.app (.app (.const o.name []) t) u)
  | succ : Cd E a t → Cd E (.succ a) (.app (.const ``Nat.succ []) t)
  /-- Code for a term may be code for something that the term reduces to. -/
  | red : (∀ s, (∀ t ∈ s, Closed t) → ClosedN s.length t → Red E (t.sub s 0) (t'.sub s 0)) →
      (∀ k, ClosedN k t → ClosedN k t') → Cd E c t' → Cd E c t
inductive HeadOk (E : Env) : Head → Term → Prop
  | ctor : E ci.name = some (.ctor ci.np ci.nf) → HeadOk E (.ctor ci) (.const ci.name ls)
  | succ : HeadOk E .succ (.const ``Nat.succ [])
  | bin : HeadOk E (.bin o) (.const o.name [])
  | elim {codes : Array RuleCode} : E r = some (.recr ps npre nidx rules) →
      (∀ (i : Nat) (c : Name) (code : Code), codes[i]? = some (RuleCode.mk c code) → RuleOk E r ps ls rules c code) →
      HeadOk E (.elim nb npre nidx codes) (.const r ls)
/-- Variable 0 of the code of a rule is the recursor itself. -/
inductive RuleOk (E : Env) : Name → List Name → List Lvl → List Rule → Name → Code → Prop
  | mk : rule ∈ rules → E rule.ctor = some (.ctor np rule.nfields) →
      Cd E code t → ClosedN 1 t → t.sub [.const r ls] 0 = rule.rhs.instL ps ls →
      RuleOk E r ps ls rules rule.ctor code
end

/-- Induction over the rule `red` only. -/
theorem Cd.ind {E : Env} {P : (c : Code) → (t : Term) → Cd E c t → Prop}
    (err : ∀ {t}, P .err t .err) (var : ∀ {i}, P (.var i) (.bvar i) .var) (lit : ∀ {n}, P (.lit n) (.nat n) .lit)
    (lam : ∀ {c b ty} (h : Cd E c b), P (.lam c) (.lam ty b) (.lam h))
    (app : ∀ {f t a u} (h : Cd E f t) (h' : Cd E a u), P (.app f a) (.app t u) (.app h h'))
    (letE : ∀ {v t b u ty} (h : Cd E v t) (h' : Cd E b u), P (.letE v b) (.letE ty t u) (.letE h h'))
    (proj : ∀ {e t i S} (h : Cd E e t), P (.proj i e) (.proj S i t) (.proj h))
    (glob : ∀ {th t} (h : Rep E (Thunk.get th) t) (h' : Closed t), P (.glob th) t (.glob h h'))
    (head : ∀ {h t} (h1 : HeadOk E h t) (h2 : Closed t), P (.head h) t (.head h1 h2))
    (bin : ∀ {a t b u o} (h : Cd E a t) (h' : Cd E b u), P (.bin o a b) (.app (.app (.const (Op.name o) []) t) u) (.bin h h'))
    (succ : ∀ {a t} (h : Cd E a t), P (.succ a) (.app (.const ``Nat.succ []) t) (.succ h))
    (red : ∀ {c t t'} (h1 : ∀ s, (∀ t ∈ s, Closed t) → ClosedN s.length t → Red E (t.sub s 0) (t'.sub s 0))
      (h2 : ∀ k, ClosedN k t → ClosedN k t') (h3 : Cd E c t'), P c t' h3 → P c t (.red h1 h2 h3))
    {c : Code} {t : Term} (h : Cd E c t) : P c t h := by
  refine Cd.rec (E := E) (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True)
    (motive_3 := P) (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals intros
  all_goals first
    | trivial
    | exact err | exact var | exact lit | exact lam ‹_› | exact app ‹_› ‹_›
    | exact letE ‹_› ‹_› | exact proj ‹_› | exact glob ‹_› ‹_›
    | exact head ‹_› ‹_› | exact bin ‹_› ‹_› | exact succ ‹_›
    | (apply red <;> assumption)

theorem Rep.red {v : Val} {t t' : Term} (h : Red E t t') (hv : Rep E v t') : Rep E v t := by
  cases hv with
  | err => exact .err
  | nat h1 => exact .nat (h.trans h1)
  | ctor h1 h2 h3 h4 h5 => exact .ctor (h.trans h1) h2 h3 h4 h5
  | clos h1 h2 h3 h4 => exact .clos (h.trans h1) h2 h3 h4
  | pap h1 h2 h3 => exact .pap (h.trans h1) h2 h3
  | delayed h1 h2 => exact .delayed (h.trans h1) h2

theorem Rep.force {v : Val} {t : Term} (h : Rep E v t) : Rep E (force v) t := by
  cases h with
  | delayed h1 h2 => exact h2.red h1
  | err => exact .err
  | nat h1 => exact .nat h1
  | ctor h1 h2 h3 h4 h5 => exact .ctor h1 h2 h3 h4 h5
  | clos h1 h2 h3 h4 => exact .clos h1 h2 h3 h4
  | pap h1 h2 h3 => exact .pap h1 h2 h3

theorem Reps.closed {vs : List Val} {ts : List Term} (h : Reps E vs ts) : ∀ t ∈ ts, Closed t := by
  induction ts generalizing vs with
  | nil => simp
  | cons t ts ih =>
    cases h with
    | cons _ h2 h3 => 
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h2
      · exact ih h3 u hu

theorem Reps.length {vs : List Val} {ts : List Term} (h : Reps E vs ts) : vs.length = ts.length := by
  induction ts generalizing vs with
  | nil => cases h; rfl
  | cons t ts ih => cases h with | cons _ _ h3 => simp [ih h3]

theorem Reps.look {vs : List Val} {ts : List Term} (h : Reps E vs ts) {i : Nat} {t : Term}
    (hi : ts[i]? = some t) : Rep E (look vs i) t := by
  induction ts generalizing vs i with
  | nil => simp at hi
  | cons u ts ih =>
    cases h with
    | cons h1 h2 h3 =>
      cases i with
      | zero => simp at hi; subst hi; exact h1
      | succ i => exact ih h3 (by simpa using hi)

theorem look_err {vs : List Val} {i : Nat} (h : vs.length ≤ i) : look vs i = .err := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih => cases i with
    | zero => simp at h
    | succ i => exact ih (by simpa using h)

theorem Reps.append {vs vs' : List Val} {ts ts' : List Term} (h : Reps E vs ts) (h' : Reps E vs' ts') :
    Reps E (appV vs vs') (ts ++ ts') := by
  induction ts generalizing vs with
  | nil => cases h; exact h'
  | cons t ts ih => cases h with | cons h1 h2 h3 => exact .cons h1 h2 (ih h3)

theorem Reps.drop {vs : List Val} {ts : List Term} (h : Reps E vs ts) (k : Nat) :
    Reps E (dropV k vs) (ts.drop k) := by
  induction k generalizing vs ts with
  | zero => simpa [dropV] using h
  | succ k ih => cases h with
    | nil => exact .nil
    | cons h1 h2 h3 => exact ih h3

theorem Reps.takeApp {vs vs' : List Val} {ts ts' : List Term} (h : Reps E vs ts) (h' : Reps E vs' ts') (k : Nat) :
    Reps E (takeApp k vs vs') (ts.take k ++ ts') := by
  induction k generalizing vs ts with
  | zero => simpa [VE.takeApp] using h'
  | succ k ih => cases h with
    | nil => simpa [VE.takeApp] using h'
    | cons h1 h2 h3 => exact .cons h1 h2 (ih h3)

/-! ### The evaluator -/

/-- What we assume about the environment: `Bool` is the usual type. -/
structure Std (E : Env) : Prop where
  true : E ``Bool.true = some (.ctor 0 0)
  false : E ``Bool.false = some (.ctor 0 0)
  zero : E ``Nat.zero = some (.ctor 0 0)
  succ : E ``Nat.succ = some (.ctor 0 1)

/-- The induction hypothesis on the evaluator. -/
def EvOk (E : Env) (ev : Ev) : Prop :=
  ∀ {c t ρ s σ as}, Cd E c t → ClosedN s.length t → Reps E ρ s → Reps E σ as →
    Rep E (ev c ρ σ) (apps (t.sub s 0) as)

theorem delay_ok {ev : Ev} (hev : EvOk E ev) {c : Code} {t : Term} {ρ : List Val} {s : List Term}
    (hc : Cd E c t) (ht : ClosedN s.length t) (hρ : Reps E ρ s) : Rep E (delay ev c ρ) (t.sub s 0) := by
  have key : Rep E (.delayed (Thunk.mk fun _ => ev c ρ [])) (t.sub s 0) :=
    .delayed .refl (hev hc ht hρ .nil)
  induction hc using Cd.ind with
  | var =>
    rename_i i
    have hi : i < s.length := ht
    simp only [sub, Nat.not_lt_zero, if_false, Nat.sub_zero, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hρ.look (List.getElem?_eq_getElem hi)
  | red h1 h2 h3 ih =>
    exact (ih (h2 _ ht) (.delayed .refl (hev h3 (h2 _ ht) hρ .nil))).red (h1 s hρ.closed ht)
  | err => exact .err
  | lit => exact .nat .refl
  | lam h => exact .clos .refl hρ h (by have := ht.2; rwa [Nat.add_comm] at this)
  | glob h hcl => rw [sub_closed _ hcl]; exact .delayed .refl h
  | _ => exact key

theorem op_ok (hE : Std E) {o : Op} {a b : Nat} : Rep E (op o a b) (o.result a b) := by
  have hb : ∀ x, Rep E (boolV x) (Op.bool x) := by
    intro x; cases x
    · exact .ctor (ls := []) (ps := []) (ts := []) .refl hE.false rfl rfl .nil
    · exact .ctor (ls := []) (ps := []) (ts := []) .refl hE.true rfl rfl .nil
  cases o <;> first
    | exact .nat .refl
    | exact hb _
    | (simp only [op]; split <;> first | exact .err | exact .nat .refl)

theorem rule_ok {ev : Ev} (hev : EvOk E ev) {r : Name} {ls : List Lvl} {ps : List Name} {npre nidx np nf : Nat}
    {rules : List Rule} {codes : Array RuleCode} {nb : Bool} {tag : Nat} {name : Name} {vs : List Val} {pre idx cps fs rest : List Term} {ls' : List Lvl}
    (hr : E r = some (.recr ps npre nidx rules))
    (hcodes : ∀ (i : Nat) (c : Name) (code : Code), codes[i]? = some (RuleCode.mk c code) → RuleOk E r ps ls rules c code)
    (hc : E name = some (.ctor np nf)) (hpre : pre.length = npre) (hidx : idx.length = nidx)
    (hcps : cps.length = np) (hfs : fs.length = nf) (hargs : Reps E vs (pre ++ (fs ++ rest))) :
    Rep E (runRule ev (.elim nb npre nidx codes) codes tag name vs)
      (apps (.const r ls) (pre ++ (idx ++ (apps (.const name ls') (cps ++ fs) :: rest)))) := by
  unfold runRule
  split
  case h_2 => exact .err
  case h_1 c code hcode =>
    split
    case isFalse => exact .err
    case isTrue h =>
      subst h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcodes _ _ _ hcode
      rename_i t
      rw [hc] at h2; cases h2
      have hself : Reps E [.pap (.elim nb npre nidx codes) []] [.const r ls] :=
        .cons (.pap (ts := []) .refl (.elim hr hcodes) .nil) trivial .nil
      have := hev h3 (s := [.const r ls]) h4 hself hargs
      rw [h5] at this
      refine this.red ?_
      have step := Step.iota (ls := ls) (ls' := ls') hr h1 hc hpre hidx hcps hfs
      have := (Red.one step).apps rest
      simpa [apps_append] using this

theorem head_ok (hE : Std E) {ev : Ev} (hev : EvOk E ev) {h : Head} {t : Term} {σ : List Val} {as : List Term}
    (hh : HeadOk E h t) (hσ : Reps E σ as) : Rep E (runHead ev h σ) (apps t as) := by
  cases hh with
  | ctor hc =>
    rename_i ci ls
    simp only [runHead]
    split
    · rename_i hl
      rw [hσ.length] at hl
      refine .ctor (ls := ls) (ps := as.take ci.np) (ts := as.drop ci.np) ?_ hc ?_ ?_ (hσ.drop _)
      · rw [List.take_append_drop]; exact .refl
      · simp; omega
      · simp; omega
    · exact .pap .refl (.ctor hc) hσ
  | succ =>
    simp only [runHead]
    split
    · cases hσ with
      | cons h1 h2 h3 =>
        cases h3
        have h1 := h1.force
        split
        · rename_i n hn
          rw [hn] at h1
          cases h1 with
          | nat h1 => exact .nat (h1.appR.trans (.one .litSucc))
        · exact .err
    · exact .pap .refl .succ hσ
  | bin =>
    rename_i o
    simp only [runHead]
    split
    · cases hσ with
      | cons h1 h2 h3 => cases h3 with
        | cons h3 h4 h5 =>
          cases h5
          have h1 := h1.force
          have h3 := h3.force
          split
          · rename_i x hx
            rw [hx] at h1
            cases h1 with
            | nat h1 =>
              split
              · rename_i y hy
                rw [hy] at h3
                cases h3 with
                | nat h3 =>
                  exact (op_ok hE).red ((h1.appR.appL.trans h3.appR).trans (.one (.bin o)))
              · exact .err
          · exact .err
    · exact .pap .refl .bin hσ
  | elim hr hcodes =>
    rename_i r ps npre nidx rules ls nb codes
    simp only [runHead]
    have hd := hσ.drop (npre + nidx)
    split
    · exact .pap .refl (.elim hr hcodes) hσ
    · rename_i m rest hm
      rw [hm] at hd
      generalize hts : as.drop (npre + nidx) = ts at hd
      cases hd with
      | cons h1 h2 h3 =>
        rename_i mt rest'
        have hlen : npre + nidx < as.length := by
          have := congrArg List.length hts; simp at this; omega
        have has : as = as.take npre ++ ((as.drop npre).take nidx ++ (mt :: rest')) := by
          rw [← hts, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        have hpre : (as.take npre).length = npre := by simp; omega
        have hidx : ((as.drop npre).take nidx).length = nidx := by simp; omega
        have h1 := h1.force
        have done : ∀ {vs name np nf tag cps fs ls'}, Red E mt (apps (.const name ls') (cps ++ fs)) →
            E name = some (.ctor np nf) → cps.length = np → fs.length = nf →
            Reps E vs (as.take npre ++ (fs ++ rest')) →
            Rep E (runRule ev (.elim nb npre nidx codes) codes tag name vs) (apps (.const r ls) as) := by
          intro vs name np nf tag cps fs ls' hm hn hcps hfs hvs
          rw [has]
          refine (rule_ok (ls' := ls') hev hr hcodes hn hpre hidx hcps hfs hvs).red ?_
          have := hm.apps_mid (f := .const r ls) (as.take npre ++ (as.drop npre).take nidx) rest'
          simpa [List.append_assoc] using this
        split
        · rename_i hv
          rw [hv] at h1
          cases h1 with
          | nat h1 =>
            split
            · exact done (cps := []) (fs := []) (ls' := []) (h1.trans (.one .zero)) hE.zero rfl rfl (hσ.takeApp h3 _)
            · exact .err
        · rename_i k hv
          rw [hv] at h1
          cases h1 with
          | nat h1 =>
            split
            · exact done (cps := []) (fs := [.nat k]) (ls' := []) (h1.trans (.one .succ)) hE.succ rfl rfl
                (hσ.takeApp (.cons (.nat .refl) trivial h3) _)
            · exact .err
        · rename_i ci fs hv
          rw [hv] at h1
          cases h1 with
          | ctor h1 h4 h5 h6 h7 => exact done h1 h4 h5 h6 (hσ.takeApp (h7.append h3) _)
        · exact .err

theorem apply_ok (hE : Std E) {ev : Ev} (hev : EvOk E ev) {v : Val} {t : Term} {σ : List Val} {as : List Term}
    (hv : Rep E v t) (hσ : Reps E σ as) : Rep E (applyV ev v σ) (apps t as) := by
  unfold applyV
  split
  · cases hσ; exact hv
  · rename_i a σ'
    cases hσ with
    | cons h1 h2 h3 =>
      rename_i u us
      split
      · cases hv with
        | clos h4 h5 h6 h7 =>
          rename_i ty s b
          have := hev h6 (by simpa [Nat.add_comm] using h7) (.cons h1 h2 h5) h3
          refine this.red ?_
          have hr : Red E (.app t u) (b.sub (u :: s) 0) := by
            refine h4.appL.trans (.one ?_)
            have := Step.beta (E := E) (ty := ty) (b := b.sub s 1) h2
            rwa [sub_sub h5.closed u (by simpa using h7)] at this
          exact hr.apps us
      · cases hv with
        | pap h4 h5 h6 =>
          have := head_ok hE hev h5 (h6.append (.cons h1 h2 h3))
          refine this.red ?_
          have := h4.apps (u :: us)
          simpa [apps_append] using this
      · exact .err

theorem eval_ok (hE : Std E) : ∀ n, EvOk E (eval n) := by
  intro n
  induction n with
  | zero => intro c t ρ s σ as hc ht hρ hσ; exact .err
  | succ n hev =>
    intro c t ρ s σ as hc ht hρ hσ
    induction hc using Cd.ind with
    | err => exact .err
    | var =>
      rename_i i
      have hi : i < s.length := ht
      simp only [sub, Nat.not_lt_zero, if_false, Nat.sub_zero, List.getElem?_eq_getElem hi, Option.getD_some]
      exact apply_ok hE hev (hρ.look (List.getElem?_eq_getElem hi)).force hσ
    | lit => exact apply_ok hE hev (.nat .refl) hσ
    | @lam c b ty h =>
      simp only [eval]
      have hcl : ClosedN (1 + s.length) b := by have := ht.2; rwa [Nat.add_comm] at this
      split
      · cases hσ; exact .clos .refl hρ h hcl
      · cases hσ with
        | cons h1 h2 h3 =>
          rename_i u us
          refine (hev h (by simpa using ht.2) (.cons h1 h2 hρ) h3).red ?_
          have := Step.beta (E := E) (ty := ty.sub s 0) (b := b.sub s 1) h2
          rw [sub_sub hρ.closed u (by simpa using hcl)] at this
          exact (Red.one this).apps us
    | app h1 h2 =>
      have := hev h1 ht.1 hρ (.cons (delay_ok hev h2 ht.2 hρ) (closed_sub hρ.closed (by simpa using ht.2)) hσ)
      exact this
    | @letE v t b u ty h1 h2 =>
      have hv : Closed (t.sub s 0) := closed_sub hρ.closed (by simpa using ht.2.1)
      refine (hev h2 (by simpa using ht.2.2) (.cons (delay_ok hev h1 ht.2.1 hρ) hv hρ) hσ).red ?_
      have := Step.zeta (E := E) (ty := ty.sub s 0) (b := u.sub s 1) hv
      rw [sub_sub hρ.closed _ (by have := ht.2.2; simpa [Nat.add_comm] using this)] at this
      exact (Red.one this).apps as
    | @proj e t i S h1 =>
      have he := hev (σ := []) (as := []) h1 ht hρ .nil
      simp only [eval]
      split
      · rename_i ci fs hv
        rw [hv] at he
        cases he with
        | ctor h4 h5 h6 h7 h8 =>
          rename_i ls ps ts
          by_cases hi : i < ts.length
          · have hi' := List.getElem?_eq_getElem hi
            refine (apply_ok hE hev (h8.look hi').force hσ).red ?_
            exact ((Red.projC h4).trans (.one (.proj h5 h6 h7 hi'))).apps as
          · have : look fs i = .err := look_err (by rw [h8.length]; omega)
            rw [this]
            unfold applyV force
            split <;> exact .err
      · exact .err
    | glob h hcl =>
      rw [sub_closed _ hcl]
      exact apply_ok hE hev h hσ
    | head h hcl =>
      rw [sub_closed _ hcl]
      exact head_ok hE hev h hσ
    | @bin a t b u o h1 h2 =>
      have ha := hev (σ := []) (as := []) h1 ht.1.2 hρ .nil
      have hb := hev (σ := []) (as := []) h2 ht.2 hρ .nil
      simp only [eval]
      split
      · rename_i x hx
        rw [hx] at ha
        cases ha with
        | nat ha =>
          split
          · rename_i y hy
            rw [hy] at hb
            cases hb with
            | nat hb =>
              refine (apply_ok hE hev (op_ok hE) hσ).red ?_
              exact ((ha.appR.appL.trans hb.appR).trans (.one (.bin o))).apps as
          · exact .err
      · exact .err
    | succ h1 =>
      have ha := hev (σ := []) (as := []) h1 ht.2 hρ .nil
      simp only [eval]
      split
      · rename_i x hx
        rw [hx] at ha
        cases ha with
        | nat ha =>
          refine (apply_ok hE hev (.nat .refl) hσ).red ?_
          exact (ha.appR.trans (.one .litSucc)).apps as
      · exact .err
    | red h1 h2 h3 ih => exact (ih (h2 _ ht)).red ((h1 s hρ.closed ht).apps as)

/-- A number returned for a closed term is reached by reduction. -/
theorem eval_nat (hE : Std E) {c : Code} {t : Term} (hc : Cd E c t) (ht : Closed t) {n k : Nat}
    (h : eval n c [] [] = .nat k) : Red E t (.nat k) := by
  have := eval_ok hE n (s := []) (as := []) hc ht .nil .nil
  rw [h] at this
  cases this with
  | nat h => rwa [sub_closed _ ht] at h

/-- The same for constructors without arguments, such as `true`. -/
theorem eval_const (hE : Std E) {c : Code} {t : Term} (hc : Cd E c t) (ht : Closed t) {n : Nat} {ci : CtorInfo} {fs : List Val}
    (h : eval n c [] [] = .ctor ci fs) (h0 : ci.np = 0) (h1 : ci.nf = 0) : ∃ ls, Red E t (.const ci.name ls) := by
  have := eval_ok hE n (s := []) (as := []) hc ht .nil .nil
  rw [h] at this
  cases this with
  | ctor h h2 h3 h4 h5 =>
    rename_i ls ps ts
    rw [h0] at h3; rw [h1] at h4
    rw [List.length_eq_zero_iff] at h3 h4
    subst h3 h4
    exact ⟨ls, by rw [sub_closed _ ht] at h; exact h⟩

#print axioms eval_nat
#print axioms eval_const
end VE
