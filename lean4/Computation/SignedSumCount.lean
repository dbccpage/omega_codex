/-!
# Signed sums of F2 polynomials are model counts of a parsimonious CNF

Source: Omega Codex (read-only) at main `416cd75`, the research note
`atlas/090_computation_complexity_pvnp/p_vs_np_and_eth_from_genesis.md` Section 5.3
(Proposition 5.1 and its proof) and the checks script
`atlas/090_computation_complexity_pvnp/checks/complexity_checks.py` (`sign_sum`,
`cnf_for_zero_set`, `count_models`, `check_sign_sum_reduction`). The legacy TFQM repository
(`dbccpage/theory_of_finite_quantum_mechanics` at revision
`fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`) holds no Lean and no Python for this proposition;
the atlas text is labelled *Prose* there and the checks are bounded random instances. This
module is a Lean 4.33 core-only reconstruction written from those statements; the proofs are
new.

Layer: formal distinction (an exact counting identity between two finite enumerations, and the
shape of an explicit formula). It is not an operational specification of a counting procedure,
not a performed witnessing, and carries no physical or complexity-theoretic reading.

Content. A polynomial over F2 is a list of monomials, each a list of variable indices; `eval`
is the xor of the monomial values on a Boolean vector `x`. `cnf n p` is the formula of the
checks script over `n + 2m` variables: `y_j` (variable `n + j`) forced to the product of the
`j`-th monomial by `¬y_j ∨ x_i` and `y_j ∨ ⋁ ¬x_i`; `z_0 = y_0` by two clauses and
`z_j = z_{j-1} xor y_j` by the four width-3 clauses (variable `n + m + j`); the unit clause
`¬z_{m-1}`; no clause at all when `m = 0`.
* `degree p` is the syntactic degree: the length of the longest monomial list, repeated
  indices counted (so `[0, 0, 0, 0]` has syntactic degree 4 although as a polynomial over F2
  it is `x0`, of degree 1). Every degree hypothesis below is on this syntactic degree, which
  is what bounds the clause width.
* `cnf_width`: every clause has at most `max (degree p + 1) 3` literals; `cnf_width_four`:
  at most 4 for syntactic degree at most 3.
* `cnf_vars`: every literal names a variable below `numVars n p = n + 2m` (well-formed `p`).
* `cnf_length`: the exact clause count is `Σ_j (|mono_j| + 1) + (4m - 1)` for `m ≥ 1` and
  `0` for `m = 0`; `cnf_length_le`: for degree at most 3 this is at most `8m - 1` (truncated
  subtraction), hence at most the note's `8m + 1`.
* `cnf_sat_iff` (parsimony): for `x` of length `n` and parts `ys`, `zs` of length `m`, the
  assignment `x ++ ys ++ zs` satisfies `cnf n p` iff `ys = forcedY x p`, `zs = forcedZ x p`
  and `p(x) = false`; `cnf_sat_iff_forced` restates it for any assignment of length `n + 2m`.
  `extensions_count`: over each `x`, exactly one satisfying extension when `p(x) = false`,
  none when `p(x) = true`. What is carried is that every model is determined by its `x`
  part (`cnf_sat_iff_forced`) together with the equality of the two counts; no explicit
  bijection between models and zeros is stated as a function.
* `models_eq_zeros`: over the explicit enumeration `allVecs` (each vector of the given length
  occurs exactly once, `mem_allVecs`, `count_allVecs`, `length_allVecs`),
  `#models(cnf p) = #{x : p x = false}`.
* `signedSum_eq_zeros`, `signedSum_eq_models`: `S(p) = Σ_x (-1)^{p x} = 2 #zeros - 2^n
  = 2 #models - 2^n` in `Int`.
* Fixtures (decided): `x012_cnf` (the CNF of `x0 x1 x2` equals the checks script's output
  literal for literal), `x012_counts` (5 variables, 7 clauses = 8m - 1, a clause of width 4,
  7 models, `S = 6`), `mixed_counts` (`x0x1x2 + x0x1 + x2`: 9 variables, 20 clauses,
  3 models, `S = -2`), `empty_poly` (`m = 0`), `constant_monomial` (the empty monomial,
  value 1: no model, `S = -2`).
* Countermodels (decided): `needs_wellFormed` (an index `≥ n` names a `y` variable: 2 models
  against 1 zero), `needs_wellFormed_vars` (a literal beyond the declared variables),
  `needs_wellFormed_parsimony` (an index `≥ n` lets a satisfying assignment carry a `y`
  part other than the forced one), `needs_length_x` (a longer `x` shifts the parts and
  breaks parsimony), `needs_length_y` and `needs_length_z` (a `y` or `z` part of the wrong
  length satisfies the CNF without being the forced value), `needs_length_x_ext` (with a
  longer `x`, a zero of `p` has 2 satisfying extensions), `needs_length_a` (an assignment
  longer than `n + 2m` satisfies the CNF without having the forced form),
  `degree_four_exceeds` (syntactic degree 4: a clause of width 5 and 8 clauses for `m = 1`).

No minimum or lower bound is claimed. The clause, width and variable counts are upper bounds
on the size of this one construction (task: a CNF whose models are determined by their `x`
part and are as many as the zeros of `p`; measure: clause count, clause width, variable count); no comparison with other
encodings is made.

Imported, cited only (docstring, not used by any proof): degree-2 signed sums are computed in
polynomial time (Dickson's normal form; Ehrenfeucht and Karpinski 1990); degree-3 signed sums
are #P-hard and equal, up to a power of `√2`, an amplitude of a Hadamard and
controlled-controlled-Z circuit with `n` Hadamard variables (Dawson et al. 2005; Montanaro
2017). The reported refutation of ETH and the note's Conditional 5.2 are not used, not
stated and not checked here.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen encoding: monomials as lists of `Nat` indices, literals as `Nat × Bool`
  (`true` = positive), assignments as `List Bool` read by `lookup` with default `false`,
  the variable layout of the checks script (`x`, then the `y` block, then the `z` block).
* Explicit enumeration: `allVecs k` lists the `2^k` vectors of length `k`; counts are
  `List.countP` over it.
* Signed sum carried in `Int`.

Differences from the source.
* The note's bound `8m + 1` clauses is loose: the construction has at most `8m - 1`
  (`cnf_length_le`), attained by `x0 x1 x2` (`x012_counts`); the exact count is stated.
* The note's width claim "at most 4" is stated for syntactic degree at most 3 (longest
  monomial list, repeated indices counted); on a monomial with a repeated index this is
  stricter than the note's polynomial degree. The general width is `max (degree + 1) 3`,
  and `degree_four_exceeds` shows the degree hypothesis is needed.
* The note asks for a bijection between models and zeros; what is stated is that each model
  is determined by its `x` part plus the equality of the counts, not an explicit bijection.
* The note asks for no constant term; the construction needs no such hypothesis (the empty
  monomial is forced true by its unit clause, `constant_monomial`), so none is assumed.
* Well-formedness of indices (`< n`) is implicit in the note and the script; here it is an
  explicit hypothesis with countermodels.
* The checks script tests 80 random instances with at most 4 variables; the statements here
  hold for every `n` and every polynomial.

Left out: any counting algorithm or its running time; the #P-hardness and the Hadamard-CCZ
reading (imported, above); the reported ETH material; the degree-2 polynomial-time case; the
note's side remark that a constant term only changes the sign of `S(p)` (here a constant term
is simply an empty monomial, handled by the same construction).
-/

namespace OmegaCodex.Computation.SignedSumCount

/-! ## Polynomials over F2 -/

/-- A monomial: the list of the variable indices it multiplies (repeats are harmless). -/
abbrev Monomial := List Nat
/-- A polynomial over F2: the xor of its monomials, given as a list. -/
abbrev Poly := List Monomial

/-- Reading of a Boolean vector at an index; outside the vector the value is `false`. -/
def lookup (a : List Bool) (i : Nat) : Bool := a[i]?.getD false

/-- Value of a monomial: the product (conjunction) of its variables. -/
def monoVal (x : List Bool) (mono : Monomial) : Bool := mono.all (lookup x)

/-- The forced values of the monomial variables `y_j`. -/
def forcedY (x : List Bool) (p : Poly) : List Bool := p.map (monoVal x)

/-- The value `p(x)`: the xor of the monomial values. -/
def eval (x : List Bool) (p : Poly) : Bool := (forcedY x p).foldl xor false

/-- The running xor `y_0 xor ... xor y_k`. -/
def prefXor (ys : List Bool) (k : Nat) : Bool := (ys.take (k + 1)).foldl xor false

/-- The forced values of the running-xor variables `z_j`. -/
def forcedZ (x : List Bool) (p : Poly) : List Bool :=
  (List.range p.length).map (prefXor (forcedY x p))

/-- Syntactic degree: the length of the longest monomial list, repeated indices counted
(0 for the empty polynomial). It bounds the clause width; it can exceed the degree of the
polynomial over F2 when a monomial repeats an index. -/
def degree (p : Poly) : Nat := p.foldr (fun mono d => max mono.length d) 0

/-- Every variable index of every monomial is below `n`. -/
def WellFormed (n : Nat) (p : Poly) : Prop := ∀ mono ∈ p, ∀ i ∈ mono, i < n

instance (n : Nat) (p : Poly) : Decidable (WellFormed n p) := by
  unfold WellFormed; exact inferInstance

/-! ## CNF formulas over signed literals -/

/-- A literal: a variable index and a polarity (`true` = positive). -/
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def litSat (a : List Bool) (l : Lit) : Bool := lookup a l.1 == l.2
def clauseSat (a : List Bool) (c : Clause) : Bool := c.any (litSat a)
def cnfSat (a : List Bool) (f : CNF) : Bool := f.all (clauseSat a)

/-! ## The construction of the checks script (`cnf_for_zero_set`)

Variables: `x_0 .. x_{n-1}` at `0 .. n-1`, `y_j` at `n + j`, `z_j` at `n + m + j`. -/

/-- Clauses forcing `y = prod_i x_i`: `¬y ∨ x_i` for each variable, and `y ∨ ⋁ ¬x_i`. -/
def monoClauses (yv : Nat) (mono : Monomial) : CNF :=
  mono.map (fun i => [(yv, false), (i, true)]) ++ [(yv, true) :: mono.map (fun i => (i, false))]

/-- The monomial block, the `j`-th remaining monomial getting variable `n + j`. -/
def yBlock (n : Nat) : Nat → Poly → CNF
  | _, [] => []
  | j, mono :: rest => monoClauses (n + j) mono ++ yBlock n (j + 1) rest

/-- `z_0 = y_0` (two clauses), and `z_j = z_{j-1} xor y_j` (four width-3 clauses). -/
def xorClauses (n m j : Nat) : CNF :=
  if j = 0 then [[(n + m, false), (n, true)], [(n + m, true), (n, false)]]
  else
    [[(n + m + j, false), (n + m + j - 1, true), (n + j, true)],
     [(n + m + j, false), (n + m + j - 1, false), (n + j, false)],
     [(n + m + j, true), (n + m + j - 1, false), (n + j, true)],
     [(n + m + j, true), (n + m + j - 1, true), (n + j, false)]]

def zBlock (n m : Nat) : CNF := (List.range m).flatMap (xorClauses n m)

/-- The unit clause `¬z_{m-1}`; no clause when `m = 0`. -/
def unitClause (n m : Nat) : CNF := if m = 0 then [] else [[(n + m + m - 1, false)]]

/-- The CNF `cnf(p)` of the checks script. -/
def cnf (n : Nat) (p : Poly) : CNF := yBlock n 0 p ++ zBlock n p.length ++ unitClause n p.length

/-- The declared variable count `n + 2m`. -/
def numVars (n : Nat) (p : Poly) : Nat := n + 2 * p.length

/-! ## Explicit enumeration and counts -/

/-- All Boolean vectors of length `k`, listed explicitly. -/
def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allVecs k).map (false :: ·) ++ (allVecs k).map (true :: ·)

/-- Number of models of `cnf(p)` among all `2^(n+2m)` assignments. -/
def models (n : Nat) (p : Poly) : Nat :=
  (allVecs (numVars n p)).countP (fun a => cnfSat a (cnf n p))

/-- Number of zeros of `p` among all `2^n` inputs. -/
def zeros (n : Nat) (p : Poly) : Nat := (allVecs n).countP (fun x => !eval x p)

/-- The signed sum `S(p) = Σ_x (-1)^{p(x)}`. -/
def signedSum (n : Nat) (p : Poly) : Int :=
  ((allVecs n).map (fun x => if eval x p then (-1 : Int) else 1)).sum

/-! ## Semantics of the blocks -/

theorem cnfSat_append (a : List Bool) (f g : CNF) :
    cnfSat a (f ++ g) = (cnfSat a f && cnfSat a g) := by
  simp [cnfSat, List.all_append]

theorem monoClauses_eval (a : List Bool) (yv : Nat) (mono : Monomial) :
    cnfSat a (monoClauses yv mono) =
      (mono.all (fun i => !lookup a yv || lookup a i) && (lookup a yv || !mono.all (lookup a))) := by
  have hany : ∀ l : List Nat, l.any (fun i => lookup a i == false) = !l.all (lookup a) := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      simp only [List.any_cons, List.all_cons, ih]
      cases lookup a b <;> rfl
  have pt : (fun i => clauseSat a [(yv, false), (i, true)]) = (fun i => !lookup a yv || lookup a i) := by
    funext i
    simp only [clauseSat, litSat, List.any_cons, List.any_nil]
    cases lookup a yv <;> cases lookup a i <;> rfl
  simp only [monoClauses, cnfSat, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Function.comp_def, Bool.and_true]
  rw [pt]
  simp only [clauseSat, List.any_cons, List.any_map, litSat, Function.comp_def]
  rw [hany]
  cases lookup a yv <;> rfl

theorem monoClauses_sat (a : List Bool) (yv : Nat) (mono : Monomial) :
    cnfSat a (monoClauses yv mono) = true ↔ lookup a yv = mono.all (lookup a) := by
  rw [monoClauses_eval]
  have hT : (fun i => !true || lookup a i) = lookup a := by
    funext i; cases lookup a i <;> rfl
  have hF : mono.all (fun i => !false || lookup a i) = true := by
    have e : (fun i => !false || lookup a i) = (fun _ => true) := by funext i; rfl
    rw [e]
    induction mono with
    | nil => rfl
    | cons b t ih => simp only [List.all_cons, ih]; rfl
  cases lookup a yv
  · rw [hF]; cases mono.all (lookup a) <;> decide
  · rw [hT]; cases mono.all (lookup a) <;> decide

theorem yBlock_sat (a : List Bool) (n : Nat) :
    ∀ (j : Nat) (rest : Poly), cnfSat a (yBlock n j rest) = true ↔
      ∀ k (h : k < rest.length), lookup a (n + j + k) = rest[k].all (lookup a)
  | j, [] => by simp [yBlock, cnfSat]
  | j, mono :: rest => by
    rw [yBlock, cnfSat_append, Bool.and_eq_true, monoClauses_sat, yBlock_sat a n (j + 1) rest]
    constructor
    · rintro ⟨h0, hr⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        have := hr k (by simp at hk; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    · intro h
      refine ⟨by have h0 := h 0 (by simp); simpa using h0, fun k hk => ?_⟩
      have := h (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem xorClauses_sat (a : List Bool) (n m j : Nat) :
    cnfSat a (xorClauses n m j) = true ↔
      lookup a (n + m + j) =
        (if j = 0 then lookup a n else xor (lookup a (n + m + j - 1)) (lookup a (n + j))) := by
  by_cases hj : j = 0
  · subst hj
    cases h1 : lookup a (n + m) <;> cases h2 : lookup a n <;>
      simp [xorClauses, cnfSat, clauseSat, litSat, h1, h2]
  · cases h1 : lookup a (n + m + j) <;> cases h2 : lookup a (n + m + j - 1) <;>
      cases h3 : lookup a (n + j) <;>
      simp [xorClauses, cnfSat, clauseSat, litSat, hj, h1, h2, h3]

theorem zBlock_sat (a : List Bool) (n m : Nat) :
    cnfSat a (zBlock n m) = true ↔ ∀ j, j < m →
      lookup a (n + m + j) =
        (if j = 0 then lookup a n else xor (lookup a (n + m + j - 1)) (lookup a (n + j))) := by
  unfold zBlock
  simp only [cnfSat, List.all_eq_true, List.mem_flatMap, List.mem_range]
  constructor
  · intro h j hj
    rw [← xorClauses_sat]
    simp only [cnfSat, List.all_eq_true]
    exact fun c hc => h c ⟨j, hj, hc⟩
  · rintro h c ⟨j, hj, hc⟩
    have := (xorClauses_sat a n m j).2 (h j hj)
    simp only [cnfSat, List.all_eq_true] at this
    exact this c hc

theorem unitClause_sat (a : List Bool) (n m : Nat) :
    cnfSat a (unitClause n m) = true ↔ (m ≠ 0 → lookup a (n + m + m - 1) = false) := by
  by_cases hm : m = 0
  · simp [unitClause, hm, cnfSat]
  · cases h : lookup a (n + m + m - 1) <;> simp [unitClause, hm, cnfSat, clauseSat, litSat, h]

/-! ## Reading the three parts of an assignment -/

theorem lookup_append_left (l r : List Bool) (i : Nat) (h : i < l.length) :
    lookup (l ++ r) i = lookup l i := by
  simp [lookup, List.getElem?_append_left h]

theorem lookup_append_right (l r : List Bool) (i : Nat) :
    lookup (l ++ r) (l.length + i) = lookup r i := by
  simp [lookup, List.getElem?_append_right (Nat.le_add_right l.length i)]

theorem lookup_eq_getElem (l : List Bool) (i : Nat) (h : i < l.length) : lookup l i = l[i] := by
  simp [lookup, List.getElem?_eq_getElem h]

theorem ext_lookup (l₁ l₂ : List Bool) (hl : l₁.length = l₂.length)
    (h : ∀ k, k < l₁.length → lookup l₁ k = lookup l₂ k) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← lookup_eq_getElem l₁ i h1, ← lookup_eq_getElem l₂ i h2]
  exact h i h1

theorem lookup_forcedY (x : List Bool) (p : Poly) (k : Nat) (h : k < p.length) :
    lookup (forcedY x p) k = monoVal x p[k] := by
  simp [lookup, forcedY, List.getElem?_eq_getElem h]

theorem lookup_forcedZ (x : List Bool) (p : Poly) (k : Nat) (h : k < p.length) :
    lookup (forcedZ x p) k = prefXor (forcedY x p) k := by
  simp [lookup, forcedZ, List.getElem?_range h]

theorem length_forcedY (x : List Bool) (p : Poly) : (forcedY x p).length = p.length := by
  simp [forcedY]

theorem length_forcedZ (x : List Bool) (p : Poly) : (forcedZ x p).length = p.length := by
  simp [forcedZ]

theorem prefXor_zero (ys : List Bool) (h : 0 < ys.length) : prefXor ys 0 = lookup ys 0 := by
  cases ys with
  | nil => simp at h
  | cons b t => simp [prefXor, lookup]

theorem prefXor_succ (ys : List Bool) (k : Nat) (h : k + 1 < ys.length) :
    prefXor ys (k + 1) = xor (prefXor ys k) (lookup ys (k + 1)) := by
  unfold prefXor
  rw [List.take_add_one (l := ys) (i := k + 1), List.foldl_append,
    List.getElem?_eq_getElem h]
  simp [lookup, List.getElem?_eq_getElem h]

theorem prefXor_last (ys : List Bool) (h : 0 < ys.length) :
    prefXor ys (ys.length - 1) = ys.foldl xor false := by
  unfold prefXor
  rw [Nat.sub_add_cancel h, List.take_length]

theorem all_congr_mem (l : List Nat) (f g : Nat → Bool) (h : ∀ i ∈ l, f i = g i) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [List.all_cons]
    rw [h b (by simp), ih (fun i hi => h i (by simp [hi]))]

/-- The running-xor recurrence has exactly one solution, the list of prefix xors. -/
theorem zs_rec_iff (ys zs : List Bool) (hz : zs.length = ys.length) :
    (∀ j, j < ys.length → lookup zs j =
        (if j = 0 then lookup ys 0 else xor (lookup zs (j - 1)) (lookup ys j))) ↔
      zs = (List.range ys.length).map (prefXor ys) := by
  constructor
  · intro h
    have key : ∀ j, j < ys.length → lookup zs j = prefXor ys j := by
      intro j
      induction j with
      | zero => intro hj; rw [h 0 hj, prefXor_zero ys hj]; rfl
      | succ k ih =>
        intro hj
        rw [h (k + 1) hj, prefXor_succ ys k hj]
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        rw [ih (by omega)]
    apply ext_lookup _ _ (by simp [hz])
    intro k hk
    rw [key k (by omega)]
    simp [lookup, List.getElem?_range (show k < ys.length by omega)]
  · intro h j hj
    have hl : ∀ i, i < ys.length → lookup zs i = prefXor ys i := by
      intro i hi; rw [h]; simp [lookup, List.getElem?_range hi]
    rw [hl j hj]
    cases j with
    | zero => simp [prefXor_zero ys hj]
    | succ k =>
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [hl k (by omega), prefXor_succ ys k hj]

theorem eval_eq_prefXor (x : List Bool) (p : Poly) (hm : p.length ≠ 0) :
    eval x p = prefXor (forcedY x p) (p.length - 1) := by
  have := prefXor_last (forcedY x p) (by rw [length_forcedY]; omega)
  rw [length_forcedY] at this
  rw [this]; rfl

/-- Parsimony. For `x` of length `n` and `y`, `z` parts of length `m`, the assignment
`x ++ ys ++ zs` satisfies `cnf n p` exactly when `ys` and `zs` are the forced values and
`p(x) = false`. -/
theorem cnf_sat_iff (n : Nat) (p : Poly) (hwf : WellFormed n p)
    (x ys zs : List Bool) (hx : x.length = n) (hy : ys.length = p.length)
    (hz : zs.length = p.length) :
    cnfSat (x ++ ys ++ zs) (cnf n p) = true ↔
      ys = forcedY x p ∧ zs = forcedZ x p ∧ eval x p = false := by
  -- reading the three parts
  have hxy : (x ++ ys).length = n + p.length := by simp [hx, hy]
  have rx : ∀ i, i < n → lookup (x ++ ys ++ zs) i = lookup x i := by
    intro i hi
    rw [lookup_append_left _ _ i (by omega), lookup_append_left _ _ i (by omega)]
  have ry : ∀ k, k < p.length → lookup (x ++ ys ++ zs) (n + k) = lookup ys k := by
    intro k hk
    rw [lookup_append_left _ _ _ (by omega), ← hx, lookup_append_right]
  have rz : ∀ k, lookup (x ++ ys ++ zs) (n + p.length + k) = lookup zs k := by
    intro k
    rw [← hxy, lookup_append_right]
  -- the monomial block
  have hY : cnfSat (x ++ ys ++ zs) (yBlock n 0 p) = true ↔ ys = forcedY x p := by
    rw [yBlock_sat]
    constructor
    · intro h
      apply ext_lookup _ _ (by rw [hy, length_forcedY])
      intro k hk
      have hk' : k < p.length := by omega
      have e := h k hk'
      rw [Nat.add_zero, ry k hk',
        all_congr_mem _ _ (lookup x) (fun i hi => rx i (hwf _ (List.getElem_mem hk') i hi))] at e
      rw [e, lookup_forcedY x p k hk']; rfl
    · intro h k hk
      rw [Nat.add_zero, ry k hk,
        all_congr_mem _ _ (lookup x) (fun i hi => rx i (hwf _ (List.getElem_mem hk) i hi)), h,
        lookup_forcedY x p k hk]; rfl
  -- the running-xor block
  have hZ : cnfSat (x ++ ys ++ zs) (zBlock n p.length) = true ↔
      (∀ j, j < ys.length → lookup zs j =
        (if j = 0 then lookup ys 0 else xor (lookup zs (j - 1)) (lookup ys j))) := by
    rw [zBlock_sat, hy]
    apply forall_congr'; intro j; apply imp_congr_right; intro hj
    rw [rz j]
    by_cases h0 : j = 0
    · subst h0; simp only [if_true]; rw [← ry 0 hj, Nat.add_zero]
    · simp only [h0, if_false]
      rw [ry j hj, show n + p.length + j - 1 = n + p.length + (j - 1) by omega, rz]
  have hU : cnfSat (x ++ ys ++ zs) (unitClause n p.length) = true ↔
      (p.length ≠ 0 → lookup zs (p.length - 1) = false) := by
    rw [unitClause_sat]
    apply imp_congr_right; intro hm
    rw [show n + p.length + p.length - 1 = n + p.length + (p.length - 1) by omega, rz]
  rw [cnf, cnfSat_append, cnfSat_append, Bool.and_eq_true, Bool.and_eq_true, hY, hZ, hU]
  constructor
  · rintro ⟨⟨hys, hzs⟩, hu⟩
    have hzs' := (zs_rec_iff ys zs (by omega)).1 hzs
    have hzf : zs = forcedZ x p := by rw [hzs', hys, length_forcedY]; rfl
    refine ⟨hys, hzf, ?_⟩
    by_cases hm : p.length = 0
    · rw [List.length_eq_zero_iff.1 hm]; rfl
    · rw [eval_eq_prefXor x p hm, ← lookup_forcedZ x p _ (by omega), ← hzf]; exact hu hm
  · rintro ⟨hys, hzf, he⟩
    refine ⟨⟨hys, ?_⟩, ?_⟩
    · apply (zs_rec_iff ys zs (by omega)).2
      rw [hzf, hys, length_forcedY]; rfl
    · intro hm
      rw [hzf, lookup_forcedZ x p _ (by omega), ← eval_eq_prefXor x p hm]; exact he

/-- Parsimony restated on a whole assignment of the declared length: it satisfies `cnf n p`
exactly when it is `x ++ forcedY x p ++ forcedZ x p` for its first `n` entries `x`, and
`p(x) = false`. -/
theorem cnf_sat_iff_forced (n : Nat) (p : Poly) (hwf : WellFormed n p) (a : List Bool)
    (ha : a.length = numVars n p) :
    cnfSat a (cnf n p) = true ↔
      a = a.take n ++ forcedY (a.take n) p ++ forcedZ (a.take n) p ∧ eval (a.take n) p = false := by
  have hsplit : a = a.take n ++ (a.drop n).take p.length ++ (a.drop n).drop p.length := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlx : (a.take n).length = n := by simp [numVars] at ha ⊢; omega
  have hly : ((a.drop n).take p.length).length = p.length := by simp [numVars] at ha ⊢; omega
  have hlz : ((a.drop n).drop p.length).length = p.length := by simp [numVars] at ha ⊢; omega
  conv => lhs; rw [hsplit]
  rw [cnf_sat_iff n p hwf _ _ _ hlx hly hlz]
  constructor
  · rintro ⟨hy, hz, he⟩
    refine ⟨?_, he⟩
    conv => lhs; rw [hsplit]
    rw [hy, hz]
  · rintro ⟨h, he⟩
    have e2 : a.take n ++ ((a.drop n).take p.length ++ (a.drop n).drop p.length) =
        a.take n ++ (forcedY (a.take n) p ++ forcedZ (a.take n) p) := by
      rw [← List.append_assoc, ← List.append_assoc, ← hsplit]; exact h
    have e3 := List.append_cancel_left e2
    have := List.append_inj e3 (by rw [hly, length_forcedY])
    exact ⟨this.1, this.2, he⟩

/-! ## Counting over the explicit enumeration -/

theorem length_allVecs : ∀ k, (allVecs k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [allVecs, length_allVecs k, Nat.pow_succ]; omega

theorem mem_allVecs : ∀ (k : Nat) (w : List Bool), w ∈ allVecs k ↔ w.length = k
  | 0, [] => by simp [allVecs]
  | 0, b :: w => by simp [allVecs]
  | k + 1, [] => by
    simp only [allVecs, List.mem_append, List.mem_map, List.length_nil]
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact nomatch h
    · intro h; exact absurd h (Nat.succ_ne_zero k).symm
  | k + 1, b :: w => by
    simp only [allVecs, List.mem_append, List.mem_map, List.length_cons, List.cons.injEq]
    rw [Nat.add_right_cancel_iff, ← mem_allVecs k w]
    cases b
    · constructor
      · rintro (⟨v, hv, _, rfl⟩ | ⟨v, hv, h, _⟩)
        · exact hv
        · exact Bool.noConfusion h
      · intro h; exact Or.inl ⟨w, h, rfl, rfl⟩
    · constructor
      · rintro (⟨v, hv, h, _⟩ | ⟨v, hv, _, rfl⟩)
        · exact Bool.noConfusion h
        · exact hv
      · intro h; exact Or.inr ⟨w, h, rfl, rfl⟩

/-- Each vector of length `k` occurs exactly once in the enumeration. -/
theorem count_allVecs : ∀ (k : Nat) (w : List Bool), w.length = k →
    (allVecs k).countP (fun v => v == w) = 1
  | 0, w, h => by rw [List.length_eq_zero_iff.1 h]; rfl
  | k + 1, [], h => absurd h (Nat.succ_ne_zero k).symm
  | k + 1, b :: w, h => by
    have hw : w.length = k := Nat.succ.inj h
    have ih := count_allVecs k w hw
    have zero : ∀ l : List (List Bool), l.countP (fun _ => false) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons c t iht => rw [List.countP_cons_of_neg (by decide)]; exact iht
    have e0 : (allVecs k).countP (fun v => (false :: v) == (b :: w)) =
        (if b then 0 else 1) := by
      cases b
      · exact ih
      · exact zero _
    have e1 : (allVecs k).countP (fun v => (true :: v) == (b :: w)) =
        (if b then 1 else 0) := by
      cases b
      · exact zero _
      · exact ih
    simp only [allVecs, List.countP_append, List.countP_map, Function.comp_def]
    rw [e0, e1]; cases b <;> rfl

/-- Splitting the enumeration of length `n + k` into a prefix of length `n` and a rest. -/
theorem countP_allVecs_add (q : List Bool → Bool) :
    ∀ n k, (allVecs (n + k)).countP q =
      ((allVecs n).map (fun x => (allVecs k).countP (fun w => q (x ++ w)))).sum
  | 0, k => by simp [allVecs]
  | n + 1, k => by
    rw [Nat.succ_add]
    simp only [allVecs, List.countP_append, List.countP_map, Function.comp_def, List.map_append,
      List.sum_append, List.map_map]
    rw [countP_allVecs_add (fun v => q (false :: v)) n k,
      countP_allVecs_add (fun v => q (true :: v)) n k]
    rfl

theorem countP_eq_sum_indicator {α : Type} (q : α → Bool) :
    ∀ l : List α, l.countP q = (l.map (fun x => if q x then 1 else 0)).sum
  | [] => rfl
  | b :: t => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, countP_eq_sum_indicator q t]
    cases q b <;> simp [Nat.add_comm]

theorem sum_map_congr_mem {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-- Fibre count: over a fixed `x` of length `n`, the number of satisfying extensions is 1 when
`p(x) = false` and 0 when `p(x) = true`. -/
theorem extensions_count (n : Nat) (p : Poly) (hwf : WellFormed n p) (x : List Bool)
    (hx : x.length = n) :
    (allVecs (2 * p.length)).countP (fun w => cnfSat (x ++ w) (cnf n p)) =
      (if eval x p then 0 else 1) := by
  have hc : ∀ w ∈ allVecs (2 * p.length), (cnfSat (x ++ w) (cnf n p) = true ↔
      ((w == forcedY x p ++ forcedZ x p) && !eval x p) = true) := by
    intro w hw
    have hl := (mem_allVecs _ w).1 hw
    have hsplit : x ++ w = x ++ w.take p.length ++ w.drop p.length := by
      rw [List.append_assoc, List.take_append_drop]
    have h1 : (w.take p.length).length = p.length := by rw [List.length_take]; omega
    have h2 : (w.drop p.length).length = p.length := by rw [List.length_drop]; omega
    rw [hsplit, cnf_sat_iff n p hwf x _ _ hx h1 h2]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨hy, hz, he⟩
      refine ⟨?_, he⟩
      rw [← hy, ← hz, List.take_append_drop]
    · rintro ⟨h, he⟩
      have e : w.take p.length ++ w.drop p.length = forcedY x p ++ forcedZ x p := by
        rw [List.take_append_drop]; exact h
      have := List.append_inj e (by rw [h1, length_forcedY])
      exact ⟨this.1, this.2, he⟩
  rw [List.countP_congr hc]
  cases he : eval x p
  · simp only [Bool.not_false, Bool.and_true]
    exact count_allVecs _ _ (by rw [List.length_append, length_forcedY, length_forcedZ]; omega)
  · simp only [Bool.not_true, Bool.and_false]
    induction allVecs (2 * p.length) with
    | nil => rfl
    | cons c t iht => rw [List.countP_cons_of_neg (by decide)]; exact iht

/-- Model count equals zero count: `#models(cnf p) = #{x : p x = false}`. -/
theorem models_eq_zeros (n : Nat) (p : Poly) (hwf : WellFormed n p) :
    models n p = zeros n p := by
  unfold models zeros numVars
  rw [countP_allVecs_add, countP_eq_sum_indicator]
  apply sum_map_congr_mem
  intro x hx
  rw [extensions_count n p hwf x ((mem_allVecs n x).1 hx)]
  cases eval x p <;> rfl

theorem signed_sum_list {α : Type} (q : α → Bool) :
    ∀ l : List α, (l.map (fun x => if q x then (-1 : Int) else 1)).sum =
      2 * (l.countP (fun x => !q x) : Int) - l.length
  | [] => rfl
  | b :: t => by
    rw [List.map_cons, List.sum_cons, signed_sum_list q t, List.countP_cons, List.length_cons]
    cases q b <;> simp <;> omega

/-- `S(p) = 2 #{p = 0} - 2^n`. -/
theorem signedSum_eq_zeros (n : Nat) (p : Poly) :
    signedSum n p = 2 * (zeros n p : Int) - 2 ^ n := by
  unfold signedSum zeros
  rw [signed_sum_list, length_allVecs, Int.natCast_pow]; rfl

/-- `S(p) = 2 #models(cnf p) - 2^n`. -/
theorem signedSum_eq_models (n : Nat) (p : Poly) (hwf : WellFormed n p) :
    signedSum n p = 2 * (models n p : Int) - 2 ^ n := by
  rw [models_eq_zeros n p hwf, signedSum_eq_zeros]

/-! ## Shape: width, variables, clause count -/

theorem length_le_degree : ∀ (p : Poly) (mono : Monomial), mono ∈ p → mono.length ≤ degree p
  | [], _, h => by simp at h
  | b :: t, mono, h => by
    simp only [degree, List.foldr_cons] at *
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (length_le_degree t mono h) (Nat.le_max_right _ _)

theorem monoClauses_mem (yv : Nat) (mono : Monomial) (c : Clause) (h : c ∈ monoClauses yv mono) :
    (∃ i ∈ mono, c = [(yv, false), (i, true)]) ∨ c = (yv, true) :: mono.map (fun i => (i, false)) := by
  simp only [monoClauses, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨i, hi, rfl⟩ | rfl
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr rfl

theorem yBlock_mem (n : Nat) : ∀ (j : Nat) (rest : Poly) (c : Clause), c ∈ yBlock n j rest →
    ∃ k, ∃ hk : k < rest.length, c ∈ monoClauses (n + j + k) rest[k]
  | _, [], c, h => by simp [yBlock] at h
  | j, mono :: rest, c, h => by
    simp only [yBlock, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨k, hk, hc⟩ := yBlock_mem n (j + 1) rest c h
      refine ⟨k + 1, by simp; omega, ?_⟩
      have e : n + (j + 1) + k = n + j + (k + 1) := by omega
      rw [e] at hc
      simpa using hc

theorem xorClauses_shape (n m j : Nat) (c : Clause) (h : c ∈ xorClauses n m j) :
    c.length ≤ 3 ∧ ∀ l ∈ c, l.1 = n + m + j ∨ l.1 = n + m + j - 1 ∨ l.1 = n + j ∨ l.1 = n := by
  unfold xorClauses at h
  by_cases hj : j = 0
  · subst hj
    simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
    · refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
  · simp only [hj, if_false, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
    · refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))

/-- Width: every clause of `cnf n p` has at most `max (degree p + 1) 3` literals. -/
theorem cnf_width (n : Nat) (p : Poly) :
    ∀ c ∈ cnf n p, c.length ≤ max (degree p + 1) 3 := by
  intro c hc
  simp only [cnf, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨k, hk, hm⟩ := yBlock_mem n 0 p c hc
    have hdeg : p[k].length ≤ degree p := length_le_degree p _ (List.getElem_mem hk)
    rcases monoClauses_mem _ _ c hm with ⟨i, _, rfl⟩ | rfl
    · simp; omega
    · simp; omega
  · simp only [zBlock, List.mem_flatMap] at hc
    obtain ⟨j, _, hj⟩ := hc
    have := (xorClauses_shape n p.length j c hj).1
    omega
  · unfold unitClause at hc
    by_cases hm : p.length = 0
    · simp [hm] at hc
    · simp only [hm, if_false, List.mem_singleton] at hc
      subst hc; simp; omega

/-- For degree at most 3 every clause has at most 4 literals. -/
theorem cnf_width_four (n : Nat) (p : Poly) (hd : degree p ≤ 3) :
    ∀ c ∈ cnf n p, c.length ≤ 4 := by
  intro c hc
  have := cnf_width n p c hc
  omega

/-- Variables: every literal of `cnf n p` names a variable below `n + 2m`. -/
theorem cnf_vars (n : Nat) (p : Poly) (hwf : WellFormed n p) :
    ∀ c ∈ cnf n p, ∀ l ∈ c, l.1 < numVars n p := by
  intro c hc l hl
  unfold numVars
  simp only [cnf, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨k, hk, hm⟩ := yBlock_mem n 0 p c hc
    have hw : ∀ i ∈ p[k], i < n := hwf _ (List.getElem_mem hk)
    rcases monoClauses_mem _ _ c hm with ⟨i, hi, rfl⟩ | rfl
    · have := hw i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp <;> omega
    · simp only [List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨i, hi, rfl⟩
      · simp; omega
      · have := hw i hi; simp; omega
  · simp only [zBlock, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨j, hj, hcj⟩ := hc
    have := (xorClauses_shape n p.length j c hcj).2 l hl
    omega
  · unfold unitClause at hc
    by_cases hm : p.length = 0
    · simp [hm] at hc
    · simp only [hm, if_false, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hl
      subst hl; simp; omega

theorem length_yBlock (n : Nat) : ∀ (j : Nat) (rest : Poly),
    (yBlock n j rest).length = (rest.map (fun mono => mono.length + 1)).sum
  | _, [] => rfl
  | j, mono :: rest => by
    simp [yBlock, monoClauses, length_yBlock n (j + 1) rest]
    omega

theorem length_zBlock_aux (n m : Nat) : ∀ k,
    ((List.range k).map (fun j => (xorClauses n m j).length)).sum =
      (if k = 0 then 0 else 4 * k - 2)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, length_zBlock_aux n m k]
    by_cases hk : k = 0
    · subst hk; simp [xorClauses]
    · simp [xorClauses, hk]; omega

/-- Exact clause count: `Σ_j (|mono_j| + 1)` monomial clauses, `4m - 2` xor clauses and one
unit clause when `m ≥ 1`; no clause at all when `m = 0`. -/
theorem cnf_length (n : Nat) (p : Poly) :
    (cnf n p).length = (p.map (fun mono => mono.length + 1)).sum +
      (if p.length = 0 then 0 else 4 * p.length - 1) := by
  rw [cnf, List.length_append, List.length_append, length_yBlock, zBlock, List.length_flatMap,
    length_zBlock_aux]
  by_cases hm : p.length = 0
  · simp [hm, unitClause]
  · simp [hm, unitClause]; omega

theorem sum_le_four (p : Poly) (hd : ∀ mono ∈ p, mono.length ≤ 3) :
    (p.map (fun mono => mono.length + 1)).sum ≤ 4 * p.length := by
  induction p with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hd b (by simp)
    have h2 := ih (fun mono hm => hd mono (by simp [hm]))
    omega

/-- For degree at most 3: at most `8m - 1` clauses (truncated subtraction, so `0` at `m = 0`),
hence at most `8m + 1`, the bound of the research note. -/
theorem cnf_length_le (n : Nat) (p : Poly) (hd : degree p ≤ 3) :
    (cnf n p).length ≤ 8 * p.length - 1 ∧ (cnf n p).length ≤ 8 * p.length + 1 := by
  have hs := sum_le_four p (fun mono hm => Nat.le_trans (length_le_degree p mono hm) hd)
  rw [cnf_length]
  by_cases hm : p.length = 0
  · simp only [hm, if_true]
    have : (p.map (fun mono => mono.length + 1)).sum = 0 := by
      rw [List.length_eq_zero_iff.1 hm]; rfl
    constructor <;> omega
  · simp only [hm, if_false]
    constructor <;> omega

/-! ## Fixtures (decided) -/

/-- `p = x0 x1 x2` on `n = 3`: the CNF is the checks script's output, literal for literal
(`[[-4,1],[-4,2],[-4,3],[4,-1,-2,-3],[-5,4],[5,-4],[-5]]` with `±(index+1)`). -/
theorem x012_cnf :
    cnf 3 [[0, 1, 2]] =
      [[(3, false), (0, true)], [(3, false), (1, true)], [(3, false), (2, true)],
       [(3, true), (0, false), (1, false), (2, false)],
       [(4, false), (3, true)], [(4, true), (3, false)], [(4, false)]] := by decide

/-- `p = x0 x1 x2` on `n = 3`: 5 variables, 7 clauses (= 8m - 1), a clause of width 4,
7 models, 7 zeros, `S = 6`. -/
theorem x012_counts :
    numVars 3 [[0, 1, 2]] = 5 ∧ (cnf 3 [[0, 1, 2]]).length = 7 ∧
      [(3, true), (0, false), (1, false), (2, false)] ∈ cnf 3 [[0, 1, 2]] ∧
      models 3 [[0, 1, 2]] = 7 ∧ zeros 3 [[0, 1, 2]] = 7 ∧ signedSum 3 [[0, 1, 2]] = 6 := by
  decide

/-- Mixed degrees, `p = x0 x1 x2 + x0 x1 + x2` on `n = 3`: 9 variables, 20 clauses
(`(4 + 3 + 2) + (4·3 - 1)`), 3 models among the 512 assignments, `S = -2`. -/
theorem mixed_counts :
    numVars 3 [[0, 1, 2], [0, 1], [2]] = 9 ∧ (cnf 3 [[0, 1, 2], [0, 1], [2]]).length = 20 ∧
      models 3 [[0, 1, 2], [0, 1], [2]] = 3 ∧ signedSum 3 [[0, 1, 2], [0, 1], [2]] = -2 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  set_option maxRecDepth 20000 in decide

/-- `m = 0`: no clause, every assignment of the `n` variables is a model, `S = 2^n`. -/
theorem empty_poly :
    cnf 2 [] = [] ∧ models 2 [] = 4 ∧ signedSum 2 [] = 4 := by decide

/-- A constant term (the empty monomial, value 1) is handled by the same construction: the
monomial block is the unit clause `[y_0]`; no model, `S = -2^n`. -/
theorem constant_monomial :
    cnf 1 [[]] = [[(1, true)], [(2, false), (1, true)], [(2, true), (1, false)], [(2, false)]] ∧
      models 1 [[]] = 0 ∧ signedSum 1 [[]] = -2 := by decide

/-! ## Countermodels: the hypotheses are needed -/

/-- Without `WellFormed`, model count and zero count differ: on `n = 1`, `p = x0 + "x1"`, the
index 1 names `y_0`, and the CNF has 2 models while `p` (reading `x1` as `false`) has 1 zero. -/
theorem needs_wellFormed :
    ¬ WellFormed 1 [[0], [1]] ∧ models 1 [[0], [1]] = 2 ∧ zeros 1 [[0], [1]] = 1 := by decide

/-- Without `x.length = n` the parsimony statement fails: on `n = 1`, `p = x0`, the vector
`x = [false, false]` shifts the parts, the assignment satisfies the CNF, but `zs` is not the
forced value. -/
theorem needs_length_x :
    WellFormed 1 [[0]] ∧
      cnfSat ([false, false] ++ [false] ++ [true]) (cnf 1 [[0]]) = true ∧
      [true] ≠ forcedZ [false, false] [[0]] := by decide

/-- Without `WellFormed` the variable bound fails: on `n = 1`, `p = "x7"`, the monomial clause
`¬y_0 ∨ x_7` names variable 7, beyond the 3 declared variables. -/
theorem needs_wellFormed_vars :
    ¬ WellFormed 1 [[7]] ∧ [(1, false), (7, true)] ∈ cnf 1 [[7]] ∧ ¬ 7 < numVars 1 [[7]] := by
  decide

/-- Without `WellFormed` parsimony fails: on `n = 1`, `p = x0 + "x1"`, the index 1 names `y_0`,
and a satisfying assignment carries the `y` part `[true, true]`, not the forced `[true, false]`. -/
theorem needs_wellFormed_parsimony :
    ¬ WellFormed 1 [[0], [1]] ∧
      cnfSat ([true] ++ [true, true] ++ [true, false]) (cnf 1 [[0], [1]]) = true ∧
      [true, true] ≠ forcedY [true] [[0], [1]] := by decide

/-- Without `ys.length = p.length` parsimony fails: on `n = 1`, `p = x0`, a `y` part of length 2
(with `x` and `z` of the right lengths) satisfies the CNF and is not the forced value. -/
theorem needs_length_y :
    WellFormed 1 [[0]] ∧
      cnfSat ([false] ++ [false, false] ++ [false]) (cnf 1 [[0]]) = true ∧
      [false, false] ≠ forcedY [false] [[0]] := by decide

/-- Without `zs.length = p.length` parsimony fails: on `n = 1`, `p = x0`, a `z` part of length 2
(with `x` and `y` of the right lengths) satisfies the CNF and is not the forced value. -/
theorem needs_length_z :
    WellFormed 1 [[0]] ∧
      cnfSat ([false] ++ [false] ++ [false, true]) (cnf 1 [[0]]) = true ∧
      [false, true] ≠ forcedZ [false] [[0]] := by decide

/-- Without `x.length = n` the fibre count fails: on `n = 1`, `p = x0`, the vector
`x = [false, false]` is a zero of `p` but has 2 satisfying extensions, not 1. -/
theorem needs_length_x_ext :
    WellFormed 1 [[0]] ∧ eval [false, false] [[0]] = false ∧
      (allVecs (2 * 1)).countP (fun w => cnfSat ([false, false] ++ w) (cnf 1 [[0]])) = 2 := by
  decide

/-- Without `a.length = numVars n p` the forced form fails: on `n = 1`, `p = x0`, an assignment
of length 4 satisfies the CNF but is not `x ++ forcedY x p ++ forcedZ x p`. -/
theorem needs_length_a :
    WellFormed 1 [[0]] ∧ cnfSat [false, false, false, true] (cnf 1 [[0]]) = true ∧
      [false, false, false, true] ≠
        [false, false, false, true].take 1 ++ forcedY ([false, false, false, true].take 1) [[0]] ++
          forcedZ ([false, false, false, true].take 1) [[0]] := by decide

/-- The degree hypothesis of the width-4 and `8m - 1` bounds is needed: one monomial of syntactic
degree 4 gives a clause of width 5 and 8 clauses (`> 8·1 - 1`). -/
theorem degree_four_exceeds :
    degree [[0, 1, 2, 3]] = 4 ∧
      [(4, true), (0, false), (1, false), (2, false), (3, false)] ∈ cnf 4 [[0, 1, 2, 3]] ∧
      (cnf 4 [[0, 1, 2, 3]]).length = 8 := by decide

end OmegaCodex.Computation.SignedSumCount
