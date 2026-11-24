import ChoiCCZ

/-!
# Scaled unitarity: every column of `run C` has squared norm `2^{h(C)}`

Core Lean only. Intended axioms: at most `propext` and `Quot.sound`.

For every well-formed H/S/CX/CCZ circuit and every state `ψ` on `q` qubits,
`Σ_y |run C ψ y|² = 2^{hCount2 C} · Σ_y |ψ y|²` (`run_norm`). Hence each Choi norm is
`‖C‖² = 2^{q + h(C)}` (`choi_norm`). With that, the normalised equivalence test needs ONE
evaluation, the cross overlap (`equivOne_correct`):

  equivOne q C1 C2 = true  ↔  ∃ a b ≠ 0, a·run C1 = b·run C2 (all x, y) ∧ |a|²·2^{h1} = |b|²·2^{h2},

i.e. the normalised maps agree up to a scalar of modulus one. Cost: `2^(#CCZ1 + #CCZ2)` AQ branches
(`bigCQ_book`). The "C1 nonzero" clause is gone.
-/

namespace Unitarity
open BookedPhase AQEval Clifford AffineBook Equiv CircEquiv Choi ProjEquiv CCZCompiler ChoiCCZ
open MinTwoCCZ (mem_allVecs_of_length)

/-! ## Integer sums over `allVecs q` -/

theorem isum_append {α : Type} (a b : List α) (F : α → Int) :
    isum (a ++ b) F = isum a F + isum b F := by
  induction a with
  | nil => simp [isum]
  | cons x xs ih => simp only [List.cons_append, isum, ih]; omega

theorem isum_map {α β : Type} (l : List α) (g : α → β) (F : β → Int) :
    isum (l.map g) F = isum l (fun a => F (g a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, isum, ih]

theorem isum_add {α : Type} (l : List α) (F G : α → Int) :
    isum l (fun a => F a + G a) = isum l F + isum l G := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [isum, ih]; omega

theorem isum_neg {α : Type} (l : List α) (F : α → Int) :
    isum l (fun a => -F a) = -isum l F := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [isum, ih]; omega

theorem isum_comm {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Int) :
    isum l1 (fun a => isum l2 (F a)) = isum l2 (fun b => isum l1 (fun a => F a b)) := by
  induction l1 with
  | nil => simp only [isum]; exact (isum_zero l2).symm
  | cons a as ih =>
    simp only [isum]
    rw [ih, ← isum_add]

theorem count_one : ∀ (q : Nat) (w : List Bool), w.length = q →
    isum (allVecs q) (fun y => if y = w then (1 : Int) else 0) = 1
  | 0, [], _ => by simp [allVecs, isum]
  | q + 1, b :: w, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [allVecs, isum_append, isum_map, List.cons.injEq]
    have ih := count_one q w h
    cases b
    · simp only [true_and, Bool.true_eq_false, false_and, if_false]
      rw [ih, isum_zero]; rfl
    · simp only [Bool.false_eq_true, false_and, if_false, true_and]
      rw [ih, isum_zero]; rfl

theorem delta_isum (q : Nat) (w : List Bool) (hw : w.length = q) (F : List Bool → Int) :
    isum (allVecs q) (fun z => if z = w then F z else 0) = F w := by
  rw [isum_congr _ _ (fun z => F w * (if z = w then (1 : Int) else 0)) (fun z _ => by
    by_cases h : z = w
    · subst h; simp
    · simp [h])]
  rw [isum_smul, count_one q w hw, Int.mul_one]

/-- Reindexing a sum along `σ`, weighted by fibre counts. -/
theorem reindex (q : Nat) (σ : List Bool → List Bool) (hσ : ∀ y, y.length = q → (σ y).length = q)
    (F : List Bool → Int) :
    isum (allVecs q) (fun y => F (σ y)) =
      isum (allVecs q) (fun z => F z * isum (allVecs q) (fun y => if σ y = z then (1 : Int) else 0)) := by
  rw [isum_congr _ _ (fun y => isum (allVecs q) (fun z => if z = σ y then F z else 0))
    (fun y hy => (delta_isum q (σ y) (hσ y (length_of_mem_allVecs q y hy)) F).symm)]
  rw [isum_comm]
  apply isum_congr; intro z _
  rw [← isum_smul]
  apply isum_congr; intro y _
  by_cases h : σ y = z
  · simp [h]
  · have : ¬ z = σ y := fun e => h e.symm
    simp [h, this]

theorem invol_sum (q : Nat) (σ : List Bool → List Bool) (hσ : ∀ y, y.length = q → (σ y).length = q)
    (hinv : ∀ y, y.length = q → σ (σ y) = y) (F : List Bool → Int) :
    isum (allVecs q) (fun y => F (σ y)) = isum (allVecs q) F := by
  rw [reindex q σ hσ]
  apply isum_congr; intro z hz
  have hzl := length_of_mem_allVecs q z hz
  rw [isum_congr _ _ (fun y => if y = σ z then (1 : Int) else 0) (fun y hy => by
    have hyl := length_of_mem_allVecs q y hy
    by_cases h : σ y = z
    · have : y = σ z := by rw [← h, hinv y hyl]
      simp [h, this, hinv z hzl]
    · have : ¬ y = σ z := fun e => h (by rw [e, hinv z hzl])
      simp [h, this])]
  rw [count_one q (σ z) (hσ z hzl), Int.mul_one]

/-! ## List facts for `set` -/

theorem getB_eq (y : List Bool) (j : Nat) (hj : j < y.length) : getB y j = y[j] := by
  simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem set_self (y : List Bool) (j : Nat) (hj : j < y.length) : y.set j (getB y j) = y := by
  rw [getB_eq y j hj, List.set_getElem_self]

theorem getB_set_same (y : List Bool) (j : Nat) (b : Bool) (hj : j < y.length) :
    getB (y.set j b) j = b := by
  rw [getB_set y j j b hj, if_pos rfl]

/-! ## Gate lemmas for the norm -/

def nsum (q : Nat) (ψ : List Bool → GI) : Int := isum (allVecs q) (fun y => gn (ψ y))

theorem gn_ipow (k : Nat) : gn (ipow k) = 1 := by
  rw [ipow_mod]
  have : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize k % 4 = r at this
  match r, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem norm_phase (q : Nat) (ψ : List Bool → GI) (k : List Bool → Nat) :
    nsum q (fun y => gmul (ipow (k y)) (ψ y)) = nsum q ψ := by
  unfold nsum
  apply isum_congr; intro y _
  rw [gn_mul, gn_ipow, Int.one_mul]

theorem norm_cx (q c t : Nat) (hc : c < q) (ht : t < q) (hct : c ≠ t) (ψ : List Bool → GI) :
    nsum q (fun y => ψ (y.set t (xor (getB y t) (getB y c)))) = nsum q ψ := by
  unfold nsum
  have hσ : ∀ y : List Bool, y.length = q → (y.set t (xor (getB y t) (getB y c))).length = q := by
    intro y hy; simp [hy]
  have hinv : ∀ y : List Bool, y.length = q →
      (fun y => y.set t (xor (getB y t) (getB y c))) ((fun y => y.set t (xor (getB y t) (getB y c))) y) = y := by
    intro y hy
    show (y.set t (xor (getB y t) (getB y c))).set t
      (xor (getB (y.set t (xor (getB y t) (getB y c))) t)
        (getB (y.set t (xor (getB y t) (getB y c))) c)) = y
    rw [getB_set y t t _ (by omega), if_pos rfl, getB_set y t c _ (by omega),
      if_neg hct, List.set_set]
    rw [show xor (xor (getB y t) (getB y c)) (getB y c) = getB y t by
      cases getB y t <;> cases getB y c <;> rfl]
    exact set_self y t (by omega)
  exact invol_sum q (fun y => y.set t (xor (getB y t) (getB y c))) hσ hinv (fun y => gn (ψ y))

/-- The parallelogram identity with a sign `(-1)^e`. -/
theorem gn_pm (a b : GI) (e : Bool) :
    gn (gadd a (gmul (ipow (2 * bn e)) b)) =
      gn a + gn b + (if e then -((gmul (gconj a) b).1 + (gmul (gconj a) b).1)
        else (gmul (gconj a) b).1 + (gmul (gconj a) b).1) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  cases e <;>
  · simp only [bn, ipow, gn, gadd, gmul, gconj, if_true, if_false, Bool.false_eq_true]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one, Int.zero_mul,
      Int.mul_zero]
    omega

theorem count_set (q j : Nat) (hj : j < q) (b : Bool) (z : List Bool) (hz : z.length = q) :
    isum (allVecs q) (fun y => if y.set j b = z then (1 : Int) else 0) =
      if getB z j = b then 2 else 0 := by
  by_cases hzb : getB z j = b
  · rw [if_pos hzb]
    have hne : z ≠ z.set j (!b) := by
      intro e
      have := congrArg (fun l => getB l j) e
      simp only [getB_set_same z j (!b) (by omega), hzb] at this
      cases b <;> simp at this
    rw [isum_congr _ _ (fun y => (if y = z then (1 : Int) else 0) +
      (if y = z.set j (!b) then (1 : Int) else 0)) (fun y hy => by
        have hyl := length_of_mem_allVecs q y hy
        by_cases h1 : y = z
        · subst h1
          have : y.set j b = y := by rw [← hzb]; exact set_self y j (by omega)
          rw [if_pos this, if_pos rfl, if_neg hne]; rfl
        · by_cases h2 : y = z.set j (!b)
          · subst h2
            have : (z.set j (!b)).set j b = z := by
              rw [List.set_set, ← hzb]; exact set_self z j (by omega)
            rw [if_pos this, if_neg h1, if_pos rfl]; rfl
          · have : ¬ y.set j b = z := by
              intro e
              have hy' : y = z.set j (getB y j) := by
                rw [← e, List.set_set]; exact (set_self y j (by omega)).symm
              have hzs : z.set j b = z := by rw [← hzb]; exact set_self z j (by omega)
              by_cases hb : getB y j = b
              · exact h1 (by rw [hy', hb, hzs])
              · have hnb : getB y j = !b := by
                  revert hb; cases getB y j <;> cases b <;> decide
                exact h2 (by rw [hy', hnb])
            rw [if_neg this, if_neg h1, if_neg h2]; rfl)]
    rw [isum_add, count_one q z hz, count_one q _ (by simp [hz])]
    rfl
  · rw [if_neg hzb]
    rw [isum_congr _ _ (fun _ => (0 : Int)) (fun y hy => by
      have hyl := length_of_mem_allVecs q y hy
      have : ¬ y.set j b = z := by
        intro e
        apply hzb
        rw [← e, getB_set_same y j b (by omega)]
      simp [this]), isum_zero]

theorem set_sum (q j : Nat) (hj : j < q) (F : List Bool → Int) :
    isum (allVecs q) (fun y => F (y.set j false)) + isum (allVecs q) (fun y => F (y.set j true)) =
      2 * isum (allVecs q) F := by
  rw [reindex q (fun y => y.set j false) (fun y h => by simp [h]),
    reindex q (fun y => y.set j true) (fun y h => by simp [h]), ← isum_add, ← isum_smul]
  apply isum_congr; intro z hz
  have hzl := length_of_mem_allVecs q z hz
  rw [count_set q j hj false z hzl, count_set q j hj true z hzl]
  cases getB z j <;> simp <;> omega

theorem norm_h (q j : Nat) (hj : j < q) (ψ : List Bool → GI) :
    nsum q (fun y => gadd (ψ (y.set j false)) (gmul (ipow (2 * bn (getB y j))) (ψ (y.set j true)))) =
      2 * nsum q ψ := by
  unfold nsum
  rw [isum_congr _ _ _ (fun y _ => gn_pm _ _ _), isum_add, isum_add]
  -- the cross terms cancel under the flip y ↦ y.set j (!y_j)
  have hcross : isum (allVecs q) (fun y =>
      if getB y j then -((gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1 +
        (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1)
      else (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1 +
        (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1) = 0 := by
    let G : List Bool → Int := fun y =>
      if getB y j then -((gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1 +
        (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1)
      else (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1 +
        (gmul (gconj (ψ (y.set j false))) (ψ (y.set j true))).1
    have hflip := invol_sum q (fun y => y.set j (!getB y j)) (fun y h => by simp [h])
      (fun y hy => by
        show (y.set j (!getB y j)).set j (!getB (y.set j (!getB y j)) j) = y
        rw [getB_set_same y j _ (by omega), List.set_set, Bool.not_not]
        exact set_self y j (by omega)) G
    have hneg : isum (allVecs q) (fun y => G (y.set j (!getB y j))) = -isum (allVecs q) G := by
      rw [← isum_neg]
      apply isum_congr; intro y hy
      have hyl := length_of_mem_allVecs q y hy
      simp only [G, getB_set_same y j _ (by omega), List.set_set]
      cases getB y j <;> simp
    rw [hflip] at hneg
    show isum (allVecs q) G = 0
    omega
  rw [hcross, Int.add_zero, set_sum q j hj (fun z => gn (ψ z))]

/-! ## Run norms -/

theorem run_norm (q : Nat) : ∀ (C : List CCZCompiler.Gate), C.all (CCZCompiler.gateOK q) = true →
    ∀ ψ : List Bool → GI, nsum q (CCZCompiler.run C ψ) = 2 ^ hCount2 C * nsum q ψ
  | [], _, ψ => by simp [CCZCompiler.run, hCount2]
  | g :: C, hC, ψ => by
    simp only [List.all_cons, Bool.and_eq_true] at hC
    have ih := run_norm q C hC.2 (CCZCompiler.applyG g ψ)
    show nsum q (CCZCompiler.run C (CCZCompiler.applyG g ψ)) = _
    rw [ih]
    have hg := hC.1
    cases g with
    | S j =>
      simp only [CCZCompiler.applyG, hCount2]
      rw [norm_phase q ψ (fun y => bn (getB y j))]
    | CCZ a b c =>
      simp only [CCZCompiler.applyG, hCount2]
      rw [norm_phase q ψ (fun y => 2 * (bn (getB y a) * (bn (getB y b) * bn (getB y c))))]
    | CX c t =>
      simp only [CCZCompiler.gateOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hg
      obtain ⟨⟨hc, ht⟩, hct⟩ := hg
      simp only [CCZCompiler.applyG, hCount2]
      rw [norm_cx q c t hc ht hct ψ]
    | H j =>
      simp only [CCZCompiler.gateOK, decide_eq_true_eq] at hg
      simp only [CCZCompiler.applyG, hCount2]
      rw [norm_h q j hg ψ, Int.pow_succ]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem isum_const {α : Type} (l : List α) (k : Int) : isum l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum, ih, List.length_cons]; push_cast; rw [Int.add_mul, Int.one_mul]; omega

theorem basis_norm (q : Nat) (x : List Bool) (hx : x.length = q) : nsum q (basisState x) = 1 := by
  unfold nsum
  rw [isum_congr _ _ (fun y => if y = x then (1 : Int) else 0) (fun y _ => by
    by_cases h : y = x
    · simp [basisState, h, gn]
    · simp [basisState, h, gn, gzero]), count_one q x hx]

theorem isum_flat (l1 l2 : List (List Bool)) (F : List Bool × List Bool → Int) :
    isum (l1.flatMap (fun x => l2.map (fun y => (x, y)))) F =
      isum l1 (fun x => isum l2 (fun y => F (x, y))) := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, isum_append, isum_map, ih, isum]

/-- SCALED UNITARITY (Choi norm). -/
theorem choi_norm (q : Nat) (C : List CCZCompiler.Gate) (hC : C.all (CCZCompiler.gateOK q) = true) :
    nrm (pairs q) (entry2 C) = 2 ^ q * 2 ^ hCount2 C := by
  unfold nrm
  have e : ∀ F : List Bool × List Bool → Int, isum (pairs q) F =
      isum (allVecs q) (fun x => isum (allVecs q) (fun y => F (x, y))) := by
    intro F
    unfold pairs
    exact isum_flat (allVecs q) (allVecs q) F
  rw [e]
  rw [isum_congr _ _ (fun _ => 2 ^ hCount2 C) (fun x hx => by
    have := run_norm q C hC (basisState x)
    rw [basis_norm q x (length_of_mem_allVecs q x hx), Int.mul_one] at this
    exact this)]
  rw [isum_const, length_allVecs]
  push_cast
  rfl

/-! ## One evaluation decides normalised equivalence -/

def equivOne (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Bool :=
  gn (choiEvalCCZ q C1 C2) == (2 ^ q * 2 ^ hCount2 C1) * (2 ^ q * 2 ^ hCount2 C2)

theorem equivOne_correct (q : Nat) (C1 C2 : List CCZCompiler.Gate)
    (h1 : C1.all (CCZCompiler.gateOK q) = true) (h2 : C2.all (CCZCompiler.gateOK q) = true) :
    equivOne q C1 C2 = true ↔
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
        (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
          gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y)) ∧
        gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C2 := by
  have n1 := choi_norm q C1 h1
  have n2 := choi_norm q C2 h2
  have pq : (0 : Int) < 2 ^ q := Int.pow_pos (by decide)
  have p1 : (0 : Int) < 2 ^ hCount2 C1 := Int.pow_pos (by decide)
  have p2 : (0 : Int) < 2 ^ hCount2 C2 := Int.pow_pos (by decide)
  have hN1 : 0 < nrm (pairs q) (entry2 C1) := by rw [n1]; exact Int.mul_pos pq p1
  have hN2 : 0 < nrm (pairs q) (entry2 C2) := by rw [n2]; exact Int.mul_pos pq p2
  unfold equivOne
  rw [beq_iff_eq, ← ip_choi2 q C1 C2 h1 h2, ← n1, ← n2, cs_equality _ _ _ hN1 hN2]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a, b, ha, hb, (pairs_conv q (entry2 C1) (entry2 C2) a b).mpr h, ?_⟩
    have e := Normalised.nrm_scale (pairs q) (entry2 C1) (entry2 C2) a b h
    rw [n1, n2] at e
    generalize (2 : Int) ^ q = Q at *
    generalize (2 : Int) ^ hCount2 C1 = A1 at *
    generalize (2 : Int) ^ hCount2 C2 = A2 at *
    have : Q * (gn a * A1) = Q * (gn b * A2) := by
      have k1 : Q * (gn a * A1) = gn a * (Q * A1) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have k2 : Q * (gn b * A2) = gn b * (Q * A2) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [k1, k2, e]
    exact Int.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨a, b, ha, hb, h, _⟩
    exact ⟨a, b, ha, hb, (pairs_conv q (entry2 C1) (entry2 C2) a b).mp h⟩

/-! ## Fixtures (one evaluation each) -/

theorem one_ccz_sq : equivOne 3 [.CCZ 0 1 2, .CCZ 0 1 2] [] = true := by decide
theorem one_ccz_not_id : equivOne 3 [.CCZ 0 1 2] [] = false := by decide
theorem one_hh : equivOne 1 [.H 0, .H 0] [] = true := by decide
theorem one_sh3 : equivOne 1 [.H 0, .S 0, .H 0, .S 0, .H 0, .S 0] [] = true := by decide
theorem one_s_not_id : equivOne 1 [.S 0] [] = false := by decide
theorem one_toffoli_sq :
    equivOne 3 [.H 2, .CCZ 0 1 2, .H 2, .H 2, .CCZ 0 1 2, .H 2] [] = true := by decide

end Unitarity
