import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Group

namespace SteinbergRankThree.SL3

open Filter Topology Subgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement

section
variable {K : Type*} [Field K] {i j k : Fin 3}

theorem transvection_mul_apply (h : i ≠ j) (c : K) (g : SL(3, K)) (r s) :
    (transvection h c * g).1 r s = g.1 r s + if r = i then c * g.1 j s else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  obtain rfl | e := eq_or_ne r i <;> simp [transvection, *]

theorem mul_transvection_apply (h : i ≠ j) (c : K) (g : SL(3, K)) (r s) :
    (g * transvection h c).1 r s = g.1 r s + if s = j then c * g.1 r i else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  obtain rfl | e := eq_or_ne s j <;> simp [transvection, *]

theorem transvection_apply (h : i ≠ j) (c : K) (r s) : (transvection h c).1 r s = (if r = s then 1 else 0) + if i = r ∧ j = s then c else 0 := rfl

theorem conj_apply (h : i ≠ j) (c : K) (g : SL(3, K)) (r s) : (transvection h c * g * (transvection h c)⁻¹).1 r s =
    g.1 r s + (if r = i then c * g.1 j s else 0) + if s = j then -c * (g.1 r i + if r = i then c * g.1 j i else 0) else 0 := by
  simp only [transvection_inv, mul_transvection_apply, transvection_mul_apply]

theorem commutator_transvection (p : i ≠ j) (q : j ≠ k) (h : i ≠ k) (a b : K) : ⁅transvection p a, transvection q b⁆ = transvection h (a * b) := by
  ext r s
  simp only [commutatorElement_def, transvection_inv, mul_transvection_apply, transvection_apply]
  grind

theorem eq_top_of_transvection {N : Subgroup SL(3, K)} (h : ∀ i j (p : i ≠ j) c, transvection p c ∈ N) : N = ⊤ := by
  refine eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ N) g (fun i j p a n => ?_) h fun _ _ => mul_mem
  have : diag2n p a n = transvection p.symm (a⁻¹ - 1) * transvection p 1 * transvection p.symm (a - 1) * transvection p (-a⁻¹) := by
    ext r s
    simp only [diag2n_coe, Matrix.diagonal_apply, mul_transvection_apply, transvection_apply]
    grind
  rw [this]; exact mul_mem (mul_mem (mul_mem (h ..) (h ..)) (h ..)) (h ..)

theorem commutator_eq_top : commutator SL(3, K) = ⊤ := eq_top_of_transvection fun i k h c => by
  obtain ⟨j, p, q⟩ := (by decide : ∀ i k : Fin 3, ∃ j, i ≠ j ∧ j ≠ k) i k
  rw [← mul_one c, ← commutator_transvection p q]; exact commutator_mem_commutator trivial trivial

variable {N : Subgroup SL(3, K)} [n : N.Normal]

theorem eq_top_of_transvection_mem {a : K} (ne : a ≠ 0) (m : transvection (by decide : (0 : Fin 3) ≠ 2) a ∈ N) : N = ⊤ := by
  let P (i j : Fin 3) := ∀ (h : i ≠ j) c, transvection h c ∈ N
  have A {i j} {p : i ≠ j} {a : K} (ne : a ≠ 0) (m : transvection p a ∈ N) (k) (q : j ≠ k) : P i k := fun h c => by
    rw [← mul_div_cancel₀ c ne, ← commutator_transvection p q]; exact commutator_le_left N ⊤ (commutator_mem_commutator m trivial)
  have B {i j} (m : P i j) (k) (p : i ≠ j) (q : k ≠ i) : P k j := fun h c => by
    rw [← mul_one c, ← commutator_transvection q p]; exact commutator_le_right ⊤ N (commutator_mem_commutator trivial (m ..))
  have p01 := A ne m 1 (by decide)
  have p02 := A one_ne_zero (p01 (by decide) 1) 2 (by decide)
  have p21 := B p01 2 (by decide) (by decide)
  have p12 := B p02 1 (by decide) (by decide)
  have p20 := A one_ne_zero (p21 (by decide) 1) 0 (by decide)
  have p10 := B p20 1 (by decide) (by decide)
  refine eq_top_of_transvection fun i j => show P i j from ?_
  fin_cases i <;> fin_cases j
  exacts [(absurd rfl ·), p01, p02, p10, (absurd rfl ·), p12, p20, p21, (absurd rfl ·)]

theorem mem_center {g : SL(3, K)} (z : K) (h : ∀ i j, g.1 i j = if i = j then z else 0) : g ∈ center SL(3, K) := by
  have : g.1 = z • 1 := by ext i j; simp [h, Matrix.one_apply]
  exact Subgroup.mem_center_iff.2 fun x => Subtype.ext <| show x.1 * g.1 = g.1 * x.1 by simp [this]

theorem eq_of_row (top : N ≠ ⊤) {g g' : SL(3, K)} (m : g ∈ N) (m' : g' ∈ N) (e : ∀ s, g.1 2 s = g'.1 2 s) : g = g' := by
  have C {g c : SL(3, K)} (t) (m : g ∈ N) (e : g * t = c * (t * g)) : c ∈ N := by
    convert mul_mem m (n.conj_mem _ (inv_mem m) t) using 1
    rw [eq_mul_inv_of_mul_eq e.symm]; group
  have p : (0 : Fin 3) ≠ 2 := by decide
  have q : (1 : Fin 3) ≠ 2 := by decide
  have Z {a} (m : transvection p a ∈ N) : a = 0 := by_contra fun h => top (eq_top_of_transvection_mem h m)
  have A (a b : K) (m : transvection p a * transvection q b ∈ N) : a = 0 ∧ b = 0 := by
    obtain rfl : b = 0 := neg_eq_zero.1 <| Z <| C (transvection zero_ne_one 1) m <| by
      ext r s; simp only [mul_assoc, transvection_mul_apply, transvection_apply]; fin_cases r <;> fin_cases s <;> simp
    exact ⟨Z (by simpa using m), rfl⟩
  have R (s) : (g * g'⁻¹).1 2 s = if 2 = s then 1 else 0 := by
    refine .trans (b := (g' * g'⁻¹).1 2 s) ?_ (by rw [mul_inv_cancel]; rfl)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, e]
  replace m := mul_mem m (inv_mem m')
  rw [← mul_inv_eq_one]
  generalize g * g'⁻¹ = x at R m
  have a := A (x.1 0 0 - 1) (x.1 1 0) <| C (transvection p 1) m <| by
    ext r s; simp only [mul_assoc, transvection_mul_apply, mul_transvection_apply]; fin_cases r <;> fin_cases s <;> simp [R]
  have b := A (x.1 0 1) (x.1 1 1 - 1) <| C (transvection q 1) m <| by
    ext r s; simp only [mul_assoc, transvection_mul_apply, mul_transvection_apply]; fin_cases r <;> fin_cases s <;> simp [R]
  rw [sub_eq_zero] at a b
  have c : x = transvection p (x.1 0 2) * transvection q (x.1 1 2) := by
    ext r s; simp only [transvection_mul_apply, transvection_apply]; fin_cases r <;> fin_cases s <;> simp [R, a, b]
  have := A _ _ (c ▸ m)
  rw [c, this.1, this.2]; simp

theorem eq_top_of_normal {g : SL(3, K)} (m : g ∈ N) (h : g ∉ center SL(3, K)) : N = ⊤ := by
  by_contra top
  have C {g : SL(3, K)} (t) (h : t * g * t⁻¹ ∈ center SL(3, K)) : g ∈ center SL(3, K) := by
    simpa [mul_assoc] using Normal.conj_mem' inferInstance _ h t
  have A {g : SL(3, K)} (m : g ∈ N) (z : g.1 2 0 = 0) : g ∈ center SL(3, K) := by
    have e (j) (p : 0 ≠ j) (r s) := congrArg (·.1 r s) <|
      eq_of_row top (n.conj_mem _ m (transvection p 1)) m fun s => by rw [conj_apply]; simp [z]
    simp only [conj_apply] at e
    have a := e 1 (by decide) 0 0
    have b := e 1 (by decide) 0 1
    have c := e 1 (by decide) 0 2
    have d := e 2 (by decide) 0 1
    have f := e 2 (by decide) 0 2
    simp at a c d
    simp [a, z] at b f
    have e (r s) := congrArg (·.1 r s) <|
      eq_of_row top (n.conj_mem _ m (transvection one_ne_zero 1)) m fun s => by rw [conj_apply]; simp [d]
    simp only [conj_apply] at e
    have u := e 1 1
    have v := e 1 2
    simp at u v
    refine mem_center (g.1 0 0) fun r s => ?_
    fin_cases r <;> fin_cases s <;> simp [a, c, d, u, v, z]
    · linear_combination b
    · linear_combination f
  have B {g : SL(3, K)} (m : g ∈ N) (z : g.1 1 0 ≠ 0) : g ∈ center SL(3, K) :=
    C (transvection (by decide : (2 : Fin 3) ≠ 1) (-g.1 2 0 / g.1 1 0)) <| A (n.conj_mem _ m _) <| by rw [conj_apply]; simp [z]
  by_cases z : g.1 2 0 = 0
  · exact h (A m z)
  exact h <| C (transvection (by decide : (1 : Fin 3) ≠ 2) ((1 - g.1 1 0) / g.1 2 0)) <| B (n.conj_mem _ m _) <| by rw [conj_apply]; simp [z]

end

variable {K : Type*} [NontriviallyNormedField K]

theorem eventually_center : ∀ᶠ g in 𝓝 (1 : SL(3, K)), g ∈ center SL(3, K) → g = 1 := by
  have : Finite (center SL(3, K)) := .of_equiv _ (center_equiv_rootsOfUnity' (R := K) (0 : Fin 3)).symm.toEquiv
  filter_upwards [((center SL(3, K) : Set SL(3, K)).toFinite.sdiff (t := {1})).isClosed.compl_mem_nhds (x := 1) (by simp)] with g h c
  exact by_contra fun n => h ⟨c, n⟩

theorem exists_bound {C : Set SL(3, K)} (h : IsCompact C) (i j) : ∃ r, ∀ g ∈ C, ‖g.1 i j‖ ≤ r :=
  h.exists_bound_of_continuousOn (continuous_subtype_val.matrix_elem i j).continuousOn

instance instNoncompactSpaceSpecialLinearGroupFinOfNatNat : NoncompactSpace SL(3, K) := ⟨fun h => by
  obtain ⟨r, h⟩ := exists_bound h 0 1
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm K r
  exact l.not_ge (by simpa [transvection_apply] using h (transvection zero_ne_one c) trivial)⟩

theorem eq_top_of_nhds {N : Subgroup SL(3, K)} [N.Normal] (h : ∀ᶠ g in 𝓝 1, g ∈ N) : N = ⊤ := by
  have c : Continuous fun c : K => transvection (by decide : (0 : Fin 3) ≠ 2) c := by
    refine continuous_induced_rng.2 (continuous_matrix fun r s => ?_)
    exact continuous_const.add (continuous_id.if_const _ continuous_const)
  obtain ⟨a, ne, m⟩ := (eventually_mem_nhdsWithin (s := {(0 : K)}ᶜ)).and (nhdsWithin_le_nhds (c.tendsto' 0 1 (by simp) h)) |>.exists
  exact eq_top_of_transvection_mem ne m

variable (K) in
theorem exists_escape : ∃ T : Set SL(3, K), T.Finite ∧
    ∀ B C : Set SL(3, K), IsCompact C → B ⊆ C → (∀ t ∈ T, ∀ g ∈ B, t * g * t⁻¹ ∈ B) → B ⊆ center SL(3, K) := by
  obtain ⟨c, l⟩ := NormedField.exists_one_lt_norm K
  have n : c ≠ 0 := norm_pos_iff.1 (one_pos.trans l)
  refine ⟨⋃ (i) (j) (h : i ≠ j), {diag2n h c n, transvection h 1},
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => by simp, fun B C k s st g m => ?_⟩
  simp only [Set.mem_iUnion] at st
  have Z {i j} (h : i ≠ j) {g} (m : g ∈ B) : g.1 i j = 0 := by
    by_contra z
    have P (e : ℕ) : ∃ x ∈ B, x.1 i j = (c ^ 2) ^ e * g.1 i j := by
      induction e with
      | zero => exact ⟨g, m, by simp⟩
      | succ e ih =>
        obtain ⟨x, m, q⟩ := ih
        refine ⟨_, st _ ⟨i, j, h, .inl rfl⟩ x m, ?_⟩
        have := congrArg (·.1 i j) (inv_mul_cancel_right (diag2n h c n * x) (diag2n h c n))
        generalize diag2n h c n * x * _⁻¹ = y at this ⊢
        simp [diag2n_coe, h.symm, q] at this
        field_simp at this
        rw [this]; ring
    obtain ⟨r, b⟩ := exists_bound k i j
    obtain ⟨e, q⟩ := pow_unbounded_of_one_lt (r / ‖g.1 i j‖) (one_lt_pow₀ l two_ne_zero)
    obtain ⟨x, m, p⟩ := P e
    exact ((div_lt_iff₀ (norm_pos_iff.2 z)).1 q).not_ge (by simpa [p] using b x (s m))
  refine mem_center (g.1 0 0) fun i j => ?_
  obtain h | rfl := ne_or_eq i j
  · simp [h, Z h m]
  obtain rfl | h := eq_or_ne 0 i
  · simp
  have := Z h (st _ ⟨_, _, h, .inr rfl⟩ g m)
  rw [conj_apply] at this
  simpa [Z h m, Z h.symm m, add_neg_eq_zero] using this

end SteinbergRankThree.SL3
