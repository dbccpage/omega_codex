import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra

namespace SteinbergForms.SLn

open Filter Topology Subgroup
open Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement

variable [Base]

section
variable {K : Type*} [Field K] {i j k : Fin n}

theorem transvection_mul_apply (h : i ≠ j) (c : K) (g : SL(n, K)) (r s) :
    (transvection h c * g).1 r s = g.1 r s + if r = i then c * g.1 j s else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  obtain rfl | e := eq_or_ne r i <;> simp [transvection, *]

theorem mul_transvection_apply (h : i ≠ j) (c : K) (g : SL(n, K)) (r s) :
    (g * transvection h c).1 r s = g.1 r s + if s = j then c * g.1 r i else 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  obtain rfl | e := eq_or_ne s j <;> simp [transvection, *]

theorem transvection_apply (h : i ≠ j) (c : K) (r s) : (transvection h c).1 r s = (if r = s then 1 else 0) + if i = r ∧ j = s then c else 0 := rfl

theorem conj_apply (h : i ≠ j) (c : K) (g : SL(n, K)) (r s) : (transvection h c * g * (transvection h c)⁻¹).1 r s =
    g.1 r s + (if r = i then c * g.1 j s else 0) + if s = j then -c * (g.1 r i + if r = i then c * g.1 j i else 0) else 0 := by
  simp only [transvection_inv, mul_transvection_apply, transvection_mul_apply]

theorem commutator_transvection (p : i ≠ j) (q : j ≠ k) (h : i ≠ k) (a b : K) : ⁅transvection p a, transvection q b⁆ = transvection h (a * b) := by
  ext r s
  simp only [commutatorElement_def, transvection_inv, mul_transvection_apply, transvection_apply]
  grind

theorem eq_top_of_transvection {N : Subgroup SL(n, K)} (h : ∀ i j (p : i ≠ j) c, transvection p c ∈ N) : N = ⊤ :=
  eq_top_iff.2 fun g _ => SLn.induction (P := (· ∈ N)) h (fun _ _ => mul_mem) g

theorem commutator_eq_top : commutator SL(n, K) = ⊤ := eq_top_iff.2 fun g _ => (QuotientGroup.eq_one_iff g).1 (map_eq_one Abelianization.of g)

variable {N : Subgroup SL(n, K)} [normal : N.Normal]

theorem eq_top_of_transvection_mem {a : K} (ne : a ≠ 0) {p : i ≠ j} (m : transvection p a ∈ N) : N = ⊤ := by
  let P (i j : Fin n) := ∀ (h : i ≠ j) c, transvection h c ∈ N
  have A {i j} {p : i ≠ j} {a : K} (ne : a ≠ 0) (m : transvection p a ∈ N) (k) (q : j ≠ k) : P i k := fun h c => by
    rw [← mul_div_cancel₀ c ne, ← commutator_transvection p q]; exact commutator_le_left N ⊤ (commutator_mem_commutator m trivial)
  replace A {i j} {p : i ≠ j} {a : K} (ne : a ≠ 0) (m : transvection p a ∈ N) (k) : P i k := by
    obtain q | rfl := ne_or_eq j k
    · exact A ne m k q
    obtain ⟨l, x, y⟩ := exists_third_index i j
    exact A one_ne_zero (A ne m l y.symm x 1) j y
  refine eq_top_of_transvection fun r s => show P r s from ?_
  obtain rfl | q := eq_or_ne r i
  · exact A ne m s
  obtain ⟨l, x, y⟩ := exists_third_index r i
  refine A (p := x) (a := 1 * 1) (by simp) ?_ s
  rw [← commutator_transvection q y.symm]; exact commutator_le_right ⊤ N (commutator_mem_commutator trivial (A ne m ..))

theorem mem_center {g : SL(n, K)} (z : K) (h : ∀ i j, g.1 i j = if i = j then z else 0) : g ∈ center SL(n, K) := by
  have : g.1 = z • 1 := by ext i j; simp [h, Matrix.one_apply]
  exact Subgroup.mem_center_iff.2 fun x => Subtype.ext <| show x.1 * g.1 = g.1 * x.1 by simp [this]

open scoped Matrix

open Matrix (vecMulVec)

variable {u f w h : Fin n → K} {g : SL(n, K)}

private theorem bracket (m : g ∈ N) (o : h ⬝ᵥ w = 0) : ∃ c ∈ N, c.1 = (1 + vecMulVec (g.1 *ᵥ w) (h ᵥ* g⁻¹.1)) * (1 - vecMulVec w h) := by
  let t : SL(n, K) := ⟨1 + vecMulVec w h, by rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, o, add_zero]⟩
  have e : t⁻¹.1 = 1 - vecMulVec w h := left_inv_eq_right_inv (a := t.1) congr($(inv_mul_cancel t).1) (by
    simp [t, mul_sub, add_mul, Matrix.vecMulVec_mul_vecMulVec, o])
  refine ⟨⁅g, t⁆, commutator_le_left N ⊤ (commutator_mem_commutator m trivial), ?_⟩
  show g.1 * (1 + vecMulVec w h) * g⁻¹.1 * t⁻¹.1 = _
  rw [e, mul_add, add_mul _ _ g⁻¹.1, mul_one, show g.1 * g⁻¹.1 = 1 from congr($(mul_inv_cancel g).1), Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

omit normal in
private theorem cancel (g : SL(n, K)) (h) : h ᵥ* g.1 ᵥ* g⁻¹.1 = h := by
  rw [Matrix.vecMul_vecMul, show g.1 * g⁻¹.1 = 1 from congr($(mul_inv_cancel g).1), Matrix.vecMul_one]

private theorem left (m : g ∈ N) (e : h ᵥ* g.1 = h) (o : h ⬝ᵥ w = 0) : ∃ c ∈ N, c.1 = 1 + vecMulVec (g.1 *ᵥ w - w) h := by
  have := cancel g h
  rw [e] at this
  refine (bracket m o).imp fun c k => ⟨k.1, ?_⟩
  rw [k.2, this]; simp [mul_sub, add_mul, Matrix.vecMulVec_mul_vecMulVec, o, Matrix.sub_vecMulVec, add_sub_assoc]

private theorem right (m : g ∈ N) (e : g.1 *ᵥ w = w) (o : h ⬝ᵥ w = 0) : ∃ c ∈ N, c.1 = 1 + vecMulVec w (h ᵥ* g.1 - h) := by
  have := congrArg (g⁻¹.1 *ᵥ ·) e
  simp only [Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from congr($(inv_mul_cancel g).1), Matrix.one_mulVec] at this
  refine (bracket (inv_mem m) o).imp fun c k => ⟨k.1, ?_⟩
  rw [k.2, ← this, inv_inv]
  simp [mul_sub, add_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, e, o, Matrix.vecMulVec_sub, add_sub_assoc]

private theorem exists_form (u : Fin n → K) (j) : ∃ (h : Fin n → K) (k : Fin n), h k = 1 ∧ h j = 0 ∧ h ⬝ᵥ u = 0 := by
  obtain ⟨i, p, -⟩ := exists_third_index j j
  obtain ⟨k, q, r⟩ := exists_third_index j i
  by_cases z : u i = 0
  · exact ⟨Pi.single i 1, i, by simp [p, z]⟩
  · exact ⟨Pi.single k 1 - Pi.single i (u k / u i), k, by simp [p, q, r.symm, z]⟩

private theorem rank_one (top : N ≠ ⊤) (m : ∃ g ∈ N, g.1 = 1 + vecMulVec u f) (o : f ⬝ᵥ u = 0) (e : f j = 1) : u = 0 := by
  suffices z : u = Pi.single j (u j) by rw [z, dotProduct_single, e, one_mul] at o; rw [z, o, Pi.single_zero]
  ext i
  obtain rfl | p := eq_or_ne i j
  · simp
  rw [Pi.single_eq_of_ne p]
  by_contra z
  obtain ⟨g, m, x⟩ := m
  obtain ⟨h, k, a, b, c⟩ := exists_form u j
  obtain ⟨l, q, r⟩ := exists_third_index j k
  obtain ⟨g, m, x⟩ : ∃ g ∈ N, g.1 = 1 + vecMulVec u h := by
    simpa [-Matrix.mulVec_single, x, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, e] using
      left (h := h) (w := Pi.single j 1) m (by simp [x, Matrix.vecMul_add, Matrix.vecMul_vecMulVec, c]) (by simp [b])
  obtain ⟨g, m, x⟩ : ∃ g ∈ N, g.1 = 1 + vecMulVec (Pi.single j 1) h := by
    simpa [-Matrix.single_vecMul, x, Matrix.vecMul_add, Matrix.vecMul_vecMulVec, z] using right (h := Pi.single i (u i)⁻¹) (w := Pi.single j 1) m
      (by rw [x, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]; simp [b]) (by simp [p])
  obtain ⟨g, m, x⟩ : ∃ g ∈ N, g.1 = 1 + vecMulVec (Pi.single j 1) (Pi.single l 1) := by
    simpa [-Matrix.mulVec_single, x, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, a] using
      left (h := Pi.single l 1) (w := Pi.single k 1) m (by rw [x, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec]; simp [q]) (by simp [r])
  obtain rfl : g = transvection q 1 := Subtype.ext (by rw [x, ← Matrix.single_eq_single_vecMulVec_single]; rfl)
  exact top (eq_top_of_transvection_mem one_ne_zero m)

theorem eq_top_of_normal (m : g ∈ N) (h : g ∉ center SL(n, K)) : N = ⊤ := by
  by_contra top
  have A {c} (m : c ∈ N) {h : Fin n → K} {k} (a : h k = 1) (e : h ᵥ* c.1 = h) : c.1 = 1 := by
    have o (w) : h ⬝ᵥ (c.1 *ᵥ w - w) = 0 := by rw [dotProduct_sub, Matrix.dotProduct_mulVec, e, sub_self]
    have x : c.1 = 1 + vecMulVec (c.1 *ᵥ Pi.single k 1 - Pi.single k 1) h := by
      ext r s
      have := congrFun (rank_one top (left (w := Pi.single s 1 - h s • Pi.single k 1) m e (by simp [a])) (o _) a) r
      simp [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply] at this ⊢
      grind
    rw [x, rank_one top ⟨c, m, x⟩ (o _) a]; simp
  refine h (Subgroup.mem_center_iff.2 (SLn.induction (P := (Commute · g)) (fun i j p a => ?_) fun _ _ => .mul_left))
  obtain ⟨h, k, x, y, z⟩ := exists_form (g.1 *ᵥ Pi.single i a) i
  obtain ⟨c, m, e⟩ := bracket (h := Pi.single j 1) (w := Pi.single i a) m (by simp [p])
  have := A m x (by
    rw [e, ← Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.vecMul_vecMulVec, z]; simp [Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, y])
  have v : vecMulVec (Pi.single i a) (Pi.single j 1) = Matrix.single i j a := by ext; simp [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single]; grind
  suffices ⁅g, transvection p a⁆ = 1 from (commutatorElement_eq_one_iff_commute.1 this).symm
  suffices k : ⁅g, transvection p a⁆.1 = c.1 from Subtype.ext (k.trans this)
  rw [e, ← Matrix.mul_vecMulVec, ← Matrix.vecMulVec_mul, v, commutatorElement_def, transvection_inv]
  show g.1 * (1 + Matrix.single i j a) * g⁻¹.1 * (1 + Matrix.single i j (-a)) = _
  rw [mul_add g.1, add_mul _ _ g⁻¹.1, mul_one, show g.1 * g⁻¹.1 = 1 from congr($(mul_inv_cancel g).1), mul_assoc g.1, sub_eq_add_neg, Matrix.single_neg]

end

variable {K : Type*} [NontriviallyNormedField K]

theorem eventually_center : ∀ᶠ g in 𝓝 (1 : SL(n, K)), g ∈ center SL(n, K) → g = 1 := by
  have : Finite (center SL(n, K)) := .of_equiv _ (center_equiv_rootsOfUnity' (R := K) (0 : Fin n)).symm.toEquiv
  filter_upwards [((center SL(n, K) : Set SL(n, K)).toFinite.sdiff (t := {1})).isClosed.compl_mem_nhds (x := 1) (by simp)] with g h c
  exact by_contra fun n => h ⟨c, n⟩

theorem exists_bound {C : Set SL(n, K)} (h : IsCompact C) (i j) : ∃ r, ∀ g ∈ C, ‖g.1 i j‖ ≤ r :=
  h.exists_bound_of_continuousOn (continuous_subtype_val.matrix_elem i j).continuousOn

instance : NoncompactSpace SL(n, K) := ⟨fun h => by
  obtain ⟨r, h⟩ := exists_bound h 0 1
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm K r
  exact l.not_ge (by simpa [transvection_apply] using h (transvection zero_ne_one c) trivial)⟩

theorem eq_top_of_nhds {N : Subgroup SL(n, K)} [N.Normal] (h : ∀ᶠ g in 𝓝 1, g ∈ N) : N = ⊤ := by
  have c : Continuous fun c : K => transvection (zero_ne_one' (Fin n)) c := by
    refine continuous_induced_rng.2 (continuous_matrix fun r s => ?_)
    exact continuous_const.add (continuous_id.if_const _ continuous_const)
  obtain ⟨a, ne, m⟩ := (eventually_mem_nhdsWithin (s := {(0 : K)}ᶜ)).and (nhdsWithin_le_nhds (c.tendsto' 0 1 (by simp) h)) |>.exists
  exact eq_top_of_transvection_mem ne m

variable (K) in
theorem exists_escape : ∃ T : Set SL(n, K), T.Finite ∧
    ∀ B C : Set SL(n, K), IsCompact C → B ⊆ C → (∀ t ∈ T, ∀ g ∈ B, t * g * t⁻¹ ∈ B) → B ⊆ center SL(n, K) := by
  obtain ⟨c, l⟩ := NormedField.exists_one_lt_norm K
  have ne : c ≠ 0 := norm_pos_iff.1 (one_pos.trans l)
  refine ⟨⋃ (i) (j) (h : i ≠ j), {diag2n h c ne, transvection h 1},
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
        have := congrArg (·.1 i j) (inv_mul_cancel_right (diag2n h c ne * x) (diag2n h c ne))
        generalize diag2n h c ne * x * _⁻¹ = y at this ⊢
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

end SteinbergForms.SLn
