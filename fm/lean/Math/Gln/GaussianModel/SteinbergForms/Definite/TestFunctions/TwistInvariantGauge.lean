import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.HeightRepresentation
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.InvariantFunction
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.RadialGauge
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition

noncomputable section
namespace SteinbergForms.Definite.Tests
open Set Function Filter Topology MeasureTheory Minors
open scoped Pointwise MatrixGroups Matrix.Norms.Frobenius
variable [Datum]

def size (x : ArchimedeanGroup) : ℝ := ∑ w, ‖(x w).1‖ ^ 2

theorem size_mul (x y : ArchimedeanGroup) : size (x * y) = ∑ w, (star (x w).1 * (x w).1 * ((y w).1 * star (y w).1)).trace.re := Finset.sum_congr rfl fun w _ => by
  have k (a : Mat ℂ) : ‖a‖ ^ 2 = (a * star a).trace.re := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  rw [k, mul_assoc, Matrix.trace_mul_comm (star _)]; simp [mul_assoc]

theorem size_rotate {u : ArchimedeanGroup} (h : ∀ w, u w ∈ Cartan.SU _) (x) : size (u * x) = size x ∧ size (x * u) = size x :=
  ⟨.trans (by simp only [size_mul, (Cartan.mem_specialUnitary.1 (h _)).1]; simp) (congrArg size (one_mul x)),
    .trans (by simp only [size_mul, (Cartan.mem_specialUnitary.1 (h _)).2]; simp) (congrArg size (mul_one x))⟩

theorem exists_height : ∃ h : Height realFactor.R, (∀ C, IsCompact {x | h.val x ≤ C}) ∧ ∀ u ∈ realFactor.U, ∀ x, h.val (u * x) = h.val x ∧ h.val (x * u) = h.val x := by
  choose s sec using ArchimedeanGroup.ofD_surjective
  have e (x) : size (s (ArchimedeanGroup.ofD x)) = size x := .trans (by simp) (size_rotate (u := x⁻¹ * s (ArchimedeanGroup.ofD x)) (fun w => by
    obtain ⟨r, p, k⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 ((ArchimedeanGroup.ofD_eq_one (g := x⁻¹ * s (ArchimedeanGroup.ofD x))).1 (by simp [sec]) w)
    rw [Cartan.mem_specialUnitary, ← k, Matrix.mem_unitaryGroup_iff]
    simp [Matrix.star_eq_conjTranspose, Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one p (by simp)]) x).2
  have q : IsOpenQuotientMap ArchimedeanGroup.ofD := QuotientGroup.isOpenQuotientMap_mk.comp realAgree.toHomeomorph.isOpenQuotientMap
  have c : Continuous (size ∘ s) := q.continuous_comp_iff.1 (.congr (by unfold size; fun_prop) fun x => (e x).symm)
  have le (x : ArchimedeanGroup) (w) : ‖(x w).1‖ ^ 2 ≤ size x := Finset.single_le_sum (f := fun w => ‖(x w).1‖ ^ 2) (fun _ _ => sq_nonneg _) (by simp)
  have mul (x g) : size (s (x * g)) = size (s x * s g) := by rw [← e (_ * _), map_mul, sec, sec]
  refine ⟨⟨fun x => size (s x), c, fun x => Finset.sum_pos (fun w _ => pow_pos (norm_pos_iff.2 (s x w).toGL.ne_zero) _) Finset.univ_nonempty, fun g => ⟨size (s g), fun x => ?_⟩, ?_⟩,
    fun C => ?_, fun u m => ArchimedeanGroup.ofD_surjective.forall.2 fun x => ?_⟩
  · rw [mul, mul_comm, size, size, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => by grw [← le _ w, ← mul_pow, ← norm_mul_le]; rfl
  · let B := Module.finBasis ℝ (NumberField.InfinitePlace F → Mat ℂ)
    refine ⟨_, inferInstance, fun i x => B.repr (fun w => star (s x w).1 * (s x w).1) i, fun g => ?_⟩
    obtain ⟨b, k⟩ : ∃ b : (NumberField.InfinitePlace F → Mat ℂ) →ₗ[ℝ] ℝ, ∀ x : ArchimedeanGroup, size (x * s g) = b fun w => star (x w).1 * (x w).1 :=
      ⟨⟨⟨fun a => ∑ w, (a w * ((s g w).1 * star (s g w).1)).trace.re, by simp [add_mul, Finset.sum_add_distrib]⟩, by simp [Finset.mul_sum]⟩, fun x => size_mul ..⟩
    exact ⟨fun i => b (B i), fun x => by rw [mul, k]; exact (congrArg b (B.sum_repr _)).symm.trans (by simp only [map_sum, map_smul, smul_eq_mul, mul_comm])⟩
  · have : ProperSpace (Mat ℂ) := FiniteDimensional.proper ℂ _
    exact ((isCompact_univ_pi fun _ => Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : Mat ℂ) √C)).image
      q.continuous).of_isClosed_subset (isClosed_le c continuous_const) fun x l => ⟨s x, fun w _ => mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ((le _ w).trans l)), sec x⟩
  · obtain ⟨u, k, rfl⟩ := mem_realFactor_U.1 m
    simpa only [← map_mul, e] using size_rotate k x

theorem exists_realRep : ∃ (A : Type) (_ : NormedRing A) (_ : NormOneClass A) (_ : NormedAlgebra ℝ A) (_ : ProperSpace A) (ρ : realFactor.R →* A), Continuous ρ ∧
    (∀ r, IsCompact {x | length ρ x ≤ r}) ∧ (∀ x, length ρ x ≤ 0 → x = 1) ∧
    ∀ α : realFactor.R ≃ₜ* realFactor.R, KeepsCosets realFactor.U α → ∀ x, length ρ (α x) = length ρ x := by
  obtain ⟨h, proper, rot⟩ := exists_height
  obtain ⟨A, _, _, _, _, ρ, c, le, ker, inv⟩ := h.exists_rep (E := h.space) (.refl ..)
  refine ⟨A, _, ‹_›, ‹_›, ‹_›, ρ, c, fun r => (proper (Real.exp r * h.val 1)).of_isClosed_subset (isClosed_le (continuous_length ρ c) continuous_const) fun x l =>
    (le x).trans (mul_le_mul_of_nonneg_right ((norm_le_exp ρ x).trans (Real.exp_le_exp.2 l)) (h.pos 1).le), fun x l => ?_, fun α k x => ?_⟩
  · rw [← Real.exp_le_one_iff, exp_length, add_le_iff_nonpos_right] at l
    have one : ρ x = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 (le_sup_left.trans l))
    let H : Subgroup realFactor.R := ⟨⟨⟨{g | ∀ x, h.val (x * g) = h.val x}, fun a b x => by rw [← mul_assoc, b, a]⟩, by simp⟩, fun a x => by rw [← a, inv_mul_cancel_right]⟩
    exact realFactor_eq_one fun d => le_realFactor_U (H := H) (fun u m x => (rot u m x).2) (proper (h.val 1)) (fun g m => by simpa using (m 1).le)
      fun y => by simpa [mul_assoc] using (ker x).1 one (y * d) d⁻¹
  · simp only [length, reachOf, ← map_inv α, inv α fun x => let ⟨u, a, v, b, e⟩ := k x; by rw [e, (rot v b _).2, (rot u a _).1]]

structure Cylinder extends OpenSubgroup LeafGroup where
  incl (r) : realFactor.incl r ∈ toSubgroup
  compact : ∃ K, IsCompact K ∧ ∀ u ∈ toSubgroup, realFactor.proj u = 1 → u ∈ K

def Cylinder.over (Λ : Cylinder) (V : Set realFactor.R) : Set LeafGroup := {u | u ∈ Λ.toSubgroup ∧ realFactor.proj u ∈ V}

theorem Cylinder.exists_gauge (Λ : Cylinder) {V} (v : V ∈ 𝓝 1) : ∃ w : Gauge LeafGroup, support w.weight ⊆ Λ.toSubgroup ∧ IsBump (Λ.over V) w.bump ∧ HasCompactSupport w.bump ∧
    (∀ k ∈ Λ.over {1}, ∀ u, w.bump (k * u) = w.bump u) ∧
    ∀ α : realFactor.R ≃ₜ* realFactor.R, KeepsCosets realFactor.U α → IsSymmetry w (realFactor.extend α) := by
  classical
  obtain ⟨A, _, _, _, _, ρ, c, proper, ker, inv⟩ := exists_realRep
  have cont := continuous_length ρ c
  obtain ⟨r, pos, far⟩ := ((proper 1).diff (isOpen_interior (s := V))).exists_forall_le' (a := 0) cont.continuousOn fun x m =>
    not_le.1 fun l => m.2 (ker x l ▸ mem_interior_iff_mem_nhds.2 v)
  let σ := ρ.comp realFactor.proj.toMonoidHom
  have len (u) : length σ u = length ρ (realFactor.proj u) := by simp [σ, length, reachOf]
  obtain ⟨K, k, sub⟩ := Λ.compact
  have compact (r) : IsCompact (lengthBall σ Λ.1 r) := (k.mul ((proper r).image (map_continuous realFactor.incl))).of_isClosed_subset
    (Λ.1.isClosed.inter (isClosed_le (continuous_length σ (c.comp (map_continuous realFactor.proj))) continuous_const)) fun u m =>
      ⟨_, sub _ (Λ.mul_mem m.1 (inv_mem (Λ.incl (realFactor.proj u)))) (by simp), _, ⟨_, (len u).ge.trans m.2, rfl⟩, inv_mul_cancel_right ..⟩
  obtain ⟨w, ω, t, weight, ball, bump⟩ := exists_radial σ Λ.1 (c.comp (map_continuous realFactor.proj)) compact (lt_min pos one_pos)
  have supp {u} (z : w.bump u ≠ 0) : u ∈ Λ.1 ∧ length σ u < r ∧ length σ u < 1 := by simpa [bump] using z
  have a : Continuous w.bump := bump ▸ Λ.1.isClopen.continuous_indicator (by simp only [len]; fun_prop)
  have b : HasCompactSupport w.bump := .of_support_subset_isCompact (compact 1) fun _ z => ⟨(supp z).1, (supp z).2.2.le⟩
  refine ⟨w, weight ▸ support_indicator_subset, ⟨⟨a, a.bounded_above_of_compact_support b⟩, a.integrable_of_hasCompactSupport b,
    bump ▸ indicator_nonneg fun _ _ => le_sup_right, by simpa [bump] using pos, fun u z => ?_⟩, b, fun k m u => ?_, fun α k => ?_⟩
  · obtain ⟨m, a, b⟩ := len u ▸ supp z
    exact ⟨m, interior_subset (by_contra fun n => a.not_ge (far _ ⟨b.le, n⟩))⟩
  · simp [bump, indicator_apply, mul_mem_cancel_left (show k ∈ Λ.1 from m.1), len, show realFactor.proj k = 1 from m.2]
  have m (u) : realFactor.extend α u ∈ Λ.1 ↔ u ∈ Λ.1 := Λ.mul_mem_cancel_right (Λ.incl _)
  have e (u) : length σ (realFactor.extend α u) = length σ u := by simp [len, realFactor.extend_apply, inv α k]
  exact ⟨(realFactor.keeps_extend α k).measurePreserving realFactor.isCompact_rotations _, by simp [weight, indicator_apply, m, e],
    by simp [bump, indicator_apply, m, e], by simp [ball, lengthBall, m, e]⟩

end SteinbergForms.Definite.Tests
