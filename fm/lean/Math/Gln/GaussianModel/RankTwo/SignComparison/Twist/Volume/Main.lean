import Gln.GaussianModel.RankTwo.SignComparison.Twist.Volume.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Volume.LineBundleProductBound
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses

namespace RankTwoForms.Same.Twist
open GaussianFoundations Maass Points Descent Volume Filter Topology MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {B : Shallow S} {φ : Lattices.Lat → ℝ} {U : Set Lattices.Lat}

theorem exists_hasSteps (h : IsType φ) : ∃ M > 0, HasSteps φ M := by
  obtain ⟨C, s⟩ := h.exists_steps
  obtain ⟨D, b⟩ := h.bdd
  exact ⟨max (max C D) 1, by simp, fun Λ => by simp [b Λ], fun ε e => let ⟨t, c, p, l, k⟩ := s ε e; ⟨t, c, p, by simp [l], k⟩⟩

theorem Volume.isNear {θ ν} (h : IsNearSet B.coeff.id.spec U θ ν) : B.Q.IsNear B.sides U θ := by
  convert h.near
  refine Prod.ext (h.takes.fst_eq h.takes_compl) (ext_inner_left ℝ fun D => ?_)
  have e : B.coeff.id.prim D = D := B.coeff.id.prim.injective (Coeff.Hom.prim_comp B.coeff.id B.coeff.id D).symm
  simpa only [e] using h.takes.inner_eq h.takes_compl (e' := B.coeff.id) (e := B.coeff.id) rfl D

theorem Volume.area_le {α θ d} (h : B.Q.IsNear B.sides U θ) (u : MeasurableSet U) (p : 0 ≤ α.1 0 + d 0) :
    Volume.area α θ d - ((α.1 0 + d 0) * (α.1 1 + d 1) - ‖α.2‖ ^ 2) ≤
      (2 - volume.real U) * (α.1 1 + d 1 + 2 * (α.1 0 + d 0 + 1) / exp B.ξ) - 2 * ⟪α.2, θ.2⟫ := by
  have l : volume.real U ≤ 1 := measureReal_le_one
  have : (1 + volume.real U) * (α.1 0 + d 0 + (2 - volume.real U)) ≤ 2 * ((2 - volume.real U) * (α.1 0 + d 0 + 1)) := by gcongr ?_ * ?_ <;> nlinarith
  simp [Volume.area, Surf.dot_self, h.fst B.sides_pos u, nearDegrees, norm_add_sq_real, exp_neg, Matrix.vecHead, Matrix.vecTail,
    -Surf.dot_add_right, -Surf.dot_add_left]
  linear_combination (exp B.ξ)⁻¹ * this + sq_nonneg ‖θ.2‖

theorem Volume.exists_weights {η} {M m γ δ : ℝ} (h : NearAt φ B η) (s : HasSteps φ M) (g : 0 < γ) (l : 2 * M * γ ≤ m) (e : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → _) (c : ι → ℝ) (θ : ι → _), (∀ i, MeasurableSet (U i) ∧ 0 ≤ c i ∧ B.Q.IsNear B.sides (U i) (θ i)) ∧
      ∑ i, c i * (2 - volume.real (U i)) = m ∧ (∀ Λ, m + γ * (φ Λ - δ) ≤ ∑ i, c i * (2 - (U i).indicator 1 Λ)) ∧
      ∃ η', ‖η - η'‖ ≤ δ ∧ ∑ i, c i • (θ i).2 = -(γ / exp (B.ξ / 2)) • η' := by
  obtain ⟨t, c, p, le, k⟩ := s.out δ e
  obtain ⟨θ, n, near⟩ := h.out
  choose ν n using n
  obtain ⟨θ₀, _, n₀⟩ := h.exists_empty
  have z : θ₀.2 = 0 := by simpa using (isNear n₀).inner B.sides_pos .empty (isNear n₀) .empty
  have v (q) := probReal_compl_eq_one_sub (μ := volume) (n q).measurable
  refine ⟨Option t, inferInstance, fun i => (i.elim ∅ fun q => {Λ | q.1 < φ Λ})ᶜ,
    (·.elim (m - γ * ∑ q ∈ t, c q * (2 - volume.real {Λ | q < φ Λ}ᶜ)) (γ * c ·)), fun i => nearSum B.sides - i.elim θ₀ (θ ·), ?_, ?_, fun Λ => ?_,
    _, Near.le_of_sq_le_integral (near t c) k, ?_⟩
  · rintro (_ | q)
    · refine ⟨.compl .empty, sub_nonneg.2 ?_, (isNear n₀).compl B.sides_pos .empty⟩
      grw [← l, ← le, mul_comm γ, mul_comm 2, sum_mul t c]; gcongr with q
      exacts [p q, by simp]
    · exact ⟨(n q).measurable.compl, mul_nonneg g.le (p q), (isNear (n q)).compl B.sides_pos (n q).measurable⟩
  · simp only [Fintype.sum_option, Option.elim, mul_assoc, ← mul_sum, ← sum_coe_sort t]; norm_num
  · grw [sub_le_comm.1 (le_of_abs_le (k Λ))]
    simp only [Fintype.sum_option, Option.elim, mul_assoc, ← mul_sum, ← sum_coe_sort t, v, Set.indicator_compl, centred]
    simp [mul_sub]; linarith
  · simp [Fintype.sum_option, z, ← sum_coe_sort t, smul_sum, smul_smul, -univ_eq_attach]
    exact sum_congr rfl fun _ _ => by congr 1; field_simp

theorem hasMixtures (B : Shallow S) : HasMixtures B := by
  intro φ η X α d M m γ ε h s g l x ap d₀ d₁ e
  have M0 := (abs_nonneg _).trans (s.le (Nonempty.some (nonempty_of_isProbabilityMeasure volume)))
  have := mul_nonneg M0 g.le
  have m0 : 0 < m := by linarith
  have p : 0 ≤ α.1 0 + d 0 := by linarith [(Surf.Nef.of_tendsto ap.tendsto (by simp)).fst_nonneg 0]
  obtain ⟨δ, small, (δ0 : 0 < δ)⟩ := (Eventually.and (p := fun δ => (m + 2 * γ * δ) * (α.1 1 + d 1 + 2 * (α.1 0 + d 0 + 1) / exp B.ξ + δ) +
      2 * γ / exp (B.ξ / 2) * (⟪α.2, η⟫ + ‖α.2‖ * δ) < m * (α.1 1 + d 1) + 10 * m * (α.1 0 + d 0 + 1) / exp B.ξ + 2 * γ / exp (B.ξ / 2) * ⟪α.2, η⟫ + ε)
    (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      have : 0 ≤ m * (α.1 0 + d 0 + 1) / exp B.ξ := by positivity
      linear_combination e + 8 * this))) (eventually_mem_nhdsWithin (a := 0) (s := .Ioi 0))).exists
  have := mul_pos g δ0
  obtain ⟨ι, _, U, c, θ, n, total, side, η', near, sum⟩ := exists_weights (m := m + 2 * γ * δ) h s g (by linarith) δ0
  choose u c0 n using n
  refine ⟨ι, _, U, c, u, c0, fun Λ => (side Λ).trans_lt' (by linarith), fun Λ Λ0 => ?_⟩
  have := eventually_all.2 fun i => eventually_hull_le (d := d) B.sides_pos (u i) x ap (n i)
    (by simp [Fin.forall_fin_two, exp_neg]; exact ⟨by linarith, by linear_combination d₁⟩) Λ0.le δ0
  simp only [Near.fine, eventually_curry_iff] at this
  refine this.mono fun _ h => h.mono fun _ h => h.mono fun _ h => ?_
  choose W w h using h
  obtain ⟨τ, h, t⟩ := ((eventually_all.2 h).and eventually_mem_nhdsWithin).exists
  refine ⟨W, w, τ, t, fun t l => (eventually_all.2 (h · t l)).mono fun k h => ?_⟩
  have := ((real_inner_le_norm α.2 (η' - η)).trans (mul_le_mul_of_nonneg_left (norm_sub_rev η η' ▸ near) (norm_nonneg _)))
  rw [inner_sub_right] at this
  trans ∑ i, (c i * (2 - volume.real (U i)) * (α.1 1 + d 1 + 2 * (α.1 0 + d 0 + 1) / exp B.ξ + δ) - 2 * ⟪α.2, c i • (θ i).2⟫)
  · refine sum_le_sum fun i _ => ?_
    have := c0 i
    rw [inner_smul_right]
    linear_combination c i * (h i + area_le (n i) (u i) p + δ * (measureReal_le_one (μ := volume) (s := U i)))
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← inner_sum, total, sum, inner_smul_right]
  linear_combination small.le + 2 * γ / exp (B.ξ / 2) * this

end RankTwoForms.Same.Twist
