import Gln.GaussianModel.AllRanks.LabelsAndSlopes.UnitMajorant
import Gln.GaussianModel.AllRanks.Chain.Blocks.Graph
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.GreenFunction

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Grand.𝔸 Grand.Entry Real MeasureTheory
open FormsAsCovers.Tube (ι)
open scoped SchwartzMap RealInnerProductSpace FourierTransform ContDiff
noncomputable section
variable {d : ℕ} {f g f' g' : Euc (Fin d) → ℝ} {F G : 𝓢(Euc (Fin d), ℝ)} {r : ℝ}
local notation "V" => Euc (Fin d)

structure IsPair (f g : V → ℝ) : Prop where
  schwartz : ∃ F : 𝓢(V, ℝ), ⇑F = f
  even (u) : f (-u) = f u
  eq (ξ) : ∫ u, cos (2 * π * ⟪ξ, u⟫) * f u = g ξ

theorem integrable_cos (F : 𝓢(V, ℝ)) {a : V → ℝ} (h : Continuous a := by fun_prop) : Integrable fun u => cos (a u) * F u :=
  F.integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => abs_cos_le_one _)

theorem exists_shift (F : 𝓢(V, ℝ)) (a : V) : ∃ G : 𝓢(V, ℝ), ∀ u, G u = F (u + a) :=
  ⟨Schwartz.ofDecays _ fun k => ⟨_, (Schwartz.decays F k).translate (-a)⟩, by simp⟩

theorem integral_shifts (F : 𝓢(V, ℝ)) (a ξ : V) (s t : ℝ) : ∫ u, cos (2 * π * ⟪ξ, u⟫) * (s * F (u + a) + t * F (u - a)) =
    ∫ u, (s * cos (2 * π * ⟪ξ, u⟫ - 2 * π * ⟪ξ, a⟫) + t * cos (2 * π * ⟪ξ, u⟫ + 2 * π * ⟪ξ, a⟫)) * F u := by
  have i (a : V) : Integrable fun u => cos (2 * π * ⟪ξ, u⟫) * F (u + a) := by
    obtain ⟨G, e⟩ := exists_shift F a
    simp only [← e]; exact integrable_cos G
  have k (a : V) : ∫ u, cos (2 * π * ⟪ξ, u⟫) * F (u + a) = ∫ u, cos (2 * π * ⟪ξ, u⟫ - 2 * π * ⟪ξ, a⟫) * F u := by
    rw [← integral_sub_right_eq_self _ a]; simp [inner_sub_right, mul_sub]
  simp only [mul_add, add_mul, mul_left_comm (cos _), sub_eq_add_neg _ a, mul_assoc s, mul_assoc t]
  rw [integral_add ((i _).const_mul _) ((i _).const_mul _), integral_add ((integrable_cos F).const_mul _) ((integrable_cos F).const_mul _)]
  simp [integral_const_mul, k]

namespace IsPair

theorem congr (h : IsPair f g) (a : ∀ x, f x = f' x) (b : ∀ x, g x = g' x) : IsPair f' g' := funext a ▸ funext b ▸ h

theorem cosine_eq (h : IsPair f g) (ξ) : cosine f ((-2 * π) • innerSL ℝ ξ) = g ξ := by simp [← h.eq, cosine]

open Classical in
theorem mirror_apply (h : IsPair F g) (ξ) : Test.mirror (Test.cell F 0 1) ξ = if finite ξ ∈ lattice (Fin d) 1 then g (real ξ) else 0 := by
  rw [Label.mirror_cell_one h.even, h.cosine_eq]

theorem mirror (h : IsPair F G) : Test.mirror (Test.cell F 0 1) = Test.cell G 0 1 := by
  ext ξ; rw [h.mirror_apply, Test.cell_apply _ _ one_ne_zero, sub_zero]

protected theorem symm (h : IsPair f g) : IsPair g f := by
  obtain ⟨F, rfl⟩ := h.schwartz
  obtain ⟨G, rfl⟩ : ∃ G : 𝓢(V, ℝ), ⇑G = g := ⟨(Test.mirror (Test.cell F 0 1)).slice 0, by ext; simp [h.mirror_apply]⟩
  have k : IsPair G _ := ⟨⟨G, rfl⟩, by simp [← h.eq], fun _ => rfl⟩
  refine k.congr (fun _ => rfl) fun x => ?_
  have := k.mirror_apply (vec x 0)
  rw [← h.mirror, Label.mirror_mirror_cell h.even] at this
  simpa [Test.cell_apply] using this.symm

theorem integral_eq (h : IsPair f g) : ∫ u, f u = g 0 := by simp [← h.eq]

protected theorem zero : IsPair (fun _ : V => 0) fun _ => 0 := ⟨⟨0, rfl⟩, by simp, by simp⟩

protected theorem add (h : IsPair f g) (k : IsPair f' g') : IsPair (fun x => f x + f' x) fun x => g x + g' x := by
  obtain ⟨F, rfl⟩ := h.schwartz
  obtain ⟨G, rfl⟩ := k.schwartz
  exact ⟨⟨F + G, rfl⟩, by simp [h.even, k.even], fun ξ => by simp only [mul_add]; rw [integral_add (integrable_cos F) (integrable_cos G), h.eq, k.eq]⟩

protected theorem mul (h : IsPair f g) (c : ℝ) : IsPair (fun x => c * f x) fun x => c * g x := by
  obtain ⟨F, rfl⟩ := h.schwartz
  exact ⟨⟨c • F, rfl⟩, by simp [h.even], by simp [mul_left_comm _ c, integral_const_mul, h.eq]⟩

protected theorem sub (h : IsPair f g) (k : IsPair f' g') : IsPair (fun x => f x - f' x) fun x => g x - g' x :=
  (h.add (k.mul (-1))).congr (by grind) (by grind)

protected theorem sum {I : Type} (s : Finset I) {f g : I → V → ℝ} (h : ∀ i, IsPair (f i) (g i)) : IsPair (∑ i ∈ s, f i ·) (∑ i ∈ s, g i ·) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ k => simpa using (h i).add k

theorem shift (h : IsPair f g) (a : V) : IsPair (fun x => (f (x + a) + f (x - a)) / 2) fun x => cos (2 * π * ⟪x, a⟫) * g x := by
  obtain ⟨F, rfl⟩ := h.schwartz
  obtain ⟨A, p⟩ := exists_shift F a
  obtain ⟨B, q⟩ := exists_shift F (-a)
  refine ⟨⟨(2⁻¹ : ℝ) • (A + B), by ext; simp [p, q, sub_eq_add_neg]; ring⟩, fun u => ?_, fun ξ => ?_⟩
  · rw [← h.even (u + a), ← h.even (u - a), add_comm]; congr 3 <;> abel
  · rw [← h.eq, ← integral_const_mul]
    convert integral_shifts F a ξ 2⁻¹ 2⁻¹ using 3
    · ring
    · rw [cos_add, cos_sub]; ring

theorem isPair_cos_mul (h : IsPair f g) (a : V) : IsPair (fun x => cos (2 * π * ⟪x, a⟫) * f x) fun x => (g (x + a) + g (x - a)) / 2 := (h.symm.shift a).symm

theorem turn (h : IsPair f g) (O : V ≃ₗᵢ[ℝ] V) : IsPair (fun x => f (O x)) fun x => g (O x) := by
  obtain ⟨F, rfl⟩ := h.schwartz
  refine ⟨⟨subst O.toContinuousLinearEquiv F, rfl⟩, by simp [h.even], fun ξ => ?_⟩
  rw [← h.eq, eq_comm, ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]; simp

theorem dilate (h : IsPair f g) (p : 0 < r) : IsPair (fun x => f (r • x)) fun x => (r ^ d)⁻¹ * g (r⁻¹ • x) := by
  obtain ⟨F, rfl⟩ := h.schwartz
  refine ⟨⟨stretch r⁻¹ F, by ext; simp [stretch_apply, p.ne']⟩, by simp [h.even], fun ξ => ?_⟩
  have := Measure.integral_comp_smul_of_nonneg volume (fun u => cos (2 * π * ⟪r⁻¹ • ξ, u⟫) * F u) r (hR := p.le)
  rw [h.eq] at this
  simpa [inner_smul_left, inner_smul_right, p.ne'] using this

theorem prod (h : IsPair f g) (k : IsPair f' g') : IsPair (fun x => f' x * f x) fun ξ => ∫ a, g' a * ((g (ξ + a) + g (ξ - a)) / 2) := by
  obtain ⟨F, rfl⟩ := h.schwartz
  obtain ⟨A, rfl⟩ := k.schwartz
  obtain ⟨B, rfl⟩ := k.symm.schwartz
  refine ⟨⟨SchwartzMap.smulLeftCLM ℝ A F, by ext; simp [A.hasTemperateGrowth]⟩, by simp [h.even, k.even], fun ξ => ?_⟩
  simp only [← fun a => (h.isPair_cos_mul a).eq ξ, ← k.symm.eq, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr with a; congr with u; rw [real_inner_comm a u]; ring
  · refine (F.integrable.mul_prod B.integrable).norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ⟨u, a⟩ => ?_)
    simp only [Function.uncurry, norm_mul, norm_eq_abs]
    grw [abs_cos_le_one, abs_cos_le_one]; simp [mul_comm]

theorem summable (h : IsPair f g) : Summable fun v => f (ι v) := by
  obtain ⟨F, rfl⟩ := h.schwartz
  simpa [Test.cell_apply, FormsAsCovers.Tube.finite_diag_mem] using (FormsAsCovers.Tube.hasSum_diag (φ := Test.cell F 0 1) (by simp)).summable

theorem poisson (h : IsPair f g) : ∑' v, f (ι v) = ∑' v, g (ι v) := by
  obtain ⟨F, rfl⟩ := h.schwartz
  obtain ⟨G, rfl⟩ := h.symm.schwartz
  have := FormsAsCovers.Tube.tsum_mirror (Test.cell F 0 1)
  rw [h.mirror, Test.tsum_cell, Test.tsum_cell] at this
  exact this.symm

end IsPair

def gauss (x : V) : ℝ := exp (-π * ‖x‖ ^ 2)

theorem gauss_pos (x : V) : 0 < gauss x := exp_pos _

@[simp] theorem gauss_zero : gauss (0 : V) = 1 := by simp [gauss]

theorem isPair_gauss : IsPair (d := d) gauss gauss := by
  obtain ⟨F, e⟩ := Chain.Blocks.exists_gaussian (κ := Fin d) pi_pos
  have k : IsPair F _ := ⟨⟨F, rfl⟩, by simp [e], fun _ => rfl⟩
  refine k.congr e fun ξ => Complex.ofReal_injective ?_
  rw [← k.cosine_eq, ← fourier_eq_cosine F.integrable k.even]
  have := fourier_gaussian_innerProductSpace (b := π) pi_pos ξ
  simp only [e, gauss]; push_cast
  rw [this, div_self (by simp), Complex.one_cpow, one_mul]; congr 1; field_simp

end
end FormsAsCovers.Graph.GraphBandOrders
