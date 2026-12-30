import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.NewtonOperatorOrders
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset MeasureTheory
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {w w' : ℤ} {f g : Flat n → ℂ} {Ω : Type} [MeasurableSpace Ω]

def Spin (w : ℤ) (f : Flat n → ℂ) : Prop := ∀ u : ℂ, ‖u‖ = 1 → ∀ v, f (u • v) = u ^ w * f v

theorem Spin.mul (a : Spin w f) (b : Spin w' g) : Spin (w + w') fun v => f v * g v := fun u o v => by
  simp only [a u o, b u o, zpow_add₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))]; ring

theorem Spin.neg (a : Spin w f) : Spin w (-f ·) := fun u o v => by simp [a u o]

theorem Spin.div (a : Spin w f) (c : ℂ) : Spin w (f · / c) := fun u o v => by simp [a u o, mul_div_assoc]

theorem Spin.coord (e : Bool) (a) : Spin (if e then -1 else 1) fun v : Flat n => tw e (v a) := fun u o v => by
  cases e <;> simp [Complex.inv_eq_conj o]

structure BumpWithPhaseWeight (n : ℕ) extends Bump n where
  w : ℤ
  spin : Spin w toFun

instance : Coe (BumpWithPhaseWeight n) (Bump n) := ⟨BumpWithPhaseWeight.toBump⟩

theorem round_eq {κ : Kernel n Ω} (r : κ.IsRound) {u : ℂ} (o : ‖u‖ = 1) (c : Continuous f) : ∫ a, κ.φ a * f (u • κ.pos a) ∂κ.μ = ∫ a, κ.φ a * f (κ.pos a) ∂κ.μ := by
  have := r (fun _ => u) (fun _ => o) (fun v => f v • 1) (by fun_prop)
  simp only [smul_smul, integral_smul_const] at this
  simpa using! congrFun this ∅

theorem spin_of_round {φ : Bump n} (r : φ.kernel.IsRound) : Spin 0 φ := fun u o v => by
  let t := rotation ⟨u, by simpa [Submonoid.unitSphere] using o⟩
  have m : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Period n => t.toHomeomorph.toMeasurableEquiv) := volume_preserving_pi fun _ => t.measurePreserving
  have c := φ.smooth.continuous
  have d : Continuous fun v => φ (u • v) := by fun_prop
  rw [zpow_zero, one_mul]
  refine congrFun ((d.ae_eq_iff_eq volume c).1 (ae_eq_of_integral_contDiff_smul_eq d.locallyIntegrable c.locallyIntegrable fun g s _ => ?_)) v
  have := (m.integral_comp' fun v => φ v * g (u⁻¹ • v)).trans (round_eq (f := fun v => g (u⁻¹ • v)) r o (by have := s.continuous; fun_prop)).symm
  change ∫ v, φ (u • v) * g (u⁻¹ • u • v) = ∫ v, φ v * g (u⁻¹ • u • v) at this
  simpa [inv_smul_smul₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero)), mul_comm] using this

theorem exists_conv (k : Kernel n Ω) (φ : Bump n) : ∃ ψ : Bump n, (∀ u, ψ u = ∫ a, k.φ a • φ (u - k.pos a) ∂k.μ) ∧ ∀ R,
    conv k R * mollify φ R = mollify ψ R ∧ mollify φ R * conv k R = mollify ψ R := by
  obtain ⟨r, b⟩ := k.bounded; obtain ⟨s, c⟩ := φ.bounded
  have p := φ.smooth
  have t {r w u} (a : ‖w‖ ≤ r) (z : φ (u - w) ≠ 0) : ‖u‖ ≤ r + s := by linarith [c _ z, norm_sub_norm_le u w]
  refine ⟨⟨fun u => ∫ a, k.φ a • φ (u - k.pos a) ∂k.μ, contDiff_iff_contDiffAt.2 fun u =>
    k.contDiffAt_integral (F := fun z : Flat n × Flat n => φ (z.1 - z.2)) isOpen_univ
      (fun _ _ => (p.comp (by fun_prop)).contDiffAt) trivial,
    compact_of_bounded (r + s) fun u h => integral_eq_zero_of_ae (.of_forall fun a => ?_)⟩, fun _ => rfl, fun R => ?_⟩
  · by_contra z
    exact h.not_ge (t (b a (left_ne_zero_of_mul z)) (right_ne_zero_of_mul z))
  have q := p.continuous
  suffices h : _ ∧ mollify φ R * conv k R = conv k R * mollify φ R from ⟨h.1, h.2.trans h.1⟩
  constructor <;> refine FormOperator.ext fun W x hx => ?_ <;> have f := (contDiff_along W R hx).continuous <;>
    simp only [Module.End.mul_apply, conv_apply _ _ _ hx, mollify_apply _ _ _ hx, shift_shift, ← smul_add,
      conv_apply _ _ _ ((shift_mem _ x).2 hx), mollify_apply _ _ _ ((shift_mem _ x).2 hx)]
  · convert k.swap (H := fun z => φ (z.2 - z.1) • W (shift (R • z.2) x))
      ((q.comp (by fun_prop)).smul (f.comp continuous_snd))
      fun r => ⟨r + s, fun w u a z => t a (left_ne_zero_of_smul z)⟩ using 3 with a u
    · symm; rw [← integral_add_left_eq_self _ (k.pos a)]; simp only [add_sub_cancel_left]
    · simp only [← integral_smul_const, smul_assoc]
  · symm
    convert k.swap (H := fun z => φ z.2 • W (shift (R • (z.1 + z.2)) x))
      ((q.comp continuous_snd).smul (f.comp continuous_add))
      fun r => ⟨s, fun w u _ z => c _ (left_ne_zero_of_smul z)⟩ using 3 with u
    simp only [← integral_smul, smul_comm (φ u), add_comm u]

namespace BumpWithPhaseWeight

variable (φ : BumpWithPhaseWeight n) {κ : Kernel n Ω}

theorem conv_weight (r : κ.IsRound) (c : Continuous f) (s : Spin w f) : ∃ ψ : BumpWithPhaseWeight n, ∀ R,
    conv (κ.weight c) R * mollify φ R = mollify ψ R ∧ mollify φ R * conv (κ.weight c) R = mollify ψ R := by
  obtain ⟨ψ, e, h⟩ := exists_conv (κ.weight c) φ
  refine ⟨⟨ψ, w + φ.w, fun u o v => ?_⟩, h⟩
  have this (v) : ψ v = ∫ a, κ.φ a * (f (κ.pos a) * φ.1 (v - κ.pos a)) ∂κ.μ := (e v).trans (by simp only [Kernel.weight, smul_eq_mul]; congr; ext; ring)
  rw [this, this, ← round_eq (f := fun a => f a * φ.1 (u • v - a)) r o (by have := φ.smooth.continuous; fun_prop), ← integral_const_mul]
  simp only [← smul_sub, s u o, φ.spin u o, zpow_add₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))]; congr; ext; ring

protected theorem conv (r : κ.IsRound) : ∃ ψ : BumpWithPhaseWeight n, ∀ R, conv κ R * mollify φ R = mollify ψ R ∧ mollify φ R * conv κ R = mollify ψ R := by
  simpa [Kernel.weight] using φ.conv_weight (w := 0) r (continuous_const (y := 1)) (by simp [Spin])

theorem dilate {c : ℝ} (h : c ≠ 0) : ∃ ψ : BumpWithPhaseWeight n, ∀ R, mollify φ.1 (c * R) = mollify ψ R := by
  refine ⟨⟨⟨fun v => (|(c ^ Module.finrank ℝ (Flat n))⁻¹| : ℝ) * φ.1 (c⁻¹ • v),
    contDiff_const.mul (φ.smooth.comp (by fun_prop)), (φ.compact.comp_smul (inv_ne_zero h)).mul_left⟩, φ.w,
    fun u o v => by simp only [smul_comm _ u, φ.spin u o]; ring⟩, fun R => FormOperator.ext fun W x hx => ?_⟩
  simp only [mollify_apply _ _ _ hx, mul_smul, Complex.coe_smul, integral_smul]
  rw [← Measure.integral_comp_smul]; simp only [inv_smul_smul₀ h, smul_comm c R]

end BumpWithPhaseWeight

end FormsAsCovers.Summit.Tempered.Leaf
