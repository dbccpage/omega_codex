import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix Complex Filter Topology
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat)
open AppellHumbert₂ (E Period lat fac Herm Theta)
open ComplexMultiplication (Mx)
open SiegelFamily (Frame)
open scoped Real

namespace MovesAux
variable {g n d : ℕ}

lemma ratio_diff {ι : Type} {P Q : E g → ι → ℂ} {k : E g → ℂ} (hP : ∀ i, Differentiable ℂ fun w => P w i)
    (hQ : ∀ i, Differentiable ℂ fun w => Q w i) (h0 : ∀ w, P w ≠ 0) (h : ∀ w, Q w = k w • P w) : Differentiable ℂ k := fun z => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 z)
  have hi' : P z i ≠ 0 := hi
  refine ((hQ i z).mul ((hP i z).inv hi')).congr_of_eventuallyEq ?_
  filter_upwards [(hP i).continuous.continuousAt.eventually_ne hi'] with y hy
  simp only [Pi.mul_apply, Pi.inv_apply, h y, Pi.smul_apply, smul_eq_mul]
  rw [mul_inv_cancel_right₀ hy]

lemma trivial_of_ne {Ω : Period g} {T : E g →L[ℂ] E g} {u : (HomologyBasisIndex g → ℤ) → ℂ} {k : E g → ℂ} (hT : Herm T)
    (hu : ∀ a, ‖u a‖ = 1) (h : Theta Ω T u k) (hk : ∀ w, k w ≠ 0) : T = 0 ∧ (∀ a, u a = 1) ∧ ∀ w, k w = k 0 := by
  have hn : ∀ a v, ‖k (v + lat Ω a)‖ = ‖fac T (lat Ω a) v * k v‖ := fun a v => by
    rw [h.shift, mul_assoc, norm_mul, hu, one_mul]
  have p1 := AppellHumbert₂.positive g Ω T k hT h.diff (fun e => hk 0 (congrFun e 0)) hn
  have p2 := AppellHumbert₂.positive g Ω (-T) (fun w => (k w)⁻¹) (fun x y => by simp [hT x y]) (h.diff.inv hk)
    (fun e => inv_ne_zero (hk 0) (congrFun e 0)) fun a v => by
      have : fac (-T) (lat Ω a) v = (fac T (lat Ω a) v)⁻¹ := by
        rw [fac, fac, ← exp_neg]
        congr 1
        simp only [_root_.neg_apply, inner_neg_right]
        ring
      rw [this, ← mul_inv, norm_inv, norm_inv, hn]
  have hT0 : T = 0 := by
    have : (T : E g →ₗ[ℂ] E g) = 0 := by
      refine (inner_map_self_eq_zero _).1 fun x => ?_
      have a := p1 x
      have b := p2 x
      have c : (inner ℂ (T x) x : ℂ) = starRingEnd ℂ (inner ℂ (T x) x) := by rw [inner_conj_symm, hT]
      have c' := congrArg Complex.im c
      simp only [_root_.neg_apply, inner_neg_right, neg_re] at b
      rw [conj_im] at c'
      rw [← hT] at a b
      refine Complex.ext ?_ ?_
      · change (inner ℂ (T x) x : ℂ).re = 0
        linarith
      · change (inner ℂ (T x) x : ℂ).im = 0
        linarith
    exact ContinuousLinearMap.coe_injective this
  have f1 : ∀ x y, fac T x y = 1 := fun x y => by simp [fac, hT0]
  have c := AppellHumbert₂.liouville g Ω k h.diff fun a v => by rw [hn, f1, one_mul]
  refine ⟨hT0, fun a => ?_, fun w => c w 0⟩
  have := h.shift a 0
  rw [f1, mul_one, c _ 0] at this
  exact mul_right_cancel₀ (hk 0) (by rw [one_mul]; exact this.symm)

lemma shift (F : Frame g n d) (a : HomologyBasisIndex g → ℤ) (v : E g) :
    F.θ (v + lat F.Ω a) = (F.χ a * fac ((d : ℂ) • 1) (lat F.Ω a) v) • F.θ v :=
  funext fun i => (F.theta i).shift a v

lemma cast_mulVec (s : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) : (intMat ℝ s *ᵥ fun i => (a i : ℝ)) = fun i => ((s *ᵥ a) i : ℝ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

lemma χ_ne (F : Frame g n d) (a : HomologyBasisIndex g → ℤ) : F.χ a ≠ 0 := fun e => by simpa [e] using F.norm a

lemma core (F F' : Frame g n d) (hd : 0 < d) (L : E g →ₗ[ℂ] E g) (s : (HomologyBasisIndex g → ℤ) → HomologyBasisIndex g → ℤ) (γ : HomogeneousSquareMatrix n ℂ) (β : E g)
    (hL : ∀ a, L (lat F.Ω a) = lat F'.Ω (s a)) (h : ∀ w, Same (γ *ᵥ F.θ (w + β)) (F'.θ (L w))) :
    (∀ w, ‖L w‖ = ‖w‖) ∧ (∀ a, F'.χ (s a) = F.χ a * exp (2 * d * π * I * (inner ℂ (lat F.Ω a) β).im)) ∧
      ∃ C : ℂ, C ≠ 0 ∧ ∀ w, F'.θ (L w) = (C * exp (-(d * π * inner ℂ β w))) • γ *ᵥ F.θ (w + β) := by
  choose c hc using fun w => (h w).2
  have c0 : ∀ w, c w ≠ 0 := fun w e => (h w).1 (by rw [hc, e, zero_smul])
  let L' : E g →L[ℂ] E g := LinearMap.toContinuousLinearMap L
  have dc : Differentiable ℂ c := ratio_diff (P := fun w => F'.θ (L w)) (Q := fun w => γ *ᵥ F.θ (w + β))
    (fun i => (F'.theta i).diff.comp L'.differentiable)
    (fun i => by
      simp only [mulVec, dotProduct]
      exact Differentiable.fun_sum fun j _ => ((F.theta j).diff.comp (differentiable_id.add_const β)).const_mul (γ i j))
    (fun w => F'.ne _) hc
  let T : E g →L[ℂ] E g := (d : ℂ) • (1 - ContinuousLinearMap.adjoint L' ∘L L')
  have hT : ∀ x y, inner ℂ x (T y) = d * (inner ℂ x y - inner ℂ (L x) (L y)) := fun x y => by
    change inner ℂ x ((d : ℂ) • (y - ContinuousLinearMap.adjoint L' (L' y))) = _
    rw [inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have herm : Herm T := fun x y => by
    rw [← inner_conj_symm, hT, hT, map_mul, map_sub, inner_conj_symm, inner_conj_symm, map_natCast]
  have th : Theta F.Ω T (fun a => F.χ a * exp (2 * d * π * I * (inner ℂ (lat F.Ω a) β).im) * (F'.χ (s a))⁻¹)
      fun w => c w * exp (-(d * π * inner ℂ β w)) := by
    refine ⟨dc.mul (((innerSL ℂ β).differentiable.const_mul _).neg.cexp), fun a v => ?_⟩
    have e := hc (v + lat F.Ω a)
    rw [add_right_comm, shift, mulVec_smul, hc, map_add, hL, shift, smul_smul, smul_smul, ← hL] at e
    have e := smul_left_injective ℂ (F'.ne _) e
    have x0 := χ_ne F' (s a)
    have i1 : (inner ℂ (lat F.Ω a) β : ℂ) - inner ℂ β (lat F.Ω a) = 2 * I * (inner ℂ (lat F.Ω a) β).im := by
      rw [← inner_conj_symm β, sub_conj]
      push_cast
      ring
    have k : fac ((d : ℂ) • 1) (lat F.Ω a) (v + β) * exp (-(d * π * inner ℂ β (v + lat F.Ω a))) =
        exp (2 * d * π * I * (inner ℂ (lat F.Ω a) β).im) * fac T (lat F.Ω a) v * exp (-(d * π * inner ℂ β v)) *
          fac ((d : ℂ) • 1) (L (lat F.Ω a)) (L v) := by
      rw [AppellHumbert₂.CountAux.fac_eq, AppellHumbert₂.CountAux.fac_eq, fac, hT, hT, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
        inner_add_right, inner_add_right]
      congr 1
      linear_combination (π * d : ℂ) * i1
    have f0 : fac ((d : ℂ) • 1) (L (lat F.Ω a)) (L v) ≠ 0 := exp_ne_zero _
    refine mul_right_cancel₀ (mul_ne_zero x0 f0) ?_
    have xi := inv_mul_cancel₀ x0
    linear_combination (-exp (-(d * π * inner ℂ β (v + lat F.Ω a)))) * e + F.χ a * c v * k -
      F.χ a * c v * (exp (2 * d * π * I * (inner ℂ (lat F.Ω a) β).im) * fac T (lat F.Ω a) v *
        exp (-(d * π * inner ℂ β v)) * fac ((d : ℂ) • 1) (L (lat F.Ω a)) (L v)) * xi
  have k0 : ∀ w, c w * exp (-(d * π * inner ℂ β w)) ≠ 0 := fun w => mul_ne_zero (c0 w) (exp_ne_zero _)
  obtain ⟨t0, u1, kc⟩ := trivial_of_ne herm (fun a => by
    rw [norm_mul, norm_mul, norm_inv, F.norm, F'.norm, norm_exp]
    simp) th k0
  refine ⟨fun w => ?_, fun a => ?_, (c 0 * exp (-(d * π * inner ℂ β (0 : E g))))⁻¹, inv_ne_zero (k0 0), fun w => ?_⟩
  · have := hT w w
    rw [t0, _root_.zero_apply, inner_zero_right] at this
    have := sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hd.ne'))
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ w, this]
  · exact ((mul_inv_eq_one₀ (χ_ne F' (s a))).1 (u1 a)).symm
  · rw [hc, smul_smul, mul_assoc, mul_comm _ (c w), kc w, inv_mul_cancel₀ (k0 0), one_smul]

lemma same_of {ι : Type} [Fintype ι] {γ : Matrix ι ι ℂ} {P P' Q Q' : ι → ℂ} (h : Same (γ *ᵥ P) Q) (hP : Same P P')
    (hQ : Same Q Q') : Same (γ *ᵥ P') Q' := by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨p0, a, rfl⟩ := hP
  obtain ⟨-, b, rfl⟩ := hQ
  have a0 : a ≠ 0 := fun e => p0 (by rw [e, zero_smul])
  rw [mulVec_smul] at h0 hc
  refine ⟨fun e => h0 (by rw [e, smul_zero]), a⁻¹ * (c * b), ?_⟩
  rw [mul_smul, mul_smul, ← hc, inv_smul_smul₀ a0]

lemma same_symm {ι : Type} {P Q : ι → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨p0, a, rfl⟩ := h
  have a0 : a ≠ 0 := fun e => p0 (by rw [e, zero_smul])
  exact ⟨fun e => p0 (by rw [e, smul_zero]), a⁻¹, (inv_smul_smul₀ a0 Q).symm⟩

end MovesAux
open MovesAux

theorem fMoves : FMoves := by
  intro ℓ _ g X Φ z z' γ b s m
  obtain ⟨L, hL⟩ := m.linear
  obtain ⟨h1, h2, C, hC, h3⟩ := core (Φ.fr z) (Φ.fr z') (by norm_num) L (s *ᵥ ·) γ (X.period z b)
    (fun a => by rw [Φ.period, Φ.period, lat, lat, hL, cast_mulVec]) fun w => by
      obtain ⟨a, rfl⟩ := (X.period z).surjective w
      rw [← map_add, hL]
      exact same_of (m.same a) (Φ.theta _ _) (Φ.theta _ _)
  refine ⟨fun a => by rw [← hL, h1], fun a => ?_, C, hC, fun a => ?_⟩
  · rw [h2, Φ.period]
    congr 2
    push_cast
    ring
  · rw [← hL, h3, map_add]
    rfl

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
