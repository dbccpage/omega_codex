import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaTuplesWeilPairing
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.OsgoodLemma

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex FrameAux
open AppellHumbert₂ (E Period lat Theta Principal fac)
open AppellHumbert₂.CountAux (fac_eq)
open SiegelFamily (Frame)
open SiegelFamily.Lift (same_symm same_trans)
open scoped Real

variable {g n d : ℕ}

namespace MovedAux
open Filter Topology SiegelFamily.Lift

theorem exists_linear (F : Frame g n d) (Ω : Period g) {P : E g → Fin (n + 1) → ℂ} (hP : ∀ i, Differentiable ℂ fun z => P z i)
    (hper : ∀ a z, Same (P (z + lat Ω a)) (P z)) (h : ∀ z, ∃ w, Same (P z) (F.θ w)) (h0 : Same (P 0) (F.θ 0)) :
    ∃ L : E g →L[ℂ] E g, ∀ z, Same (P z) (F.θ (L z)) := by
  have hPa (z) : AnalyticAt ℂ P z :=
    AnalyticAt.pi fun i => AppellHumbert₂.osgood g Set.univ _ isOpen_univ (hP i).differentiableOn z trivial
  choose φ hφ using fun z => exists_isLift AppellHumbert₂.osgood (hPa z) h
  set D := fun z => fderiv ℂ (φ z) z with hD
  have hDd : Differentiable ℂ D := fun z => by
    have h1 : D =ᶠ[𝓝 z] fderiv ℂ (φ z) := by
      filter_upwards [(hφ z).eventually] with y hy
      exact (hφ y).fderiv_eq hy
    exact (hφ z).1.fderiv.differentiableAt.congr_of_eventuallyEq h1
  have hDp (a : HomologyBasisIndex g → ℤ) (z) : D (z + lat Ω a) = D z := by
    have h1 := ((hφ _).translate (hper a)).fderiv_eq (hφ z)
    rwa [fderiv_comp_add_right] at h1
  obtain ⟨M, hM⟩ := AppellHumbert₂.Basics.bounded Ω (fun v => ‖D v‖) hDd.continuous.norm fun a v => by rw [hDp]
  have hb : Bornology.IsBounded (Set.range D) := isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩
  exact ⟨D 0, same_of_fderiv (D 0) (fun z => ⟨_, hφ z⟩)
    (fun z ψ hψ => (hψ.fderiv_eq (hφ z)).trans (hDd.apply_eq_apply_of_bounded hb z 0)) h0⟩

theorem norm_le (Ω : Period g) (hd : 0 < d) (A B : E g →L[ℂ] E g) {r : E g → ℂ} (hr : Differentiable ℂ r) (h0 : r 0 ≠ 0)
    (h : ∀ a z, ‖r (z + lat Ω a)‖ * ‖fac ((d : ℂ) • 1) (B (lat Ω a)) (B z)‖ = ‖fac ((d : ℂ) • 1) (A (lat Ω a)) (A z)‖ * ‖r z‖)
    (v : E g) : ‖B v‖ ≤ ‖A v‖ := by
  obtain ⟨T, hT⟩ : ∃ T : E g →L[ℂ] E g, ∀ x y, inner ℂ x (T y) = d * (inner ℂ (A x) (A y) - inner ℂ (B x) (B y)) :=
    ⟨(d : ℂ) • (A.adjoint ∘L A - B.adjoint ∘L B), fun x y => by
      simp [ContinuousLinearMap.adjoint_inner_right]⟩
  have h1 := AppellHumbert₂.positive g Ω T r (fun x y => by
      rw [← inner_conj_symm, hT, hT, map_mul, map_sub, inner_conj_symm, inner_conj_symm, map_natCast])
    hr (Function.ne_iff.2 ⟨0, h0⟩) (fun a z => by
      refine mul_right_cancel₀ (norm_ne_zero_iff.2 (fac_ne (d := d) (B (lat Ω a)) (B z))) ?_
      rw [h, norm_mul, mul_right_comm, ← norm_mul (fac T _ _)]
      congr 2
      rw [fac_eq, fac_eq, fac, hT, hT, ← exp_add]
      congr 1
      ring) v
  have h2 (x : E g) : (inner ℂ x x : ℂ) = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [hT, h2, h2] at h1
  norm_cast at h1
  have h3 := nonneg_of_mul_nonneg_right h1 (Nat.cast_pos.2 hd)
  exact (abs_le_of_sq_le_sq' (sub_nonneg.1 h3) (norm_nonneg _)).2

end MovedAux
open MovedAux

theorem lMoved : LMoved := by
  intro g n d F F' y γ hd _ hm
  have A := ((auto F).translate y).mulVec γ
  have hne (w) : γ *ᵥ F.θ w ≠ 0 := (hm.1 w).choose_spec.1
  have s (w) : Same (γ *ᵥ F.θ (y + w)) (γ *ᵥ translate d y F.θ w) := by
    rw [add_comm y]
    exact same_mulVec ⟨hne _, 1, (one_smul _ _).symm⟩ (same_symm (same_translate F y w))
  have hper (a z) : Same (γ *ᵥ translate d y F.θ (z + lat F.Ω a)) (γ *ᵥ translate d y F.θ z) :=
    ⟨(same_symm (s _)).1, _, A.shift a z⟩
  obtain ⟨L, hL⟩ := exists_linear F' F.Ω A.diff hper
    (fun z => (hm.1 (y + z)).imp fun _ h => same_trans (same_symm (s z)) h)
    (same_trans (same_symm (s 0)) (by rw [add_zero]; exact hm.2))
  have hint (a) : ∃ t, L (lat F.Ω a) = lat F'.Ω t := by
    have h1 := (SiegelFamily.Lift.same_iff F' _ _).1 (same_trans (same_symm (hL _)) (same_trans (hper a 0) (hL 0)))
    rw [map_zero, sub_zero, zero_add] at h1
    choose t ht using h1
    exact ⟨t, by rw [lat, lat, ← funext ht]; exact (F'.Ω.apply_symm_apply _).symm⟩
  choose t ht using hint
  obtain ⟨r, hr, h0, hz⟩ := exists_ratio (Q := fun z => F'.θ (L z)) A.diff (fun i => ((auto F').diff i).comp L.differentiable) hL
  have key (a z) : ‖r (z + lat F.Ω a)‖ * ‖fac ((d : ℂ) • 1) (L (lat F.Ω a)) (L z)‖ = ‖fac ((d : ℂ) • 1) (lat F.Ω a) z‖ * ‖r z‖ := by
    have h1 := A.shift a z
    rw [hz, hz z, map_add, ht, (auto F').shift, smul_smul, smul_smul, ← ht] at h1
    have h2 := congrArg (‖·‖) (smul_left_injective ℂ (F'.ne _) h1)
    simpa only [norm_mul, norm_pow, norm_expRiemannForm, F.norm, F'.norm, one_pow, one_mul] using h2
  have hn (v) : ‖L v‖ = ‖v‖ := le_antisymm (norm_le F.Ω hd 1 L hr (h0 0) key v)
    (norm_le F.Ω hd L 1 (r := fun z => (r z)⁻¹) (hr.inv h0) (inv_ne_zero (h0 0)) (fun a z => by
      have h1 := norm_ne_zero_iff.2 (h0 z)
      have h2 := norm_ne_zero_iff.2 (h0 (z + lat F.Ω a))
      rw [norm_inv, norm_inv, inv_mul_eq_iff_eq_mul₀ h2, ← mul_assoc, key, mul_inv_cancel_right₀ h1]
      rfl) v)
  let L' : E g →ₗᵢ[ℂ] E g := ⟨L.toLinearMap, hn⟩
  let f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ := Matrix.of fun i k => t (Pi.single k 1) i
  have hf (a) : L (F.Ω a) = F'.Ω (intMat ℝ f *ᵥ a) := by
    have : (L.toLinearMap.restrictScalars ℝ) ∘ₗ F.Ω.toLinearMap = F'.Ω.toLinearMap ∘ₗ (intMat ℝ f).mulVecLin :=
      (Pi.basisFun ℝ (HomologyBasisIndex g)).ext fun k => by
        have h : (fun j => ((Pi.single k 1 : HomologyBasisIndex g → ℤ) j : ℝ)) = Pi.single k 1 := by
          funext j
          simp [Pi.single_apply]
        have h1 := ht (Pi.single k 1)
        rw [lat, h] at h1
        rw [Pi.basisFun_apply]
        refine h1.trans (congrArg F'.Ω ?_)
        rw [mulVecLin_apply, mulVec_single_one]
        rfl
    exact LinearMap.congr_fun this a
  refine ⟨L'.toLinearIsometryEquiv rfl, f, ?_, hf, fun w => same_trans (s w) (hL w)⟩
  obtain ⟨ψ, hdet, hψ⟩ := F.principal
  obtain ⟨ψ', -, hψ'⟩ := F'.principal
  have h1 (a b) : a ⬝ᵥ intMat ℝ ψ *ᵥ b = a ⬝ᵥ intMat ℝ (fᵀ * ψ' * f) *ᵥ b := by
    have e1 : intMat ℝ (fᵀ * ψ' * f) = (intMat ℝ f)ᵀ * intMat ℝ ψ' * intMat ℝ f := by
      ext i j
      simp [Matrix.mul_apply]
    rw [e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a (intMat ℝ f)ᵀ, vecMul_transpose, ← hψ, ← hψ', ← hf, ← hf]
    exact congrArg _ (L'.inner_map_map _ _).symm
  have h2 : ψ = fᵀ * ψ' * f := by
    ext k l
    simpa using h1 (Pi.single k 1) (Pi.single l 1)
  rw [h2, det_mul] at hdet
  exact (isUnit_iff_isUnit_det f).2 (isUnit_of_mul_isUnit_right (hdet ▸ isUnit_one))

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
