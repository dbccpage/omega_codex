import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ThetaNullFractionField
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ThetaNullRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix
open SiegelFamily (sym siegel)

theorem exists_adjoin_eval {A ι : Type} [CommRing A] [Algebra ℂ A] (t : ι → A) (q : MvPolynomial ι ℂ) :
    ∃ c : Algebra.adjoin ℂ (Set.range t), ∀ φ : A →ₐ[ℂ] ℂ, φ c.1 = q.eval fun i => φ (t i) :=
  ⟨⟨MvPolynomial.aeval t q, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩⟩,
    fun φ => MvPolynomial.comp_aeval_apply t φ q⟩

namespace Sys
variable {g : ℕ} {D : Datum g} (S : Sys D) (η₀ : HomologyBasisIndex g → Fin 2)

theorem degreeA (hg : StGeneral) (hq : StQuasi) (hi : ThetaNullImmersion) (x₀ : S.U η₀) : ∃ C : ℕ, ∀ f : S.A η₀, (∀ γ, S.thetaNullRingAction η₀ γ f = f) →
    ∃ p : Polynomial (Algebra.adjoin ℂ (Set.range (S.t η₀))), p ≠ 0 ∧ p.natDegree ≤ C ∧ Polynomial.aeval f p = 0 := by
  obtain ⟨C, hC⟩ := S.degree
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨e, G, hG, h⟩ := S.exists_num η₀ hq f.2
  have hf' (γ) (x : S.U η₀) : f.1 (S.mv η₀ γ x) = f.1 x := by
    have := congrFun (congrArg Subtype.val (hf γ⁻¹)) x
    rwa [show (S.thetaNullRingAction η₀ γ⁻¹ f).1 x = f.1 (S.mv η₀ γ⁻¹⁻¹ x) from rfl, inv_inv] at this
  have hmove (γ) (z) (hz : z ∈ S.B) : G (S.act γ z) = S.c γ z ^ e * G z := by
    obtain ⟨η, hη⟩ := (hi g D S.toChart).1 _ (S.mem_siegel hz)
    have a1 := S.analyticOnNhd_thetaNull₂ hq (half η)
    have := S.zero_of_zero η₀ hg hq x₀
      (G := fun x => G (S.act γ x) * th (S.κ x) (half η) ^ e - th (S.κ (S.act γ x)) (half η) ^ e * G x)
      (((hG.comp (S.an γ) (S.maps γ)).mul (a1.pow e)).sub (((a1.comp (S.an γ) (S.maps γ)).pow e).mul hG))
      (fun x => by
        have h1 : G (S.act γ x.1) = f.1 (S.mv η₀ γ x) * th (S.κ (S.act γ x.1)) (half η₀) ^ e := h (S.mv η₀ γ x)
        simp only [h1, h x, hf', S.null γ _ _ x.2.1]; ring) z hz
    simp only [S.null γ _ _ hz] at this
    refine mul_right_cancel₀ (pow_ne_zero e hη) ?_
    rw [sub_eq_zero.1 this]; ring
  obtain ⟨k, q, hk, ⟨i₀, z, hz, hne⟩, hrel⟩ := hC e G (fun x => th (S.κ x) (half η₀) ^ e) hG ((S.analyticOnNhd_thetaNull₂ hq _).pow e)
    fun γ z hz => ⟨hmove γ z hz, by simp only [S.null γ _ _ hz, mul_pow]⟩
  choose c h1 using fun i => exists_adjoin_eval (S.t η₀) (q i)
  have hc (i) (x : S.U η₀) : (q i).eval (fun η => th (S.κ x.1) (half η)) = th (S.κ x.1) (half η₀) ^ k * S.ev η₀ x (c i).1 := by
    rw [h1, ← eval_homogeneous (hk i)]
    congr 2
    funext η
    exact (mul_div_cancel₀ _ x.2.2).symm
  refine ⟨∑ i : Fin (C + 1), Polynomial.monomial i (c i), fun h0 => hne ?_, ?_, ?_⟩
  · have h1 : c i₀ = 0 := by
      simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (fun p => Polynomial.coeff p i₀) h0
    refine S.zero_of_zero η₀ hg hq x₀ (G := fun x => (q i₀).eval fun η => th (S.κ x) (half η)) ?_ (fun x => ?_) z hz
    · exact AnalyticOnNhd.aeval_mvPolynomial (f := fun x η => th (S.κ x) (half η)) (fun η => S.analyticOnNhd_thetaNull₂ hq _) (q i₀)
    · simp only [hc, h1, ZeroMemClass.coe_zero, map_zero, mul_zero]
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · refine S.ev_ext η₀ fun x => ?_
    refine mul_left_cancel₀ (pow_ne_zero (k + e * C) x.2.2) ?_
    rw [map_zero, mul_zero]
    refine Eq.trans ?_ (hrel _ x.2.1)
    simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 i.2)
    rw [hc, h x, show C - i = m by omega, show k + e * C = k + e * i + e * m by rw [add_assoc, ← mul_add, ← hm]]
    change _ * (S.ev η₀ x (c i).1 * f.1 x ^ (i : ℕ)) = _
    ring

def LevelFourThetaQuotient (hc : StComb) (a : DyadicVector g) (c : Fin g → Fin 4) : S.A η₀ :=
  ⟨fun x => (th (S.κ x.1) (half η₀))⁻¹ * P (S.κ x.1) (vec ℝ a) c, by
    obtain ⟨k, hk⟩ := (hc g).1 (vec ℝ a) c
    have : (fun x : S.U η₀ => (th (S.κ x.1) (half η₀))⁻¹ * P (S.κ x.1) (vec ℝ a) c) =
        ∑ η, k η • S.y η₀ (2 • vec ℝ (a.1, a.2) + half η) := funext fun x => by
      rw [hk _ (S.mem_siegel x.2.1), Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [y, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact Subalgebra.sum_mem _ fun η _ => Subalgebra.smul_mem _ (by rw [two_vec]; exact S.y_mem η₀ _ _) _⟩

end Sys

theorem stFld (hg : StGeneral) (hq : StQuasi) (hc : StComb) (h4 : StFour) (hi : ThetaNullImmersion) (hs : StStable) : StFld := by
  intro g D S
  obtain ⟨η₀, h₀⟩ := (hi g D S.toChart).1 _ D.mem
  obtain ⟨z, hz, hz'⟩ := S.bij.surjOn (hs g D).1
  let x₀ : S.U η₀ := ⟨z, hz, by rwa [hz']⟩
  refine fld_of_ring D (S.A η₀) (S.thetaNullRingAction η₀) (S.LevelFourThetaQuotient η₀ hc) (S.t η₀) (fun γ η => Subtype.ext (S.pull_half η₀ γ η))
    (S.integral η₀ hq h4) (fun γ j a c => Subtype.ext ((S.thetaNullRingAction_val η₀ γ _).trans (S.pull_eq η₀ fun x => ?_)))
    ⟨S.ev η₀ x₀, _, inv_ne_zero x₀.2.2, fun a c => by rw [← hz']; rfl⟩ (fun T hT => ?_) (S.degreeA η₀ hg hq hi x₀)
  · change (th (S.κ (S.act γ x.1)) _)⁻¹ * P (S.κ (S.act γ x.1)) _ c = (th (S.κ x.1) (half η₀))⁻¹ * P (S.κ x.1) (vec ℝ (j, a)) c
    have h1 := S.ne γ _ x.2.1
    rw [← intMat_vec, S.moveP γ _ _ x.2.1, S.null γ _ _ x.2.1, Pi.smul_apply, smul_eq_mul, mul_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ h1, one_mul]
  · have := hT.to_subtype
    choose e G hG h using fun r : T => S.exists_num η₀ hq r.1.2
    obtain ⟨x, hx⟩ := S.exists_general η₀ hg hq x₀ G hG
    refine ⟨_, S.mem_siegel x.2.1, S.ev η₀ x, _, inv_ne_zero x.2.2, fun a c => rfl, fun r hr h0 => Subtype.ext (funext fun w => ?_)⟩
    have h1 := hx ⟨r, hr⟩ (by rw [h, show r.1 x = 0 from h0, zero_mul]) _ w.2.1
    rw [h] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ w.2.2)

end AbelianMotives.ClassicalResults₂.HalfTwist₂
