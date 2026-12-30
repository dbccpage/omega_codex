import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Ideals
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.GoodLevelData
import Gln.ZilberPink.Siegel.IdealDenominators.PerfectIdealDenominator

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix IntegralMatrixEigenvalues
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem effectiveIdealBound_holds (h1 : L1) (h3 : L3) (h5 : L5) : EffectiveIdealBound := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (SymplecticIndex g × SymplecticIndex g) + 4) * Fintype.card (SymplecticIndex g × SymplecticIndex g), SiegelEffective.step0 hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h𝔥 h𝔫 hle hid hperf hN
  obtain ⟨hcc, -, hQ, hdet, -⟩ := (h1 g).1 τ h𝔥.1
  obtain ⟨P, hP⟩ := exists_root _ hQ
  have hPd : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at hdet
    exact IsUnit.of_mul_eq_one_right _ hdet
  obtain ⟨st, b, I, hst⟩ := exists_inv P P⁻¹ (Matrix.mul_nonsing_inv P hPd) (Matrix.nonsing_inv_mul P hPd)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, Nor 𝔩 τ → ∀ x ∈ rs 𝔩, st x ∈ rs 𝔩 := by
    intro 𝔩 h𝔩 x hx
    have hsp : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (isSymplecticLie_on_rs h𝔩.2.1 x hx)
    have e : qf τ * st x = qf τ * (cx τ * x * cx τ) := by
      rw [hst, qf, Matrix.mul_neg, ← Matrix.mul_assoc, hsp, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (cx τ) x, Matrix.mul_assoc _ (cx τ), ← Matrix.mul_assoc (cx τ) (cx τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h𝔩).1 x hx
  obtain ⟨-, -, -, hv, -, hpr⟩ := h5 g 𝔥 τ h𝔥
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, hpr₀⟩ := h5 g 𝔫 τ h𝔫
  obtain ⟨v, hv⟩ := (hv N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, e3, -⟩ := hpr N v hv
  obtain ⟨p1, p2, p3, -⟩ := hpr₀ N₀ v₀ hv₀
  have he : IsScaledTraceProjector (rs 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, e3⟩
  have hp₀ : IsScaledTraceProjector (rs 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, p3⟩
  have hN0 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : IsScaledTraceProjector (rs 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [ap_smul]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [ap_smul, hp₀.id x hx, smul_smul, inv_mul_cancel₀ hN0]
    · rw [ap_smul, ap_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, hDle, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h𝔥) (hstab 𝔫 h𝔫)
    (rs_le_of_forall_toR_mem _ fun A hA => toR_mem_rs_of_mem (hle hA)) (commutator_mem_rs_of_le_normalizer hid) (trace_mul_eq_zero_of_perfect_realSpan hperf)
  refine ⟨D, hDle.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, hB2⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_toQ]), fun Y hY => ?_⟩
  have h := hB2 _ (toR_mem_rs_of_mem hY)
  rw [← toR_toQ, ← toR_toQ, ← Rat.cast_natCast, ← toR_smul, ← toR_sub, ← toR_mul, toR_trace] at h
  exact_mod_cast h

end SiegelZilberPink
