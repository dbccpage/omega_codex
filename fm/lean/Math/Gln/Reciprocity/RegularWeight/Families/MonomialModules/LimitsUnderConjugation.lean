import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationStable
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.NakayamaAtPrime
section

open scoped Matrix
open PadicHodge Matrix Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugationLimitPoints
variable {p : ℕ} [Fact p.Prime]

def cst {N : ℕ} (Q R : Matrix (Fin N) (Fin N) (Qp p)) : ℝ := ∑ a, ∑ b, ∑ d, ∑ c, ‖Q a c‖ * ‖R d b‖

theorem cst_nonneg {N : ℕ} (Q R : Matrix (Fin N) (Fin N) (Qp p)) : 0 ≤ cst Q R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem conj_bound {N : ℕ} (Q R X : Matrix (Fin N) (Fin N) (Qp p)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ c d, ‖X c d‖ ≤ ε) (a b : Fin N) : ‖(Q * X * R) a b‖ ≤ ε * cst Q R := by
  have h1 : ‖(Q * X * R) a b‖ ≤ ∑ d, (∑ c, ‖Q a c‖ * ε) * ‖R d b‖ := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul, Matrix.mul_apply]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)) (norm_nonneg _)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hX c d) (norm_nonneg _)
  have h2 : ∑ d, (∑ c, ‖Q a c‖ * ε) * ‖R d b‖ = ε * ∑ d, ∑ c, ‖Q a c‖ * ‖R d b‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have h3 : ∑ d, ∑ c, ‖Q a c‖ * ‖R d b‖ ≤ cst Q R := by
    have nn : ∀ a' b', 0 ≤ ∑ d, ∑ c, ‖Q a' c‖ * ‖R d b'‖ := fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun a' => ∑ b', ∑ d, ∑ c, ‖Q a' c‖ * ‖R d b'‖)
      (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b' => ∑ d, ∑ c, ‖Q a c‖ * ‖R d b'‖) (fun j _ => nn a j)
      (Finset.mem_univ b)
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hε)

theorem limitPoints_conj (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (m M N : ℕ)
    (ρ : Γ p → Matrix (Fin N) (Fin N) (Qp p)) (E' : PadicCoeffField p) (ρ' : Γ p → Matrix (Fin N) (Fin N) (OE E'))
    (P : GL (Fin N) (Qp p)) (w s : Γ p → Fin N → ℤ) (A : ℕ → Qp p)
    (hρ : ∀ h ∈ H, ρ h * P.val = P.val * (ρ' h).map (OE E').val) (hL : LimPts H f T π m M ρ w s A) :
    LimPts H f T π m M (fun h => (ρ' h).map (OE E').val) w s A := by
  obtain ⟨r, k, α, hk, hR, hc, hA⟩ := hL
  set K := cst (P⁻¹ : GL (Fin N) (Qp p)).val P.val
  have hK : 0 ≤ K := cst_nonneg _ _
  have key : ∀ g ∈ H, ∀ n, ((P⁻¹ * r n g * P⁻¹⁻¹ : GL (Fin N) (Qp p)).val) - (ρ' g).map (OE E').val =
      (P⁻¹ : GL (Fin N) (Qp p)).val * ((r n g).val - ρ g) * P.val := by
    intro g hg n
    have e : (P⁻¹ : GL (Fin N) (Qp p)).val * ρ g * P.val = (ρ' g).map (OE E').val := by
      rw [Matrix.mul_assoc, hρ g hg, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, e, inv_inv, Units.val_mul, Units.val_mul]
  have close : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g ∈ H, ∀ a b,
      ‖(P⁻¹ * r n g * P⁻¹⁻¹ : GL (Fin N) (Qp p)).val a b - (ρ' g).map (OE E').val a b‖ ≤ ε := by
    intro ε hε
    have hε' : 0 < ε / (K + 1) := div_pos hε (by linarith)
    filter_upwards [hc (ε / (K + 1)) hε'] with n hn g hg a b
    have := conj_bound (P⁻¹ : GL (Fin N) (Qp p)).val P.val ((r n g).val - ρ g) hε'.le
      (fun c d => hn g hg c d) a b
    rw [← key g hg n] at this
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (close 1 one_pos)
  refine ⟨fun n g => P⁻¹ * r (n + N₀) g * P⁻¹⁻¹, fun n => k (n + N₀), fun n => α (n + N₀),
    hk.comp (tendsto_add_atTop_nat N₀), fun n => ?_, fun ε hε => ?_,
    fun i hi => (hA i hi).comp (tendsto_add_atTop_nat N₀)⟩
  · refine refinedPointConjStable_holds p H f N _ _ (r (n + N₀)) P⁻¹ (hR _) fun g hg a b => ?_
    have h1 := hN₀ (n + N₀) (Nat.le_add_left _ _) g hg a b
    have h2 : ‖(ρ' g).map (OE E').val a b‖ ≤ 1 := ((ρ' g) a b).2.2
    have := IsUltrametricDist.norm_add_le_max
      ((P⁻¹ * r (n + N₀) g * P⁻¹⁻¹ : GL (Fin N) (Qp p)).val a b - (ρ' g).map (OE E').val a b)
      ((ρ' g).map (OE E').val a b)
    rw [sub_add_cancel] at this
    exact this.trans (max_le h1 h2)
  · exact (tendsto_add_atTop_nat N₀).eventually (close ε hε)

end ConjugationLimitPoints
end Classicality
end
end
section

namespace Classicality
namespace ConjugationLimitDoubleCoset

theorem dBsInvariantUnderSameK_holds : DBsInvariantUnderSameK := by
  intro p _ E H m V δ δ' w hV hK hd
  have hh := PeriodModule.SameEmbeddingWeights.inv_mul_mem_of_sameEmbedding hV.op hK
  have := DoubleCosetInvariance.doubleCoset_mul_mem₂ hV hh hd
  rwa [mul_inv_cancel_left] at this

theorem limitPointsConjugation_holds : LimitPointsConjugation := fun _ _ H f T π m M N ρ E' ρ' P w s A hρ hL =>
  ConjugationLimitPoints.limitPoints_conj H f T π m M N ρ E' ρ' P w s A hρ hL

end ConjugationLimitDoubleCoset
end Classicality

end
