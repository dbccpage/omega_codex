import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation

open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace EigenvalueSpread
variable {l : ℕ} [Fact l.Prime]

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have h := PadicAlgCl.valuation_coe l (l : Ql l)
  rw [PadicAlgCl.valuation_p] at h
  rw [← h]
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ hl

theorem norm_eq_near (a b : Ql l) (ε : ℝ) (h1 : ‖a - b‖ ≤ ε) (h2 : ε < ‖b‖) : ‖a‖ = ‖b‖ := by
  have hne : ‖b‖ ≠ ‖a - b‖ := by intro h; linarith
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [add_sub_cancel] at this
  rw [this, max_eq_left (by linarith)]

end EigenvalueSpread
end FramedDeformation

theorem Classicality.eigenvalue_spread_of_nonzero_values (hz : Classicality.RefinedPointStatements.ApZ) : Classicality.InteriorCohomologyKernel.SpreadNz := by
  unfold Classicality.InteriorCohomologyKernel.SpreadNz
  intro hSid
  unfold Classicality.T.ForallBoundedGaloisData Classicality.T.AllF
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hD
  obtain ⟨-, -, hz0⟩ := hz l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨hM, hη, hmono, -, -⟩ := hD
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨k₀, hk₀⟩ := FramedDeformation.UniformiserEmbeddings₂.key F.Lc F.v₀ (l ^ 𝒢.f) (pow_ne_zero _ hl0)
    (fun e i => Classicality.wtU F.Lc.pl o Z.β IwahoriModel.Rank.r e i) (fun e i => Classicality.wtU F.Lc.pl o Z.η 0 e i) M hM s hmono.injective
    (fun e he => hη e he) (F.yU Φ.pointOnThirdRing) (fun i _ => hz0 i)
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i : Fin (2 * IwahoriModel.Rank.r + 1), ‖(l : Ql l)‖ ^ N < ‖F.yU Φ.pointOnThirdRing i.val‖ := by
    rw [eventually_all]
    intro i
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) FramedDeformation.EigenvalueSpread.norm_l_lt).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (hz0 i.val)))
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨N, k₀, fun k hk y hy hyN => ?_⟩
  have hnorm : ∀ i ≤ 2 * IwahoriModel.Rank.r, ‖F.yU y i‖ = ‖F.yU Φ.pointOnThirdRing i‖ := by
    intro i hi
    have hlt : i < 2 * IwahoriModel.Rank.r + 1 := by omega
    have h2 := hN ⟨i, hlt⟩
    unfold Classicality.UnitaryHeckeFrame.yU at h2 ⊢
    simp only [dif_pos hlt] at h2 ⊢
    exact FramedDeformation.EigenvalueSpread.norm_eq_near (y fun _ => MvPolynomial.X (.inr ⟨i, hlt⟩))
      (Φ.pointOnThirdRing fun _ => MvPolynomial.X (.inr ⟨i, hlt⟩)) _ (hyN fun _ => MvPolynomial.X (.inr ⟨i, hlt⟩)) h2
  exact hk₀ k hk (F.yU y) hnorm
