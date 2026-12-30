import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.HermitianSplitting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.CongruenceIndex
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Transpose
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryAdelicProjection
open GroupProjectionGenerators
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem mem_prod {J : LocalLevelFamily E} (g : UUa E) : g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

theorem mem_cong {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} (γ : UUq E) :
    γ ∈ unitaryCongruenceSubgroup₂ S₀ J ↔ ∀ w ∈ S₀, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ) ∈ J w := by
  simp [unitaryCongruenceSubgroup₂, Subgroup.mem_iInf]

theorem mem_lev (Λ : Type) [CommRing Λ] {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} (g : UUa E) :
    g ∈ (unitaryLevelAwayFrom Λ S₀ J).K ↔ ∀ w ∉ S₀, unitaryLocalComponent w g ∈ J w := by
  show g ∈ unitaryProductLevel₂ _ ↔ _
  rw [mem_prod]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  split_ifs with hw
  · exact Subgroup.mem_top _
  · exact h w hw

variable {S₀ : Finset (Pl E)} (P : Prj (UUa E)) (he : ∀ g w, unitaryLocalComponent w (P.ep g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
include he

theorem cmpUU_cpl (g : UUa E) (w : Pl E) : unitaryLocalComponent w (P.complementaryProjection g) = if w ∈ S₀ then 1 else unitaryLocalComponent w g := by
  rw [Prj.cpl_eq_inv_ep_mul, map_mul, map_inv, he]; split_ifs <;> simp

variable (Λ : Type) [CommRing Λ] {J J' : LocalLevelFamily E}

theorem cpl_mem_levU (hle : ∀ w, J' w ≤ J w) : ∀ k ∈ unitaryProductLevel₂ J', P.complementaryProjection k ∈ (unitaryLevelAwayFrom Λ S₀ J).K := by
  intro k hk; rw [mem_lev]; intro w hw; rw [cmpUU_cpl P he, if_neg hw]; exact hle w ((mem_prod k).1 hk w)

theorem cpl_mem_prodUU (hoff : ∀ w ∉ S₀, J' w = J w) : ∀ k ∈ (unitaryLevelAwayFrom Λ S₀ J).K, P.complementaryProjection k ∈ unitaryProductLevel₂ J' := by
  intro k hk; rw [mem_prod]; intro w; rw [cmpUU_cpl P he]; split_ifs with hw
  · exact one_mem _
  · rw [hoff w hw]; exact (mem_lev Λ k).1 hk w hw

theorem ep_mem_levU (g : UUa E) : P.ep g ∈ (unitaryLevelAwayFrom Λ S₀ J).K := by
  rw [mem_lev]; intro w hw; rw [he, if_neg hw]; exact one_mem _

omit Λ in
theorem projection_mem_prodLevel {g : UUa E} (hg : ∀ w ∈ S₀, unitaryLocalComponent w g = 1) : P.ep g ∈ unitaryProductLevel₂ J' := by
  rw [mem_prod]; intro w; rw [he]; split_ifs with hw
  · rw [hg w hw]; exact one_mem _
  · exact one_mem _

omit Λ in
theorem ep_mem_prodUU {k : UUa E} (hk : k ∈ unitaryProductLevel₂ J') : P.ep k ∈ unitaryProductLevel₂ J' := by
  rw [mem_prod]; intro w; rw [he]; split_ifs with hw
  · exact (mem_prod k).1 hk w
  · exact one_mem _

omit he in
theorem prod_le_lev (hle : ∀ w, J' w ≤ J w) : unitaryProductLevel₂ J' ≤ (unitaryLevelAwayFrom Λ S₀ J).K := by
  intro k hk; rw [mem_lev]; intro w hw; exact hle w ((mem_prod k).1 hk w)

theorem mem_unitaryLevelAwayFrom_iff (hoff : ∀ w ∉ S₀, J' w = J w) (g : UUa E) :
    g ∈ (unitaryLevelAwayFrom Λ S₀ J).K ↔ (P.ep g)⁻¹ * g ∈ unitaryProductLevel₂ J' := by
  rw [mem_lev, ← Prj.cpl_eq_inv_ep_mul, mem_prod]
  refine ⟨fun h w => ?_, fun h w hw => ?_⟩
  · rw [cmpUU_cpl P he]; split_ifs with hw
    · exact one_mem _
    · rw [hoff w hw]; exact h w hw
  · have := h w; rwa [cmpUU_cpl P he, if_neg hw, hoff w hw] at this

omit Λ in
theorem mem_unitaryCongruenceSubgroup_iff (γ : UUq E) : γ ∈ unitaryCongruenceSubgroup₂ S₀ J' ↔ P.ep (rationalToAdelicUnitary₂ E γ) ∈ unitaryProductLevel₂ J' := by
  rw [mem_cong, mem_prod]
  constructor
  · intro hγ w
    rw [he]; split_ifs with hw
    · exact hγ w hw
    · exact one_mem _
  · intro hγ w hw
    have := hγ w
    rwa [he, if_pos hw] at this

end UnitaryAdelicProjection
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryLevelTransfer
open GroupProjectionGenerators

theorem transU [Rank] : DeepLevelLocalStatements.TransU := by
  intro hSh hPU E _ _ Λ T _ _ _ S₀ J J' hJ hJ' hcj hle hoff a
  obtain ⟨e, he, hidem, hcomm, happ⟩ := hPU E S₀ hcj
  let P : Prj (UUa E) := ⟨e, hidem, hcomm⟩
  have he' : ∀ g w, unitaryLocalComponent w (P.ep g) = if w ∈ S₀ then unitaryLocalComponent w g else 1 := he
  have hK' := UnitaryAdelicProjection.cpl_mem_levU P he' Λ hle
  have hK := UnitaryAdelicProjection.cpl_mem_prodUU P he' Λ hoff
  have heK : ∀ k ∈ (unitaryLevelAwayFrom Λ S₀ J).K, P.ep k ∈ (unitaryLevelAwayFrom Λ S₀ J).K := fun k _ => UnitaryAdelicProjection.ep_mem_levU P he' Λ k
  let a' : (unitaryLevelAwayFrom Λ S₀ J).Act T := ProjectionHeckeAction.act P hK' hK heK a
  have hop : ∀ t, a'.op t = P.piA Λ (a.op t) := fun t => rfl
  refine ⟨a', fun t y hy _ => ?_, fun hoffS c D hkill b hb => ?_⟩
  · have h1 := ProjectionHeckeAction.sub_map_mem (K := (unitaryLevelAwayFrom Λ S₀ J).K) P (a.op t) (fun g _ => UnitaryAdelicProjection.ep_mem_levU P he' Λ g)
    have h2 := ProjectionIdealSupport.ideal_mono (UnitaryAdelicProjection.prod_le_lev (S₀ := S₀) Λ hle) hy
    have h3 : a'.op t - y = (a.op t - y) - (a.op t - P.piA Λ (a.op t)) := by rw [hop]; abel
    rw [h3]; exact sub_mem h2 h1
  · have hS : IntegralDuality.SPartProjection (rationalToAdelicUnitary₂ E) (Level.triv Λ (unitaryProductLevel₂ J')).K (unitaryLevelAwayFrom Λ S₀ J).K (unitaryCongruenceSubgroup₂ S₀ J') e :=
      ⟨hidem, hcomm, fun k hk => UnitaryAdelicProjection.ep_mem_prodUU P he' hk, UnitaryAdelicProjection.mem_unitaryLevelAwayFrom_iff P he' Λ hoff,
        fun γ => UnitaryAdelicProjection.mem_unitaryCongruenceSubgroup_iff P he' γ⟩
    have hlev : IntegralDuality.IsUnitaryLevel (unitaryProductLevel₂ J') := ⟨fun g hg => (UnitaryAdelicProjection.mem_prod g).2 fun w =>
      (hJ'.1 w).2 ((UnitaryAdelicProjection.mem_prod g).1 hg w), J', hJ', le_rfl⟩
    have hops : ∀ t, ∃ x : MonoidAlgebra Λ (UUa E), (∀ g ∈ x.coeff.support, e g = 1) ∧
        a.op t - x ∈ (Level.triv Λ (unitaryProductLevel₂ J')).ideal ∧ a'.op t - x ∈ (unitaryLevelAwayFrom Λ S₀ J).ideal := by
      intro t
      obtain ⟨x, hx, hsupp⟩ := hoffS t
      refine ⟨P.piA Λ x, ProjectionIdealSupport.projection_eq_one_of_mem_support P x, ?_, ?_⟩
      · have h4 := ProjectionHeckeAction.sub_map_mem (K := unitaryProductLevel₂ J') P x (fun g hg => UnitaryAdelicProjection.projection_mem_prodLevel P he' (hsupp g hg))
        have h5 : a.op t - P.piA Λ x = (a.op t - x) + (x - P.piA Λ x) := by abel
        rw [h5]; exact add_mem hx h4
      · rw [hop, ← map_sub]; exact ProjectionHeckeAction.map_ideal P hK' hx
    have hcle : unitaryCongruenceSubgroup₂ S₀ J' ≤ unitaryCongruenceSubgroup₂ S₀ J := fun γ hγ =>
      (UnitaryAdelicProjection.mem_cong γ).2 fun w hw => hle w ((UnitaryAdelicProjection.mem_cong γ).1 hγ w hw)
    have hχ : ∀ k, (Level.triv Λ (unitaryProductLevel₂ J')).χ k = 1 := fun k => Units.ext rfl
    have hχ' : ∀ k, (unitaryLevelAwayFrom Λ S₀ J).χ k = 1 := fun k => Units.ext rfl
    have k4 := AbstractVanishingTransport.trans_abs hSh (rationalToAdelicUnitary₂ E) (Level.triv Λ (unitaryProductLevel₂ J')) (unitaryLevelAwayFrom Λ S₀ J) (unitaryCongruenceSubgroup₂ S₀ J') e a a' hS
      (happ _ hlev) hχ hχ' hops (Subgroup.subgroupOfEquivOfLe hcle)
      ((ιU S₀ J).comp ((unitaryCongruenceSubgroup₂ S₀ J').subgroupOf (unitaryCongruenceSubgroup₂ S₀ J)).subtype)
      (fun g => by simp only [ιU, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.subgroupOfEquivOfLe_apply_coe])
      c b (hkill b hb)
    intro t ht x
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    rw [mul_smul, k4 x, smul_zero]

end UnitaryLevelTransfer
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
noncomputable section
namespace AutomorphicCohomology

theorem deepLevelVanishingOfTrivial_of [Rank] (hT : DeepLevelLocalStatements.TransU) : DeepLevelVanishingStatements.DeepLevelVanishingOfTrivial := fun hW hS hU hL hSph _ =>
  ConstantCoefficientVanishing.deepLevelConstantVanishing_of_transU hW hS hU hL hSph principalCongruenceBasis_holds repsProd_holds doubleCosetPushforward_holds hT CongruenceFiniteIndex.congFin

theorem deepLevelVanishingOfTrivial_holds [Rank] : DeepLevelVanishingStatements.DeepLevelVanishingOfTrivial := deepLevelVanishingOfTrivial_of UnitaryLevelTransfer.transU

theorem vanTOf_holds [Rank] : VanTOf := vanTOf_of deepLevelVanishingOfTrivial_holds sphAct_holds genInt_holds genSame_holds

end AutomorphicCohomology
end
end
