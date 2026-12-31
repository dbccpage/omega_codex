import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CongruenceFiniteIndex
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem loc_fin {w : Pl E} {A B : Subgroup (GLv (Fin (2 * Rank.r)) w)} (hO : IsOpen (B : Set (GLv (Fin (2 * Rank.r)) w)))
    (h : B ≤ A) (hA : A ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) : B.relIndex A ≠ 0 := by
  have h1 : Finite (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ⧸ B.subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) :=
    Subgroup.quotient_finite_of_isOpen _ (hO.preimage continuous_subtype_val)
  have h2 : B.relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← Subgroup.relIndex_mul_relIndex B A _ h hA] at h2
  exact left_ne_zero_of_mul h2

def psi (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (w : Pl E) : unitaryCongruenceSubgroup₂ S₀ J →* GLv (Fin (2 * Rank.r)) w :=
  ((unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ E)).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype

theorem fin_w {S₀ : Finset (Pl E)} {J J' : LocalLevelFamily E} (hJ : IsLev J) (hJ' : IsLev J') (hle : ∀ w, J' w ≤ J w)
    {w : Pl E} (hw : w ∈ S₀) : ((J' w).comap (psi S₀ J w)).FiniteIndex := by
  have htop : (J w).comap (psi S₀ J w) = ⊤ := by
    rw [eq_top_iff]; intro γ _
    exact (CongruenceLevelGeometry.mem_cong γ.1).1 γ.2 w hw
  have h := Subgroup.relIndex_comap_ne_zero (psi S₀ J w) (loc_fin (hJ'.1 w).1 (hle w) (hJ.1 w).2)
  rw [htop, Subgroup.relIndex_top_right] at h
  exact ⟨h⟩

theorem congFin : DeepLevelLocalStatements.CongFin := by
  intro E _ _ S₀ J J' hJ hJ' hle
  have hI := Subgroup.finiteIndex_iInf' (s := S₀) (fun w => (J' w).comap (psi S₀ J w)) fun w hw => fin_w hJ hJ' hle hw
  refine Subgroup.finiteIndex_of_le (H := ⨅ w ∈ S₀, (J' w).comap (psi S₀ J w)) fun γ hγ => ?_
  rw [Subgroup.mem_subgroupOf, CongruenceLevelGeometry.mem_cong]
  intro w hw
  have := (Subgroup.mem_iInf.1 hγ w)
  exact (Subgroup.mem_iInf.1 this hw)

end CongruenceFiniteIndex
end AutomorphicCohomology
