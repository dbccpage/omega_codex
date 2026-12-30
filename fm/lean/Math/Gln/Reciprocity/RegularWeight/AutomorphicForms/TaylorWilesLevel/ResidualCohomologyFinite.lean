import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem

open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev IsTorsionFreeLevel Level)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality.NeatLevelFiniteCohomology
variable {L : Fld} [NumberField L] {m : ℕ} (e : GLa L m →* GLa L m)

theorem e_rest (hi : ∀ g, e (e g) = e g) (g : GLa L m) : e ((e g)⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, hi, inv_mul_cancel]

def projectionSplitLevel (hi : ∀ g, e (e g) = e g) (hm : ∀ g h, e h = 1 → e g * h = h * e g) (J : NormFunctor.LvJ L m)
    (K' : Subgroup (GLa L m)) : Subgroup (GLa L m) where
  carrier := {g | e g ∈ prodGL J ∧ (e g)⁻¹ * g ∈ K'}
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, inv_one, one_mul]; exact ⟨one_mem _, one_mem _⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨by rw [map_mul]; exact mul_mem hg1 hh1, ?_⟩
    have hc := hm h⁻¹ _ (e_rest e hi g)
    rw [map_inv] at hc
    have : (e (g * h))⁻¹ * (g * h) = ((e g)⁻¹ * g) * ((e h)⁻¹ * h) := by
      calc (e (g * h))⁻¹ * (g * h) = (e h)⁻¹ * ((e g)⁻¹ * g) * h := by rw [map_mul]; group
        _ = (e g)⁻¹ * g * (e h)⁻¹ * h := by rw [hc]
        _ = _ := by group
    rw [this]; exact mul_mem hg2 hh2
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨by rw [map_inv]; exact inv_mem hg1, ?_⟩
    have hc := hm g _ (e_rest e hi g)
    have h0 : g = (e g)⁻¹ * g * e g := by rw [mul_inv_cancel_left] at hc; exact hc
    have h1 : e g * g = g * e g := by
      calc e g * g = e g * ((e g)⁻¹ * g * e g) := congrArg _ h0
        _ = g * e g := by group
    have h2 : (e g⁻¹)⁻¹ * g⁻¹ = ((e g)⁻¹ * g)⁻¹ := by
      rw [map_inv, inv_inv, mul_inv_rev, inv_inv]
      calc e g * g⁻¹ = g⁻¹ * (g * e g) * g⁻¹ := by group
        _ = g⁻¹ * (e g * g) * g⁻¹ := by rw [h1]
        _ = g⁻¹ * e g := by group
    rw [h2]; exact inv_mem hg2

variable {hi : ∀ g, e (e g) = e g} {hm : ∀ g h, e h = 1 → e g * h = h * e g} {J : NormFunctor.LvJ L m}
  {K' : Subgroup (GLa L m)} {P : Set (Pl L)}

theorem mem_projectionSplitLevel {g} : g ∈ projectionSplitLevel e hi hm J K' ↔ e g ∈ prodGL J ∧ (e g)⁻¹ * g ∈ K' := Iff.rfl

theorem mem_prod {ι : Type} [Fintype ι] [DecidableEq ι] {J : ∀ w : Pl L, Subgroup (GL ι (Fv L w))} {g} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem e_mem {l : ℕ} (hc : ∀ g w, localComponentGL w (e g) = if w ∈ P then localComponentGL w g else 1) (J' : NormFunctor.LvJ L m)
    (hP : ∀ w, w ∈ P ↔ w ∈ UnitaryTraceFormula.ovP L l) (g : GLa L m) : e g ∈ NormFunctor.levelAwayFromPrime l J' := by
  rw [NormFunctor.levelAwayFromPrime, mem_prod]
  intro w
  rw [hc]
  by_cases h : w ∈ P
  · rw [if_pos ((hP w).1 h)]; exact Subgroup.mem_top _
  · rw [if_neg h]; exact one_mem _

variable {l : ℕ} (hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1)
include hc

theorem spart (J' : NormFunctor.LvJ L m) (hJ' : NormFunctor.levelAwayFromPrime l J' ≤ K') :
    SPartProjection (rationalToAdelicGL₅ L m) (projectionSplitLevel e hi hm J K') K' (NormFunctor.levelArithmeticSubgroup l J) e where
  idem := hi
  comm := hm
  eK k hk := ⟨by rw [hi]; exact hk.1, by rw [hi, inv_mul_cancel]; exact one_mem _⟩
  memP g := by
    have heg : e g ∈ K' := hJ' (e_mem e hc J' (fun _ => Iff.rfl) g)
    rw [mem_projectionSplitLevel, e_rest e hi g, inv_one, one_mul, Subgroup.mul_mem_cancel_left K' (inv_mem heg)]
    exact ⟨fun h => ⟨one_mem _, h⟩, fun h => h.2⟩
  memG γ := by
    rw [mem_projectionSplitLevel, hi, inv_mul_cancel]
    simp only [one_mem, and_true]
    rw [mem_prod]
    simp only [NormFunctor.levelArithmeticSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro h w
      rw [hc]
      by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
      · rw [if_pos hw]; exact h w hw
      · rw [if_neg hw]; exact one_mem _
    · intro h w hw
      have := h w
      rwa [hc, if_pos hw] at this

theorem projectionSplitLevel_le_prodGL (hK' : K' ≤ NormFunctor.levelAwayFromPrime l J) : projectionSplitLevel e hi hm J K' ≤ prodGL J := by
  rintro g ⟨h1, h2⟩
  rw [mem_prod] at h1 ⊢
  intro w
  have h3 := mem_prod.1 (hK' h2) w
  try dsimp only at h3
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · have := h1 w
    rwa [hc, if_pos hw] at this
  · rw [if_neg hw, map_mul, map_inv, hc, if_neg hw, inv_one, one_mul] at h3
    exact h3

theorem levGL_projectionSplitLevel (hJ : IsLev J) (hK' : K' ≤ NormFunctor.levelAwayFromPrime l J) (J' : NormFunctor.LvJ L m) (hJ'l : IsLev J')
    (hJ' : NormFunctor.levelAwayFromPrime l J' ≤ K') : IsGeneralLinearLevel (projectionSplitLevel e hi hm J K') := by
  refine ⟨fun g hg => mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 (projectionSplitLevel_le_prodGL e hc hK' hg) w),
    fun w => if w ∈ UnitaryTraceFormula.ovP L l then J w else J' w, ⟨fun w => ?_, ?_⟩, fun g hg => ?_⟩
  · dsimp only
    split_ifs
    · exact hJ.1 w
    · exact hJ'l.1 w
  · refine (hJ.2.union hJ'l.2).subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw
    split_ifs at hw
    · exact Or.inl hw
    · exact Or.inr hw
  · rw [mem_prod] at hg
    refine ⟨mem_prod.2 fun w => ?_, hJ' (mem_prod.2 fun w => ?_)⟩
    · have := hg w
      try dsimp only at this
      rw [hc]
      by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
      · rw [if_pos hw] at this ⊢; exact this
      · rw [if_neg hw]; exact one_mem _
    · have := hg w
      try dsimp only at this ⊢
      rw [map_mul, map_inv, hc]
      by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
      · rw [if_pos hw, if_pos hw]; exact Subgroup.mem_top _
      · rw [if_neg hw, if_neg hw, inv_one, one_mul]
        rwa [if_neg hw] at this

theorem neat_kernelLevel (hK' : K' ≤ NormFunctor.levelAwayFromPrime l J) (hN : IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL J)) : IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (projectionSplitLevel e hi hm J K') :=
  fun g γ h => hN g γ (projectionSplitLevel_le_prodGL e hc hK' h)
end IntegralDuality.NeatLevelFiniteCohomology

open LocalLiftingRing (OE)
namespace IntegralDuality

theorem topFin_of (hG : GeneralLinearGeometricData) (hP : PartGL) (hS : GeometricDatumSLevel) (hF : FinTop) : NormFunctor.TopFin := by
  intro L _ _ m l _ ι hm J S E d W K' hJ hE hK' hJ'
  obtain ⟨J', hJ'l, hJ'⟩ := hJ'
  obtain ⟨e, hc0, hi, hcm, -⟩ := hP L m (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  have hgeo := hG L m (NeatLevelFiniteCohomology.projectionSplitLevel e hi hcm J K') hm (NeatLevelFiniteCohomology.levGL_projectionSplitLevel e hc hJ.lev hK' J' hJ'l hJ')
    (NeatLevelFiniteCohomology.neat_kernelLevel e hc hK' hJ.neat)
  have hgeo' := hS (GLq L m) (GLa L m) (RepresentationLines (stdRep L (Fin m))) (RepresentationLines (stdRep L (Fin m))) (rationalToAdelicGL₅ L m) _ K'
    (NormFunctor.levelArithmeticSubgroup l J) e _ (((InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily).comap (NormFunctor.levelArithmeticSubgroup l J).subtype id fun _ _ => rfl) _ id
    (NeatLevelFiniteCohomology.spart e hc J' hJ') Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) hgeo
  have : Finite (NormFunctor.IntegersModMaximalPow E 1) := DerivedPatching.LiftingTheoremHelpers.fin_lam hE 1
  have hk : (Level.triv (OE E) K').χ = 1 := rfl
  intro j
  have := hF (OE E) (OE E) (NormFunctor.levelArithmeticSubgroup l J) (GLa L m) (Fin d → NormFunctor.IntegersModMaximalPow E 1) _ (Level.triv (OE E) K')
    (Level.triv (OE E) K').scalarHeckeAction (NormFunctor.latticeRepBaseChange W (NormFunctor.IntegersModMaximalPow E 1)) (NormFunctor.arithmeticSubgroupEmbedding l J) _ _ hgeo' hk j
  exact ⟨(this.2.1 inferInstance).1, fun h => (this.1 h).1⟩

end IntegralDuality
