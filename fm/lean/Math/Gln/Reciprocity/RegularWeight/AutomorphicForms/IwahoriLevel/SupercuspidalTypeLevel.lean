import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.TensorDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Vandermonde
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SupercuspidalTypeCharacter
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)

theorem pow_mod_eq (u : ℂˣ) {n : ℕ} (hu : u ^ n = 1) (m : ℕ) : u ^ (m % n) = u ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

def zmodInvPowerCharacter (u : ℂˣ) (n : ℕ) [NeZero n] (hu : u ^ n = 1) : Multiplicative (ZMod n) →* ℂˣ where
  toFun a := (u ^ (Multiplicative.toAdd a).val)⁻¹
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, pow_mod_eq u hu, pow_add, mul_inv]

theorem zmodInvPowerCharacter_val (u : ℂˣ) (n : ℕ) [NeZero n] (hu : u ^ n = 1) (a : Multiplicative (ZMod n)) :
    ((zmodInvPowerCharacter u n hu a : ℂˣ) : ℂ) = ((u : ℂ) ^ (Multiplicative.toAdd a).val)⁻¹ := by
  simp [zmodInvPowerCharacter, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]

theorem zmodInvPowerCharacter_ne_one (u : ℂˣ) (n : ℕ) [NeZero n] (hu : u ^ n = 1) (h1 : 1 < n) (hne : u ≠ 1) : zmodInvPowerCharacter u n hu ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  simp only [zmodInvPowerCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, MonoidHom.one_apply] at this
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1, pow_one, inv_eq_one] at this
  exact hne this

end SupercuspidalTypeCharacter

namespace SupercuspidalProductLevel
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)

theorem product_level_with_supercuspidal_type : WeightedShifting.TensorDecompositionStatements.CharacterLevelSupercuspidalType := by
  intro _ F _ _ p _ k r₀ S₀ S J w₀ lamc X ζ hS hw hF hJc hζ hζ1
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp⟩
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (pow_ne_zero _ hp)] at hζ; exact zero_ne_one hζ
  have hu : Units.mk0 ζ hζ0 ^ (p ^ k) = 1 := Units.ext (by simp [hζ])
  have h1 : 1 < p ^ k := by
    rcases Nat.lt_or_ge 1 (p ^ k) with h | h
    · exact h
    · exfalso
      have e : p ^ k = 1 := le_antisymm h (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp))
      rw [e, pow_one] at hζ; exact hζ1 hζ
  have hne : Units.mk0 ζ hζ0 ≠ 1 := fun h => hζ1 (by simpa using congrArg Units.val h)
  have hwS : w₀ ∈ S := hS.sub hw
  have hS' : AutomorphicCohomology.LevelShape p S S J := ⟨hS.lev, hS.off, hS.split, subset_rfl,
    fun w => ⟨fun h => by have h' := (hS.split _ h).2; rwa [UnitaryLift.conjPlace_conjPlace₆] at h', fun h => (hS.split w h).2⟩,
    hS.ov.trans (by exact_mod_cast hS.sub), hS.neat⟩
  obtain ⟨r₁, hdeep⟩ := hF.deep
  refine ⟨AutomorphicCohomology.WeightZeroAndLevelComponent.lev J w₀ lamc (SupercuspidalTypeCharacter.zmodInvPowerCharacter _ (p ^ k) hu), rfl,
    AutomorphicCohomology.LocalTypeLevel.isUnitaryLevel_characterLevel hS' hwS lamc _ r₁ hdeep,
    ⟨w₀, hwS, AutomorphicCohomology.LocalTypeLevel.typeAt_lev IwahoriModel.VC.localUnitaryEmbedding_exists (hS.split w₀ hwS).1 ?_ lamc _
      (SupercuspidalTypeCharacter.zmodInvPowerCharacter_ne_one _ _ hu h1 hne) hF.cusp⟩, fun x => ⟨AutomorphicCohomology.WeightZeroAndLevelComponent.mem_cmp x.2 w₀, ?_⟩⟩
  · intro x hx j hj
    rw [hJc]
    exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL (by rw [hj.self]; exact (hS.lev.1 w₀).2 hx)
  · show ((SupercuspidalTypeCharacter.zmodInvPowerCharacter _ (p ^ k) hu (lamc (AutomorphicCohomology.WeightZeroAndLevelComponent.prj J w₀ x)) : ℂˣ) : ℂ) = _
    rw [SupercuspidalTypeCharacter.zmodInvPowerCharacter_val]
    rfl

end SupercuspidalProductLevel
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
open scoped Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
def DecTensZ : Prop := ∀ [Rank] (B : ℕ), ∃ B' : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (k r₀ : ℕ) (S₀ S : Finset (Pl F)) (J : AutomorphicCohomology.LocalLevelFamily F) (w w₀ : Pl F) (r : ℕ) (τ : Fin r → (F →+* ℂ))
  (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (lamc : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (Wu : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p))
  (ρA : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (TensorPowerIndex r a b → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  AutomorphicCohomology.LevelShape p S₀ S J → Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∀ i, a i ≤ B ∧ b i ≤ B) → w ∈ S₀ → cP w ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ w → w₀ ≠ cP w →
  AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k r₀ (J w₀) lamc X → J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) →
  (∀ γ, (Wu γ).map (algebraMap (Ol p) (Ql p)) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))) →
  (∀ γ (h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀) x, ρA γ x = fun i => (AdjoinRoot.root _ : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ^
    (Multiplicative.toAdd (lamc ⟨_, h⟩)).val * ∑ i', algebraMap (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) (Wu γ i i') * x i') →
  ∃ (I : Type) (_ : Fintype I) (l : I → AutomorphicCohomology.UnitaryWeight F) (L : I → ArithmeticGroupCohomology.Level ℂ (UUa F))
    (u : ∀ i, (TensorPowerIndex r a b → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) →ₛₗ[AutomorphicCohomology.toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)),
    AutomorphicCohomology.SupercuspidalTypeDecomposition ι S ρA I l L u ∧ (∀ i σ t, |(l i).a σ t| ≤ B') ∧
    ∀ i (x : (L i).K), unitaryLocalComponent w₀ x.1 = 1 → (L i).χ x = 1
namespace SupercuspidalPlaceMembership
theorem mem_w₀ [Rank] {F : Fld} [NumberField F] [IsCMField F] {S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {w₀ : Pl F}
    (hw₀ : w₀ ∈ S₀) (γ : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀ := by
  have h := γ.2
  simp only [AutomorphicCohomology.unitaryCongruenceSubgroup₂, Subgroup.mem_iInf, Subgroup.mem_comap] at h
  exact h w₀ hw₀
theorem aux (h1 : TensorDecompositionStatements.DecAlg) (h2 : TensorDecompositionStatements.GeometricSumRingEvaluation)
    (h3 : TensorDecompositionStatements.CharacterLevelSupercuspidalType) : DecTensZ := by
  intro _ B
  obtain ⟨B', hB'⟩ := h1 B
  refine ⟨B', ?_⟩
  intro F _ _ p _ ι k r₀ S₀ S J w w₀ r τ e a b lamc X Wu ρA hS hτ hov hex hab hw hwc hw₀ hne hne' hfs hJc hWu hρ
  obtain ⟨I0, _, l0, q, hbij, hint, hbd⟩ := hB' F p ι w r τ e a b hτ hov hex hab (hS.split w (hS.sub hw)).1
  obtain ⟨Z, _, ζ, ev, hζ, hev, hroot, hbas⟩ := h2 p ι k
  choose L hLK hLU hLT hLχ using fun z => h3 F p k r₀ S₀ S J w₀ lamc X (ζ z) hS hw₀ hfs hJc (hζ z).1 (hζ z).2
  refine ⟨Z × I0, inferInstance, fun i => l0 i.2, fun i => L i.1,
    fun i => BaseChangeEquivalence.uM (AutomorphicCohomology.toC ι) (ev i.1) (hev i.1) (q i.2), ⟨fun i => hLK i.1, fun i => ⟨hLU i.1, hLT i.1⟩, ?_, ?_, ?_⟩,
    fun i => hbd i.2, ?_⟩
  · intro i x hx
    obtain ⟨h', hχ⟩ := hLχ i.1 x
    have e1 : (⟨unitaryLocalComponent w₀ x.1, h'⟩ : J w₀) = 1 := Subtype.ext (hx w₀ hw₀)
    apply Units.ext
    rw [hχ, e1, map_one]
    simp
  · intro i γ x hx v
    have hγ := SupercuspidalPlaceMembership.mem_w₀ hw₀ γ
    obtain ⟨h', hχ⟩ := hLχ i.1 x
    have e1 : (⟨unitaryLocalComponent w₀ x.1, h'⟩ : J w₀) = ⟨_, hγ⟩ := Subtype.ext (hx w₀ hw₀)
    rw [e1] at hχ
    have hq : q i.2 * (Wu γ).map (AutomorphicCohomology.toC ι) = (l0 i.2).ρ γ.1 * q i.2 := by
      rw [← hint i.2 γ.1, ← hWu γ, Matrix.map_map]
      rfl
    show BaseChangeEquivalence.uM (AutomorphicCohomology.toC ι) (ev i.1) (hev i.1) (q i.2) (ρA γ v) = _
    rw [hρ γ hγ v, BaseChangeEquivalence.eqv_calc (AutomorphicCohomology.toC ι) (ev i.1) (hev i.1) (q i.2) (Wu γ) _ hq, hroot, Units.smul_def,
      Units.val_inv_eq_inv_val, hχ, inv_inv]
  · intro m bs
    have hb := BaseChangeEquivalence.linearIndependent_and_span_top_baseChange (V := fun j => ∀ c, Fin ((l0 j).d c)) q hbij
      (fun j (z : Z) (x : TensorPowerIndex r a b) => ev z (bs j x)) (hbas _ m bs).1 (hbas _ m bs).2
    have e : (fun j (i : Z × I0) => BaseChangeEquivalence.uM (AutomorphicCohomology.toC ι) (ev i.1) (hev i.1) (q i.2) (bs j)) =
        fun j (i : Z × I0) => q i.2 *ᵥ (fun x => ev i.1 (bs j x)) := rfl
    rw [e]
    exact hb
  · intro i x hx
    obtain ⟨h', hχ⟩ := hLχ i.1 x
    have e1 : (⟨unitaryLocalComponent w₀ x.1, h'⟩ : J w₀) = 1 := Subtype.ext hx
    apply Units.ext
    rw [hχ, e1, map_one]
    simp
end SupercuspidalPlaceMembership
theorem decTensZ_of (h1 : TensorDecompositionStatements.DecAlg) : DecTensZ := SupercuspidalPlaceMembership.aux h1 CoefficientRingComplexification.geometricSumRingEvaluation_holds SupercuspidalProductLevel.product_level_with_supercuspidal_type
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalIsotypicDimensionBounds
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem not_mem_base {v w : Pl E} {S₀ : Finset (Pl E)} (hw : w ∉ sPlus S₀ v) : w ∉ S₀ :=
  fun h => hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
theorem level_eq_integralGL_of_notMem_sPlus {v w : Pl E} {S₀ : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} (hJ : ∀ w ∉ S₀, J w = unitaryIwahoriLevel v w)
    (hw : w ∉ sPlus S₀ v) : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have h1 : ¬ (w = v ∨ w = cP v) := by
    rintro (h | h)
    · exact hw (by rw [h]; exact Finset.mem_insert_self _ _)
    · exact hw (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [hJ w (not_mem_base hw)]
  exact if_neg h1
theorem conj_notMem_sPlus {v w : Pl E} {S₀ : Finset (Pl E)} (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀) (hw : w ∉ sPlus S₀ v) :
    cP w ∉ sPlus S₀ v := by
  intro h
  apply hw
  have e : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
  rcases Finset.mem_insert.1 h with h | h
  · show w ∈ insert v (insert (cP v) S₀)
    rw [← e, h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.1 h with h | h
  · have e' : cP (cP v) = v := AutomorphyLiftingStatement.cPl_cPl v
    have : w = v := by rw [← e, h, e']
    rw [this]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hcj w).1 h))
section fix
variable {v : Pl E} {S₀ : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E} (hJ : ∀ w ∉ S₀, J w = unitaryIwahoriLevel v w) (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀)
  {L : Level ℂ (UUa E)} (hK : L.K = unitaryProductLevel₂ J) (hoff : ∀ k : L.K, (∀ u ∈ S₀, unitaryLocalComponent u k.1 = 1) → L.χ k = 1)
include hJ hcj hK hoff
theorem fix_off (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) {w : Pl E} (hw : w ∉ sPlus S₀ v) (hne : cP w ≠ w)
    {e : GLv (Fin (2 * Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e) {σ : Rp (GLv (Fin (2 * Rank.r)) w)} {y : σ.Y}
    (hy : AutomorphicCohomology.IsoAt L e σ y) : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), σ.π z y = y := by
  have hc := conj_notMem_sPlus hcj hw
  have e1 := level_eq_integralGL_of_notMem_sPlus hJ hw
  have e2 := level_eq_integralGL_of_notMem_sPlus hJ hc
  intro z hz
  refine hIso E S₀ J L w e σ y hK hoff (not_mem_base hw) (not_mem_base hc) hne (fun z hz => ?_) he hy z
    (by rw [e1]; exact hz)
  rw [e2]
  rw [e1] at hz
  exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL (by rw [he.self]; exact hz)
theorem fix_v (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) (hIwC : IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori) (hv : v ∉ S₀) (hne : cP v ≠ v)
    {e : GLv (Fin (2 * Rank.r)) v →* UUa E} (he : IsLocalUnitaryEmbedding v e) {σ : Rp (GLv (Fin (2 * Rank.r)) v)} {y : σ.Y}
    (hy : AutomorphicCohomology.IsoAt L e σ y) : ∀ z ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r), σ.π z y = y := by
  have hc : cP v ∉ S₀ := fun h => hv ((hcj v).1 h)
  have e1 : J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) := by rw [hJ v hv]; exact if_pos (Or.inl rfl)
  have e2 : J (cP v) = AutomorphicRepresentationsGL.Iw (cP v) (2 * Rank.r) := by rw [hJ _ hc]; exact if_pos (Or.inr rfl)
  intro z hz
  refine hIso E S₀ J L v e σ y hK hoff hv hc hne (fun z hz => ?_) he hy z (by rw [e1]; exact hz)
  rw [e2]
  rw [e1] at hz
  exact hIwC E v e he z hz
theorem dim_off (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) (hProjectiveLineFourPlaces : IwahoriLiftingStatements.SphericalVectorsAtMostLine) {w : Pl E} (hw : w ∉ sPlus S₀ v) (hne : cP w ≠ w)
    {e : GLv (Fin (2 * Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e) (Pi : Cusp E (Fin (2 * Rank.r))) {n : ℕ}
    (y : Fin n → (Pi.loc w).Y) (hy : ∀ k, AutomorphicCohomology.IsoAt L e (Pi.loc w) (y k)) (hli : LinearIndependent ℂ y) : n ≤ 1 :=
  hProjectiveLineFourPlaces E w (2 * Rank.r) (Pi.loc w) (by have := Rank.pos; omega) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Pi w) n y
    (fun k => fix_off hJ hcj hK hoff hIso hw hne he (hy k)) hli
theorem dim_v (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) (hIwC : IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori) (hD : IwahoriFixedDimensionBound₃) (hv : v ∉ S₀) (hne : cP v ≠ v)
    {e : GLv (Fin (2 * Rank.r)) v →* UUa E} (he : IsLocalUnitaryEmbedding v e) (Pi : Cusp E (Fin (2 * Rank.r))) {n : ℕ}
    (y : Fin n → (Pi.loc v).Y) (hy : ∀ k, AutomorphicCohomology.IsoAt L e (Pi.loc v) (y k)) (hli : LinearIndependent ℂ y) :
    n ≤ (2 * Rank.r).factorial :=
  hD E v (2 * Rank.r) (Pi.loc v) (by have := Rank.pos; omega) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Pi v) n y
    (fun k => fix_v hJ hcj hK hoff hIso hIwC hv hne he (hy k)) hli
end fix
end LocalIsotypicDimensionBounds
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EvaluationVanishing
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem ev_zero (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) (hIwC : IwahoriLiftingStatements.IwahoriMapsToConjugateIwahori) (hHk : IwahoriLiftingStatements.IwahoriDoubleCosetOperatorEq) (hRef : IwahoriLiftingStatements.IwahoriEigenvectorGivesRefinement) (hD : IwahoriFixedDimensionBound₃)
    (hL : NonPolarizableAndCovers.IwahoriRefinements) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {E₀ : Fld} {v : Pl E} {S₀ : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E}
    (hJ : ∀ w ∉ S₀, J w = unitaryIwahoriLevel v w) (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀) {L : Level ℂ (UUa E)} (hK : L.K = unitaryProductLevel₂ J)
    (hoff : ∀ k : L.K, (∀ u ∈ S₀, unitaryLocalComponent u k.1 = 1) → L.χ k = 1) (hv : v ∉ S₀) (hne : cP v ≠ v)
    (Pi : Cusp E (Fin (2 * IwahoriModel.Rank.r))) (x₀ : GPt p ι E₀ (2 * IwahoriModel.Rank.r) (sPlus S₀ v))
    (hx₀ : ∀ (i : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) (sPlus S₀ v)) (y : (Pi.loc i.1.1).Y),
      (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)), (Pi.loc i.1.1).π z y = y) →
      (Pi.loc i.1.1).π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)))
        (UnitaryTraceFormula.tk i.1.1 (2 * IwahoriModel.Rank.r) i.2))) y = AutomorphicCohomology.toC ι (x₀.b i) • y)
    {M : ℕ} (x : Fin M → IwahoriRefinedGaloisPoint p ι E₀ IwahoriModel.Rank.r S₀ v)
    (hfam : ∀ α, NonPolarizableAndCovers.HasIwahoriEigenvector (Pi.loc v) α → ∃ n, (x n).b = x₀.b ∧ (x n).α = α)
    (Q : IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S₀ v) (hQ : Q ∈ iwahoriFamilyVanishingIdeal p ι x) (c : (Σ b, IwahoriLiftEvaluationSums.IwahoriPlaceVariables (sPlus S₀ v) b) → ℂ)
    (hc : ∀ b, ∃ e y, IsLocalUnitaryEmbedding (IwahoriLiftEvaluationSums.underlyingPlace v b) e ∧ y ≠ 0 ∧ AutomorphicCohomology.IsoAt L e (Pi.loc (IwahoriLiftEvaluationSums.underlyingPlace v b)) y ∧
      ∀ x', (Pi.loc (IwahoriLiftEvaluationSums.underlyingPlace v b)).π.asAlgebraHom (AutomorphicCohomology.zC ι (IwahoriLiftEvaluationSums.zv p v b x')) y = c ⟨b, x'⟩ • y) :
    MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) c (rename IwahoriLiftEvaluationSums.fV Q) = 0 := by
  have hs : ∀ (w : IwahoriLiftEvaluationSums.SplitPlacesOff (sPlus S₀ v)) (i : Fin (2 * IwahoriModel.Rank.r + 1)), c ⟨some w, i⟩ = AutomorphicCohomology.toC ι (x₀.b (w, i)) := by
    intro w i
    obtain ⟨e, y, he, hy0, hiso, hev⟩ := hc (some w)
    have hfix := LocalIsotypicDimensionBounds.fix_off hJ hcj hK hoff hIso w.2.1 w.2.2 he hiso
    have h1 := hx₀ (w, i) y hfix
    have h2 := hev i
    exact smul_left_injective ℂ hy0 (h2.symm.trans h1)
  obtain ⟨e, y, he, hy0, hiso, hev⟩ : ∃ (e : GLv (Fin (2 * IwahoriModel.Rank.r)) v →* UUa E) (y : (Pi.loc v).Y), IsLocalUnitaryEmbedding v e ∧
      y ≠ 0 ∧ AutomorphicCohomology.IsoAt L e (Pi.loc v) y ∧ ∀ k : Fin (IwahoriModel.Rank.r + 1), (Pi.loc v).π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p)
        (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r)) (UnitaryTraceFormula.tk v (2 * IwahoriModel.Rank.r) k))) y = c ⟨none, k⟩ • y := hc none
  have hfix := LocalIsotypicDimensionBounds.fix_v hJ hcj hK hoff hIso hIwC hv hne he hiso
  let c' : ℕ → ℂ := fun k => if h : k < IwahoriModel.Rank.r + 1 then c ⟨none, ⟨k, h⟩⟩ else 0
  have hmem : y ∈ UnitaryBaseChange.fx (Pi.loc v) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r)) :=
    (Representation.mem_invariants _ _).2 fun g => hfix g.1 g.2
  have hev' : ∀ k ≤ IwahoriModel.Rank.r, UnitaryBaseChange.hk (Pi.loc v) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r)) (SymplecticTransfer.tμ (2 * IwahoriModel.Rank.r) v
      (NonPolarizableAndCovers.fundamentalCoweight (2 * IwahoriModel.Rank.r) k)) y = c' k • y := by
    intro k hk
    have h2 := (hHk E p ι v (2 * IwahoriModel.Rank.r) k (Pi.loc v) y hfix).symm.trans (hev ⟨k, by omega⟩)
    have h3 : c' k = c ⟨none, ⟨k, by omega⟩⟩ := dif_pos (by omega)
    rw [h3]
    exact h2
  obtain ⟨α, hα, hcα⟩ := hRef hD hL E v (2 * IwahoriModel.Rank.r) IwahoriModel.Rank.r (Pi.loc v) (by have := IwahoriModel.Rank.pos; omega)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Pi v) y hmem hy0 c' hev'
  obtain ⟨n, hb, hα'⟩ := hfam α hα
  have hu : ∀ k : Fin (IwahoriModel.Rank.r + 1), c ⟨none, k⟩ = AutomorphicCohomology.toC ι ((x n).u k) := by
    intro k
    have h4 := hcα k (by omega) (by omega)
    have h5 : c' k = c ⟨none, k⟩ := dif_pos k.isLt
    rw [← h5, h4, ← hα']
    exact ((x n).refinementEigenvalue k).symm
  have hQ0 : MvPolynomial.eval (Sum.elim (x n).b (x n).u) Q = 0 := RingHom.mem_ker.mp ((Ideal.mem_iInf.mp hQ) n)
  have hcf : c = fun s => AutomorphicCohomology.toC ι (Sum.elim (x n).b (x n).u (IwahoriLiftEvaluationSums.eV s)) := by
    funext ⟨b, i⟩
    rcases b with _ | w
    · exact hu i
    · rw [hs w i, hb]
      rfl
  rw [MvPolynomial.eval₂_rename, hcf]
  have h6 : ((fun s => AutomorphicCohomology.toC ι (Sum.elim (x n).b (x n).u (IwahoriLiftEvaluationSums.eV s))) ∘ IwahoriLiftEvaluationSums.fV) =
      fun s => AutomorphicCohomology.toC ι (Sum.elim (x n).b (x n).u s) := by
    funext s
    simp only [Function.comp_apply, IwahoriLiftEvaluationSums.variableIndex_left_inv]
  rw [h6]
  exact PolarizedColonIdeal.eval2_toC_eq_zero_of_eval_eq_zero₂ ι _ Q hQ0
end EvaluationVanishing
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EigenformLift
open IwahoriLiftingStatements
set_option maxHeartbeats 1000000 in
theorem lift_of [IwahoriModel.Rank] (hIwD : IwahoriFixedDimensionBound₃) (hPZ : SaturatedIdealPolarisation) (hPol : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) (hIwL : NonPolarizableAndCovers.IwahoriRefinements) (hGal : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms)
    (hPart : IntegralDuality.UnitarySPartExists) (hLoc : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (hLN : AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces) (hGen : GenericElementAndOperatorSupport) (hDec : DecompositionForSubsetOfPlaces) (hIso : IsotypicVectorsLevelFixed)
    (hIwC : IwahoriMapsToConjugateIwahori) (hProjectiveLineFourPlaces : SphericalVectorsAtMostLine) (hPt : WeightZeroCuspGaloisPoint) (hOv : PlaceOverAndFrobeniusExist) (hFin : FinitelyManyRefinements) (hInt : RefinementEigenvaluesIntegral) (hRef : IwahoriEigenvectorGivesRefinement) (hHk : IwahoriDoubleCosetOperatorEq)
    (hSat : NatEqUnitMulPrimePow) : IwahoriLevelLifting := by
  intro d
  obtain ⟨N₁, hN⟩ := hLN d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hcard hIQ hBs
  obtain ⟨bad₁, hb₁⟩ := hN E p S J₀ hcard hIQ hBs
  obtain ⟨bad₃, hb₃⟩ := hGen E p S
  refine ⟨bad₁ ∪ bad₃, ?_⟩
  intro ℓ hℓ hbad hspl S₀ J hshp hJ₀ v hS hv hcv hJiw ι E₀ k r₀ w₀ lam X' lam' ρ a hw₀ hfsp hcw hlam hrep hX
  have hb1 : ℓ ∉ bad₁ := fun h => hbad (Finset.mem_union_left _ h)
  have hb3 : ℓ ∉ bad₃ := fun h => hbad (Finset.mem_union_right _ h)
  have hgen := hb₃ ℓ hℓ hb3 hspl S₀ v J a hS hv hcv hshp.cj hX
  obtain ⟨hPA, hFr, hFi⟩ := AutomorphicCohomology.PadicCoefficientRing.coefficientsContinuousFreeFinite_holds E p S₀ J k r₀ w₀ lam X' lam' ρ hw₀ hfsp hlam hrep
  obtain ⟨I, hIf, l, L, u, hdec, hl0⟩ := hDec hPart hLoc E p S₀ S J ι k r₀ w₀ lam X' lam' ρ hshp hw₀ hfsp hcw hlam hrep
  have hlg := hb₁ ℓ hℓ hb1 hspl S₀ J hshp hJ₀ ι (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S₀ v) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) a ρ
    (IwahoriInteriorStatements.genI p IwahoriModel.Rank.r S₀ v ℓ) I l L u hgen.1 hgen.2 hPA hFr hFi hdec
  obtain ⟨m, i, Pi, hPi, hmain⟩ := hlg
  subst hS
  have hvo : v ∉ UnitaryTraceFormula.ovP E p := fun h => hv (hshp.ov h)
  have hcoh : ∀ j, UnitaryTraceFormula.Coh 0 (Pi j) := fun j => by
    have h1 := (hPi j).1
    rwa [hl0 (i j)] at h1
  have hpt := fun j => hPt hGal hPol E p ι E₀ (sPlus S₀ v) (Pi j) (hshp.ov.trans hshp.sub) (hcoh j) (hPi j).2.1
    (hPi j).2.2.1
  choose x₀ hx₀ using hpt
  obtain ⟨M, x, hfam⟩ := LevelFamilyAssembly.family hOv hFin hInt ι E₀ S₀ v hvo Pi x₀
    (fun j o α hα => (hx₀ j).2 v o α hvo hcv hα)
  refine ⟨M, x, PolarizedColonIdeal.smul_mem_ptors_of_mem_pow hSat hPZ _ _ _ ?_⟩
  intro Q hQ y
  have hm := hmain (Option (IwahoriLiftEvaluationSums.SplitPlacesOff (sPlus S₀ v))) (IwahoriLiftEvaluationSums.IwahoriPlaceVariables (sPlus S₀ v)) (IwahoriLiftEvaluationSums.underlyingPlace v) (fun s => X (IwahoriLiftEvaluationSums.eV s))
    (IwahoriLiftEvaluationSums.zv p v) IwahoriLiftEvaluationSums.IwahoriPlaceDimensionBound {none} (rename IwahoriLiftEvaluationSums.fV Q) ?_ ?_ ?_ ?_ ?_ y
  · rwa [IwahoriLiftEvaluationSums.aeval_rename_fV, IwahoriLiftEvaluationSums.sum_F] at hm
  · rintro (_ | w) x'
    · exact ⟨hv, hX.2 x'⟩
    · exact ⟨LocalIsotypicDimensionBounds.not_mem_base w.2.1, hX.1 (w, x')⟩
  · rintro (_ | w) hb
    · exact absurd (Finset.mem_singleton_self _) hb
    · exact le_refl 1
  · rintro (_ | w)
    · exact hcv
    · exact w.2.2
  · rintro j (_ | w) e n y' he hy' hli
    · exact LocalIsotypicDimensionBounds.dim_v hJiw hshp.cj (hdec.K (i j)) (hdec.off (i j)) hIso hIwC hIwD hv hcv he (Pi j) y' hy' hli
    · exact LocalIsotypicDimensionBounds.dim_off hJiw hshp.cj (hdec.K (i j)) (hdec.off (i j)) hIso hProjectiveLineFourPlaces w.2.1 w.2.2 he (Pi j) y' hy' hli
  · intro j c hc
    exact EvaluationVanishing.ev_zero hIso hIwC hHk hRef hIwD hIwL ι hJiw hshp.cj (hdec.K (i j)) (hdec.off (i j)) hv hcv (Pi j) (x₀ j)
      (hx₀ j).1 x (hfam j) Q hQ c hc
end EigenformLift
end WeightedShifting
end
end
