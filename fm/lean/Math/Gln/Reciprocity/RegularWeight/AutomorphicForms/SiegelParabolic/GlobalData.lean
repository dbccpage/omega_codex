import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def BiActionSet {Γ ℋ 𝒢 : Type} [Group Γ] [Group ℋ] [Group 𝒢] (ι : Γ →* 𝒢) (j : ℋ →* 𝒢) : Type := 𝒢
section
variable {Γ ℋ 𝒢 : Type} [Group Γ] [Group ℋ] [Group 𝒢] (ι : Γ →* 𝒢) (j : ℋ →* 𝒢)
def BiActionSet.val : BiActionSet ι j ≃ 𝒢 := Equiv.refl _
end
@[reducible] def BiActionSet.left {Γ ℋ 𝒢 : Type} [Group Γ] [Group ℋ] [Group 𝒢] (ι : Γ →* 𝒢) (j : ℋ →* 𝒢) : MulAction Γ (BiActionSet ι j) where
  smul γ z := (ι γ * (show 𝒢 from z) : 𝒢)
  one_smul z := by show (ι 1 * _ : 𝒢) = _; rw [map_one, one_mul]
  mul_smul a b z := by show (ι (a * b) * _ : 𝒢) = ι a * (ι b * _); rw [map_mul, mul_assoc]
@[reducible] def BiActionSet.right {Γ ℋ 𝒢 : Type} [Group Γ] [Group ℋ] [Group 𝒢] (ι : Γ →* 𝒢) (j : ℋ →* 𝒢) : MulAction ℋ (BiActionSet ι j) where
  smul h z := ((show 𝒢 from z) * (j h)⁻¹ : 𝒢)
  one_smul z := by show (_ * (j 1)⁻¹ : 𝒢) = _; rw [map_one, inv_one, mul_one]
  mul_smul a b z := by show (_ * (j (a * b))⁻¹ : 𝒢) = _ * (j b)⁻¹ * (j a)⁻¹; rw [map_mul, mul_inv_rev, mul_assoc]
instance instAlgebraInvariantRing {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ) : Algebra A (𝒬.WeylInvariantLevelRing J n) :=
  ((𝒬.tW J n).comp (C.comp (Ideal.Quotient.mk _))).toAlgebra

def HasPackages {F : Type} [Field F] [NumberField F] {l q h : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (O : Type) [CommRing O] {A : Type}
    [CommRing A] [Algebra O A] (J : Ideal A) (η : Fin h → A) : Prop := (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) ∧
  ∀ (m : ℕ) (ℋ Γ Z : Type) [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z] (𝒬 : GlobalLevelData Λ m ℋ)
    (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m), 0 < m → 𝒬.Tame Z → Eqv c → Nonempty (CochainPackage 𝒬 J Γ Z η c)

section gl
variable (L : Fld) [NumberField L] (m : ℕ)
def AdelicGLBiSet : Type := BiActionSet (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m))
instance : MulAction (GLq L m) (AdelicGLBiSet L m) := BiActionSet.left _ _
instance : MulAction (GLa L m) (AdelicGLBiSet L m) := BiActionSet.right _ _
abbrev GLLines : Type := IntegralDuality.RepresentationLines (IntegralDuality.stdRep L (Fin m))
abbrev bdG : IntegralDuality.InvariantDownwardFamily (GLq L m) (GLLines L m) := (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep L (Fin m))).spanDownwardFamily
variable {L m} {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
structure GeneralLinearGlobalData (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) : Prop where
  K : 𝒬.K = levelAwayFromPrime l J
  proj : ∀ n g i, (𝒬.D n).p g i = localComponentGL (Λ.w n i) g
  emb : ∀ n g w', (∀ i, w' ≠ Λ.w n i) → localComponentGL w' ((𝒬.D n).j g) = 1
  inj : ∀ n, Function.Injective (Λ.w n)
  off : ∀ n i, Λ.w n i ∉ UnitaryTraceFormula.ovP L l ∧ J (Λ.w n i) = SymplecticTransfer.IntegralGLSubgroup _ (Fin m)
  ops : ∀ n i, (ix n i).1 ∉ UnitaryTraceFormula.ovP L l ∧ J (ix n i).1 = SymplecticTransfer.IntegralGLSubgroup _ (Fin m) ∧ (∀ a, (ix n i).1 ≠ Λ.w n a) ∧ (ix n i).2.1 ≤ m ∧
    opS ℤ (𝒬.X n i) - dbl ℤ (localToAdelicGL (ix n i).1) (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m))
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹) ∈ (Level.triv ℤ ((𝒬.D n).lev ⊥)).ideal
structure GeneralLinearAtP (l : ℕ) {𝒢 σ : Type} [Group 𝒢] (jp : GLa L m →* 𝒢) (J : LvJ L m) (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) : Prop where
  sur : Function.Surjective jp
  ker : ∀ g, jp g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1
  iot : P.ι = jp.comp (rationalToAdelicGL₅ L m)
  lev : ∀ g, g ∈ prodGL J ↔ g ∈ levelAwayFromPrime l J ∧ jp g ∈ P.K
variable [IsCMField L]
structure IsDbl (Λ : AuxiliaryLocalData L l q U) (Λ₂ : AuxiliaryLocalData L l (q + q) U) : Prop where
  κ : Λ₂.κ = Λ.κ
  fst : ∀ n i, ∃ h : Λ.w n i = Λ₂.w n (Fin.castAdd q i), Λ₂.π n _ = h ▸ Λ.π n i ∧ Λ₂.u n _ = h ▸ Λ.u n i
  snd : ∀ n i, ∃ h : cP (Λ.w n i) = Λ₂.w n (Fin.natAdd q i), (Λ₂.π n (Fin.natAdd q i)).val = UnitaryLift.cL h (Λ.π n i).val ∧
    (Λ₂.u n (Fin.natAdd q i)).val = UnitaryLift.cL h (Λ.u n i).val
  sep : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j
end gl

section uu
variable [Rank] (L : Fld) [NumberField L] [IsCMField L]
def levelFullAtPrime (l : ℕ) {L : Fld} [NumberField L] [IsCMField L] (Jt : AutomorphicCohomology.LocalLevelFamily L) : Subgroup (UUa L) :=
  unitaryProductLevel₂ fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jt w
def hU (l : ℕ) {L : Fld} [NumberField L] [IsCMField L] (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) : Subgroup (UUa L) :=
  unitaryProductLevel₂ fun w => if w ∈ S ∧ w ∉ UnitaryTraceFormula.ovP L l then Jt w else ⊤
variable {L}
def AdelicUnitaryBiSet (H : Subgroup (UUa L)) : Type := BiActionSet (rationalToAdelicUnitary₂ L) H.subtype
instance (H : Subgroup (UUa L)) : MulAction (UUq L) (AdelicUnitaryBiSet H) := BiActionSet.left _ _
instance (H : Subgroup (UUa L)) : MulAction H (AdelicUnitaryBiSet H) := BiActionSet.right _ _
variable (L) in
abbrev UnitaryLines : Type := IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep L).comp (MonoidHom.id _))
variable (L) in
abbrev bdU : IntegralDuality.InvariantDownwardFamily (UUq L) (UnitaryLines L) := (IntegralDuality.unitaryIsotropicSubspaces L (MonoidHom.id _)).spanDownwardFamily
variable {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
structure UnitaryGlobalData {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ) : Prop where
  K : 𝒬.K = (levelFullAtPrime l Jt).subgroupOf _
  proj : ∀ n g i, (𝒬.D n).p g i = unitaryLocalComponent (Λ.w n i) g.1
  emb : ∀ n g w', (∀ i, w' ≠ Λ.w n i ∧ w' ≠ cP (Λ.w n i)) → unitaryLocalComponent w' ((𝒬.D n).j g).1 = 1
  inj : ∀ n, Function.Injective (Λ.w n)
  off : ∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j
  ops : ∀ n i, (ix n i).1 ∉ S ∧ (∀ a, (ix n i).1 ≠ Λ.w n a ∧ (ix n i).1 ≠ cP (Λ.w n a)) ∧ (ix n i).2 ≤ 2 * Rank.r ∧ ∃ j, IsLocalUnitaryEmbedding (ix n i).1 j ∧
    opS ℤ ((𝒬.X n i).map Subtype.val) - dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (ix n i).1 (2 * Rank.r) (ix n i).2) ∈
      (Level.triv ℤ (((𝒬.D n).lev ⊥).map (hU l S Jt).subtype)).ideal
structure UnitaryDataAtPrime (l : ℕ) {𝒢 σ : Type} [Group 𝒢] (jp : UUa L →* 𝒢) (Jt : AutomorphicCohomology.LocalLevelFamily L) (P : HeckeMonoidDatum (UUq L) 𝒢 σ) : Prop where
  sur : Function.Surjective jp
  ker : ∀ g, jp g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1
  iot : P.ι = jp.comp (rationalToAdelicUnitary₂ L)
  lev : ∀ g, g ∈ unitaryProductLevel₂ Jt ↔ g ∈ levelFullAtPrime l Jt ∧ jp g ∈ P.K
variable [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
structure IsLoc (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) : Prop where
  inj : Function.Injective pv
  mem : ∀ w, w ∈ UnitaryTraceFormula.ovP L l ↔ ∃ v, w = pv v ∨ w = cP (pv v)
  sep : ∀ v v', cP (pv v) ≠ pv v'
  int : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1
  bas : ∃ b : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → L, (∀ i, star (b i) = b i) ∧ (∀ x : L, star x = x → ∃! c : Fin _ → ℚ, x = ∑ i, c i • b i) ∧
    ∀ y : ∀ v, Lc.K v, ∃! c : Fin _ → ℚ_[l], y = ∑ i, c i • fun v => (κ v).symm (algebraMap L _ (b i))
structure Glob (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) : Type where
  jU : UUa L →* Lc.G (2 * Rank.r)
  hjU : ∀ g v, (jU g v).val = (unitaryLocalComponent (pv v) g).val.map (κ v).symm
  prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r
  isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA
  π : siegel L →* GLq L Rank.r
  hπ : WeightedShifting.IsSiegelProjection π
  sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)
  hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0
  s : GLq L Rank.r →* siegel L
  hs : ∀ γ, rationalToAdelicUnitary₂ L (s γ).1 = (sA (rationalToAdelicGL₅ L Rank.r γ)).1
  jG : GLa L Rank.r →* Lc.dbl.G Rank.r
  hjG : ∀ g v i j, (jG g v).val i j = (jU (sA g).1 v.1).val (posB Rank.r v.2 i) (posB Rank.r v.2 j)
  ιP : siegel L →* Lc.Par Rank.r
  hιP : ∀ γ, (ιP γ).1 = jU (rationalToAdelicUnitary₂ L γ.1)
abbrev SiegelLinesAndSubspaces (π : siegel L →* GLq L Rank.r) : Type := IntegralDuality.RepresentationLines ((IntegralDuality.stdRep L (Fin Rank.r)).comp π)
abbrev bdP (π : siegel L →* GLq L Rank.r) : IntegralDuality.InvariantDownwardFamily (siegel L) (SiegelLinesAndSubspaces π) := (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep L (Fin Rank.r)).comp π)).spanDownwardFamily
structure CompatibleLevels (l : ℕ) (S : Finset (Pl L)) (J : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : Prop where
  good : IsHyperspecialOutsideLevel l J S
  shp : ∃ S₀ : Finset (Pl L), (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l ∧ AutomorphicCohomology.LevelShape l S₀ S Jt
  pr : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), x.1 ∈ unitaryProductLevel₂ Jt → prA x ∈ prodGL J
  sec : ∀ g ∈ prodGL J, (sA g).1 ∈ unitaryProductLevel₂ Jt
section rho
variable {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) {A : Type} [CommRing A] (J : Ideal A)
def IsHeckeOperatorElement (n : ℕ) (w : Pl L) (k : ℕ) (b : Bool) (x : 𝒬₂.R J n) : Prop := (k = 0 ∧ x = 1) ∨ ∃ i, ix₂ n i = (w, k, b) ∧ x = 𝒬₂.op J n i
structure IsRho (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) : Prop where
  o : ∀ n a, ρ n (𝒬t.o J n a) = 𝒬₂.o J n a
  op : ∀ n i, ∃ x y : ℕ → 𝒬₂.R J n, (∀ a ≤ Rank.r, IsHeckeOperatorElement 𝒬₂ ix₂ J n (twistedPlaceIndex n i).1 a true (x a) ∧ IsHeckeOperatorElement 𝒬₂ ix₂ J n (cP (twistedPlaceIndex n i).1) a false (y a)) ∧
    ρ n (𝒬t.op J n i) = ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
      (Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal : 𝒬₂.R J n) ^ (a * (Rank.r - b)) * x a * y b else 0
  fst : ∀ n i a, ρ n (𝒬t.δ J n (i, posB _ false a)) = 𝒬₂.δ J n (Fin.castAdd q i, a) ∧
    ρ n (𝒬t.t J n (i, posB _ false a)) = 𝒬₂.t J n (Fin.castAdd q i, a)
  snd : ∀ n i a, ρ n (𝒬t.δ J n (i, posB _ true a)) * 𝒬₂.δ J n (Fin.natAdd q i, a.rev) = 1 ∧
    ρ n (𝒬t.t J n (i, posB _ true a)) * 𝒬₂.t J n (Fin.natAdd q i, a.rev) = 1
def IsImageFamily (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (Pt : ∀ n, PlaceRankIndex q (2 * Rank.r) → 𝒬t.R J n) (P₂ : ∀ n, PlaceRankIndex (q + q) Rank.r → 𝒬₂.R J n) : Prop :=
  ∀ n i a, P₂ n (Fin.castAdd q i, a) = ρ n (Pt n (i, posB _ false a)) ∧
    (1 + P₂ n (Fin.natAdd q i, a.rev)) * (1 + ρ n (Pt n (i, posB _ true a))) = 1
def IsRhoW (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (ρW : ∀ n, 𝒬t.WeylInvariantLevelRing J n →ₐ[A] 𝒬₂.WeylInvariantLevelRing J n) : Prop :=
  ∀ n x, InvariantRing.val _ _ (ρW n x) = ρ n (InvariantRing.val _ _ x)
end rho
end uu
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (H : Subgroup (UUa L))
def OpenSiegelOrbit : Type := {g : UUa L // ∃ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), x.1⁻¹ * g ∈ H}
def siegelRationalToAdelic (L : Fld) [NumberField L] [IsCMField L] : siegel L →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) :=
  ((rationalToAdelicUnitary₂ L).comp (siegel L).subtype).codRestrict _ fun γ => by
    have h : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := γ.2
    show (UnitaryLift.mat (rationalToAdelicUnitary₂ L γ.1)).toBlocks₂₁ = 0
    refine Matrix.ext fun i j => ?_
    exact (congrArg (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (congrFun (congrFun h i) j)).trans (map_zero _)
instance : MulAction (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (OpenSiegelOrbit H) where
  smul x z := ⟨x.1 * z.1, z.2.elim fun y hy => ⟨x * y, by simpa [mul_assoc] using hy⟩⟩
  one_smul z := Subtype.ext (one_mul _)
  mul_smul a b z := Subtype.ext (mul_assoc _ _ _)
instance : MulAction (siegel L) (OpenSiegelOrbit H) := MulAction.compHom _ (siegelRationalToAdelic L)
instance : MulAction H (OpenSiegelOrbit H) where
  smul h z := ⟨z.1 * h.1⁻¹, z.2.elim fun y hy => ⟨y, by rw [← mul_assoc]; exact mul_mem hy (inv_mem h.2)⟩⟩
  one_smul z := Subtype.ext (by show z.1 * 1⁻¹ = _; simp)
  mul_smul a b z := Subtype.ext (by show z.1 * (a.1 * b.1)⁻¹ = z.1 * b.1⁻¹ * a.1⁻¹; rw [mul_inv_rev, mul_assoc])
structure IsUnipotentQuotient (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (Z₁ : Type) [MulAction H Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit H → Z₁) : Prop where
  sur : Function.Surjective b
  rel : ∀ z z', b z = b z' ↔ ∃ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 ∧ z' = x • z
  right : ∀ (h : H) z, b (h • z) = h • b z
  left : ∀ (γ : siegel L) z, b (γ • z) = γ • b z
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)]
  [∀ n, CommRing (R' n)]
def CohomologyVanishesAbove (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) : Prop := ∀ n (a : FiniteCoefficientModule A P.Δ) j,
  (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ → D < j → Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j)
def IsBijectiveOnFiniteModules {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) : Prop :=
  ∀ n (X : ModuleCat.{0} A), Finite X → (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A X) = ⊥ → Function.Bijective (τ n X)
def IsQuasiIsoOnFiniteModules {𝒳 𝒴 : PrimeToPFunctor A Γ U R} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : Prop :=
  ∀ n (a : FiniteCoefficientModule A P.bare.Δ) (f : indRep P.bare (𝒳.F n) a ⟶ indRep P.bare (𝒴.F n) a), (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ →
    (∀ (v : IndS P.bare (𝒳.F n) a) g, (show IndS P.bare (𝒴.F n) a from f.hom v).1 g = τ n _ (v.1 g)) →
    ∀ j, Function.Bijective (hm (coefficientChangeMap 𝒜 ℬ f) j)
def SiegelZigzag₂ {Γ' Y' : Type} [Group Γ'] [MulAction Γ' Y'] (φ : Γ' →* Γ) (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ' U R') (ρ : ∀ n, R n →+* R' n)
    (P : HeckeMonoidDatum Γ 𝒢 σ) (ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y') : Prop :=
  ∃ (𝒳₀ 𝒳₁ : PrimeToPFunctor A Γ' U R) (τ : _) (τ' : _) (ι : _) (r : _), (𝒳₀.s = 𝒳.s ∧ 𝒳₀.I = 𝒳.I ∧ 𝒳₀.κ = 𝒳.κ) ∧ (𝒳₁.s = 𝒳.s ∧ 𝒳₁.I = 𝒳.I ∧ 𝒳₁.κ = 𝒳.κ) ∧
    (𝒴.I = 𝒳.I ∧ 𝒴.κ = 𝒳.κ ∧ ∀ n a, 𝒴.s n a = ρ n (𝒳.s n a)) ∧
    SemilinearNatMap (𝒳.inf φ) 𝒳₀ (fun _ => Eq) τ ∧ SemilinearNatMap 𝒳₀ (𝒳.inf φ) (fun _ => Eq) τ' ∧ (∀ n X v, τ n X (τ' n X v) = v) ∧
    SemilinearNatMap 𝒳₁ 𝒳₀ (fun _ => Eq) ι ∧ IsQuasiIsoOnFiniteModules ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all ℬ' ∧ IsQuasiIsoOnFiniteModules (Y := Y') ι (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp ∧
    SemilinearNatMap 𝒳₁ 𝒴 (fun n x y => y = ρ n x) r ∧ IsBijectiveOnFiniteModules r
end
def TensorExtensionRing.tensorRightMap {O : Type} (A : Type) [CommRing O] [CommRing A] [Algebra O A] {R₀ R₀' : Type} [CommRing R₀] [Algebra O R₀] [CommRing R₀']
    [Algebra O R₀'] (ρ : R₀ →ₐ[O] R₀') : TensorExtensionRing O A R₀ →+* TensorExtensionRing O A R₀' := (Algebra.TensorProduct.map ρ (AlgHom.id O A)).toRingHom
def IsGenU [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {S : Finset (Pl L)}
    {Jt : AutomorphicCohomology.LocalLevelFamily L} (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ) {A : Type} [CommRing A] (J : Ideal A) (n ℓ : ℕ)
    (g : 𝒬.T J n) : Prop := ∃ t : Pl L → ℕ → 𝒬.T J n, g = ∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧
  ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → t w 0 = 1 ∧ ∀ k, 1 ≤ k → k ≤ 2 * Rank.r → ∃ i, ix n i = (w, k) ∧ t w k = X i

namespace T
def SiegelDataOfZigzag : Prop := TowerLongExactSequence → TwLaw → TwMaps → ∀ (A Γ Γ' 𝒢 σ Y Y' : Type) [CommRing A] [Group Γ] [Group Γ'] [Group 𝒢] [MulAction Γ Y]
  [MulAction Γ' Y'] [Nonempty Y'] (U : Ultrafilter ℕ) (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (𝒮 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y') (m : IntegralDuality.Mor IntegralDuality.InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ' U R') (ρ : ∀ n, R n →+* R' n) (P : HeckeMonoidDatum Γ 𝒢 σ)
  (M : ProfiniteCoefficientModule A P.Δ) (θ : ∀ n, MvPolynomial σ (R n)) (q : ℕ), m.Strat → ℬ.FamilyLe 𝒮 →
  (∀ B : Set Y, B.Finite → B.Nonempty → 𝒮.mem B → ¬ ℬ.mem B → ∃ γ : Γ, (γ • ·) '' B ⊆ Set.range m.ψ) → SiegelZigzag₂ m.φ 𝒳 𝒴 ρ P ℬ' →
  IsTopologicallyNilpotentOn 𝒳.I M → (𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).Bdd U → (𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).Bdd U →
  (𝒴.cy (P.comapGlobalGroup m.φ) IntegralDuality.InvariantDownwardFamily.all ℬ' M).Bdd U → (𝒴.cy (Y := Y') (P.comapGlobalGroup m.φ) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).Bdd U →
  SiegelStratumModuleData (Nc' := ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (q + 1)) (piMvPolynomialMap σ ρ)
    ((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U q)
    ((((𝒴.tw (P.comapGlobalGroup m.φ) M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := ℬ') (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
      fun _ _ x => False.elim x).cone (piMvPolynomialMap σ ρ θ)).lm U q)
def ZigzagExtendsBase : Prop := ExtEx → ∀ (O A Γ Γ' 𝒢 σ Y' : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group Γ'] [Group 𝒢]
  [MulAction Γ' Y'] (U : Ultrafilter ℕ) (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] [∀ n, Algebra O (R n)]
  [∀ n, Algebra O (R' n)] (φ : Γ' →* Γ) (𝒳 : PrimeToPFunctor O Γ U R) (𝒴 : PrimeToPFunctor O Γ' U R') (ρ : ∀ n, R n →ₐ[O] R' n) (P : HeckeMonoidDatum Γ 𝒢 σ) (ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y')
  (𝒳A : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R n)) (𝒴A : PrimeToPFunctor A Γ' U fun n => TensorExtensionRing O A (R' n)) e e', IsExt 𝒳 𝒳A e → IsExt 𝒴 𝒴A e' →
  (∀ n X, Function.Bijective (e n X)) → (∀ n X, Function.Bijective (e' n X)) → 𝒴A.I = 𝒳A.I →
  SiegelZigzag₂ φ 𝒳 𝒴 (fun n => (ρ n : R n →+* R' n)) P ℬ' → SiegelZigzag₂ φ 𝒳A 𝒴A (fun n => TensorExtensionRing.tensorRightMap A (ρ n)) P ℬ'
def SiegelStratumInflation : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (π : siegel L →* GLq L Rank.r) (s : GLq L Rank.r →* siegel L),
  0 < Rank.r → WeightedShifting.IsSiegelProjection π → (∀ g, π (s g) = g) →
  (∃ m : IntegralDuality.Mor IntegralDuality.InvariantDownwardFamily.all (bdP π) (bdU L) ((IntegralDuality.unitaryIsotropicSubspaces L (MonoidHom.id _)).lt Rank.r).spanDownwardFamily, m.φ = (siegel L).subtype ∧ m.Strat ∧
    IntegralDuality.InvariantDownwardFamily.FamilyLe ((IntegralDuality.unitaryIsotropicSubspaces L (MonoidHom.id _)).lt Rank.r).spanDownwardFamily (bdU L) ∧
    ∀ B : Set (UnitaryLines L), B.Finite → B.Nonempty → (bdU L).mem B → ¬ ((IntegralDuality.unitaryIsotropicSubspaces L (MonoidHom.id _)).lt Rank.r).spanDownwardFamily.mem B →
      ∃ γ : UUq L, (γ • ·) '' B ⊆ Set.range m.ψ) ∧ Nonempty (SiegelLinesAndSubspaces π) ∧ Nonempty (GLLines L Rank.r) ∧ Nonempty (UnitaryLines L) ∧
  Infl π s IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (IntegralDuality.InvariantDownwardFamily.all (Y := GLLines L Rank.r)) IntegralDuality.InvariantDownwardFamily.emp (Y' := SiegelLinesAndSubspaces π) ∧
  Infl π s IntegralDuality.InvariantDownwardFamily.all (bdP π) IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) ∧ Infl π s (bdP π) IntegralDuality.InvariantDownwardFamily.emp (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp
def GlobEx : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) κ, IsLoc Lc pv κ → Nonempty (Glob Lc pv κ) ∧ ∀ 𝒢 : Glob Lc pv κ,
  (Function.Surjective 𝒢.jU ∧ ∀ g, 𝒢.jU g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1) ∧
  (Function.Surjective 𝒢.jG ∧ ∀ g, 𝒢.jG g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1) ∧ (∀ g, 𝒢.π (𝒢.s g) = g) ∧
  (∀ γ, 𝒢.prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L _ (𝒢.π γ)) ∧
  (∀ γ v i j, (𝒢.jG (rationalToAdelicGL₅ L _ (𝒢.π γ)) v).val i j = ((𝒢.ιP γ).1 v.1).val (posB _ v.2 i) (posB _ v.2 j)) ∧
  (∀ γ v i j, ((𝒢.ιP (𝒢.s γ)).1 v).val (posB _ false i) (posB _ true j) = 0) ∧ (∀ γ ∈ 𝒢.π.ker, 𝒢.ιP γ = 1 → γ = 1) ∧
  KernelSpansUnipotentBlocks 𝒢.π 𝒢.ιP (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ∧
  (∀ g v i j, (𝒢.jG g (v, false)).val i j = (κ v).symm ((localComponentGL (pv v) g).val i j)) ∧
  ∀ g v i j, κ v ((𝒢.jG g (v, true)).val i j) = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((localComponentGL (cP (pv v)) g⁻¹).val j.rev i.rev)
def LevEx : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) κ (𝒢 : Glob Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r), IsLoc Lc pv κ →
  UnitaryLift.Unr L → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → IsHyperspecialOutsideLevel l J S → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  (∃ w₀ ∈ S, w₀ ∉ UnitaryTraceFormula.ovP L l ∧ ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : 𝓞 L) ∈ w₀.asIdeal ∧ ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J w, ∀ i j,
    Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2)) →
  (∀ g, g ∈ prodGL J ↔ g ∈ levelAwayFromPrime l J ∧ 𝒢.jG g ∈ Lc.dbl.SemilocalIwahoriSubgroup Rank.r) ∧ ∃ Jt, CompatibleLevels l S J Jt 𝒢.prA 𝒢.sA ∧
    (∀ g, g ∈ unitaryProductLevel₂ Jt ↔ g ∈ levelFullAtPrime l Jt ∧ 𝒢.jU g ∈ Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) ∧
    ∀ v, Jt (pv v) = AutomorphicRepresentationsGL.Iw (pv v) (2 * Rank.r) ∧ Jt (cP (pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))
def AuxiliaryLevelDataExists : Prop := (∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (J : LvJ L m) S,
    IsHyperspecialOutsideLevel l J S → (∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S) →
    (∀ Sn : ℕ → Finset (Pl L), (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) → ∃ (𝒬 : GlobalLevelData Λ m (GLa L m)) (e : ∀ n, 𝒬.I n ≃ WeightedShifting.IxG m (Sn n)),
      GeneralLinearGlobalData 𝒬 J fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2)) ∧
    (∀ (𝒬 : GlobalLevelData Λ m (GLa L m)) ix, GeneralLinearGlobalData 𝒬 J ix → 𝒬.Tame (AdelicGLBiSet L m)) ∧ SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) ∧
    ((∀ n i j, cP (Λ.w n i) ≠ Λ.w n j) → ∃ Λ₂, IsDbl Λ Λ₂)) ∧
  ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (Jt : AutomorphicCohomology.LocalLevelFamily L) S S₀,
    AutomorphicCohomology.LevelShape l S₀ S Jt → (∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ Sn : ℕ → Finset (Pl L), (∀ n, S ⊆ Sn n ∧ (∀ w ∈ Sn n, cP w ∈ Sn n) ∧ ∀ i, Λ.w n i ∈ Sn n) →
      ∃ (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (e : ∀ n, 𝒬.I n ≃ UnitaryTraceFormula.Ix (2 * Rank.r) (Sn n)), UnitaryGlobalData 𝒬 fun n i => ((e n i).1.1, (e n i).2)) ∧
    (∀ (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) ix, UnitaryGlobalData 𝒬 ix → 𝒬.Tame (AdelicUnitaryBiSet (hU l S Jt)) ∧ 𝒬.Tame (OpenSiegelOrbit (hU l S Jt))) ∧
    SMulCommClass (UUq L) (hU l S Jt) (AdelicUnitaryBiSet (hU l S Jt)) ∧ SMulCommClass (siegel L) (hU l S Jt) (OpenSiegelOrbit (hU l S Jt))
end T
end Classicality
end
end
