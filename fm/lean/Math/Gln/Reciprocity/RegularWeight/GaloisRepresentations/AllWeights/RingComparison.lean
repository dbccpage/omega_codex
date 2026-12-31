import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
abbrev TaylorWilesVariableIndexGL (m q : ℕ) (S₁ : Finset (Pl L)) : Type := IxG m S₁ ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))
abbrev TaylorWilesLevelData₂ (E : Cf l) (J : LvJ L m) (S : Finset (Pl L)) (q n : ℕ) := TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)
def HasOnlySplitSphericalVars (E₀ : Fld) {S₁ : Finset (Pl L)} {R : Type} [CommRing R] (t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) R) : Prop :=
  ∀ z : IxG m S₁, Sum.inl z ∈ t.vars → UnitarySimilitudeShimura.SplitE E₀ z.1.1
def KillsSplitPolynomials (E₀ : Fld) {S₁ : Finset (Pl L)} {A : Type} [CommRing A] (x : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E) →+* A)
    (I : Ideal (HeckeRingGLTaylorWiles l m q S₁)) : Prop := ∀ t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E), t.map (integersInclusion E) ∈ I → HasOnlySplitSphericalVars E₀ t → x t = 0
variable (Y : TaylorWilesLevelData₂ E J S q n)
def tY (v : Pl L) (k : ℕ) : Y.T₁ := if k = 0 then 1 else
  if h : ∃ a : Y.I, (Y.inj a).1.1 = v ∧ (Y.inj a).2.val + 1 = k then X (Sum.inl h.choose) else 0
def extendHeckePoint (S₁ : Finset (Pl L)) {A : Type} [CommRing A] (x : Y.T₁ →+* A) : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) (OE E) →+* A :=
  eval₂Hom (x.comp C) (Sum.elim
    (fun z => if z.2.2 then x (tY Y z.1.1 z.2.1) else x (tY Y z.1.1 (m - z.2.1)) * Ring.inverse (x (tY Y z.1.1 m)))
    (Sum.elim (fun z => x (X (Sum.inr (Sum.inl z)))) (Sum.elim (fun z => x (X (Sum.inr (Sum.inr z))))
      fun z => x (tY Y (cP (Y.w z.1)) z.2))))
def centralHeckeMonoid : Submonoid Y.T₁ := Submonoid.closure (Set.range fun a : Y.I => tY Y (Y.inj a).1.1 m)
def pullbackHeckeIdeal (E₀ : Fld) (S₁ : Finset (Pl L)) (I : Ideal (HeckeRingGLTaylorWiles l m q S₁)) : Ideal Y.T₁ :=
  (Ideal.span (extendHeckePoint Y S₁ (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) ''
    {t | t.map (integersInclusion E) ∈ I ∧ HasOnlySplitSphericalVars E₀ t})).comap (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)))
def latticeRepOverIntegers {Γ : Type} [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) : Γ →* Matrix (Fin d) (Fin d) (Ol l) :=
  (integersInclusion E).mapMatrix.toMonoidHom.comp W
abbrev TaylorWilesCongruenceCohomology {S₂ S' : Finset (Pl L)} {M d : ℕ} {w : Fin q → Pl L} (a : (levelTaylorWiles l m q M S₂ w).Act (HeckeRingGLTaylorWiles l m q S'))
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (h : arithmeticGroupOfLevel m S₂ J ≤ levelArithmeticSubgroup l J) (b j : ℕ) :=
  AutomorphicCohomology.coefficientCohomology a (wRep l b d ((latticeRepOverIntegers W).comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S₂ J).subtype) j
def faceAnnihilator {S' : Finset (Pl L)} (A' : (hyperspecialAwayLevel l m S').Act (HeckeRingGLAwayS l m S')) (m' : Pl L → ℕ) (k B : ℕ) : Ideal (HeckeRingGLAwayS l m S') :=
  sSup {I | KillsFaceCohomology A' m' k B I}
structure DeepFaceLevel (l : ℕ) [Fact l.Prime] (m : ℕ) (S' : Finset (Pl L)) (m₀ : Pl L → ℕ) (k : ℕ) where
  A : (hyperspecialAwayLevel l m S').Act (HeckeRingGLAwayS l m S')
  lev : Pl L → ℕ
  sph : IsSphG l A
  off : ∀ v ∈ S', v ∉ UnitaryTraceFormula.ovP L l → lev v = m₀ v
  deep : ∀ v ∈ UnitaryTraceFormula.ovP L l, k * Module.finrank ℚ L ≤ lev v
structure GaloisPointFamilies (ι : Ql l ≃+* ℂ) (E₀ : Fld) (iw : Prop) (m A B' Ew b : ℕ) (S S₂ : Finset (Pl L)) (m₀ : Pl L → ℕ)
    (w : Fin q → Pl L) (φ τ : Fin q → G) : Type 1 where
  J₀ : Type
  J₁ : Type
  Ja : Pl L → Bool → Type
  f₀ : Fintype J₀
  f₁ : Fintype J₁
  fa : ∀ a s, Fintype (Ja a s)
  X₀ : J₀ → GPt l ι E₀ (2 * m) (addTaylorWilesPlaces S w)
  X₁ : J₁ → TaylorWilesGaloisPoint l ι E₀ (2 * m) q m Ew (addTaylorWilesPlaces S₂ w) w φ τ
  Xa : ∀ a s, Ja a s → GPt l ι E₀ (2 * m) (addTaylorWilesPlaces S w)
  ja : Pl L → Bool → ℤ
  F₀ : DeepFaceLevel l m (addTaylorWilesPlaces S w) m₀ b
  F₁ : DeepFaceLevel l m (addTaylorWilesPlaces S₂ w) m₀ b
  Fa : Pl L → DeepFaceLevel l m (addTaylorWilesPlaces S w) m₀ b
  u₀ : ∀ i, UnrOffQ (addTaylorWilesPlaces S w) (X₀ i).r
  u₁ : ∀ i, UnrOffQ (addTaylorWilesPlaces S₂ w) (X₁ i).r
  ok : ∀ a ∈ UnitaryTraceFormula.ovP L l, ∀ s, OkJ m A B' (ja a s) ∧ ∀ i, IsRegAlgConjSelfDualCuspidalPoint ι iw B' a (Xa a s i)
def twistedSatakeGeneric (l : ℕ) [Fact l.Prime] (m : ℕ) (S' : Finset (Pl L)) (j : ℤ) (ℓ : ℕ) : HeckeRingGLAwayS l m S' :=
  (l : HeckeRingGLAwayS l m S') * siegelSatake l m S' j (gen l (2 * m) S' ℓ)
section run
variable {ι : Ql l ≃+* ℂ} {E₀ : Fld} {iw : Prop} {A B' Ew b : ℕ} {S₂ : Finset (Pl L)} {m₀ : Pl L → ℕ} {w : Fin q → Pl L}
  {φ τ : Fin q → G} (R : GaloisPointFamilies ι E₀ iw m A B' Ew b S S₂ m₀ w φ τ) (cv : Pl L → (Ol l)ˣ) (B ℓ : ℕ)
def GaloisPointFamilies.I₀ (j : ℤ) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)) := (Ideal.span {twistedSatakeGeneric l m _ j ℓ} *
  (galoisPointVanishingIdeal l ι R.X₀).map (siegelSatake l m _ j) * faceAnnihilator R.F₀.A R.F₀.lev b B).map (rename Sum.inl)
def GaloisPointFamilies.I₁ (j : ℤ) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ w)) := Ideal.span {heckeOperatorScaling l m q _ w cv (rename Sum.inl (twistedSatakeGeneric l m _ j ℓ))} *
  ((scaledVanishingIdeal R.X₁).map (satakeTaylorWiles l m q _ w j)).map (heckeOperatorScaling l m q _ w cv) * (faceAnnihilator R.F₁.A R.F₁.lev b B).map (rename Sum.inl)
def GaloisPointFamilies.GenericVanishingIdealAt (a : Pl L) : Ideal (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)) :=
  (Ideal.span {twistedSatakeGeneric l m _ (R.ja a true) ℓ * twistedSatakeGeneric l m _ (R.ja a false) ℓ} * (galoisPointVanishingIdeal l ι (R.Xa a true)).map (siegelSatake l m _ (R.ja a true)) *
    (galoisPointVanishingIdeal l ι (R.Xa a false)).map (siegelSatake l m _ (R.ja a false)) * faceAnnihilator (R.Fa a).A (R.Fa a).lev b B).map (rename Sum.inl)
def GaloisPointFamilies.All (N : ℕ) (Φ : ∀ S' : Finset (Pl L), Ideal (HeckeRingGLTaylorWiles l m q S') → Prop) : Prop :=
  (∀ j : ℕ, A ≤ j → j ≤ A + 2 * m + 1 → Φ _ (R.I₀ B ℓ j ^ N) ∧ Φ _ (R.I₁ cv B ℓ j ^ N)) ∧ ∀ a ∈ UnitaryTraceFormula.ovP L l, Φ _ (R.GenericVanishingIdealAt B ℓ a ^ N)
end run
def AnnihilatesCohomology {d : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (b : ℕ) (f : Y.T₁) : Prop :=
  ∀ j, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f
def twistedBlockResultant (l : ℕ) [Fact l.Prime] (m : ℕ) (S' : Finset (Pl L)) (j : ℤ) (ℓ : ℕ) : HeckeRingGLAwayS l m S' :=
  ∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' w i true)
    ((UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m S' (cP w) i false).comp
      (Polynomial.C (C ((qu l w ^ ((m : ℤ) + 2 * j) : (Ol l)ˣ) : Ol l)) * Polynomial.X)) m m
def genAll (l : ℕ) [Fact l.Prime] (m q A B' : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (cv : Pl L → (Ol l)ˣ) (ℓ : ℕ) : HeckeRingGLTaylorWiles l m q S' :=
  ∏ j ∈ (Finset.Icc (-((B' + A + 3 * m + 1 : ℕ) : ℤ)) (B' + A + 3 * m + 1 : ℕ)).filter (OkJ m A (B' + A + 3 * m + 1)),
    (rename Sum.inl (twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ) * heckeOperatorScaling l m q S' w cv (rename Sum.inl (twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ)))
def IsClearedGenericElement (E₀ : Fld) (A B' : ℕ) (S' : Finset (Pl L)) (cv : Pl L → (Ol l)ˣ) (ℓ : ℕ) (g : MvPolynomial Y.I (OE E)) : Prop :=
  ∃ (t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E)) (D : centralHeckeMonoid Y) (u : (OE E)ˣ), t.map (integersInclusion E) = genAll l m q A B' S' Y.w cv ℓ ∧ HasOnlySplitSphericalVars E₀ t ∧
    algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (rename Sum.inl g) =
      algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) ((D : Y.T₁) * C (u : OE E)) * extendHeckePoint Y S' (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))) t
def LocalGlobalClause (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (ε' : ℝ → ℝ) (Kf : ℕ → ℝ → ℕ → ℕ)
    (Cw Ct Ck : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q) (g : MvPolynomial Y.I (OE E))
    (Hx : ∀ (E' : Cf l) (K : ℕ), (Y.T₁ →+* Trc E' K) → Prop) : Prop :=
  ∀ (a₂ : ℕ) (ε : ℝ) (K K' : ℕ) (E' : Cf l) (hE : E ≤ E') (x : Y.T₁ →+* Trc E' K)
    (t δ : Fin q × Fin m → OE E'), 0 < ε → Kf a₂ ε K' ≤ K → K ≤ b → FiniteDimensional ℚ_[l] E' →
    Hx E' K x → (∀ o, x (C o) = mkT E' K (incO hE o)) → (∀ z, IsUnit (t z)) → (∀ D ∈ centralHeckeMonoid Y, IsUnit (x D)) →
    (∃ o : OE E', mkT E' K o = x (rename Sum.inl g) ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖) →
    (∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) →
    (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ a ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, a))) →
    (∀ a, (Y.inj a).1.1 ∈ Cw → HasRepresentativeNear (ε' ε) (x (X (Sum.inl a))) (θ' (Y.inj a))) → (∀ z, ‖(δ z : Ql l) - 1‖ ≤ ε' ε) →
    (∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun a => t (z.1, a)) (z.2.val + 1) : OE E') : Ql l) - θ' (Y.sph z)‖ ≤ ε' ε) →
    ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
      TorsionRepOfLevel L T R' 𝒯 Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) ρ ∧
      (∀ a P φ, (Y.inj a).1.1 ∈ Ct → (Y.inj a).2.val = 0 → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ →
        Cmn (x (X (Sum.inl a))) (ρ φ⁻¹).trace) ∧
      ∀ a P φ, (Y.inj a).1.1 ∈ Ck → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ →
        Cmn (((-1) ^ ((Y.inj a).2.val + 1) * (Ideal.absNorm (Y.inj a).1.1.asIdeal : Trc E' K) ^
          (((Y.inj a).2.val + 1) * (Y.inj a).2.val / 2)) * x (X (Sum.inl a)))
          ((ρ φ⁻¹).charpoly.coeff (m - ((Y.inj a).2.val + 1)))
end defs
def heckeComparisonPlaces (l c m : ℕ) (E₀ L : Fld) [NumberField L] [IsCMField L] : Set (Pl L) :=
  {w | UnitarySimilitudeShimura.SplitE E₀ w ∧ ∀ k, 0 < k → k ≤ m → ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1}
def torsionBoxOf {l : ℕ} [Fact l.Prime] (m : ℕ) (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop) : TorsionLocalCondition l (Fin m) := fun k P E' K ρ =>
  ∃ (κ : Type) (_ : Fintype κ) (n : κ → ℕ) (σ : ∀ j, Rep (n j) (Ol l)) (D : Set G), D ⊆ AutomorphyLiftingStatement.loc k P ∧
    (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D ∧ (∀ j, Bx (n j) k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[l], (∀ g ∈ c.support, g ∈ D) → (∀ j, (c.sum fun g a => a • (AutomorphyLiftingStatement.gen (σ j) g).val) = 0) →
      ∀ ρ' : G → Matrix (Fin m) (Fin m) (OE E'), (∀ g ∈ D, (ρ' g).map (mkT E' K) = ρ g) →
        FramedDeformation.CrystallineBox.Small K (c.sum fun g a => a • (ρ' g).map ((↑) : OE E' → Ql l))
def CyclotomicTwistLocalCondition {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E₀ : Fld) (iw : Prop) (m B' : ℕ)
    (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop) : Prop :=
  ∀ a ∈ UnitaryTraceFormula.ovP L l, ∀ (S : Finset (Pl L)) (x : GPt l ι E₀ (2 * m) S) (P : Ideal Zb) (e : ℤ) (σ : Rep (2 * m) (Ol l)),
    IsRegAlgConjSelfDualCuspidalPoint ι iw B' a x → TameTaylorWilesSystems.Ov a P → |e| ≤ B' + m → IsRep (AutomorphyLiftingStatement.loc L P) σ →
    (∀ g ∈ AutomorphyLiftingStatement.loc L P, (AutomorphyLiftingStatement.gen σ g).val = eps l g ^ e • (AutomorphyLiftingStatement.gen x.r g).val) → Bx (2 * m) L P σ
structure InitialGaloisDatum {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (iw : Prop) (A : ℕ)
    (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l)) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) : Prop where
  one : 1 < m
  bd : ∀ τ i, |wt τ i| ≤ A
  fld : AdmissibleFieldData l m L E₀ S
  good : IsHyperspecialOutsideLevel l J S
  atl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w
  wt : π'.Wt wt
  rep : IsRep (Gal L) R'
  irr : Submodule.span (Ql l) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤
  isPrincipalCongruenceLevel₂ : IsPrincipalCongruenceLevel l J
  sph : ∀ w ∉ S, (π'.loc w).Sph
  frob : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))
def DSp : Prop := ∀ m A : ℕ, ∃ B' : ℕ, ∀ (iw : Prop) (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop), (∀ z : Qb, z ^ l = 1 → z ∈ L) →
  InitialGaloisDatum ι iw A wt J S E₀ R' π' → CyclotomicTwistLocalCondition (L := L) ι E₀ iw m B' Bx → NormFunctor.DegreeShiftingWithHeckePolynomials ι wt J S E₀ (torsionBoxOf m Bx) R'
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open NormFunctor (LvJ levelArithmeticSubgroup LatOf)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def DeepLevelClassesAllTwists (n : ℕ) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ v, m₀ (cP v) = m₀ v) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (k : ℕ) (m : Pl F → ℕ), (∀ v ∉ UnitaryTraceFormula.ovP F p, m v = m₀ v) → (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m v) →
  ∀ A' : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p A' →
  ∃ (m' : Pl F → ℕ) (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S),
    (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' v) ∧ (∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP F p → m' v = m₀ v) ∧ (∀ i, UnrOffQ S (x i).r) ∧
    ∀ (j : ℤ), ∀ q ≤ B, Kills ((Ideal.span {twistedSatakeGeneric p n S j ℓ} * (galoisPointVanishingIdeal p ι x).map (siegelSatake p n S j) * faceAnnihilator A' m' k B) ^ N)
      (HeckeCohomologyGL p A' (cong n S m) k q)
def DeepGOf : Prop := TwK → ∀ n, 0 < n → DeepLevelAllClasses n → DeepLevelClassesAllTwists n
def DnA : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l) (J : LvJ L m)
  (wt : (L →+* ℂ) → Fin m → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V) (d b : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)), AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W → ∃ r₀ : ℕ,
  ∀ (T : Type) [CommRing T] [Algebra (Ol l) T] (Lv : ArithmeticGroupCohomology.Level (Ol l) (GLa L m)) (a : Lv.Act T) (j : ℕ) (S₂ : Finset (Pl L))
    (J' : LvJ L m) (mm : Pl L → ℕ) (h : arithmeticGroupOfLevel m S₂ J' ≤ levelArithmeticSubgroup l J) (I : Ideal T), UnitaryTraceFormula.ovP L l ⊆ S₂ →
    (∀ v ∈ S₂, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (mm v) ≤ J' v ∧ J' v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) → (∀ v ∈ UnitaryTraceFormula.ovP L l, r₀ ≤ mm v) →
    (∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol l) (cong m S₂ mm) (Ok l b)) ((rationalToAdelicGL₅ L m).comp (cong m S₂ mm).subtype) i)) →
    Kills (I ^ (j + 1)) (AutomorphicCohomology.coefficientCohomology a (wRep l b d ((latticeRepOverIntegers W).comp (Subgroup.inclusion h))) ((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S₂ J').subtype) j)
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedFaceAnnihilator
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F))
theorem tw_add (i j : ℤ) (t : HeckeRingGLAwayS p n S) : tw p n S i (tw p n S j t) = tw p n S (i + j) t := by
  have : (tw p n S i).comp (tw p n S j) = tw p n S (i + j) := by
    ext1 x
    simp only [tw, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_add]
    congr 4
    split_ifs <;> ring
  exact AlgHom.congr_fun this t
theorem tw_zero (t : HeckeRingGLAwayS p n S) : tw p n S 0 t = t := by
  have : tw p n S 0 = AlgHom.id _ _ := by
    ext1 x
    simp [tw]
  rw [this]; rfl
theorem twist_satakeUnitary (j : ℤ) (t : HeckeRingUnitaryAwayS p (2 * n) S) : tw p n S j (siegelSatake p n S 0 t) = siegelSatake p n S j t := by
  simp only [siegelSatake, AlgHom.comp_apply]
  rw [tw_zero]
def forgetAux : HeckeRingGLTaylorWiles p n 0 S →ₐ[Ol p] HeckeRingGLAwayS p n S := aeval (Sum.elim X fun _ => 0)
def heckeRingUnitaryInclusion (N m : ℕ) : HeckeRingUnitaryAwayS p N S →ₐ[Ol p] HeckeRingUnitaryTaylorWiles p N 0 m S := rename Sum.inl
theorem forget_rename_inl (t : HeckeRingGLAwayS p n S) : forgetAux p n S (rename Sum.inl t) = t := by
  have : (forgetAux p n S).comp (rename Sum.inl) = AlgHom.id _ _ := by
    ext1 x
    simp [forgetAux]
  exact AlgHom.congr_fun this t
theorem satakeTaylorWiles_inl (w : Fin 0 → Pl F) (t : HeckeRingUnitaryAwayS p (2 * n) S) :
    satakeTaylorWiles p n 0 S w 0 (rename Sum.inl t) = rename Sum.inl (siegelSatake p n S 0 t) := by
  have : (satakeTaylorWiles p n 0 S w 0).comp (rename Sum.inl) = (rename Sum.inl).comp (siegelSatake p n S 0) := by
    ext1 x
    simp [satakeTaylorWiles]
  exact AlgHom.congr_fun this t
theorem lev_eq (M : ℕ) (w : Fin 0 → Pl F) : hyperspecialAwayLevel p n S = levelTaylorWiles p n 0 M S w := by
  unfold hyperspecialAwayLevel levelTaylorWiles
  congr 2
def actF (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) : (hyperspecialAwayLevel p n S).Act (HeckeRingGLTaylorWiles p n 0 S) where
  op t := a.op (forgetAux p n S t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
theorem exAct (M : ℕ) (w : Fin 0 → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (hA : IsSphG p A) :
    ∃ a : (levelTaylorWiles p n 0 M S w).Act (HeckeRingGLTaylorWiles p n 0 S), IsHeckeActionGLTaylorWiles ϖ u a ∧ ∀ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ) (I : Ideal (HeckeRingGLAwayS p n S)),
      Kills (I.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles p n 0 S)) (TaylorWilesLevelCohomology a Γ k q) → Kills I (HeckeCohomologyGL p A Γ k q) := by
  have key : ∀ (L : ArithmeticGroupCohomology.Level (Ol p) (ArithmeticGroupCohomology.GLa F n)) (h : hyperspecialAwayLevel p n S = L), ∃ a : L.Act (HeckeRingGLTaylorWiles p n 0 S),
      (∀ x : IxG n S, a.op (X (Sum.inl x)) - ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
        (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ L.ideal) ∧
      ∀ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k q : ℕ) (I : Ideal (HeckeRingGLAwayS p n S)),
        Kills (I.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles p n 0 S))
          (AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) q) → Kills I (HeckeCohomologyGL p A Γ k q) := by
    intro L h
    subst h
    refine ⟨actF p n S A, fun x => ?_, fun Γ k q I hI t ht y => ?_⟩
    · show A.op (forgetAux p n S (X (Sum.inl x))) - _ ∈ _
      rw [show forgetAux p n S (X (Sum.inl x)) = X x by simp [forgetAux]]
      exact hA x
    · obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds _ _ _ _ _ _ (hyperspecialAwayLevel p n S) A (actF p n S A)
        (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) q
      apply e.injective
      rw [he t (rename Sum.inl t) (by
        show A.op t - A.op (forgetAux p n S (rename Sum.inl t)) ∈ _
        rw [forget_rename_inl, sub_self]; exact zero_mem _), map_zero]
      exact hI _ (Ideal.mem_map_of_mem _ ht) _
  obtain ⟨a, h1, h2⟩ := key _ (lev_eq p n S M w)
  exact ⟨a, ⟨h1, fun z => z.1.elim0, fun z => z.1.elim0, fun z => z.1.elim0⟩, h2⟩
theorem add_eq (w : Fin 0 → Pl F) : addTaylorWilesPlaces S w = S := by simp [addTaylorWilesPlaces]
theorem killsFaceCohomology_faceAnnihilator (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (m' : Pl F → ℕ) (k B : ℕ) : KillsFaceCohomology A m' k B (faceAnnihilator A m' k B) := by
  intro σ hσ hj q hq t ht x
  have hle : faceAnnihilator A m' k B ≤ Module.annihilator (HeckeRingGLAwayS p n S) (HeckeCohomologyGL p A (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k q) :=
    sSup_le fun I hI t ht => Module.mem_annihilator.2 (hI σ hσ hj q hq t ht)
  exact Module.mem_annihilator.1 (hle ht) x
def Con (ι : Ql p ≃+* ℂ) (E₀ : Fld) (B N ℓ k : ℕ) (m : Pl F → ℕ) (w : Fin 0 → Pl F) (ϖ : ∀ i, (Fv F (w i))ˣ) (φ : Fin 0 → G)
    (S' : Finset (Pl F)) : Prop :=
  ∀ a : (levelTaylorWiles p n 0 (p ^ 0) S w).Act (HeckeRingGLTaylorWiles p n 0 S'), IsHeckeActionGLTaylorWiles ϖ ϖ a →
  ∃ (m' : Pl F → ℕ) (J : Type) (_ : Fintype J) (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) 0 n (2 * n + 1) S' w φ φ),
    (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' v) ∧ (∀ v, v ∉ UnitaryTraceFormula.ovP F p → m' v = if v ∈ S then m v else 1) ∧
    (∀ i, UnrOffQ S' (x i).r) ∧
    ∀ (A' : (hyperspecialAwayLevel p n S').Act (HeckeRingGLAwayS p n S')) (I₃ : Ideal (HeckeRingGLAwayS p n S')), IsSphG p A' → KillsFaceCohomology A' m' k B I₃ →
      ∀ j ≤ B, Kills ((genericElementIdeal p n 0 S' ℓ * (scaledVanishingIdeal x).map (satakeTaylorWiles p n 0 S' w 0) * I₃.map (rename Sum.inl)) ^ N)
        (TaylorWilesLevelCohomology a (cong n S m) k j)
end TwistedFaceAnnihilator
open TwistedFaceAnnihilator
theorem deepGOf_holds : DeepGOf := by
  intro hT n hn hX d B
  obtain ⟨N, h⟩ := hX d B 0
  refine ⟨N, ?_⟩
  intro F _ _ p _ ι E₀ S hd hb hB hS hp m₀ hm₀
  let w : Fin 0 → Pl F := fun i => i.elim0
  let ϖ : ∀ i, (Fv F (w i))ˣ := fun i => i.elim0
  let φ : Fin 0 → G := fun i => i.elim0
  obtain ⟨bad, h⟩ := h (2 * n + 1) F p ι E₀ S le_rfl hd hb hB hS hp m₀ hm₀ 0 w ϖ ϖ (fun i => i.elim0) φ φ
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨bad, fun ℓ hℓ hbad hsp k m hm hk A' hA' => ?_⟩
  have h : Con p n S ι E₀ B N ℓ k m w ϖ φ (addTaylorWilesPlaces S w) := h ℓ hℓ hbad hsp k m hm hk
  rw [add_eq S w] at h
  obtain ⟨a, ha, hK⟩ := exAct p n S (p ^ 0) w ϖ ϖ A' hA'
  obtain ⟨m', J, hJ, x, h1, h2, h3, h4⟩ := h a ha
  refine ⟨m', J, hJ, fun i => (x i).toGPt, h1, fun v hv hvp => by rw [h2 v hvp, if_pos hv, hm v hvp], h3, fun j q hq => ?_⟩
  have hF : KillsFaceCohomology A' m' k B ((faceAnnihilator A' m' k B).map (tw p n S (-j))) := fun σ hσ hj q hq =>
    hT F p n S m' _ A' k q (-j) _ hp h1 inf_le_left hA' (killsFaceCohomology_faceAnnihilator p n S A' m' k B σ hσ hj q hq)
  have h5 := h4 A' _ hA' hF q hq
  have h6 : Kills ((Ideal.span {twistedSatakeGeneric p n S 0 ℓ} * (galoisPointVanishingIdeal p ι fun i => (x i).toGPt).map (siegelSatake p n S 0) *
      (faceAnnihilator A' m' k B).map (tw p n S (-j))) ^ N) (HeckeCohomologyGL p A' (cong n S m) k q) := by
    refine hK _ k q _ fun t ht => h5 t ?_
    rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_mul] at ht
    refine Ideal.pow_right_mono (Ideal.mul_mono (Ideal.mul_mono ?_ ?_) le_rfl) N ht
    · rw [Ideal.map_span, Set.image_singleton, twistedSatakeGeneric, map_mul, map_natCast]
      exact le_rfl
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      rw [Ideal.mem_comap, Ideal.mem_comap, ← satakeTaylorWiles_inl p n S w]
      refine Ideal.mem_map_of_mem _ ?_
      rw [scaledVanishingIdeal, show uU p (2 * n) 0 n (2 * n + 1) S w = 1 by simp [uU], Ideal.span_singleton_one, Ideal.top_mul]
      refine Ideal.mem_iInf.2 fun i => ?_
      have := Ideal.mem_iInf.1 hQ i
      rw [RingHom.mem_ker] at this ⊢
      rw [eval_rename]
      exact this
  have h7 := hT F p n S m _ A' k q j _ hp hk le_rfl hA' h6
  intro t ht
  refine h7 t ?_
  rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_mul]
  refine Ideal.pow_right_mono (Ideal.mul_mono (Ideal.mul_mono ?_ ?_) ?_) N ht
  · rw [Ideal.map_span, Set.image_singleton, twistedSatakeGeneric, twistedSatakeGeneric, map_mul, map_natCast, twist_satakeUnitary]
  · rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← twist_satakeUnitary]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hQ)
  · intro t ht
    have : t = tw p n S j (tw p n S (-j) t) := by rw [tw_add, add_neg_cancel, tw_zero]
    rw [this]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht)
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TaylorWilesPlaceProjection
def plQ {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} (w : Fin q → Pl L) : Finset (Pl L) :=
  Finset.univ.image w ∪ Finset.univ.image fun i => cP (w i)
def IsPr {L : Fld} [NumberField L] {m : ℕ} (P : Finset (Pl L)) (e : GLa L m →* GLa L m) : Prop :=
  ∀ g v, localComponentGL v (e g) = if v ∈ P then localComponentGL v g else 1
def WeakApproximationDense : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (J : LvJ L m) (iw : Prop)
  (q M : ℕ) (S : Finset (Pl L)) (w : Fin q → Pl L) (m₀ : Pl L → ℕ) (e : GLa L m →* GLa L m),
  IsPr (plQ w) e → UnitaryTraceFormula.ovP L l ⊆ S → (∀ v ∈ UnitaryTraceFormula.ovP L l, J v = iwahoriOrHyperspecialLevel₂ iw m v) →
  (∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) →
  ∀ g, ∃ γ : arithmeticGroupOfLevel m S J, e (rationalToAdelicGL₅ L m γ * g) ∈ (levelTaylorWiles l m q M S w).K
def BasePointStabiliser : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l) (J : LvJ L m) (iw : Prop)
  (d b q M j : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (W₀ : arithmeticGroupLevelAtP iw L l m →* Matrix (Fin d) (Fin d) (Ol l))
  (S : Finset (Pl L)) (w : Fin q → Pl L) (m₀ : Pl L → ℕ) (e : GLa L m →* GLa L m)
  (A' : (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))) (h : arithmeticGroupOfLevel m S J ≤ levelArithmeticSubgroup l J)
  (h' : arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) ≤ arithmeticGroupLevelAtP iw L l m)
  (I : Ideal (HeckeRingGLAwayS l m (addTaylorWilesPlaces S w))), IsPr (plQ w) e → UnitaryTraceFormula.ovP L l ⊆ S → (∀ v ∈ UnitaryTraceFormula.ovP L l, J v = iwahoriOrHyperspecialLevel₂ iw m v) →
  (∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) → (∀ v ∉ S, m₀ v = 1) →
  (∀ γ hγ hγ', W₀ ⟨γ, hγ⟩ = latticeRepOverIntegers W ⟨γ, hγ'⟩) →
  (∀ i ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology A' (wRep l b d (W₀.comp (Subgroup.inclusion h'))) ((rationalToAdelicGL₅ L m).comp (Subgroup.subtype _)) i)) →
  Kills (I ^ (j + 1)) (AutomorphicCohomology.coefficientCohomology A' ((wRep l b d ((latticeRepOverIntegers W).comp (Subgroup.inclusion h))).comp
    (componentConjugateStabiliser ((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S J).subtype) e (levelTaylorWiles l m q M S w).K 1).subtype)
    (((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S J).subtype).comp
    (componentConjugateStabiliser ((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S J).subtype) e (levelTaylorWiles l m q M S w).K 1).subtype) j)
end TaylorWilesPlaceProjection
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalComponentSupport
open TaylorWilesPlaceProjection SupportCongruenceAdditivity
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
theorem cmp_loc_ne {v u : Pl L} (h : u ≠ v) (x : GL (Fin m) (Fv L v)) : localComponentGL u (localToAdelicGL v x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev u)]))
theorem gl_ext {g g' : GLa L m} (h : ∀ u, localComponentGL u g = localComponentGL u g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u =>
    congrArg (fun x : GL (Fin m) (Fv L u) => x.val a b) (h u))
theorem mem_prod {Jf : ∀ v : Pl L, Subgroup (GL (Fin m) (Fv L v))} {g : GLa L m} :
    g ∈ ArithmeticGroupCohomology.prodGL Jf ↔ ∀ v, localComponentGL v g ∈ Jf v := by
  simp [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf]
theorem e_loc {P : Finset (Pl L)} {e : GLa L m →* GLa L m} (he : IsPr P e) {v : Pl L} (hv : v ∉ P)
    (x : GL (Fin m) (Fv L v)) : e (localToAdelicGL v x) = 1 := by
  refine gl_ext fun u => ?_
  rw [he, map_one]
  by_cases hu : u ∈ P
  · rw [if_pos hu]
    exact cmp_loc_ne (by rintro rfl; exact hv hu) x
  · rw [if_neg hu]
theorem supportedInKer_single {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢] {e : 𝒢 →* 𝒢} {x : 𝒢} (hx : e x = 1) (c : Λ) :
    IsSupportedOnKer e (MonoidAlgebra.single x c) := by
  intro g hg
  have : g ∈ (Finsupp.single x c).support := hg
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset this)]
  exact hx
theorem supportedInKer_doubleCoset (Λ : Type) [CommRing Λ] {P : Finset (Pl L)} {e : GLa L m →* GLa L m} (he : IsPr P e) {v : Pl L}
    (hv : v ∉ P) (Kw : Subgroup (GL (Fin m) (Fv L v))) (δ : GL (Fin m) (Fv L v)) :
    IsSupportedOnKer e (ArithmeticGroupCohomology.dbl Λ (localToAdelicGL v) Kw δ) := by
  unfold ArithmeticGroupCohomology.dbl
  refine finsum_mem_induction _ ?_ (fun _ _ => isSupportedOnKer_add) (fun h _ => supportedInKer_single (e_loc he hv _) 1)
  intro g hg
  simp at hg
theorem mem_addTaylorWilesPlaces_of_mem {q : ℕ} {S : Finset (Pl L)} {w : Fin q → Pl L} {v : Pl L} (hv : v ∈ TaylorWilesPlaceProjection.plQ w) : v ∈ addTaylorWilesPlaces S w := by
  simp only [TaylorWilesPlaceProjection.plQ, addTaylorWilesPlaces, Finset.mem_union] at hv ⊢
  tauto
end LocalComponentSupport
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericElementStatements
def GenericElementTwists (m A B' : ℕ) : Finset ℤ :=
  (Finset.Icc (-((B' + A + 3 * m + 1 : ℕ) : ℤ)) (B' + A + 3 * m + 1 : ℕ)).filter (OkJ m A (B' + A + 3 * m + 1))
def GenericElementNonvanishing₃ : Prop := ∀ (m d : ℕ) (cc : Fin d → Fin d) (J : Finset ℤ) (K : Type) [Field K] (lR : K) (qU : Kˣ)
    (α : Fin d → Fin m → K) (P Mn : Fin d → ℕ → K), 0 < m → lR ≠ 0 → (∀ i, 1 ≤ i → i ≤ 2 * m → (qU : K) ^ i ≠ 1) →
    (∀ k s, α k s ≠ 0) →
    (∀ k a, a ≤ m → (qU : K) ^ (a * (a - 1) / 2) * P k a = ∑ T ∈ Finset.univ.powersetCard a, ∏ s ∈ T, α k s) →
    (∀ k, Mn k 0 = 1) → (∀ k b, 1 ≤ b → b ≤ m → Mn k b = P k (m - b) * (P k m)⁻¹) →
    (∀ k s s', α k s ≠ qU * α k s') →
    (∀ k s s', ∀ j ∈ J, α k s * α (cc k) s' ≠ (qU : K) ^ (-2 * j) ∧ α k s * α (cc k) s' ≠ (qU : K) ^ (-2 * j - 1) ∧
      α k s * α (cc k) s' ≠ (qU : K) ^ (-2 * j - 2)) →
    UniversalResultantMap.Phi m cc J lR qU P Mn ≠ 0
def Str : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (m q A B' dL : ℕ) (cc : Fin dL → Fin dL)
    (S' : Finset (Pl L)) (wq : Fin q → Pl L) (cv : Pl L → (Ol l)ˣ) (ℓ : ℕ) (w : Fin dL → Pl L) (qU : (Ol l)ˣ),
    Function.Injective w → (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) → (∀ k, w (cc k) = cP (w k)) →
    (∀ k, cv (w k) = 1) → (∀ k, w k ∉ S') → (∀ k, cP (w k) ≠ w k) → (∀ k, qu l (w k) = qU) → ((qU : Ol l) = ℓ) →
    genAll l m q A B' S' wq cv ℓ = UniversalResultantMap.Phi m cc (GenericElementTwists m A B') (l : HeckeRingGLTaylorWiles l m q S')
      (Units.map (C : Ol l →+* HeckeRingGLTaylorWiles l m q S').toMonoidHom qU)
      (fun k i => rename Sum.inl (tv l m S' (w k) i true)) (fun k i => rename Sum.inl (tv l m S' (w k) i false))
end GenericElementStatements
end WeightedShifting
end
end
section
open MvPolynomial
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GammaExponentBound
open IntegralResultantLift
def TwistExponents (m A B' : ℕ) : Finset ℤ := (GenericElementStatements.GenericElementTwists m A B').biUnion fun j => {-2 * j, -2 * j - 1, -2 * j - 2}
theorem ex_bd (m A B' : ℕ) : ∀ e ∈ TwistExponents m A B', e ≤ -2 * (A : ℤ) ∨ 2 * ((m : ℤ) + A) - 2 ≤ e := by
  intro e he
  obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.1 he
  have h2 := (Finset.mem_filter.1 hj).2.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> omega
theorem genericElement_spec_of_nz (hN : GenericElementStatements.GenericElementNonvanishing₃) (m A B' dL l : ℕ) [Fact l.Prime] (cc : Fin dL → Fin dL) (hm : 0 < m)
    (Γ : OptionIndexPolynomialRing dL m) (d : TopVariableSubmonoid (dL := dL) hm)
    (hd : Φu hm cc (GenericElementStatements.GenericElementTwists m A B') l * algebraMap (OptionIndexPolynomialRing dL m) (TopVariableLocalization (dL := dL) hm) (d : OptionIndexPolynomialRing dL m) = algebraMap _ _ Γ) :
    ChangeOfWeight.NonvanishingAtGenericRoots l cc (TwistExponents m A B') Γ := by
  intro q α t hq hqi hα ht hrat hprod
  let ev : OptionIndexPolynomialRing dL m →+* Ql l := (aeval fun o : Option (Fin dL × Fin m) => o.elim q t).toRingHom
  have hevq : ev (X none) = q := by simp [ev]
  have hevt : (fun z => ev (X (some z))) = t := funext fun z => by simp [ev]
  have htop : ∀ k, t (k, ⟨m - 1, by omega⟩) ≠ 0 := by
    intro k h0
    have h := ht k ⟨m - 1, by omega⟩
    have e1 : m - 1 + 1 = m := by omega
    simp only [e1, h0, mul_zero] at h
    unfold NormFunctor.elementarySymmetricValue at h
    have hc : Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
    rw [hc, Finset.sum_singleton] at h
    exact Finset.prod_ne_zero_iff.2 (fun s _ => hα k s) h.symm
  obtain ⟨g, qT, hg, hqT, hU, hΦ⟩ := lift_Phi hm ev (by rw [hevq]; exact hq.isUnit)
    (fun k => by show IsUnit (ev (X _)); simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim]; exact (htop k).isUnit)
    cc (GenericElementStatements.GenericElementTwists m A B') l
  rw [hevq] at hqT
  rw [hevt] at hΦ
  have hev : ev Γ = g (Φu hm cc (GenericElementStatements.GenericElementTwists m A B') l) * ev d := by rw [← hg, ← hg, ← map_mul, hd]
  show ev Γ ≠ 0
  rw [hev, hΦ]
  refine mul_ne_zero ?_ (hU d d.2).ne_zero
  refine hN m dL cc _ (Ql l) (l : Ql l) qT α (PositiveHeckeValue t) (NegativeHeckeValue t) hm (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    (by rw [hqT]; exact hqi) hα ?_ ?_ ?_ ?_ ?_
  · intro k a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp [PositiveHeckeValue]
    · have h := ht k ⟨a - 1, by omega⟩
      have e1 : a - 1 + 1 = a := by omega
      simp only [e1] at h
      unfold NormFunctor.elementarySymmetricValue at h
      rw [hqT]
      unfold PositiveHeckeValue
      rw [dif_neg (by omega), dif_pos ha]
      exact h
  · intro k; simp [NegativeHeckeValue]
  · intro k b hb1 hb2
    unfold NegativeHeckeValue
    rw [if_neg (by omega), if_pos hb2, Ring.inverse_eq_inv']
  · intro k s s'; rw [hqT]; exact hrat k s s'
  · intro k s s' j hj
    have hm' : ∀ e, e = -2 * j ∨ e = -2 * j - 1 ∨ e = -2 * j - 2 → α k s * α (cc k) s' ≠ (qT : Ql l) ^ e := by
      intro e he
      rw [hqT]
      refine hprod k s s' e (Finset.mem_biUnion.2 ⟨j, hj, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact he
    exact ⟨hm' _ (Or.inl rfl), hm' _ (Or.inr (Or.inl rfl)), hm' _ (Or.inr (Or.inr rfl))⟩
end GammaExponentBound
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IntegerUnitsPrimeToP
theorem p_nonunit (p : ℕ) [Fact p.Prime] : ¬ IsUnit ((p : ℕ) : Ol p) := by
  rintro ⟨u, hu⟩
  have h1 : ((u⁻¹ : (Ol p)ˣ) : Ol p) * (p : Ol p) = 1 := by rw [← hu]; simp
  have h2 : ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) * (p : Ql p) = 1 := by
    have := congrArg (fun x : Ol p => (x : Ql p)) h1; simpa using this
  have h3 := congrArg Valued.v h2
  rw [map_mul, map_one, PadicAlgCl.valuation_p] at h3
  have h4 : Valued.v ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) ≤ 1 := (((u⁻¹ : (Ol p)ˣ) : Ol p)).2
  have hp : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h5 : Valued.v ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) * (1 / (p : NNReal)) < 1 := by
    calc _ ≤ 1 * (1 / (p : NNReal)) := by gcongr
      _ < 1 := by rw [one_mul, one_div]; exact inv_lt_one_of_one_lt₀ hp
  exact absurd h3 (ne_of_lt h5)
theorem nat_unit (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : ¬ p ∣ m) : IsUnit ((m : ℕ) : Ol p) := by
  have hc : Nat.Coprime m p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hm))
  have hi : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨x, y, hxy⟩ := hi.map (Int.castRingHom (Ol p))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hxy ▸ isUnit_one) with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exact absurd (isUnit_of_mul_isUnit_right h) (p_nonunit p)
theorem inv_natCast_mem_integers {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ} (hq : IsUnit ((q : ℕ) : Ol l)) : ((q : Ql l))⁻¹ ∈ OE E := by
  refine Subring.mem_inf.2 ⟨?_, ?_⟩
  · show ((q : Ql l))⁻¹ ∈ E
    exact inv_mem (natCast_mem E q)
  · obtain ⟨u, hu⟩ := hq
    have e : ((q : Ql l))⁻¹ = ((u⁻¹ : (Ol l)ˣ) : Ol l) := by
      symm; apply eq_inv_of_mul_eq_one_left
      have := congrArg (fun x : Ol l => (x : Ql l)) (u.inv_mul)
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [← this, hu]; simp
    rw [e]; exact (((u⁻¹ : (Ol l)ˣ) : Ol l)).2
theorem isUnit_prime_integers {l : ℕ} [Fact l.Prime] (E : Cf l) {ℓ : ℕ} (hℓ : ℓ.Prime) (hl : ℓ ≠ l) : IsUnit ((ℓ : ℕ) : OE E) := by
  have hu : IsUnit ((ℓ : ℕ) : Ol l) := nat_unit l ℓ fun h => hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hℓ).1 h).symm
  have hne : ((ℓ : ℕ) : Ql l) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have h1 : ((ℓ : ℕ) : OE E) * ⟨((ℓ : Ql l))⁻¹, inv_natCast_mem_integers hu⟩ = 1 := Subtype.ext (by simp [hne])
  exact (Units.mkOfMulEqOne _ _ h1).isUnit
theorem isUnit_prime_padicIntegers {l : ℕ} [Fact l.Prime] {ℓ : ℕ} (hℓ : ℓ.Prime) (hl : ℓ ≠ l) : IsUnit ((ℓ : ℕ) : Ol l) :=
  nat_unit l ℓ fun h => hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hℓ).1 h).symm
end IntegerUnitsPrimeToP
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeVariableExtension
variable {L : Fld} [NumberField L] [IsCMField L]
def tvE (R : Type) [CommRing R] (m q : ℕ) (S' : Finset (Pl L)) (v : Pl L) (i : ℕ) (b : Bool) : MvPolynomial (TaylorWilesVariableIndexGL m q S') R :=
  if i = 0 then 1 else if h : v ∉ S' ∧ cP v ≠ v ∧ i ≤ m then X (Sum.inl (⟨v, h.1, h.2.1⟩, ⟨i, by omega⟩, b)) else 0
theorem map_heckeVariable {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (m q : ℕ) (S' : Finset (Pl L)) (v : Pl L) (i : ℕ)
    (b : Bool) : (tvE R m q S' v i b).map f = tvE T m q S' v i b := by
  unfold tvE; split_ifs <;> simp
theorem heckeVariable_eq_rename (l : ℕ) [Fact l.Prime] (m q : ℕ) (S' : Finset (Pl L)) (v : Pl L) (i : ℕ) (b : Bool) :
    tvE (Ol l) m q S' v i b = rename Sum.inl (tv l m S' v i b) := by
  unfold tvE tv; split_ifs <;> simp
theorem heckeVariable_mem_supported (R : Type) [CommRing R] (m q : ℕ) (S' : Finset (Pl L)) (v : Pl L) (i : ℕ) (b : Bool) (s : Set (TaylorWilesVariableIndexGL m q S'))
    (hs : ∀ z : IxG m S', z.1.1 = v → Sum.inl z ∈ s) : tvE R m q S' v i b ∈ supported R s := by
  unfold tvE; split_ifs with h0 h
  · exact one_mem _
  · exact Algebra.subset_adjoin ⟨_, hs _ rfl, rfl⟩
  · exact zero_mem _
section Y
variable {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData₂ E J S q n)
theorem tY_eq_X_inl_index {dL : ℕ} (w : Fin dL → Pl L) (ix : Fin dL × Fin m → Y.I) (hinj : Function.Injective Y.inj)
    (hix : ∀ z, (Y.inj (ix z)).1.1 = w z.1 ∧ (Y.inj (ix z)).2 = z.2) (k : Fin dL) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    tY Y (w k) i = X (Sum.inl (ix (k, ⟨i - 1, by omega⟩))) := by
  have h : ∃ a : Y.I, (Y.inj a).1.1 = w k ∧ (Y.inj a).2.val + 1 = i :=
    ⟨ix (k, ⟨i - 1, by omega⟩), (hix _).1, by rw [(hix _).2]; simp; omega⟩
  unfold tY
  rw [if_neg (by omega), dif_pos h]
  congr 2
  apply hinj
  have e1 := h.choose_spec
  have e2 := hix (k, ⟨i - 1, by omega⟩)
  refine Prod.ext (Subtype.ext (e1.1.trans e2.1.symm)) (Fin.ext ?_)
  rw [e2.2]; simp; omega
theorem extendHeckePoint_heckeVariable {A : Type} [CommRing A] (S' : Finset (Pl L)) (x : Y.T₁ →+* A) (v : Pl L) (hv : v ∉ S') (hc : cP v ≠ v)
    (i : ℕ) (b : Bool) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    extendHeckePoint Y S' x (tvE (OE E) m q S' v i b) = if b then x (tY Y v i) else x (tY Y v (m - i)) * Ring.inverse (x (tY Y v m)) := by
  unfold tvE
  rw [if_neg (by omega), dif_pos ⟨hv, hc, h2⟩]
  simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl]
end Y
end HeckeVariableExtension
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericElementProperty
open IntegralResultantLift HeckeVariableExtension
set_option maxHeartbeats 800000 in
theorem isG (hS : GenericElementStatements.Str) {m A B' dL l : ℕ} [Fact l.Prime] (cc : Fin dL → Fin dL) (hm : 0 < m) (Γ : OptionIndexPolynomialRing dL m)
    (d : TopVariableSubmonoid (dL := dL) hm)
    (hd : Φu hm cc (GenericElementStatements.GenericElementTwists m A B') l * algebraMap (OptionIndexPolynomialRing dL m) (TopVariableLocalization (dL := dL) hm) (d : OptionIndexPolynomialRing dL m) = algebraMap _ _ Γ)
    (L : Fld) [NumberField L] [IsCMField L] (E : Cf l) (J : NormFunctor.LvJ L m) (S S' : Finset (Pl L)) (E₀ : Fld) (q n ℓ : ℕ)
    (Q : FramedDeformation.TaylorWilesPrimes q) (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (cv : Pl L → (Ol l)ˣ) (w : Fin dL → Pl L) (ix : Fin dL × Fin m → Y.I)
    (hℓ : ℓ.Prime) (hℓl : ℓ ≠ l) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) (htw : NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L)) (hwinj : Function.Injective w)
    (hw : ∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) (hcc : ∀ k, w (cc k) = cP (w k))
    (hix : ∀ z, (Y.inj (ix z)).1.1 = w z.1 ∧ (Y.inj (ix z)).2 = z.2) (hcv : ∀ k, cv (w k) = 1)
    (hS' : ∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) :
    IsClearedGenericElement Y E₀ A B' S' cv ℓ (aeval (fun o : Option (Fin dL × Fin m) =>
      o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z)) Γ) := by
  have hwS : ∀ k, w k ∉ S' := fun k h => hS' _ h ((hw _).2 ⟨k, rfl⟩)
  have hspl : ∀ k, UnitarySimilitudeShimura.SplitE E₀ (w k) := by
    intro k
    have h := ((htw.rng (Y.inj (ix (k, ⟨0, hm⟩)))).1 ⟨_, rfl⟩).1
    rw [(hix _).1] at h
    exact h
  have hcP : ∀ k, cP (w k) ≠ w k := by
    intro k h
    obtain ⟨x, hx, -, hnx⟩ := hspl k
    exact hnx (by rw [show AutomorphyLiftingStatement.conjPlace L (w k) = cP (w k) from rfl, h]; exact hx)
  have hUl := IntegerUnitsPrimeToP.isUnit_prime_padicIntegers hℓ hℓl
  let qU : (Ol l)ˣ := hUl.unit
  have hqU : ((qU : Ol l)) = ℓ := hUl.unit_spec
  have hqu : ∀ k, qu l (w k) = qU := by
    intro k
    have hn : Ideal.absNorm (w k).asIdeal = ℓ := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact (hsp (w k) ((hw _).2 ⟨k, rfl⟩)).1
    apply Units.ext
    unfold qu
    split_ifs with h
    · rw [IsUnit.unit_spec, hqU, hn]
    · exact absurd (by rw [hn]; exact hUl) h
  have hStr := hS L l m q A B' dL cc S' Y.w cv ℓ w qU hwinj hw hcc hcv hwS hcP hqu hqU
  have hUE := IntegerUnitsPrimeToP.isUnit_prime_integers E hℓ hℓl
  let qE : (OE E)ˣ := hUE.unit
  have hqE : ((qE : OE E)) = ℓ := hUE.unit_spec
  let s : Set (TaylorWilesVariableIndexGL m q S') := {x | ∃ z : IxG m S', x = Sum.inl z ∧ z.1.1 ∈ Set.range w}
  let Sup := supported (OE E) s
  have hmem : ∀ k i b, tvE (OE E) m q S' (w k) i b ∈ Sup :=
    fun k i b => heckeVariable_mem_supported (OE E) m q S' (w k) i b s fun z hz => ⟨z, rfl, k, hz.symm⟩
  let tS : Sup := UniversalResultantMap.Phi m cc (GenericElementStatements.GenericElementTwists m A B') (l : Sup) (Units.map (algebraMap (OE E) Sup).toMonoidHom qE)
    (fun k i => ⟨_, hmem k i true⟩) (fun k i => ⟨_, hmem k i false⟩)
  let t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) := tS
  have ht1 : ∀ {T : Type} [CommRing T] (f : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* T), f t =
      UniversalResultantMap.Phi m cc (GenericElementStatements.GenericElementTwists m A B') (l : T) (Units.map (f.comp C).toMonoidHom qE)
        (fun k i => f (tvE (OE E) m q S' (w k) i true)) (fun k i => f (tvE (OE E) m q S' (w k) i false)) := by
    intro T _ f
    have := UniversalResultantMap.Phi_map (f.comp (Sup.val : Sup →+* MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E))) m cc (GenericElementStatements.GenericElementTwists m A B') (l : Sup)
      (Units.map (algebraMap (OE E) Sup).toMonoidHom qE) (fun k i => ⟨_, hmem k i true⟩) (fun k i => ⟨_, hmem k i false⟩)
    rw [map_natCast] at this
    refine (show f t = (f.comp (Sup.val : Sup →+* MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E))) tS from rfl).trans (this.trans ?_)
    congr 1
  let al := algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))
  let ψ₀ : OptionIndexPolynomialRing dL m →+* Y.T₁ :=
    (aeval (fun o : Option (Fin dL × Fin m) => o.elim (ℓ : Y.T₁) fun z => X (Sum.inl (ix z)))).toRingHom
  have hψX : ∀ z, ψ₀ (X (some z)) = X (Sum.inl (ix z)) := by intro z; simp [ψ₀]
  have hψN : ψ₀ (X none) = C (qE : OE E) := by simp [ψ₀, hqE]
  have htopc : ∀ k, ψ₀ (top hm k) ∈ centralHeckeMonoid Y := by
    intro k
    rw [top, hψX]
    have e := tY_eq_X_inl_index Y w ix htw.inj hix k m (by omega) le_rfl
    rw [← e]
    exact Submonoid.subset_closure ⟨ix (k, ⟨m - 1, by omega⟩), by
      show tY Y (Y.inj (ix (k, ⟨m - 1, by omega⟩))).1.1 m = tY Y (w k) m; rw [(hix _).1]⟩
  let Gd : Submonoid (OptionIndexPolynomialRing dL m) :=
    { carrier := {y | ∃ (D : centralHeckeMonoid Y) (a : ℕ), ψ₀ y = (D : Y.T₁) * C (((qE ^ a : (OE E)ˣ)) : OE E)}
      mul_mem' := by
        rintro x y ⟨D, a, hx⟩ ⟨D', a', hy⟩
        refine ⟨D * D', a + a', ?_⟩
        rw [map_mul, hx, hy, pow_add, Units.val_mul, map_mul, Submonoid.coe_mul]; ring
      one_mem' := ⟨1, 0, by simp⟩ }
  have hMoG : TopVariableSubmonoid (dL := dL) hm ≤ Gd := by
    refine Submonoid.closure_le.2 (Set.insert_subset_iff.2 ⟨⟨1, 1, by simp [hψN]⟩, ?_⟩)
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨_, htopc k⟩, 0, by simp⟩
  obtain ⟨D, a, hDa⟩ := hMoG d.2
  let f := al.comp ψ₀
  have h0 : IsUnit (f (X none)) := by
    show IsUnit (al (ψ₀ (X none))); rw [hψN]; exact (qE.isUnit.map C).map al
  have h1 : ∀ k, IsUnit (f (top hm k)) := fun k => IsLocalization.map_units _ (⟨_, htopc k⟩ : centralHeckeMonoid Y)
  obtain ⟨gL, qT, hgL, hqT, -, hΦL⟩ := lift_Phi (T := Localization (centralHeckeMonoid Y)) hm (f := f) h0 h1 cc (GenericElementStatements.GenericElementTwists m A B') l
  have hren : rename Sum.inl (aeval (fun o : Option (Fin dL × Fin m) =>
      o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z)) Γ) = ψ₀ Γ := by
    have e : ((rename (Sum.inl : Y.I → _)).toRingHom.comp (aeval (fun o : Option (Fin dL × Fin m) =>
        o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z))).toRingHom : OptionIndexPolynomialRing dL m →+* Y.T₁) = ψ₀ := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro o; cases o <;> simp [ψ₀]
    exact congrArg (fun F : OptionIndexPolynomialRing dL m →+* Y.T₁ => F Γ) e
  have hPg : ∀ k j, j ≤ m → PositiveHeckeValue (fun z => f (X (some z))) k j = al (tY Y (w k) j) := by
    intro k j hj
    unfold PositiveHeckeValue
    split_ifs with hj0
    · subst hj0; simp [tY]
    · rw [tY_eq_X_inl_index Y w ix htw.inj hix k j (by omega) hj]; simp [f, hψX]
  refine ⟨t, D, qE ^ a, ?_, ?_, ?_⟩
  · rw [show t.map (integersInclusion E) = (MvPolynomial.map (integersInclusion E)) t from rfl, ht1, hStr]
    congr 1
    · apply Units.ext
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, map_C]
      congr 1
    · funext k i; rw [map_heckeVariable, heckeVariable_eq_rename]
    · funext k i; rw [map_heckeVariable, heckeVariable_eq_rename]
  · intro z hz
    obtain ⟨z', e, k, hk⟩ := (mem_supported.1 tS.2) hz
    cases e
    rw [← hk]; exact hspl k
  · rw [hren]
    show f Γ = _
    rw [← hgL, ← hd, map_mul, hgL, hΦL, ht1 (extendHeckePoint (A := Localization (centralHeckeMonoid Y)) Y S' (algebraMap (NormFunctor.TaylorWilesLevelData.T₁ Y) (Localization (centralHeckeMonoid Y)))), mul_comm]
    congr 1
    · show al (ψ₀ d) = _; rw [hDa]
    · congr 1
      · apply Units.ext
        rw [hqT]
        show al (ψ₀ (X none)) = extendHeckePoint Y S' al (C (qE : OE E))
        rw [hψN]; simp [extendHeckePoint]
      · funext k i
        rcases Nat.lt_or_ge m i with hi | hi
        · have e1 : tvE (OE E) m q S' (w k) i true = 0 := by unfold tvE; rw [if_neg (by omega), dif_neg (by omega)]
          have e2 : PositiveHeckeValue (fun z => f (X (some z))) k i = 0 := by unfold PositiveHeckeValue; rw [dif_neg (by omega), dif_neg (by omega)]
          rw [e1, e2, map_zero]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have e1 : tvE (OE E) m q S' (w k) 0 true = 1 := by unfold tvE; rw [if_pos rfl]
          have e2 : PositiveHeckeValue (fun z => f (X (some z))) k 0 = 1 := by unfold PositiveHeckeValue; rw [dif_pos rfl]
          rw [e1, e2, map_one]
        rw [hPg k i hi, extendHeckePoint_heckeVariable (A := Localization (centralHeckeMonoid Y)) Y S' (algebraMap (NormFunctor.TaylorWilesLevelData.T₁ Y) (Localization (centralHeckeMonoid Y))) (w k) (hwS k) (hcP k) i true hi0 hi]; rfl
      · funext k b
        rcases Nat.lt_or_ge m b with hb | hb
        · have e1 : tvE (OE E) m q S' (w k) b false = 0 := by unfold tvE; rw [if_neg (by omega), dif_neg (by omega)]
          have e2 : NegativeHeckeValue (fun z => f (X (some z))) k b = 0 := by unfold NegativeHeckeValue; rw [if_neg (by omega), if_neg (by omega)]
          rw [e1, e2, map_zero]
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · have e1 : tvE (OE E) m q S' (w k) 0 false = 1 := by unfold tvE; rw [if_pos rfl]
          have e2 : NegativeHeckeValue (fun z => f (X (some z))) k 0 = 1 := by unfold NegativeHeckeValue; rw [if_pos rfl]
          rw [e1, e2, map_one]
        rw [extendHeckePoint_heckeVariable (A := Localization (centralHeckeMonoid Y)) Y S' (algebraMap (NormFunctor.TaylorWilesLevelData.T₁ Y) (Localization (centralHeckeMonoid Y))) (w k) (hwS k) (hcP k) b false hb0 hb]
        unfold NegativeHeckeValue
        rw [if_neg (by omega), if_pos hb, hPg k _ (by omega), hPg k m le_rfl]
        rfl
end GenericElementProperty
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SatakeOfGenericElement
variable {L : Fld} [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (m : ℕ) (S' : Finset (Pl L))
theorem twist_heckeVariable₂ (j : ℤ) (v : Pl L) (a : ℕ) (b : Bool) (ha : a ≤ m) :
    tw l m S' j (tv l m S' v a b) = C ((((qu l v) ^ (if b then j * (a : ℤ) else -(j * (a : ℤ)))) : (Ol l)ˣ) : Ol l) * tv l m S' v a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have e : tv l m S' v 0 b = 1 := by unfold tv; rw [if_pos rfl]
    rw [e]; simp
  · unfold tv
    rw [if_neg (by omega)]
    by_cases h : v ∉ S' ∧ cP v ≠ v ∧ a ≤ m
    · rw [dif_pos h]
      simp only [tw, aeval_X]
    · rw [dif_neg h, map_zero, mul_zero]
theorem genericElement_eq_universal {T : Type} [CommRing T] (N ℓ : ℕ) (t : ℕ → T) : heckeResultantGenericElement N ℓ t = UniversalResultantMap.gN N (ℓ : T) t := by
  unfold heckeResultantGenericElement UniversalResultantMap.gN
  rw [UnitarySimilitudeShimura.CC.Pres_aeval]
  rfl
theorem unit_C (qU : (Ol l)ˣ) (n : ℤ) :
    (((Units.map (C : Ol l →+* HeckeRingGLAwayS l m S').toMonoidHom qU) ^ n : (HeckeRingGLAwayS l m S')ˣ) : HeckeRingGLAwayS l m S') = C (((qU ^ n : (Ol l)ˣ)) : Ol l) := by
  rw [← map_zpow]; rfl
theorem satakeUnitary_heckeVariable (j : ℤ) (v : Pl L) (hv : v ∉ S') (hc : cP v ≠ v) (qU : (Ol l)ˣ) (hq : qu l v = qU) (hq' : qu l (cP v) = qU) :
    (siegelSatake l m S' j) ∘ (tu l (2 * m) S' v) = UniversalResultantMap.sU m (Units.map (C : Ol l →+* HeckeRingGLAwayS l m S').toMonoidHom qU) j
      (fun i => tv l m S' v i true) (fun i => tv l m S' (cP v) i false) := by
  funext i
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have e : tu l (2 * m) S' v 0 = 1 := by unfold tu; rw [if_pos rfl]
    rw [e, map_one, UniversalResultantMap.sU, Finset.sum_eq_single 0, Finset.sum_eq_single 0, if_pos rfl]
    · have e1 : tv l m S' v 0 true = 1 := by unfold tv; rw [if_pos rfl]
      have e2 : tv l m S' (cP v) 0 false = 1 := by unfold tv; rw [if_pos rfl]
      simp [e1, e2]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; simp at h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
    · intro h; simp at h
  rcases Nat.lt_or_ge (2 * m) i with hi | hi
  · have e : tu l (2 * m) S' v i = 0 := by unfold tu; rw [if_neg (by omega), dif_neg (by omega)]
    rw [e, map_zero, UniversalResultantMap.sU]
    refine (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg ?_).symm
    simp only [Finset.mem_range] at ha hb; omega
  · have e : tu l (2 * m) S' v i = X (⟨v, hv, hc⟩, ⟨i, by omega⟩) := by
      unfold tu; rw [if_neg (by omega), dif_pos ⟨hv, hc, hi⟩]
    rw [e, siegelSatake, AlgHom.comp_apply, aeval_X, map_sum, UniversalResultantMap.sU]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at ha hb
    split_ifs with hab
    · rw [map_mul, map_mul, twist_heckeVariable₂ l m S' j v a true (by omega), twist_heckeVariable₂ l m S' j (cP v) b false (by omega),
        show C (((qu l v : Ol l)) ^ (a * (m - b))) = algebraMap (Ol l) (HeckeRingGLAwayS l m S') (((qu l v : Ol l)) ^ (a * (m - b))) from rfl,
        AlgHom.commutes, hq, hq', unit_C, unit_C]
      simp only [if_true, Bool.false_eq_true, if_false, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_pow]
      rfl
    · rw [map_zero]
end SatakeOfGenericElement
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericElementStructure
open UniversalResultantMap
theorem map_fJ_eq_fJ_comp {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {d : ℕ} (m : ℕ) (cc : Fin d → Fin d) (lR : R) (qU : Rˣ)
    (P Mn : Fin d → ℕ → R) (j : ℤ) : f (fJ m cc lR qU P Mn j) =
      fJ m cc (f lR) (Units.map f.toMonoidHom qU) (fun k => f ∘ P k) (fun k => f ∘ Mn k) j := by
  have hs : ∀ k, (f ∘ sU m qU j (P k) (Mn (cc k))) = sU m (Units.map f.toMonoidHom qU) j (f ∘ P k) (f ∘ Mn (cc k)) :=
    fun k => funext fun i => map_sU_eq_sU_comp f m qU j (P k) (Mn (cc k)) i
  simp only [fJ, map_mul, map_prod, map_gN_eq_gN_comp, map_universalResultant, hs]
  rfl
theorem hpoly_eq {T : Type} [CommRing T] (N ℓ : ℕ) (t : ℕ → T) : UnitarySimilitudeShimura.hpoly N ℓ t = hp N (ℓ : T) t := rfl
set_option maxHeartbeats 800000 in
theorem str : GenericElementStatements.Str := by
  intro L _ _ l _ m q A B' dL cc S' wq cv ℓ w qU hinj hw hcc hcv hwS hcP hqu hqU
  let qT := Units.map (C : Ol l →+* HeckeRingGLAwayS l m S').toMonoidHom qU
  have hqc : ∀ k, qu l (cP (w k)) = qU := fun k => by rw [← hcc]; exact hqu _
  have hℓT : ((ℓ : ℕ) : HeckeRingGLAwayS l m S') = (qT : HeckeRingGLAwayS l m S') := by
    show _ = C (qU : Ol l); rw [hqU, map_natCast]
  have hT : ∀ n : ℤ, ((qT ^ n : (HeckeRingGLAwayS l m S')ˣ) : HeckeRingGLAwayS l m S') = C (((qU ^ n : (Ol l)ˣ)) : Ol l) :=
    fun n => SatakeOfGenericElement.unit_C l m S' qU n
  have hset : {v : Pl L | (ℓ : 𝓞 L) ∈ v.asIdeal} = Set.range w := Set.ext fun v => hw v
  have hfp : ∀ {M : Type} [CommMonoid M] (g : Pl L → M),
      ∏ᶠ v ∈ {v : Pl L | (ℓ : 𝓞 L) ∈ v.asIdeal}, g v = ∏ k, g (w k) := by
    intro M _ g; rw [hset, finprod_mem_range hinj, finprod_eq_prod_of_fintype]
  have key : ∀ j, twistedSatakeGeneric l m S' j ℓ * twistedBlockResultant l m S' j ℓ = fJ m cc (l : HeckeRingGLAwayS l m S') qT (fun k i => tv l m S' (w k) i true)
      (fun k i => tv l m S' (w k) i false) j := by
    intro j
    unfold twistedSatakeGeneric twistedBlockResultant gen fJ
    rw [hfp, hfp, map_prod]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)) (Finset.prod_congr rfl fun k _ => ?_)
    · rw [SatakeOfGenericElement.genericElement_eq_universal]
      have e := map_gN_eq_gN_comp (siegelSatake l m S' j).toRingHom (2 * m) ((ℓ : ℕ) : HeckeRingUnitaryAwayS l (2 * m) S') (tu l (2 * m) S' (w k))
      refine e.trans ?_
      rw [map_natCast, hℓT]
      congr 1
      refine (SatakeOfGenericElement.satakeUnitary_heckeVariable l m S' j (w k) (hwS k) (hcP k) qU (hqu k) (hqc k)).trans ?_
      beta_reduce
      rw [hcc k]
    · unfold rs
      rw [hpoly_eq, hpoly_eq, hℓT, hqu k, ← hT]
      beta_reduce
      rw [hcc k]
  unfold genAll UniversalResultantMap.Phi GenericElementStatements.GenericElementTwists
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [key j]
  have htv : ∀ k i b, heckeOperatorScaling l m q S' wq cv (rename Sum.inl (tv l m S' (w k) i b)) = rename Sum.inl (tv l m S' (w k) i b) := by
    intro k i b
    unfold tv
    split_ifs with h0 h
    · simp
    · simp [heckeOperatorScaling, hcv]
    · simp
  have h1 := map_fJ_eq_fJ_comp (rename (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S') : HeckeRingGLAwayS l m S' →ₐ[Ol l] HeckeRingGLTaylorWiles l m q S').toRingHom m cc (l : HeckeRingGLAwayS l m S') qT
    (fun k i => tv l m S' (w k) i true) (fun k i => tv l m S' (w k) i false) j
  have h2 := map_fJ_eq_fJ_comp ((heckeOperatorScaling l m q S' wq cv).toRingHom.comp
    (rename (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S') : HeckeRingGLAwayS l m S' →ₐ[Ol l] HeckeRingGLTaylorWiles l m q S').toRingHom) m cc (l : HeckeRingGLAwayS l m S') qT
    (fun k i => tv l m S' (w k) i true) (fun k i => tv l m S' (w k) i false) j
  have hu1 : Units.map (rename (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S') : HeckeRingGLAwayS l m S' →ₐ[Ol l] HeckeRingGLTaylorWiles l m q S').toRingHom.toMonoidHom qT =
      Units.map (C : Ol l →+* HeckeRingGLTaylorWiles l m q S').toMonoidHom qU := Units.ext (by simp [qT])
  have hu2 : Units.map ((heckeOperatorScaling l m q S' wq cv).toRingHom.comp
      (rename (Sum.inl : IxG m S' → TaylorWilesVariableIndexGL m q S') : HeckeRingGLAwayS l m S' →ₐ[Ol l] HeckeRingGLTaylorWiles l m q S').toRingHom).toMonoidHom qT =
      Units.map (C : Ol l →+* HeckeRingGLTaylorWiles l m q S').toMonoidHom qU := Units.ext (by simp [qT, heckeOperatorScaling])
  refine congrArg₂ (· * ·) (h1.trans ?_) (h2.trans ?_)
  · rw [hu1, map_natCast]; rfl
  · rw [hu2, map_natCast]
    congr 1
    · funext k i; simp only [Function.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom]; exact htv k i true
    · funext k i; simp only [Function.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom]; exact htv k i false
end GenericElementStructure
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting

theorem nz_holds : GenericElementStatements.GenericElementNonvanishing₃ := by
  intro m d cc J K _ lR qU α P Mn hm hl hqi hα hP hM0 hM hq1 hJ
  have hq : (qU : K) ≠ 0 := qU.ne_zero
  have hPe : ∀ k a, a ≤ m → (qU : K) ^ (a * (a - 1) / 2) * P k a = ElementarySymmetricVieta.es (α k) a := fun k a ha => hP k a ha
  have hMe : ∀ k b, b ≤ m →
      (qU : K) ^ (b * (b - 1) / 2) * Mn k b = ElementarySymmetricVieta.es (fun s => (qU : K) ^ (m - 1) * (α k s)⁻¹) b :=
    fun k => EsymmExponentIdentity.pow_mul_eq_es_inv _ hq (α k) (hα k) (P k) (Mn k) (hPe k) (hM0 k) (hM k)
  unfold UniversalResultantMap.Phi
  refine Finset.prod_ne_zero_iff.mpr fun j hj => mul_self_ne_zero.mpr ?_
  unfold UniversalResultantMap.fJ
  refine mul_ne_zero (mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun k _ => ?_))
    (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
  · exact GenericResultantNonzero.universalGenericElement_ne_zero hm qU j (α k) (α (cc k)) (P k) (Mn (cc k)) (hα k) (hα (cc k)) hqi (hPe k) (hMe (cc k))
      (hq1 k) (hq1 (cc k)) (fun s s' => (hJ k s s' j hj).1) (fun s s' => (hJ k s s' j hj).2.2)
  · exact GenericResultantNonzero.universalResultant_ne_zero₂ hm qU j (α k) (α (cc k)) (P k) (Mn (cc k)) (hα k) (hα (cc k)) (hPe k) (hMe (cc k))
      (fun s s' => (hJ k s s' j hj).2.1)

end WeightedShifting

end
end
