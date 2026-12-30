import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicRepresentationContinuity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentStrongApproximation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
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
variable {F : Fld} [NumberField F] [IsCMField F]
abbrev HeckeRingGLTaylorWiles (p : ℕ) [Fact p.Prime] (m q : ℕ) (S : Finset (Pl F)) : Type :=
  MvPolynomial (IxG m S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (Ol p)
abbrev HeckeRingUnitaryTaylorWiles (p : ℕ) [Fact p.Prime] (N q m : ℕ) (S : Finset (Pl F)) : Type :=
  MvPolynomial (UnitaryTraceFormula.Ix N S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))) (Ol p)
def satakeTaylorWiles (p : ℕ) [Fact p.Prime] (m q : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (j : ℤ) :
    HeckeRingUnitaryTaylorWiles p (2 * m) q m S →ₐ[Ol p] HeckeRingGLTaylorWiles p m q S :=
  aeval (Sum.elim (fun x => rename Sum.inl (siegelSatake p m S j (X x)))
    (Sum.elim (fun z => X (Sum.inr (Sum.inl z)))
      (Sum.elim (fun z => C (((qu p (w z.1) ^ ((((z.2 : ℕ) + 1) * m : ℕ) + j * (((z.2 : ℕ) + 1 : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p)) *
        X (Sum.inr (Sum.inr (Sum.inl z))))
      (fun z => C (((qu p (w z.1) ^ ((((z.2 : ℕ) * m : ℕ) : ℤ) + j * ((z.2 : ℕ) : ℤ))) : (Ol p)ˣ) : Ol p) *
        X (Sum.inr (Sum.inr (Sum.inr z)))))))
def xiQ {A : Type} [CommRing A] {q m : ℕ} (qv : Fin q → A) (t : Fin q × Fin m → A) (i : Fin q) : A :=
  ∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else t (i, s') - qv i * t (i, s)
def crossQ {A : Type} [CommRing A] {q m : ℕ} (E : ℕ) (qv : Fin q → Aˣ) (t : Fin q × Fin m → A) (b2 : Fin q × Fin (m + 1) → A)
    (i : Fin q) : A :=
  ∏ s : Fin m, ∏ e ∈ Finset.range (2 * E + 1),
    (∑ k ∈ Finset.range (m + 1), ((-1 : A) ^ k * ((qv i : A) ^ (k * (k - 1) / 2)) *
      (if h : k < m + 1 then b2 (i, ⟨k, h⟩) else 0)) * (((qv i) ^ ((e : ℤ) - E) : Aˣ) : A) ^ (m - k) * t (i, s) ^ k)
structure TaylorWilesGaloisPoint (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N q m E : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F)
    (φ τ : Fin q → G) extends GPt p ι E₀ N S where
  t : Fin q × Fin m → Ol p
  δ : Fin q × Fin m → Ol p
  b2 : Fin q × Fin (m + 1) → Ol p
  unit : ∀ z, IsUnit (t z)
  shape : ∀ i, xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) t i ≠ 0 →
    crossQ E (fun i => qu p (w i)) t b2 i ≠ 0 → ∃ β : Fin (N - m) → Ol p,
    (AutomorphyLiftingStatement.gen r (φ i)⁻¹).val.charpoly = (∏ s, (Polynomial.X - Polynomial.C ((t (i, s) : Ol p) : Ql p))) *
      ∏ s, (Polynomial.X - Polynomial.C ((β s : Ol p) : Ql p)) ∧
    (∀ j : ℕ, ((AutomorphyLiftingStatement.gen r (τ i)).val * (AutomorphyLiftingStatement.gen r (φ i)⁻¹).val ^ j).trace =
      ∑ s, ((δ (i, s) * t (i, s) ^ j : Ol p) : Ql p) + ∑ s, ((β s ^ j : Ol p) : Ql p)) ∧
    (∀ c : G, AutomorphicRepresentationsGL.IsCx c → Polynomial.C (∏ s, ((t (i, s) : Ol p) : Ql p)) * (AutomorphyLiftingStatement.gen r (c * (φ i)⁻¹ * c)).val.charpoly =
      (∏ s, (Polynomial.C ((t (i, s) : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm (w i).asIdeal : Ql p) ^ (N - 1)))) *
      ∑ k : Fin (m + 1), Polynomial.C ((-1 : Ql p) ^ (k : ℕ) * (Ideal.absNorm (w i).asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
        ((b2 (i, k) : Ol p) : Ql p)) * Polynomial.X ^ (m - k)) ∧
    (∀ P : Ideal Zb, TameTaylorWilesSystems.Ov (w i) P → IsFrob F P (φ i) → ∀ h ∈ Ine P ⊓ Gal F,
      ((AutomorphyLiftingStatement.gen r h).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r (φ i)⁻¹).val
        (∏ s, (Polynomial.X - Polynomial.C ((t (i, s) : Ol p) : Ql p))) = 0) ∧
    ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov (w i) P → IsFrob F P (φ i) → ∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ h ∈ Ine P ⊓ Gal F,
      ((AutomorphyLiftingStatement.gen r (c * h * c)).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r (c * (φ i)⁻¹ * c)).val
        (∏ s, (Polynomial.C ((t (i, s) : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm (w i).asIdeal : Ql p) ^ (N - 1)))) = 0
def TaylorWilesGaloisPoint.evQ {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N q m : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    {E : ℕ} {φ τ : Fin q → G} (x : TaylorWilesGaloisPoint p ι E₀ N q m E S w φ τ) :
    UnitaryTraceFormula.Ix N S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1)) → Ol p :=
  Sum.elim x.b (Sum.elim x.δ (Sum.elim (fun z => (((qu p (w z.1))⁻¹ ^ (((z.2 : ℕ) + 1) * (z.2 : ℕ) / 2) : (Ol p)ˣ) : Ol p) *
    ∏ a ∈ (Finset.univ : Finset (Fin m)).filter (fun a => a ≤ z.2), x.t (z.1, a)) x.b2))
def vanishingIdealTaylorWiles {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N q m E : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    {φ τ : Fin q → G} {J : Type} (x : J → TaylorWilesGaloisPoint p ι E₀ N q m E S w φ τ) : Ideal (HeckeRingUnitaryTaylorWiles p N q m S) :=
  ⨅ j, RingHom.ker (MvPolynomial.eval (x j).evQ)
def levelTaylorWiles (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) : ArithmeticGroupCohomology.Level (Ol p) (ArithmeticGroupCohomology.GLa F n) :=
  ArithmeticGroupCohomology.Level.triv _ (ArithmeticGroupCohomology.prodGL fun v => if v ∈ S then ⊤ else if ∃ i, w i = v then NormFunctor.IwahoriPowerSubgroup (v := v) n M else SymplecticTransfer.IntegralGLSubgroup v (Fin n))
def IsHeckeActionGLTaylorWiles {p : ℕ} [Fact p.Prime] {n q M : ℕ} {S S' : Finset (Pl F)} {w : Fin q → Pl F} (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q S')) : Prop :=
  (∀ x : IxG n S', a.op (X (Sum.inl x)) - ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ (levelTaylorWiles p n q M S w).ideal) ∧
  (∀ z : Fin q × Fin n, a.op (X (Sum.inr (Sum.inl z))) -
    MonoidAlgebra.single (ArithmeticGroupCohomology.localToAdelicGL (w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2})) 1 ∈ (levelTaylorWiles p n q M S w).ideal) ∧
  (∀ z : Fin q × Fin n, a.op (X (Sum.inr (Sum.inr (Sum.inl z)))) - ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL (w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := w z.1) n M)
    (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS n ((z.2 : ℕ) + 1))) ∈ (levelTaylorWiles p n q M S w).ideal) ∧
  ∀ z : Fin q × Fin (n + 1), a.op (X (Sum.inr (Sum.inr (Sum.inr z)))) - ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL (cP (w z.1)))
    (SymplecticTransfer.IntegralGLSubgroup (cP (w z.1)) (Fin n)) (UnitaryTraceFormula.tk (cP (w z.1)) n z.2) ∈ (levelTaylorWiles p n q M S w).ideal
def UnrOffQ (S : Finset (Pl F)) {N p : ℕ} [Fact p.Prime] (R : Rep N (Ol p)) : Prop :=
  ∀ (v : Pl F) (P : Ideal Zb), v ∉ S → TameTaylorWilesSystems.Ov v P → Unram F P R
def addTaylorWilesPlaces {q : ℕ} (S : Finset (Pl F)) (w : Fin q → Pl F) : Finset (Pl F) :=
  S ∪ Finset.univ.image w ∪ Finset.univ.image (fun i => cP (w i))
def DeepLevelTaylorWilesClasses (n : ℕ) : Prop := ∀ d B q E : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ v, m₀ (cP v) = m₀ v) →
  ∀ (M : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G),
    (∀ i, w i ∉ S ∧ cP (w i) ≠ w i ∧ cP (w i) ∉ Set.range w) → Function.Injective w →
    (∀ i, NormFunctor.TaylorWilesLocalData₂ (v := w i) M (ϖ i) (u i)) →
    (∀ i, TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ IsFrob F (Pq i) (φ i) ∧ τ i ∈ Ine (Pq i) ⊓ Gal F ∧
      (ϖ i : Fv F (w i)) = TameTaylorWilesSystems.rc (w i) (Pq i) (φ i)⁻¹ ∧ (u i : Fv F (w i)) = TameTaylorWilesSystems.rc (w i) (Pq i) (τ i)) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (k : ℕ) (m : Pl F → ℕ), (∀ v ∉ UnitaryTraceFormula.ovP F p, m v = m₀ v) → (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m v) →
    ∀ (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))), IsHeckeActionGLTaylorWiles ϖ u a →
    ∃ (J J' : Type) (_ : Fintype J) (_ : Fintype J') (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) q n E (addTaylorWilesPlaces S w) w φ τ)
      (y : J' → GPt p ι E₀ (2 * n) (addTaylorWilesPlaces S w)),
      (∀ i, UnrOffQ (addTaylorWilesPlaces S w) (x i).r) ∧
      ∀ q' ≤ B, ∀ t ∈ (Ideal.span {(p : HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) * rename Sum.inl (siegelSatake p n (addTaylorWilesPlaces S w) 0 (gen p (2 * n) (addTaylorWilesPlaces S w) ℓ))} *
          (vanishingIdealTaylorWiles x).map (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0) * ((galoisPointVanishingIdeal p ι y).map (siegelSatake p n (addTaylorWilesPlaces S w) 0)).map (rename Sum.inl)) ^ N,
        ∀ z : AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) (cong n S m) (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp (cong n S m).subtype) q',
          t • z = 0
def LocSatQ2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)),
  (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → k ≤ m →
  ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (m + m) m),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) K (AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype o ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal ∧
    MonoidAlgebra.mapDomain p o - ((Ideal.absNorm w.asIdeal : S) ^ (k * m)) •
      MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹) ∈
      (ArithmeticGroupCohomology.Level.triv S ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal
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
section defs
variable {F : Fld} [NumberField F] [IsCMField F]
def KillsFaceCohomology {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (m : Pl F → ℕ) (k B : ℕ)
    (I : Ideal (HeckeRingGLAwayS p n S)) : Prop :=
  ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ q ≤ B, Kills I (HeckeCohomologyGL p A (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)
def IsRegAlgConjSelfDualCuspidalPoint {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (iw : Prop) (B : ℕ) (a : Pl F) {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)}
    (x : GPt p ι E₀ N S) : Prop :=
  ∃ (Q : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ), Q.IsRegularAlgebraicConjSelfDual ∧ UnitaryTraceFormula.Coh wt Q ∧ UnitaryTraceFormula.SphIn Q ∧ HasIwahoriOrHyperspecialFixedVector iw Q a ∧
    HasIwahoriOrHyperspecialFixedVector iw Q (cP a) ∧ (∀ τ j, |wt τ j| ≤ B) ∧
    ∀ w ∉ S, ∀ v : UnitarySimilitudeShimura.Over F w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P x.r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Q.loc w)))
def arithmeticGroupLevelAtP (iw : Prop) (F : Fld) [NumberField F] (p n : ℕ) : Subgroup (ArithmeticGroupCohomology.GLq F n) :=
  ⨅ w ∈ UnitaryTraceFormula.ovP F p, (iwahoriOrHyperspecialLevel₂ iw n w).comap ((ArithmeticGroupCohomology.localComponentGL w).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))
def OkJ (n A B : ℕ) (j : ℤ) : Prop := |j| ≤ B ∧ ((A : ℤ) ≤ j ∨ j ≤ -((n : ℤ) + A))
def heckeOperatorScaling (p : ℕ) [Fact p.Prime] (n q : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (c : Pl F → (Ol p)ˣ) :
    HeckeRingGLTaylorWiles p n q S →ₐ[Ol p] HeckeRingGLTaylorWiles p n q S :=
  aeval (Sum.elim (fun x => C ((c x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p) * X (Sum.inl x))
    (Sum.elim (fun z => X (Sum.inr (Sum.inl z)))
      (Sum.elim (fun z => C ((c (w z.1) ^ ((z.2 : ℕ) + 1) : (Ol p)ˣ) : Ol p) * X (Sum.inr (Sum.inr (Sum.inl z))))
        fun z => C ((c (cP (w z.1)) ^ (z.2 : ℕ) : (Ol p)ˣ) : Ol p) * X (Sum.inr (Sum.inr (Sum.inr z))))))
def ExistsTwistingCharacter (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (k : ℕ) (c : Pl F → (Ol p)ˣ) : Prop :=
  ∃ ν : ArithmeticGroupCohomology.GLa F n →* (Ol p)ˣ, (∀ u ∈ (hyperspecialAwayLevel p n S).K, ν u = 1) ∧
    (∀ w ∉ S, ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ν (ArithmeticGroupCohomology.localToAdelicGL w h) = 1) ∧
    (∀ γ ∈ cong n S m, ∀ x : Ok p k, ((ν (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) : (Ol p)ˣ) : Ol p) • x = x) ∧
    ∀ x : IxG n S, ν (ArithmeticGroupCohomology.localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      c x.1.1 ^ (-(if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)))
abbrev TaylorWilesLevelCohomology {p : ℕ} [Fact p.Prime] {n q M : ℕ} {S S' : Finset (Pl F)} {w : Fin q → Pl F}
    (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q S')) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k j : ℕ) :=
  AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) j
structure IsTaylorWilesData (S : Finset (Pl F)) {q : ℕ} (M : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb)
    (φ τ : Fin q → G) : Prop where
  off : ∀ i, w i ∉ S ∧ cP (w i) ≠ w i ∧ cP (w i) ∉ Set.range w
  inj : Function.Injective w
  auxiliaryLocalDatum₂ : ∀ i, NormFunctor.TaylorWilesLocalData₂ (v := w i) M (ϖ i) (u i)
  gal : ∀ i, TameTaylorWilesSystems.Ov (w i) (Pq i) ∧ IsFrob F (Pq i) (φ i) ∧ τ i ∈ Ine (Pq i) ⊓ Gal F ∧
    (ϖ i : Fv F (w i)) = TameTaylorWilesSystems.rc (w i) (Pq i) (φ i)⁻¹ ∧ (u i : Fv F (w i)) = TameTaylorWilesSystems.rc (w i) (Pq i) (τ i)
def uOperatorVar (p : ℕ) [Fact p.Prime] (N q m : ℕ) (S : Finset (Pl F)) (i : Fin q) (k : ℕ) : HeckeRingUnitaryTaylorWiles p N q m S :=
  if k = 0 then 1 else if h : k - 1 < m then X (Sum.inr (Sum.inr (Sum.inl (i, ⟨k - 1, h⟩)))) else 0
def uU (p : ℕ) [Fact p.Prime] (N q m E : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) : HeckeRingUnitaryTaylorWiles p N q m S :=
  ∏ i : Fin q, ((∏ s : Fin m, uOperatorVar p N q m S i (s + 1)) *
    (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else
      C ((qu p (w i) : Ol p) ^ (s' : ℕ)) * uOperatorVar p N q m S i (s' + 1) * uOperatorVar p N q m S i s -
        C ((qu p (w i) : Ol p) ^ ((s : ℕ) + 1)) * uOperatorVar p N q m S i (s + 1) * uOperatorVar p N q m S i s') *
    ∏ s : Fin m, ∏ e ∈ Finset.range (2 * E + 1), ∑ k : Fin (m + 1),
      C ((-1) ^ (k : ℕ) * (qu p (w i) : Ol p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
          ((qu p (w i) ^ ((e : ℤ) - E) : (Ol p)ˣ) : Ol p) ^ (m - k)) * X (Sum.inr (Sum.inr (Sum.inr (i, k)))) *
        (C ((qu p (w i) : Ol p) ^ (s : ℕ)) * uOperatorVar p N q m S i (s + 1)) ^ (k : ℕ) * uOperatorVar p N q m S i s ^ (m - k))
end defs
def HGx (n : ℕ) : Prop := ∀ A : ℕ, ∃ B' : ℕ, ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (lam : (F →+* ℂ) → Fin n → ℤ) (dW B : ℕ) (W₀ : arithmeticGroupLevelAtP iw F p n →* Matrix (Fin dW) (Fin dW) (Ol p)),
  UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ a ∈ UnitaryTraceFormula.ovP F p, 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP F)) → (∀ τ j, |lam τ j| ≤ A) →
  n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ≤ B → IsWtAll ι lam (arithmeticGroupLevelAtP iw F p n) W₀ → ∃ N : ℕ,
  ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ v, m₀ (cP v) = m₀ v) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (A' : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S))
    (h : arithmeticGroupOfLevel n S (fun w => if w ∈ UnitaryTraceFormula.ovP F p then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m₀ w)) ≤ arithmeticGroupLevelAtP iw F p n),
    IsSphG p A' → ∀ a ∈ UnitaryTraceFormula.ovP F p,
    ∃ (J₁ J₂ : Type) (_ : Fintype J₁) (_ : Fintype J₂) (x₁ : J₁ → GPt p ι E₀ (2 * n) S) (x₂ : J₂ → GPt p ι E₀ (2 * n) S)
      (j₁ j₂ : ℤ) (m' : Pl F → ℕ), OkJ n A B' j₁ ∧ OkJ n A B' j₂ ∧ (∀ i, IsRegAlgConjSelfDualCuspidalPoint ι iw B' a (x₁ i)) ∧ (∀ i, IsRegAlgConjSelfDualCuspidalPoint ι iw B' a (x₂ i)) ∧
      (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧ (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) ∧
      ∀ I₃ : Ideal (HeckeRingGLAwayS p n S), KillsFaceCohomology A' m' k B I₃ → ∀ q ≤ B,
        Kills ((Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S j₁ (gen p (2 * n) S ℓ) * siegelSatake p n S j₂ (gen p (2 * n) S ℓ)} *
            (galoisPointVanishingIdeal p ι x₁).map (siegelSatake p n S j₁) * (galoisPointVanishingIdeal p ι x₂).map (siegelSatake p n S j₂) * I₃) ^ N)
          (AutomorphicCohomology.coefficientCohomology A' (wRep p k dW (W₀.comp (Subgroup.inclusion h))) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp (Subgroup.subtype _)) q)
def DeepTaylorWilesHypotheses (n : ℕ) (C : ∀ (B N E : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
    (S : Finset (Pl F)) (ℓ k : ℕ) (m : Pl F → ℕ) (q M : ℕ) (w : Fin q → Pl F) (φ τ : Fin q → G),
    (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) → Prop) : Prop :=
  ∀ d B q : ℕ, ∃ N : ℕ, ∀ (E : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), 2 * n + 1 ≤ E → Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ v, m₀ (cP v) = m₀ v) →
  ∀ (e : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G),
    IsTaylorWilesData S (p ^ e) w ϖ u Pq φ τ → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (k : ℕ) (m : Pl F → ℕ), (∀ v ∉ UnitaryTraceFormula.ovP F p, m v = m₀ v) → (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m v) →
    ∀ (a : (levelTaylorWiles p n q (p ^ e) S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))), IsHeckeActionGLTaylorWiles ϖ u a → C B N E F p ι E₀ S ℓ k m q (p ^ e) w φ τ a
def genericElementIdeal (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n q : ℕ) (S : Finset (Pl F)) (ℓ : ℕ) :
    Ideal (HeckeRingGLTaylorWiles p n q S) := Ideal.span {(p : HeckeRingGLTaylorWiles p n q S) * rename Sum.inl (siegelSatake p n S 0 (gen p (2 * n) S ℓ))}
def scaledVanishingIdeal {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n q E : ℕ} {S : Finset (Pl F)}
    {w : Fin q → Pl F} {φ τ : Fin q → G} {J : Type} (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) q n E S w φ τ) : Ideal (HeckeRingUnitaryTaylorWiles p (2 * n) q n S) :=
  Ideal.span {uU p (2 * n) q n E S w} * vanishingIdealTaylorWiles x
def DeepLevelInteriorClasses (n : ℕ) : Prop := DeepTaylorWilesHypotheses n fun B N E F _ _ p _ ι E₀ S ℓ k m q M w φ τ a =>
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ) (J : Type) (_ : Fintype J)
    (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) q n E (addTaylorWilesPlaces S w) w φ τ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧
    cong n S m' ≤ Γ ∧ (∀ v, m v ≤ m' v) ∧ (∀ v ∉ UnitaryTraceFormula.ovP F p, m' v = m v) ∧ (∀ i, UnrOffQ (addTaylorWilesPlaces S w) (x i).r) ∧
    ∀ j ≤ B, ∀ t ∈ (genericElementIdeal p n q (addTaylorWilesPlaces S w) ℓ * (scaledVanishingIdeal x).map (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0)) ^ N,
      ∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) j, t • z = 0
def DeepLevelAllClasses (n : ℕ) : Prop := DeepTaylorWilesHypotheses n fun B N E F _ _ p _ ι E₀ S ℓ k m q M w φ τ a =>
  ∃ (m' : Pl F → ℕ) (J : Type) (_ : Fintype J) (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) q n E (addTaylorWilesPlaces S w) w φ τ),
    (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' v) ∧ (∀ v, v ∉ UnitaryTraceFormula.ovP F p → m' v = if v ∈ S then m v else 1) ∧
    (∀ i, UnrOffQ (addTaylorWilesPlaces S w) (x i).r) ∧
    ∀ (A' : (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))) (I₃ : Ideal (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))), IsSphG p A' → KillsFaceCohomology A' m' k B I₃ →
      ∀ j ≤ B, Kills ((genericElementIdeal p n q (addTaylorWilesPlaces S w) ℓ * (scaledVanishingIdeal x).map (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0) * I₃.map (rename Sum.inl)) ^ N)
        (TaylorWilesLevelCohomology a (cong n S m) k j)
def DeepXOf : Prop := (∀ n, 0 < n → DeepLevelInteriorClasses n) → IntegralDuality.BdK → HochschildSerreIdealPower → IntegralDuality.ShP → IntegralDuality.PartGL → FlagStd → ∀ n, 0 < n → DeepLevelAllClasses n
def TwQ : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M k j : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (c : Pl F → (Ol p)ˣ)
  (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (I : Ideal (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))),
  (∀ v ∈ S, cP v ∈ S) → IsTaylorWilesData S M w ϖ u Pq φ τ → IsHeckeActionGLTaylorWiles ϖ u a → ExistsTwistingCharacter p n S m k c → Γ ≤ cong n S m →
  Kills I (TaylorWilesLevelCohomology a Γ k j) → Kills (I.map (heckeOperatorScaling p n q (addTaylorWilesPlaces S w) w c)) (TaylorWilesLevelCohomology a Γ k j)
def TwF : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q k B : ℕ) (S : Finset (Pl F))
  (m m' : Pl F → ℕ) (w : Fin q → Pl F) (c : Pl F → (Ol p)ˣ) (A' : (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w)))
  (I : Ideal (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))), (∀ v ∈ S, m v ≤ m' v) → IsSphG p A' → ExistsTwistingCharacter p n S m k c → KillsFaceCohomology A' m' k B I →
  ∃ I' : Ideal (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w)), KillsFaceCohomology A' m' k B I' ∧
    I.map (rename Sum.inl) ≤ (I'.map (rename Sum.inl)).map (heckeOperatorScaling p n q (addTaylorWilesPlaces S w) w c)
def GLTaylorWilesActionExists : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F))
  (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G), (∀ v ∈ S, cP v ∈ S) →
  IsTaylorWilesData S M w ϖ u Pq φ τ → ∃ a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)), IsHeckeActionGLTaylorWiles ϖ u a
def ThetaH : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L)) (N₀ : ℕ)
  (c : G), FiniteDimensional ℚ M → AutomorphicRepresentationsGL.IsCx c → ∃ (l₂ : ℕ) (q₂ : Pl L) (Q₂ : Ideal Zb) (θ : G → (Ol l)ˣ) (cv : Pl L → (Ol l)ˣ),
    l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧
    (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) ∧ (∀ g ∈ Gal L, θ g ^ l₂ = 1) ∧
    (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) ∧
    (∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 → ∃ g ∈ Gal M ⊓ FramedDeformation.CyclotomicTowerGroup l L, θ g = z₁ ∧ θ (c * g * c⁻¹) = z₂) ∧
    (∀ w, cv w ^ l₂ = 1) ∧ (∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹) ∧
    ∀ (n k : ℕ) (S₂ : Finset (Pl L)) (m : Pl L → ℕ), q₂ ∈ S₂ → 1 ≤ m q₂ → ExistsTwistingCharacter l n S₂ m k cv
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeightContinuity
def WeightLatticeContinuity : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n d : ℕ)
  (lam : (F →+* ℂ) → Fin n → ℤ) (Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p)),
  IsWtAll ι lam Γ₀ W → ∃ c : ℕ, ∀ (k : ℕ) (γ : Γ₀),
    (∀ w ∈ UnitaryTraceFormula.ovP F p, ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (c + k * Module.finrank ℚ F)) →
    (W γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1
end WeightContinuity
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeIdealInclusions
theorem principalCongruence_le_iwahori₃ {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n N ≤ AutomorphicRepresentationsGL.Iw w n := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hg.1, fun a b hab => ?_⟩
  have h := hg.2 a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at h
  have h0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have h1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  exact h.trans_lt ((pow_le_of_le_one h0 h1.le (by omega)).trans_lt h1)
theorem principalCongruence_le_integralGL₃ {F : Fld} [NumberField F] (w : Pl F) (n b : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1
theorem iwahoriOrMaximal_le_integralGL {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (n : ℕ) (w : Pl F) : iwahoriOrHyperspecialLevel₂ iw n w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  by
    by_cases hiw : iw
    · simp only [iwahoriOrHyperspecialLevel₂, if_pos hiw]; exact (Subgroup.closure_le _).2 fun _ hg => hg.1
    · simp only [iwahoriOrHyperspecialLevel₂, if_neg hiw]; exact le_rfl
theorem principalCongruence_le_iwahoriOrMaximal {F : Fld} [NumberField F] (iw : Prop) (n : ℕ) (w : Pl F) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n N ≤ iwahoriOrHyperspecialLevel₂ iw n w := by
  by_cases hiw : iw
  · simp only [iwahoriOrHyperspecialLevel₂, if_pos hiw]; exact principalCongruence_le_iwahori₃ w n hN
  · simp only [iwahoriOrHyperspecialLevel₂, if_neg hiw]; exact principalCongruence_le_integralGL₃ w n N
theorem principalCongruence_antitone₃ {F : Fld} [NumberField F] (w : Pl F) (n : ℕ) {u v : ℕ} (h : u ≤ v) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n v ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n u :=
  VanishingIdealMonotone₂.principalCongruence_le_of_le w n h
theorem mle {R : Type} [CommRing R] (I J : Ideal R) : I * J ≤ I :=
  Ideal.mul_le.2 fun a ha b _ => I.mul_mem_right b ha
theorem ideal_le (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (ℓ : ℕ)
    (j₁ j₂ : ℤ) (V : Ideal (HeckeRingUnitaryAwayS p (2 * n) S)) (I₃ : Ideal (HeckeRingGLAwayS p n S)) :
    Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S j₁ (gen p (2 * n) S ℓ) * siegelSatake p n S j₂ (gen p (2 * n) S ℓ)} *
        V.map (siegelSatake p n S j₁) * V.map (siegelSatake p n S j₂) * I₃ ≤ (gI p ℓ V).map (siegelSatake p n S j₁) ∧
    Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S j₁ (gen p (2 * n) S ℓ) * siegelSatake p n S j₂ (gen p (2 * n) S ℓ)} *
        V.map (siegelSatake p n S j₁) * V.map (siegelSatake p n S j₂) * I₃ ≤ (gI p ℓ V).map (siegelSatake p n S j₂) := by
  have hm : ∀ u : ℤ, (gI p ℓ V).map (siegelSatake p n S u) =
      Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S u (gen p (2 * n) S ℓ)} * V.map (siegelSatake p n S u) := by
    intro u
    rw [gI, Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_mul, map_natCast]
  rw [hm, hm]
  constructor
  · refine (mle _ _).trans ((mle _ _).trans (Ideal.mul_mono_left ?_))
    exact Ideal.span_singleton_le_span_singleton.2 ⟨_, rfl⟩
  · refine (mle _ _).trans ?_
    rw [mul_right_comm]
    refine (mle _ _).trans (Ideal.mul_mono_left ?_)
    exact Ideal.span_singleton_le_span_singleton.2 ⟨siegelSatake p n S j₁ (gen p (2 * n) S ℓ), by ring⟩
end HeckeIdealInclusions
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeightedRestrictionDescent
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
abbrev cW (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) {Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)} {d : ℕ} (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p))
    (k : ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (h : Γ ≤ Γ₀) : Rep (HeckeRingGLAwayS p n S) Γ :=
  AutomorphicCohomology.coefficientModule A (wRep p k d (W.comp (Subgroup.inclusion h))) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)
theorem res_kills (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) {Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)} {d : ℕ}
    (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p)) (k : ℕ) {Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)} (hΓ : Γ ≤ Γ₀) (hC : C ≤ Γ₀) (h : Γ ≤ C)
    (I : Ideal (HeckeRingGLAwayS p n S)) (b : ℕ) (hk : Kills I (groupCohomology (cW A W k Γ hΓ) b)) :
    Kills I (groupCohomology (Rep.res (Γ.subgroupOf C).subtype (cW A W k C hC)) b) :=
  VanishingIdealMonotone₂.kills_iso (groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe h) (LinearEquiv.refl _ _) (fun g => rfl) b).symm I hk
theorem descent (hNil : HochschildSerreIdealPower) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) {Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)} {d : ℕ}
    (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p)) (k : ℕ) {Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)} (hΓ : Γ ≤ Γ₀) (hC : C ≤ Γ₀) (h : Γ ≤ C)
    (hN : (Γ.subgroupOf C).Normal) (I : Ideal (HeckeRingGLAwayS p n S)) (q : ℕ)
    (hk : ∀ b ≤ q, Kills I (groupCohomology (cW A W k Γ hΓ) b)) :
    Kills (I ^ (q + 1)) (groupCohomology (cW A W k C hC) q) :=
  hNil _ _ (Γ.subgroupOf C) _ I q fun b hb => res_kills A W k hΓ hC h I b (hk b hb)
end WeightedRestrictionDescent
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeightedFlagAnnihilation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
abbrev stG (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F))) : Subgroup Γ :=
  IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl
def eqv {Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)} (hc : C ≤ Γ) (Fl : Finset (Submodule F (Fin n → F))) :
    ((C.subgroupOf Γ).subgroupOf (stG Γ Fl)) ≃* stG C Fl where
  toFun g := ⟨⟨g.1.1.1, Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 g.2)⟩, g.1.2⟩
  invFun h := ⟨⟨⟨h.1.1, hc h.1.2⟩, h.2⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.2 h.1.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem wRep_one {Γ : Type} [Group Γ] (k d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) (Ol p)) (γ : Γ)
    (h : (W γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1) (v : Fin d → quotientByPow (Ol p) p k) : wRep p k d W γ v = v := by
  show Matrix.toLin' ((W γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k))) v = v
  rw [h, Matrix.toLin'_one]; rfl
theorem flag_kill (hFl : FlagStd) (hNil : HochschildSerreIdealPower) (hPi : PiKill) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (hsph : IsSphG p A)
    {Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)} {d : ℕ} (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p)) (k : ℕ) {Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)}
    (hΓ : Γ ≤ Γ₀) (m'' : Pl F → ℕ) (hc : cong n S m'' ≤ Γ) (hnorm : ((cong n S m'').subgroupOf Γ).Normal)
    (hW1 : ∀ γ : Γ₀, γ.1 ∈ cong n S m'' → (W γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1) (I : Ideal (HeckeRingGLAwayS p n S)) (q : ℕ)
    (hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ j ≤ q,
      Kills I (HeckeCohomologyGL p A (cong n S m'' ⊓ AutomorphicCohomology.standardParabolic F n σ) k j))
    (Fl : Finset (Submodule F (Fin n → F))) (hne : Fl.Nonempty) (hW : ∀ W' ∈ Fl, W' ≠ ⊤ ∧ W' ≠ ⊥)
    (hch : ∀ W' ∈ Fl, ∀ W'' ∈ Fl, W' ≤ W'' ∨ W'' ≤ W') :
    Kills ((I ^ (q + 1)) ^ (q + 1)) (groupCohomology (Rep.res (stG Γ Fl).subtype (WeightedRestrictionDescent.cW A W k Γ hΓ)) q) := by
  have hC0 : cong n S m'' ≤ cong n S (fun _ => 0) := VanishingIdealMonotone₂.cong_anti n S fun w => Nat.zero_le _
  have hbase : ∀ b ≤ q, Kills (I ^ (q + 1)) (groupCohomology (Rep.res (((cong n S m'').subgroupOf Γ).subgroupOf
      (stG Γ Fl)).subtype (Rep.res (stG Γ Fl).subtype (WeightedRestrictionDescent.cW A W k Γ hΓ))) b) := by
    intro b hb
    obtain ⟨σ, hσne, hσ, hk⟩ := hFl F p n S m'' (cong n S m'') A k b Fl hsph le_rfl hC0 hne (fun W' h => hW W' h) hch
    have h1 := hk I fun j hj => hface σ hσne hσ j (hj.trans hb)
    have h1' : Kills (I ^ (b + 1)) (AutomorphicCohomology.coefficientCohomology A (1 : Representation (Ol p) (stG (cong n S m'') Fl) (Ok p k))
        (((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp (cong n S m'').subtype).comp (stG (cong n S m'') Fl).subtype) b) :=
      VanishingIdealMonotone₂.kills_iso (groupCohomology.mapIso (MulEquiv.refl _) (LinearEquiv.refl _ _) (fun g => rfl) b) _ h1
    have h2 := hPi (Ol p) (HeckeRingGLAwayS p n S) _ _ (Ok p k) _ A _ _ _ h1' (Fin d) (Fin d → Ok p k) LinearMap.id LinearMap.id (fun _ => rfl)
    refine FaceInductionReduction.kills_mono (VanishingIdealMonotone₂.kills_iso (groupCohomology.mapIso (eqv hc Fl) (LinearEquiv.refl _ _) ?_ b).symm _ h2)
      (Ideal.pow_le_pow_right (by omega))
    intro g
    refine LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext (a := A) fun x => ?_
    exact wRep_one k d _ _ (hW1 ⟨g.1.1.1, hΓ g.1.1.2⟩
      (Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 g.2))) _
  have := hnorm.subgroupOf (stG Γ Fl)
  exact hNil _ _ _ _ (I ^ (q + 1)) q hbase
end WeightedFlagAnnihilation
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DeepLevelAnnihilation
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
theorem gam_kill (hFl : FlagStd) (hBd : IntegralDuality.BdK) (hNil : HochschildSerreIdealPower) (hPi : PiKill) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S))
    (hsph : IsSphG p A) {Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)} {d : ℕ} (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p)) (k : ℕ)
    {Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)} (hΓ : Γ ≤ Γ₀) (m'' : Pl F → ℕ) (hc : cong n S m'' ≤ Γ)
    (hnorm : ((cong n S m'').subgroupOf Γ).Normal)
    (hW1 : ∀ γ : Γ₀, γ.1 ∈ cong n S m'' → (W γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1) (I₀ : Ideal (HeckeRingGLAwayS p n S))
    (Ni B : ℕ) (hint : ∀ q ≤ B, ∀ t ∈ I₀ ^ Ni, ∀ y ∈ intW A k (W.comp (Subgroup.inclusion hΓ)) q, t • y = 0)
    (hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ j ≤ B,
      Kills I₀ (HeckeCohomologyGL p A (cong n S m'' ⊓ AutomorphicCohomology.standardParabolic F n σ) k j)) :
    ∀ q ≤ B, Kills (I₀ ^ (Ni + (B + 1) * (B + 1) * 2 ^ n)) (groupCohomology (WeightedRestrictionDescent.cW A W k Γ hΓ) q) := by
  intro q hq
  have hflag : ∀ Fl : Finset (Submodule F (Fin n → F)), Fl.Nonempty →
      (∀ W' ∈ Fl, (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W' ∧ W' ≠ ⊥) →
      (∀ W' ∈ Fl, ∀ W'' ∈ Fl, W' ≤ W'' ∨ W'' ≤ W') → ∀ j ≤ q, Kills ((I₀ ^ (B + 1)) ^ (B + 1))
        (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
          (WeightedRestrictionDescent.cW A W k Γ hΓ)) j) := by
    intro Fl hne hW hch j hj
    refine FaceInductionReduction.kills_mono (WeightedFlagAnnihilation.flag_kill hFl hNil hPi A hsph W k hΓ m'' hc hnorm hW1 I₀ j
      (fun σ a b j' hj' => hface σ a b j' (by omega)) Fl hne (fun W' h => hW W' h) hch) ?_
    rw [← pow_mul, ← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul (by omega) (by omega))
  have hr : ∀ W', (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W' → Module.finrank F W' ≤ n :=
    fun W' _ => (Submodule.finrank_le W').trans (by simp)
  obtain ⟨-, hq2⟩ := hBd _ _ _ _ ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) (IntegralDuality.InvariantSubspaceFamily.prop _)
    (WeightedRestrictionDescent.cW A W k Γ hΓ) _ n q hr hflag
  have hm := VanishingIdealMonotone₂.kills_mul _ (I₀ ^ Ni) _ (fun t ht y hy => hint q hq t ht y hy) hq2
  refine FaceInductionReduction.kills_mono hm (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]
end DeepLevelAnnihilation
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
namespace CongruenceSubgroupNormal
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (Pl F)}
theorem mem_cG {L : ∀ u : Pl F, Subgroup (GL (Fin n) (Fv F u))} {g : ArithmeticGroupCohomology.GLq F n} :
    g ∈ arithmeticGroupOfLevel n S L ↔ ∀ u ∈ S, ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ L u := by
  simp [arithmeticGroupOfLevel, Subgroup.mem_iInf]
theorem cong_eq (m : Pl F → ℕ) : cong n S m = arithmeticGroupOfLevel n S (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) := rfl
theorem conjPlace_mem_placesOver₄ {p : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : cP w ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h
theorem conj_mem_principalCongruence {w : Pl F} {N b : ℕ} {h x : GL (Fin N) (Fv F w)} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b) :
    h * x * h⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hh hx
theorem normal_of {Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)} (L L' : ∀ u : Pl F, Subgroup (GL (Fin n) (Fv F u))) (hΓ : Γ ≤ arithmeticGroupOfLevel n S L)
    (h : ∀ u ∈ S, ∀ g ∈ L u, ∀ x ∈ L' u, g * x * g⁻¹ ∈ L' u) : ((arithmeticGroupOfLevel n S L').subgroupOf Γ).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have hg := mem_cG.1 (hΓ g.2)
  refine mem_cG.2 fun u hu => ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  exact h u hu _ (hg u hu) _ (mem_cG.1 hx u hu)
def baseLocalLevel (iw : Prop) (p n : ℕ) (m₀ : Pl F → ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if w ∈ UnitaryTraceFormula.ovP F p then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m₀ w)
theorem baseLocalLevel_le_integralGL (iw : Prop) (p : ℕ) (m₀ : Pl F → ℕ) (w : Pl F) : baseLocalLevel iw p n m₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold baseLocalLevel; split_ifs
  · exact HeckeIdealInclusions.iwahoriOrMaximal_le_integralGL iw n w
  · exact HeckeIdealInclusions.principalCongruence_le_integralGL₃ w n _
theorem iwahoriDatumLevel_le_integralGL (iw : Prop) (a : Pl F) (m : Pl F → ℕ) (w : Pl F) : IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel; split_ifs
  · exact HeckeIdealInclusions.iwahoriOrMaximal_le_integralGL iw n w
  · exact HeckeIdealInclusions.principalCongruence_le_integralGL₃ w n _
theorem g1_le (iw : Prop) (p : ℕ) {a : Pl F} (ha : a ∈ UnitaryTraceFormula.ovP F p) (m m₀ : Pl F → ℕ) (hm1 : ∀ w ∈ UnitaryTraceFormula.ovP F p, 1 ≤ m w)
    (hm0 : ∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) : arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m) ≤ arithmeticGroupOfLevel n S (baseLocalLevel iw p n m₀) := by
  intro g hg
  refine mem_cG.2 fun u hu => ?_
  have h := mem_cG.1 hg u hu
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel at h; unfold baseLocalLevel
  by_cases hup : u ∈ UnitaryTraceFormula.ovP F p
  · rw [if_pos hup]
    split_ifs at h
    · exact h
    · exact HeckeIdealInclusions.principalCongruence_le_iwahoriOrMaximal iw n u (hm1 u hup) h
  · rw [if_neg hup]
    have hne : ¬(u = a ∨ u = cP a) := by
      rintro (rfl | rfl)
      · exact hup ha
      · exact hup (conjPlace_mem_placesOver₄ ha)
    rwa [if_neg hne, hm0 u hup] at h
theorem g1_normal (iw : Prop) (p : ℕ) {a : Pl F} (ha : a ∈ UnitaryTraceFormula.ovP F p) (m m₀ : Pl F → ℕ) :
    ((arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m)).subgroupOf (arithmeticGroupOfLevel n S (baseLocalLevel iw p n m₀))).Normal := by
  refine normal_of _ _ le_rfl fun u hu g hg x hx => ?_
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel at hx ⊢
  split_ifs at hx ⊢ with h1
  · have hu' : u ∈ UnitaryTraceFormula.ovP F p := by rcases h1 with rfl | rfl; exacts [ha, conjPlace_mem_placesOver₄ ha]
    have hg' : g ∈ iwahoriOrHyperspecialLevel₂ iw n u := by unfold baseLocalLevel at hg; rwa [if_pos hu'] at hg
    exact mul_mem (mul_mem hg' hx) (inv_mem hg')
  · exact conj_mem_principalCongruence (baseLocalLevel_le_integralGL iw p m₀ u hg) hx
theorem cong_normal (iw : Prop) {a : Pl F} (m m'' : Pl F → ℕ) {Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)}
    (hΓ : Γ ≤ arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m)) : ((cong n S m'').subgroupOf Γ).Normal := by
  rw [cong_eq]
  exact normal_of _ _ hΓ fun u hu g hg x hx => conj_mem_principalCongruence (iwahoriDatumLevel_le_integralGL iw a m u hg) hx
theorem cong_le (iw : Prop) (p : ℕ) {a : Pl F} (ha : a ∈ UnitaryTraceFormula.ovP F p) (m' m'' : Pl F → ℕ)
    (h1 : ∀ w ∈ UnitaryTraceFormula.ovP F p, 1 ≤ m'' w ∧ m' w ≤ m'' w) (h0 : ∀ w ∉ UnitaryTraceFormula.ovP F p, m'' w = m' w) :
    cong n S m'' ≤ arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m') := by
  intro g hg
  refine mem_cG.2 fun u hu => ?_
  have h := mem_cG.1 ((cong_eq (S := S) m'').le hg) u hu
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel
  split_ifs with hh
  · have hu' : u ∈ UnitaryTraceFormula.ovP F p := by rcases hh with rfl | rfl; exacts [ha, conjPlace_mem_placesOver₄ ha]
    exact HeckeIdealInclusions.principalCongruence_le_iwahoriOrMaximal iw n u (h1 u hu').1 h
  · by_cases hu' : u ∈ UnitaryTraceFormula.ovP F p
    · exact HeckeIdealInclusions.principalCongruence_antitone₃ u n (h1 u hu').2 h
    · rwa [h0 u hu'] at h
end CongruenceSubgroupNormal
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeightedBlockInduction
theorem ideal_mul_le_right_factor {R : Type} [CommRing R] (I J : Ideal R) : I * J ≤ J :=
  Ideal.mul_le.2 fun a _ b hb => J.mul_mem_left a hb
theorem finite_placesOver₃ (K : Fld) [NumberField K] (l : ℕ) [Fact l.Prime] : (UnitaryTraceFormula.ovP K l).Finite := by
  have h0 : Ideal.span {((l : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw
theorem admissibleTwist_natCast_add (n A B₁ : ℕ) : OkJ n A (max B₁ (A + n)) ((A + n : ℕ) : ℤ) := by
  refine ⟨?_, Or.inl (by push_cast; omega)⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast le_max_right _ _
theorem admissibleTwist_neg_natCast_add (n A B₁ : ℕ) : OkJ n A (max B₁ (A + n)) (-((A + n : ℕ) : ℤ)) := by
  refine ⟨?_, Or.inr (by push_cast; omega)⟩
  rw [abs_neg, abs_of_nonneg (by positivity)]
  exact_mod_cast le_max_right _ _
theorem blk {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {iw : Prop} {B₁ B' : ℕ}
    (hB : B₁ ≤ B') {a : Pl F} {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} {x : GPt p ι E₀ N S} (h : IsCuspFormPointOfBoundedWeight ι iw B₁ a x) :
    IsRegAlgConjSelfDualCuspidalPoint ι iw B' a x := by
  obtain ⟨Q, wt, h1, h2, h3, -, -, h6, h7, h8, h9⟩ := h
  exact ⟨Q, wt, h1, h2, h3, h6, h7, fun τ j => (h8 τ j).trans (by exact_mod_cast hB), h9⟩
end WeightedBlockInduction
theorem hGx_of (hInt : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n) (hBd : IntegralDuality.BdK) (hNil : HochschildSerreIdealPower) (hFl : FlagStd) (hPi : PiKill)
    (hWc : WeightContinuity.WeightLatticeContinuity) : ∀ n, 0 < n → HGx n := by
  intro n hn A
  obtain ⟨B₁, hB₁⟩ := hInt n hn A (A + n) le_rfl
  refine ⟨max B₁ (A + n), ?_⟩
  intro iw F _ _ p _ ι E₀ lam dW B W₀ hbase hBs hcard hlam hB hwt
  obtain ⟨c, hc⟩ := hWc F p ι n dW lam (arithmeticGroupLevelAtP iw F p n) W₀ hwt
  let _ : Fintype (UnitaryTraceFormula.ovP F p) := (WeightedBlockInduction.finite_placesOver₃ F p).fintype
  choose Nf hNf using fun a : UnitaryTraceFormula.ovP F p =>
    hB₁ _ iw F p ι E₀ a.1 lam (arithmeticGroupLevelAtP iw F p n) dW W₀ rfl hbase hBs a.2 (hcard a.1 a.2) hlam hwt
  refine ⟨((∑ a : UnitaryTraceFormula.ovP F p, Nf a) + (B + 1) * (B + 1) * 2 ^ n) * (B + 1) * (B + 1), ?_⟩
  intro S m₀ hS hp hsym
  choose badf hbadf using fun a : UnitaryTraceFormula.ovP F p => hNf a S m₀ hS hp hsym
  refine ⟨Finset.univ.biUnion badf, ?_⟩
  intro ℓ hℓ hnb hsp k A' h hsph a ha
  let a' : UnitaryTraceFormula.ovP F p := ⟨a, ha⟩
  let m : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then max 1 (k * Module.finrank ℚ F) else m₀ w
  have hm1 : ∀ w ∈ UnitaryTraceFormula.ovP F p, 1 ≤ m w := fun w hw => by simp only [m, if_pos hw]; exact le_max_left _ _
  obtain ⟨Γ, m', hΓ, hnorm, hc', hmm, hm', hΦ⟩ := hbadf a' ℓ hℓ
    (fun hb => hnb (Finset.mem_biUnion.2 ⟨a', Finset.mem_univ _, hb⟩)) hsp k m (fun w hw => if_neg hw)
    (fun w hw _ _ => by simp only [m, if_pos hw]; exact le_max_right _ _)
  have h' : arithmeticGroupOfLevel n S (CongruenceSubgroupNormal.baseLocalLevel iw p n m₀) ≤ arithmeticGroupLevelAtP iw F p n := h
  have hG₁ : arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m) ≤ arithmeticGroupOfLevel n S (CongruenceSubgroupNormal.baseLocalLevel iw p n m₀) :=
    CongruenceSubgroupNormal.g1_le iw p ha m m₀ hm1 (fun w hw => if_neg hw)
  have hG₁₀ := hG₁.trans h'
  have hΓ₀ : Γ ≤ arithmeticGroupLevelAtP iw F p n := hΓ.trans hG₁₀
  obtain ⟨J, hJ, x, hmem, hqΦ⟩ := hΦ hΓ₀ A' hsph
  let m'' : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then max (m' w) (c + k * Module.finrank ℚ F) else m₀ w
  have hcle : cong n S m'' ≤ Γ := (CongruenceSubgroupNormal.cong_le iw p ha m' m''
    (fun w hw => by
      simp only [m'', if_pos hw]
      exact ⟨(hm1 w hw).trans ((hmm w).trans (le_max_left _ _)), le_max_left _ _⟩)
    (fun w hw => by simp only [m'', if_neg hw]; exact (hm' w hw).symm)).trans hc'
  have hcn : ((cong n S m'').subgroupOf Γ).Normal := CongruenceSubgroupNormal.cong_normal iw m m'' hΓ
  have hW1 : ∀ γ : arithmeticGroupLevelAtP iw F p n, γ.1 ∈ cong n S m'' → (W₀ γ).map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1 :=
    fun γ hγ => hc k γ fun w hw => HeckeIdealInclusions.principalCongruence_antitone₃ w n (by simp only [m'', if_pos hw]; exact le_max_right _ _)
      (CongruenceSubgroupNormal.mem_cG.1 ((CongruenceSubgroupNormal.cong_eq m'').le hγ) w (hp hw))
  refine ⟨J, J, hJ, hJ, x, x, ((A + n : ℕ) : ℤ), -((A + n : ℕ) : ℤ), m'', WeightedBlockInduction.admissibleTwist_natCast_add n A B₁,
    WeightedBlockInduction.admissibleTwist_neg_natCast_add n A B₁, fun i => WeightedBlockInduction.blk (le_max_left _ _) (hmem i),
    fun i => WeightedBlockInduction.blk (le_max_left _ _) (hmem i), fun w hw => if_neg hw,
    fun w hw => by simp only [m'', if_pos hw]; exact (Nat.le_add_left _ _).trans (le_max_right _ _), ?_⟩
  intro I₃ hface q hq
  have hle := HeckeIdealInclusions.ideal_le p n S ℓ ((A + n : ℕ) : ℤ) (-((A + n : ℕ) : ℤ)) (galoisPointVanishingIdeal p ι x) I₃
  have hint : ∀ q ≤ B, ∀ t ∈ (Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S ((A + n : ℕ) : ℤ) (gen p (2 * n) S ℓ) *
      siegelSatake p n S (-((A + n : ℕ) : ℤ)) (gen p (2 * n) S ℓ)} * (galoisPointVanishingIdeal p ι x).map (siegelSatake p n S ((A + n : ℕ) : ℤ)) *
      (galoisPointVanishingIdeal p ι x).map (siegelSatake p n S (-((A + n : ℕ) : ℤ))) * I₃) ^ (∑ a : UnitaryTraceFormula.ovP F p, Nf a),
      ∀ y ∈ intW A' k (W₀.comp (Subgroup.inclusion hΓ₀)) q, t • y = 0 := by
    intro q _ t ht y hy
    obtain ⟨u, hu, hk⟩ := hqΦ q
    refine hk t ?_ y hy
    rw [Ideal.map_pow]
    have hN' := Ideal.pow_le_pow_right (I := Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S ((A + n : ℕ) : ℤ) (gen p (2 * n) S ℓ) *
      siegelSatake p n S (-((A + n : ℕ) : ℤ)) (gen p (2 * n) S ℓ)} * (galoisPointVanishingIdeal p ι x).map (siegelSatake p n S ((A + n : ℕ) : ℤ)) *
      (galoisPointVanishingIdeal p ι x).map (siegelSatake p n S (-((A + n : ℕ) : ℤ))) * I₃)
      (Finset.single_le_sum (fun i _ => Nat.zero_le (Nf i)) (Finset.mem_univ a')) ht
    rcases hu with rfl | rfl
    · exact Ideal.pow_right_mono hle.1 _ hN'
    · exact Ideal.pow_right_mono hle.2 _ hN'
  have descentField2 := DeepLevelAnnihilation.gam_kill hFl hBd hNil hPi A' hsph W₀ k hΓ₀ m'' hcle hcn hW1 _ _ B hint
    (fun σ h1 h2 j hj => FaceInductionReduction.kills_mono (hface σ h1 h2 j hj) (WeightedBlockInduction.ideal_mul_le_right_factor _ _))
  have h1 : ∀ q ≤ B, Kills ((_ ^ ((∑ a : UnitaryTraceFormula.ovP F p, Nf a) + (B + 1) * (B + 1) * 2 ^ n)) ^ (B + 1))
      (groupCohomology (WeightedRestrictionDescent.cW A' W₀ k _ hG₁₀) q) := fun q hq =>
    FaceInductionReduction.kills_mono (WeightedRestrictionDescent.descent hNil A' W₀ k hΓ₀ hG₁₀ hΓ hnorm _ q fun b hb => descentField2 b (hb.trans hq))
      (Ideal.pow_le_pow_right (by omega))
  have h2 := WeightedRestrictionDescent.descent hNil A' W₀ k hG₁₀ h' hG₁ (CongruenceSubgroupNormal.g1_normal iw p ha m m₀) _ q fun b hb => h1 b (hb.trans hq)
  refine FaceInductionReduction.kills_mono h2 ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_assoc, Nat.mul_assoc]
  exact Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
end WeightedShifting
end
end
section
open scoped Classical
open NumberField
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightEntryCongruence

theorem mem_padicIntegers_iff_norm_le_one₃ {p : ℕ} [Fact p.Prime] (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem mem_span {p : ℕ} [Fact p.Prime] (x : Ol p) (k : ℕ) (hx : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k) :
    x ∈ Ideal.span {((p : Ol p)) ^ k} := by
  have hp : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpk : 0 < ‖(p : Ql p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  have hy : (x : Ql p) / (p : Ql p) ^ k ∈ Ol p := by
    rw [mem_padicIntegers_iff_norm_le_one₃, norm_div, norm_pow, div_le_one hpk]; exact hx
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  push_cast
  field_simp

theorem ent_eq {p : ℕ} [Fact p.Prime] {d : ℕ} (M : Matrix (Fin d) (Fin d) (Ol p)) (k : ℕ)
    (h : ∀ a b, ‖(M a b : Ql p) - ((1 : Matrix (Fin d) (Fin d) (Ol p)) a b : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k) :
    M.map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) = 1 := by
  ext a b
  have h1 : (1 : Matrix (Fin d) (Fin d) (quotientByPow (Ol p) p k)) a b =
      algebraMap (Ol p) (quotientByPow (Ol p) p k) ((1 : Matrix (Fin d) (Fin d) (Ol p)) a b) := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.map_apply, h1, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  apply mem_span
  push_cast
  exact h a b

end WeightEntryCongruence

open WeightedShifting.NearIdentityValueClosure (rho_nonneg rho_lt shift) in
theorem wCont_holds : WeightContinuity.WeightLatticeContinuity := by
  intro F i1 i2 p i3 ι n d lam Γ₀ W hW
  have hg := fun a b => AlgebraicRepEntryContinuity.good_W ι Γ₀ lam W hW a b
  choose c B hB hc using hg
  obtain ⟨c1, hc1⟩ := exists_pow_lt_of_lt_one
    (by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hB a b
        positivity : (0 : ℝ) < 1 / (∑ a, ∑ b, B a b + 1)) (rho_lt (p := p))
  refine ⟨(∑ a, ∑ b, c a b + c1) * Module.finrank ℚ F, fun k γ hγ => ?_⟩
  have hD : AlgebraicRepEntryContinuity.EmbeddedEntriesCloseToOne ι Γ₀ (∑ a, ∑ b, c a b + (c1 + k)) γ := fun σ a b =>
    DeepElementEmbedding.deep_emb ι γ.1 _ _ (le_of_eq (by ring)) hγ σ a b
  apply WeightEntryCongruence.ent_eq
  intro a b
  have hca : c a b ≤ ∑ a, ∑ b, c a b :=
    (Finset.single_le_sum (f := fun b => c a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, c a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  have hBa : B a b ≤ ∑ a, ∑ b, B a b :=
    (Finset.single_le_sum (f := fun b => B a b) (fun b _ => hB a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, B a b) (fun a _ => Finset.sum_nonneg fun b _ => hB a b)
        (Finset.mem_univ a))
  have h1 := shift (hB a b) hca (hc a b) (c1 + k) γ hD
  beta_reduce at h1
  rw [map_one] at h1
  refine h1.trans ?_
  have r0 : 0 ≤ ‖(p : Ql p)‖ ^ k := pow_nonneg rho_nonneg k
  have r1 : 0 ≤ ‖(p : Ql p)‖ ^ c1 := pow_nonneg rho_nonneg c1
  have h2 := (lt_div_iff₀ (by linarith [hB a b] : (0 : ℝ) < ∑ a, ∑ b, B a b + 1)).1 hc1
  have h3 : B a b * ‖(p : Ql p)‖ ^ c1 ≤ 1 := by nlinarith
  rw [pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left r0 h3

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IntegralDuality (powerTorsionSubmodule)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
section defs
variable [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F]
def reFin {A : Type} [CommRing A] : GL (Fin (2 * IwahoriModel.Rank.r)) A ≃* GL (Fin (IwahoriModel.Rank.r + IwahoriModel.Rank.r)) A :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℤ A (finCongr (two_mul IwahoriModel.Rank.r))).toMulEquiv
def IsParahoricTaylorWilesLevel (S : Finset (Pl F)) {q : ℕ} (M : ℕ) (w : Fin q → Pl F) (J : AutomorphicCohomology.LocalLevelFamily F) : Prop :=
  (∀ i g, g ∈ J (w i) ↔ InParQ (w i) IwahoriModel.Rank.r M (reFin g)) ∧
  ∀ v, v ∉ S → v ∉ Set.range w → J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * IwahoriModel.Rank.r))
variable (p : ℕ) [Fact p.Prime]
def IsHeckeActionUnitaryTaylorWiles {S₀ S' : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {q : ℕ} (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r S')) : Prop :=
  (∀ x : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S', AutomorphicCohomology.LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * IwahoriModel.Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * IwahoriModel.Rank.r) x.2)) (X (Sum.inl x))) ∧
  (∀ z : Fin q × Fin IwahoriModel.Rank.r, AutomorphicCohomology.LocOp a (w z.1)
    (MonoidAlgebra.single (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2}, 1))) 1) (X (Sum.inr (Sum.inl z)))) ∧
  (∀ z : Fin q × Fin IwahoriModel.Rank.r, AutomorphicCohomology.LocOp a (w z.1) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (J (w z.1))
    (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((z.2 : ℕ) + 1)), 1))))
    (X (Sum.inr (Sum.inr (Sum.inl z))))) ∧
  ∀ z : Fin q × Fin (IwahoriModel.Rank.r + 1), AutomorphicCohomology.LocOp a (w z.1) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (J (w z.1))
    (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (1, (UnitaryTraceFormula.tk (w z.1) IwahoriModel.Rank.r z.2)⁻¹)))) (X (Sum.inr (Sum.inr (Sum.inr z))))
def genericElementTaylorWiles (S' : Finset (Pl F)) (q : ℕ) (ℓ : ℕ) : HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r S' :=
  rename Sum.inl (gen p (2 * IwahoriModel.Rank.r) S' ℓ)
end defs
def UnitaryParahoricActionExists : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ)
  (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F),
  (∀ v ∈ S₀, cP v ∈ S₀) → IsTaylorWilesData S₀ M w ϖ u Pq φ τ → IsParahoricTaylorWilesLevel S₀ M w J → ArithmeticGroupCohomology.IsLev J →
  ∃ a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w)), IsHeckeActionUnitaryTaylorWiles p w ϖ u a
def SatakeSiegelParahoric : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ)
  (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F)
  (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w)))
  (B : (levelTaylorWiles p IwahoriModel.Rank.r q M S₀ w).Act (HeckeRingGLTaylorWiles p IwahoriModel.Rank.r q (addTaylorWilesPlaces S₀ w))) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ArithmeticGroupCohomology.GLa F IwahoriModel.Rank.r),
  UnitaryLift.Unr F → (∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) → UnitaryTraceFormula.ovP F p ⊆ S₀ → IsTaylorWilesData S₀ M w ϖ u Pq φ τ → IsParahoricTaylorWilesLevel S₀ M w J →
  IsHeckeActionUnitaryTaylorWiles p w ϖ u A → IsHeckeActionGLTaylorWiles ϖ u B → IsSiegelProjection pr →
  ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (levelTaylorWiles p IwahoriModel.Rank.r q M S₀ w).K ∧
  ∃ o : HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w) → MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    (∀ t, A.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal) ∧
    ∀ t, B.op (satakeTaylorWiles p IwahoriModel.Rank.r q (addTaylorWilesPlaces S₀ w) w 0 t) - MonoidAlgebra.mapDomain pr (o t) ∈ (levelTaylorWiles p IwahoriModel.Rank.r q M S₀ w).ideal
def ParahoricFixedDimensionBound : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (m M : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (m + m)) w)),
  0 < m → ρ.Good → ∀ (n : ℕ) (y : Fin n → ρ.Y), (∀ i g, InParQ w m M g → ρ.π g (y i) = y i) → LinearIndependent ℂ y →
  n ≤ (m + m).factorial
def ParahoricGaloisLift [IwahoriModel.Rank] : Prop := AutomorphicCohomology.ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (q M Eg : ℕ) (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ)
  (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G), S = addTaylorWilesPlaces S₀ w → IsTaylorWilesData S₀ M w ϖ u Pq φ τ → IsParahoricTaylorWilesLevel S₀ M w J → 2 * IwahoriModel.Rank.r + 1 ≤ Eg →
  ∀ (ι : Ql p ≃+* ℂ) (E₀ : Fld) (k r₀ : ℕ) (w₀ : Pl E) (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X
  (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k))) (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)))
  (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w))),
  UnitarySimilitudeShimura.Base E E₀ → w₀ ∈ UnitaryTraceFormula.ovP E p → AutomorphicCohomology.IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IwahoriModel.VH.IsLocalUnitaryEmbedding w₀ j → IwahoriModel.VH.unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ → IsHeckeActionUnitaryTaylorWiles p w ϖ u a →
  ∃ (m : ℕ) (x : Fin m → TaylorWilesGaloisPoint p ι E₀ (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r Eg (addTaylorWilesPlaces S₀ w) w φ τ), (∀ i, UnrOffQ (addTaylorWilesPlaces S₀ w) (x i).r) ∧
    ∀ Q ∈ scaledVanishingIdeal x ^ (1 + q * ((2 * IwahoriModel.Rank.r).factorial - 1)), ∀ Y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E),
      (genericElementTaylorWiles p (addTaylorWilesPlaces S₀ w) q ℓ * Q) • Y ∈ powerTorsionSubmodule (algebraMap (Ol p) (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w)) p) (AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E))
def GeometricDatumTaylorWiles (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (q M : ℕ)
  (w : Fin q → Pl F) (d k : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)), 0 < n → 0 < k → Fintype.card (AutomorphicRepresentationsGL.CP F) = d →
  (∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m v) → Γ ≤ cong n S m →
  cong n S m' ≤ Γ → IntegralDuality.HasGeo ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) (levelTaylorWiles p n q M S w).K
    (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (n ^ 2 * d - 1)
def DIntXOf : Prop := InteriorDegreeStatements.IntLoG → SatakeSiegelParahoric → (∀ [IwahoriModel.Rank], ParahoricGaloisLift) → UnitaryParahoricActionExists → IntegralDuality.FinTop → (∀ n, GeometricDatumTaylorWiles n) →
  ∀ n, 0 < n → DeepLevelInteriorClasses n
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ReindexTransfer
variable [Rank]
theorem reFin_val {A : Type} [CommRing A] (g : GL (Fin (2 * Rank.r)) A) (i j : Fin (Rank.r + Rank.r)) :
    (reFin g).val i j = g.val (Fin.cast (two_mul _).symm i) (Fin.cast (two_mul _).symm j) := rfl
theorem reFin_symm_val {A : Type} [CommRing A] (g : GL (Fin (Rank.r + Rank.r)) A) (i j : Fin (2 * Rank.r)) :
    (reFin.symm g).val i j = g.val (Fin.cast (two_mul _) i) (Fin.cast (two_mul _) j) := rfl
theorem mem_integralGL_iff_reindex {F : Type} [Field F] [NumberField F] (w : Pl F) (g : GL (Fin (2 * Rank.r)) (Fv F w)) :
    g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ↔ reFin g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (Rank.r + Rank.r)) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup, ← map_inv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => by rw [reFin_val]; exact h1 _ _, fun i j => by rw [reFin_val]; exact h2 _ _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have := h1 (Fin.cast (two_mul _) i) (Fin.cast (two_mul _) j)
      rwa [reFin_val] at this
    · have := h2 (Fin.cast (two_mul _) i) (Fin.cast (two_mul _) j)
      rwa [reFin_val] at this
theorem par_symm {A : Type} [CommRing A] (g : GL (Fin (Rank.r + Rank.r)) A) (hg : g ∈ AutomorphicCohomology.parJ A (Rank.r + Rank.r) Rank.r) :
    reFin.symm g ∈ AutomorphicCohomology.parJ A (2 * Rank.r) Rank.r := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [reFin_symm_val]; exact hg.1 h
  · rw [← map_inv, reFin_symm_val]; exact hg.2 h
def rho (A : Type) [CommRing A] : AutomorphicCohomology.parJ A (Rank.r + Rank.r) Rank.r →* AutomorphicCohomology.parJ A (2 * Rank.r) Rank.r where
  toFun g := ⟨reFin.symm g.1, par_symm g.1 g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
theorem leviProjection_comp_of_isSiegelLeviProjection {A : Type} [CommRing A] (pB : AutomorphicCohomology.parJ A (2 * Rank.r) Rank.r →* GL (Fin Rank.r) A × GL (Fin Rank.r) A)
    (hpB : SiegelLocalSatakeStatements.IsSiegelLeviProjection pB) : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection Rank.r Rank.r (pB.comp (rho A)) := by
  intro g
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [MonoidHom.comp_apply, (hpB _ i j).1]; rfl
  · rw [MonoidHom.comp_apply, (hpB _ i j).2]; rfl
def kp {F : Type} [Field F] [NumberField F] {w : Pl F} (J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) :
    Subgroup (GL (Fin (Rank.r + Rank.r)) (Fv F w)) := J.comap reFin.symm.toMonoidHom
theorem mem_transportedLevel_iff_parahoric {F : Type} [Field F] [NumberField F] {w : Pl F} {M : ℕ} (J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)))
    (hJ : ∀ g, g ∈ J ↔ InParQ w Rank.r M (reFin g)) (g : GL (Fin (Rank.r + Rank.r)) (Fv F w)) :
    g ∈ kp J ↔ InParQ w Rank.r M g := by
  show reFin.symm g ∈ J ↔ _
  rw [hJ, MulEquiv.apply_symm_apply]
theorem transfer {F : Type} [Field F] [NumberField F] {w : Pl F} (S : Type) [CommRing S]
    (J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (x : GL (Fin (Rank.r + Rank.r)) (Fv F w))
    (o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r))
    (h : dbl S (MonoidHom.id _) (kp J) x - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r).subtype o ∈
      (ArithmeticGroupCohomology.Level.triv S (kp J)).ideal) :
    dbl S (MonoidHom.id _) J (reFin.symm x) - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype
      (MonoidAlgebra.mapDomain (rho (Fv F w)) o) ∈ (ArithmeticGroupCohomology.Level.triv S J).ideal := by
  have hK : ∀ g, reFin.symm.toMonoidHom g ∈ J ↔ g ∈ kp J := fun g => Iff.rfl
  have h1 := DoubleCosetIsomorphism.dbl_iso (S := S) reFin.symm.toMonoidHom reFin.symm.bijective (kp J) J hK x
  have h2 := ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := S) reFin.symm.toMonoidHom (kp J) J (fun k hk => hk) h
  rw [show ∀ a b : MonoidAlgebra S (GL (Fin (Rank.r + Rank.r)) (Fv F w)), MonoidAlgebra.mapDomain reFin.symm.toMonoidHom (a - b) =
      MonoidAlgebra.mapDomain reFin.symm.toMonoidHom a - MonoidAlgebra.mapDomain reFin.symm.toMonoidHom b from
      fun a b => map_sub (MonoidAlgebra.mapDomainAlgHom S S reFin.symm.toMonoidHom) a b] at h2
  have e : MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype
      (MonoidAlgebra.mapDomain (rho (Fv F w)) o) = MonoidAlgebra.mapDomain reFin.symm.toMonoidHom
        (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (Rank.r + Rank.r) Rank.r).subtype o) := by
    rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; rfl
  rw [e]
  have := add_mem (neg_mem h1) h2
  convert this using 1
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]; abel
end ReindexTransfer
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (dbl Level)
set_option linter.unusedSectionVars false
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GluedUnitaryLevel
section glue
variable {R : Type} [CommRing R] {U G Hl Lv : Type} [Group U] [Group G] [Group Hl] [Group Lv]
theorem glue (K1 : Subgroup U) (K2 : Subgroup G) (P : Subgroup U) (pr : P →* G) (j : Hl →* U) (Kv : Subgroup Hl)
    (hjK : ∀ g ∈ Kv, j g ∈ K1) (Par : Subgroup Hl) (pB : Par →* Lv) (Φ : Lv →* G) (K12 : Subgroup Lv)
    (hΦ : ∀ k ∈ K12, Φ k ∈ K2) (hjP : ∀ g : Par, ∃ h : j g.1 ∈ P, pr ⟨_, h⟩ = Φ (pB g))
    (a : MonoidAlgebra R U) (z : MonoidAlgebra R Hl) (o : MonoidAlgebra R Par) (b : MonoidAlgebra R Lv)
    (c : MonoidAlgebra R G) (hA : a - MonoidAlgebra.mapDomain j z ∈ (Level.triv R K1).ideal)
    (h1 : z - MonoidAlgebra.mapDomain Par.subtype o ∈ (Level.triv R Kv).ideal)
    (h2 : MonoidAlgebra.mapDomain pB o - b ∈ (Level.triv R K12).ideal)
    (hB : c - MonoidAlgebra.mapDomain Φ b ∈ (Level.triv R K2).ideal) :
    ∃ y : MonoidAlgebra R P, a - MonoidAlgebra.mapDomain P.subtype y ∈ (Level.triv R K1).ideal ∧
      c - MonoidAlgebra.mapDomain pr y ∈ (Level.triv R K2).ideal := by
  let ιP : Par →* P :=
    { toFun := fun g => ⟨j g.1, (hjP g).fst⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j _ _) }
  refine ⟨MonoidAlgebra.mapDomain ιP o, ?_, ?_⟩
  · have e1 : MonoidAlgebra.mapDomain P.subtype (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom R R j (MonoidAlgebra.mapDomain Par.subtype o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; rfl
    have hm := ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := R) j Kv K1 hjK h1
    replace hm : MonoidAlgebra.mapDomainAlgHom R R j (z - MonoidAlgebra.mapDomain Par.subtype o) ∈ _ := hm
    rw [map_sub] at hm
    rw [e1]
    have := add_mem hA hm
    convert this using 1
    show _ = _ - MonoidAlgebra.mapDomain j z + (MonoidAlgebra.mapDomain j z - _)
    abel
  · have e3 : MonoidAlgebra.mapDomain pr (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom R R Φ (MonoidAlgebra.mapDomain pB o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := R) f o)
        (congrArg DFunLike.coe (MonoidHom.ext fun g => (hjP g).snd))
    have hm := ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := R) Φ K12 K2 hΦ h2
    replace hm : MonoidAlgebra.mapDomainAlgHom R R Φ (MonoidAlgebra.mapDomain pB o - b) ∈ _ := hm
    rw [map_sub] at hm
    rw [e3]
    have := sub_mem hB hm
    convert this using 1
    show _ = _ - MonoidAlgebra.mapDomain Φ b - (_ - MonoidAlgebra.mapDomain Φ b)
    abel
end glue
section lev
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def taylorWilesLocalLevel (n q M : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) :=
  if v ∈ S then ⊤ else if ∃ i, w i = v then NormFunctor.IwahoriPowerSubgroup (v := v) n M else SymplecticTransfer.IntegralGLSubgroup v (Fin n)
theorem mem_levelTaylorWiles {n q M : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} {g : ArithmeticGroupCohomology.GLa F n} :
    g ∈ (levelTaylorWiles p n q M S w).K ↔ ∀ v, ArithmeticGroupCohomology.localComponentGL v g ∈ taylorWilesLocalLevel n q M S w v := by
  show g ∈ ArithmeticGroupCohomology.prodGL _ ↔ _
  simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl
theorem localEmbedding_mem_levelTaylorWiles {n q M : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} (v : Pl F) {k : GL (Fin n) (Fv F v)}
    (hk : k ∈ taylorWilesLocalLevel n q M S w v) : ArithmeticGroupCohomology.localToAdelicGL v k ∈ (levelTaylorWiles p n q M S w).K := by
  rw [mem_levelTaylorWiles]
  intro u
  by_cases h : u = v
  · subst h; rw [ResidueCardinalityCongruence.cmp_loc_self]; exact hk
  · rw [ResidueCardinalityCongruence.cmp_loc_ne h]; exact one_mem _
theorem taylorWilesLocalLevel_self {n q M : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} (i : Fin q) (h : w i ∉ S) :
    taylorWilesLocalLevel n q M S w (w i) = NormFunctor.IwahoriPowerSubgroup (v := w i) n M := by
  unfold taylorWilesLocalLevel; rw [if_neg h, if_pos ⟨i, rfl⟩]
theorem taylorWilesLocalLevel_of_notMem {n q M : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} (v : Pl F) (h : v ∉ S) (h' : v ∉ Set.range w) :
    taylorWilesLocalLevel n q M S w v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  unfold taylorWilesLocalLevel; rw [if_neg h, if_neg (fun ⟨i, hi⟩ => h' ⟨i, hi⟩)]
theorem mem_unitaryLevel_iff [Rank] {Λ : Type} [CommRing Λ] {S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {g : IwahoriModel.VH.UUa F} :
    g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom Λ S₀ J).K ↔ ∀ v, v ∉ S₀ → IwahoriModel.VH.unitaryLocalComponent v g ∈ J v := by
  show g ∈ IwahoriModel.VH.unitaryProductLevel₂ _ ↔ _
  simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h v hv => by simpa [hv] using h v, fun h v => ?_⟩
  by_cases hv : v ∈ S₀
  · simp [hv]
  · simpa [hv] using h v hv
theorem jK [Rank] {Λ : Type} [CommRing Λ] {S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} (v : Pl F)
    (j : GL (Fin (2 * Rank.r)) (Fv F v) →* IwahoriModel.VH.UUa F) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding v j)
    (hc : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), IwahoriModel.VH.unitaryLocalComponent (cP v) (j g) ∈ SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)))
    (hJc : cP v ∉ S₀ → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r))) (hJ : J v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)))
    (hcv : cP v ≠ v) : ∀ g ∈ J v, j g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom Λ S₀ J).K := by
  intro g hg
  rw [mem_unitaryLevel_iff]
  intro u hu
  by_cases h1 : u = v
  · subst h1; rw [hj.self]; exact hg
  · by_cases h2 : u = cP v
    · subst h2; rw [hJc hu]; exact hc g (hJ hg)
    · rw [hj.other g u h1 h2]; exact one_mem _
end lev
end GluedUnitaryLevel
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricLocalEmbedding
theorem locEmbQ [Rank] (F : Fld) [NumberField F] [IsCMField F] (w : Pl F)
    (j : GL (Fin (2 * Rank.r)) (Fv F w) →* IwahoriModel.VH.UUa F) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ArithmeticGroupCohomology.GLa F Rank.r)
    (pB : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w))
    (hU : UnitaryLift.Unr F) (hne : cP w ≠ w) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) (hpr : WeightedShifting.IsSiegelProjection pr) (hpB : SiegelLocalSatakeStatements.IsSiegelLeviProjection pB) :
    ∃ τ : GL (Fin Rank.r) (Fv F w) →* GL (Fin Rank.r) (Fv F (cP w)),
    (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), τ g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) ∧
    (∀ (S : Type) [CommRing S] (i : ℕ), i ≤ Rank.r →
      MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i)) -
        dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈
        (ArithmeticGroupCohomology.Level.triv S (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r))).ideal) ∧
    (∀ (S : Type) [CommRing S] (i : ℕ), i ≤ Rank.r →
      MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i)⁻¹) -
        dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i) ∈
        (ArithmeticGroupCohomology.Level.triv S (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r))).ideal) ∧
    (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), IwahoriModel.VH.unitaryLocalComponent (cP w) (j g) ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) ∧
    ∀ g : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r, ∃ h : j g.1 ∈ IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      pr ⟨_, h⟩ = ArithmeticGroupCohomology.localToAdelicGL w (pB g).1 * ArithmeticGroupCohomology.localToAdelicGL (cP w) (τ (pB g).2) := by
  obtain ⟨τ', hd, hbij, hKx, -⟩ := ArithmeticGroupCohomology.SiegelBlockRelations.dual_ex w Rank.r
  have eτ : τ' = ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) :=
    MonoidHom.ext fun d => Units.ext (Matrix.ext fun a b => hd d a b)
  subst eτ
  have hK : ∀ g, ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r) ↔
      g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) := fun g => by
    rw [← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄, ← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄]; exact hKx g
  refine ⟨ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl), fun g hg => DualMatrixConjugation.dual_K w hg, ?_, ?_, ?_,
    fun g => SiegelLeviProjection₂.exists_mem_siegel_proj_eq w hne j hj pr hpr pB hpB g⟩
  · intro S _ i hi
    have h1 := DoubleCosetIsomorphism.dbl_iso (S := S) _ hbij _ _ hK (UnitaryTraceFormula.tk w Rank.r i)
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DualHeckeDoubleCoset.dual_heckeDiagonal_mem_doubleCoset w Rank.r i
    rwa [DoubleCosetIsomorphism.doubleCosetElement_eq_of_mul (MonoidHom.id _) _ hk₁ hk₂ he] at h1
  · intro S _ i hi
    have h1 := DoubleCosetIsomorphism.dbl_iso (S := S) _ hbij _ _ hK (UnitaryTraceFormula.tk w Rank.r i)⁻¹
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DualHeckeDoubleCoset.dual_heckeDiagonal_mem_doubleCoset w Rank.r i
    have he' : ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (UnitaryTraceFormula.tk w Rank.r i)⁻¹ =
        k₂⁻¹ * UnitaryTraceFormula.tk (cP w) Rank.r i * k₁⁻¹ := by
      rw [map_inv, he]; group
    rwa [DoubleCosetIsomorphism.doubleCosetElement_eq_of_mul (MonoidHom.id _) _ (inv_mem hk₂) (inv_mem hk₁) he'] at h1
  · intro g hg
    rw [DualMatrixConjugation.dual_cmp, hj.self]
    exact DualMatrixConjugation.dual_K w hg
end ParahoricLocalEmbedding
end WeightedShifting
end
end
section
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricSiegelLift
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def splitLeviMap (v : Pl F) (τ : GL (Fin Rank.r) (Fv F v) →* GL (Fin Rank.r) (Fv F (cP v))) (h : v ≠ cP v) :
    GL (Fin Rank.r) (Fv F v) × GL (Fin Rank.r) (Fv F v) →* GLa F Rank.r :=
  MonoidHom.noncommCoprod (localToAdelicGL v) ((localToAdelicGL (cP v)).comp τ) (fun a b => SphericalDoubleCosetCongruence.loc_comm h a _)
theorem splitLeviMap_apply (v : Pl F) (τ : GL (Fin Rank.r) (Fv F v) →* GL (Fin Rank.r) (Fv F (cP v))) (h : v ≠ cP v) (x) :
    splitLeviMap v τ h x = localToAdelicGL v x.1 * localToAdelicGL (cP v) (τ x.2) := rfl
theorem mapDomain_splitLeviMap_inl {R : Type} [CommRing R] (v : Pl F) (τ : GL (Fin Rank.r) (Fv F v) →* GL (Fin Rank.r) (Fv F (cP v)))
    (h : v ≠ cP v) (x : MonoidAlgebra R (GL (Fin Rank.r) (Fv F v))) :
    MonoidAlgebra.mapDomain (splitLeviMap v τ h) (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) x) =
      MonoidAlgebra.mapDomain (localToAdelicGL v) x := by
  rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
  exact congrArg (fun f => MonoidAlgebra.mapDomain (R := R) f x)
    (congrArg DFunLike.coe (MonoidHom.ext fun y => by simp [splitLeviMap]))
theorem mapDomain_splitLeviMap_inr {R : Type} [CommRing R] (v : Pl F) (τ : GL (Fin Rank.r) (Fv F v) →* GL (Fin Rank.r) (Fv F (cP v)))
    (h : v ≠ cP v) (x : MonoidAlgebra R (GL (Fin Rank.r) (Fv F v))) :
    MonoidAlgebra.mapDomain (splitLeviMap v τ h) (MonoidAlgebra.mapDomain (MonoidHom.inr _ _) x) =
      MonoidAlgebra.mapDomain (localToAdelicGL (cP v)) (MonoidAlgebra.mapDomain τ x) := by
  rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
  exact congrArg (fun f => MonoidAlgebra.mapDomain (R := R) f x)
    (congrArg DFunLike.coe (MonoidHom.ext fun y => by simp [splitLeviMap]))
theorem pre (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (Pq : Fin q → Ideal Zb) (φ τ₀ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
    (hU : UnitaryLift.Unr F) (hS : ∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) (hT : IsTaylorWilesData S₀ M w ϖ u Pq φ τ₀) (hJ : IsParahoricTaylorWilesLevel S₀ M w J)
    (hpr : IsSiegelProjection pr) (i : Fin q) (j : GL (Fin (2 * Rank.r)) (Fv F (w i)) →* IwahoriModel.VH.UUa F) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding (w i) j) :
    ∃ (pB : AutomorphicCohomology.parJ (Fv F (w i)) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F (w i)) × GL (Fin Rank.r) (Fv F (w i)))
      (τ : GL (Fin Rank.r) (Fv F (w i)) →* GL (Fin Rank.r) (Fv F (cP (w i)))), SiegelLocalSatakeStatements.IsSiegelLeviProjection pB ∧
    (∀ (S : Type) [CommRing S] (k : ℕ), k ≤ Rank.r →
      MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin Rank.r)) (UnitaryTraceFormula.tk (w i) Rank.r k)⁻¹) -
        dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP (w i)) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP (w i)) Rank.r k) ∈
        (Level.triv S (SymplecticTransfer.IntegralGLSubgroup (cP (w i)) (Fin Rank.r))).ideal) ∧
    ∀ (a : MonoidAlgebra (Ol p) (IwahoriModel.VH.UUa F)) (z : MonoidAlgebra (Ol p) (GL (Fin (2 * Rank.r)) (Fv F (w i))))
      (o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (Fv F (w i)) (2 * Rank.r) Rank.r))
      (b : MonoidAlgebra (Ol p) (GL (Fin Rank.r) (Fv F (w i)) × GL (Fin Rank.r) (Fv F (w i)))) (c : MonoidAlgebra (Ol p) (GLa F Rank.r)),
      a - MonoidAlgebra.mapDomain j z ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal →
      z - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F (w i)) (2 * Rank.r) Rank.r).subtype o ∈ (Level.triv (Ol p) (J (w i))).ideal →
      MonoidAlgebra.mapDomain pB o - b ∈
        (Level.triv (Ol p) ((NormFunctor.IwahoriPowerSubgroup (v := w i) Rank.r M).prod (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin Rank.r)))).ideal →
      c - MonoidAlgebra.mapDomain (splitLeviMap (w i) τ (hT.off i).2.1.symm) b ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal →
      ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
        a - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧
        c - MonoidAlgebra.mapDomain pr y ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
  obtain ⟨hwS, hne, hcw⟩ := hT.off i
  have hcS : cP (w i) ∉ S₀ := fun h => hwS (by
    have := (hS _ h).2; rwa [show cP (cP (w i)) = w i from AutomorphyLiftingStatement.cPl_cPl (w i)] at this)
  obtain ⟨pB, hpB⟩ := SphericalDoubleCosetCongruence.exists_isSiegelLeviProjection (Fv F (w i))
  obtain ⟨τ, hτK, -, hτi, hjK, hjP⟩ := ParahoricLocalEmbedding.locEmbQ F (w i) j pr pB hU hne hj hpr hpB
  refine ⟨pB, τ, hpB, hτi, fun a z o b c hA h1 h2 hB => ?_⟩
  have hJle : J (w i) ≤ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin (2 * Rank.r)) := fun g hg =>
    (ReindexTransfer.mem_integralGL_iff_reindex _ _).2 (((hJ.1 i g).1 hg).1)
  have hjL := GluedUnitaryLevel.jK (Λ := Ol p) (S₀ := S₀) (J := J) (w i) j hj hjK (fun _ => hJ.2 _ hcS hcw) hJle hne
  have hΦ : ∀ k ∈ (NormFunctor.IwahoriPowerSubgroup (v := w i) Rank.r M).prod (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin Rank.r)),
      splitLeviMap (w i) τ hne.symm k ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := by
    intro k hk
    rw [splitLeviMap_apply]
    refine mul_mem (GluedUnitaryLevel.localEmbedding_mem_levelTaylorWiles _ ?_) (GluedUnitaryLevel.localEmbedding_mem_levelTaylorWiles _ ?_)
    · rw [GluedUnitaryLevel.taylorWilesLocalLevel_self i hwS]; exact (Subgroup.mem_prod.1 hk).1
    · rw [GluedUnitaryLevel.taylorWilesLocalLevel_of_notMem _ hcS hcw]; exact hτK _ (Subgroup.mem_prod.1 hk).2
  exact GluedUnitaryLevel.glue _ _ _ pr j (J (w i)) hjL _ pB (splitLeviMap (w i) τ hne.symm) _ hΦ (fun g => hjP g) a z o b c hA h1 h2 hB
end ParahoricSiegelLift
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriReindexGenerator
variable [Rank]
theorem reindex_iwahori_eq {F : Type} [Field F] [NumberField F] (v : Pl F) :
    ReindexTransfer.kp (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) = AutomorphicRepresentationsGL.Iw v (Rank.r + Rank.r) := by
  ext g
  show reFin.symm g ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r) ↔ _
  rw [AutomorphicCohomology.UnipotentTorusConjugation.memI, AutomorphicCohomology.UnipotentTorusConjugation.memI]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j hij => ?_⟩
    · have := h1 (Fin.cast (two_mul _).symm i) (Fin.cast (two_mul _).symm j)
      rwa [← map_inv, ReindexTransfer.reFin_symm_val, ReindexTransfer.reFin_symm_val] at this
    · have := h2 (Fin.cast (two_mul _).symm i) (Fin.cast (two_mul _).symm j) hij
      rwa [ReindexTransfer.reFin_symm_val] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j hij => ?_⟩
    · rw [← map_inv, ReindexTransfer.reFin_symm_val, ReindexTransfer.reFin_symm_val]; exact h1 _ _
    · rw [ReindexTransfer.reFin_symm_val]; exact h2 _ _ hij
theorem reFin_symm_tk {F : Type} [Field F] [NumberField F] (v : Pl F) (k : ℕ) :
    reFin.symm (UnitaryTraceFormula.tk v (Rank.r + Rank.r) k) = UnitaryTraceFormula.tk v (2 * Rank.r) k := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [ReindexTransfer.reFin_symm_val]
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.diagonal_apply, Fin.ext_iff]
theorem tk_zero_eq_one {F : Type} [Field F] [NumberField F] (v : Pl F) (n : ℕ) : UnitaryTraceFormula.tk v n 0 = 1 :=
  Units.ext (Matrix.ext fun i j => by simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.one_apply])
theorem keyEq {R G : Type} [CommRing R] [Group G] (q : R) (c D Y : MonoidAlgebra R G) :
    c - q • (D * Y) = (c - q • D) - q • (D * (Y - 1)) := by
  rw [mul_sub, mul_one, smul_sub]; abel
theorem monoidAlgebra_mapDomain_smul {R M N : Type} [CommRing R] [Monoid M] [Monoid N] (f : M →* N) (c : R) (x : MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain f (c • x) = c • MonoidAlgebra.mapDomain f x :=
  map_smul (MonoidAlgebra.mapDomainAlgHom R R f) c x
theorem genV (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
    (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p Rank.r S v)) (B : (iwahoriPairLevel p Rank.r S v).Act (TIw p Rank.r S v))
    (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (hU : UnitaryLift.Unr F) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hvS : v ∉ S) (hvc : cP v ≠ v) (hvp : v ∉ UnitaryTraceFormula.ovP F p)
    (hA : UnitaryIwahoriStatements.IsHeckeActionUnitaryIwahori p S v A) (hB : IsIwahoriOperatorAction p B) (hpr : IsSiegelProjection pr) (k : Fin (Rank.r + 1)) :
    ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inr k)) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).ideal ∧
      B.op (twistedIwahoriSiegelSatake p Rank.r S v 0 (X (Sum.inr k))) - MonoidAlgebra.mapDomain pr y ∈ (iwahoriPairLevel p Rank.r S v).ideal := by
  have hcS : cP v ∉ S := fun h => hvS (by
    have := (hS _ h).2; rwa [show cP (cP v) = v from AutomorphyLiftingStatement.cPl_cPl v] at this)
  obtain ⟨-, j, hj, hAx⟩ := hA.2 k
  obtain ⟨pB, hpB⟩ := SphericalDoubleCosetCongruence.exists_isSiegelLeviProjection (Fv F v)
  have hkr : (k : ℕ) ≤ Rank.r := Nat.lt_succ_iff.1 k.2
  have hk : (k : ℕ) ≤ Rank.r + Rank.r := by omega
  obtain ⟨-, o₀, h1, h2⟩ := AutomorphicCohomology.iwahoriSatakeParabolic_holds F v (Ol p) Rank.r Rank.r k (pB.comp (ReindexTransfer.rho _))
    (ReindexTransfer.leviProjection_comp_of_isSiegelLeviProjection pB hpB) hk
  have h1' := ReindexTransfer.transfer (Ol p) (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) _ o₀ (by rw [reindex_iwahori_eq]; exact h1)
  rw [reFin_symm_tk] at h1'
  let τ : GL (Fin Rank.r) (Fv F v) →* GL (Fin Rank.r) (Fv F (cP v)) := ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := v) rfl)
  have hτ : ∀ z ∈ AutomorphicRepresentationsGL.Iw v Rank.r, τ z ∈ AutomorphicRepresentationsGL.Iw (cP v) Rank.r := fun z hz => IwahoriLevelDuality.dualT_mem_iwahori v hz
  have hjL : ∀ g ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r), j g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).K := by
    intro g hg
    rw [GluedUnitaryLevel.mem_unitaryLevel_iff]
    intro u hu
    by_cases h1 : u = v
    · rw [h1, hj.self, IwahoriLevelDuality.unitaryIwahoriLevel_v]; exact hg
    · by_cases h2 : u = cP v
      · rw [h2, IwahoriLevelDuality.unitaryIwahoriLevel_c, DualMatrixConjugation.dual_cmp, hj.self]; exact IwahoriLevelDuality.dualT_mem_iwahori v hg
      · rw [hj.other g u h1 h2]; exact one_mem _
  have hΦ : ∀ z ∈ (AutomorphicRepresentationsGL.Iw v Rank.r).prod (AutomorphicRepresentationsGL.Iw v Rank.r), ParahoricSiegelLift.splitLeviMap v τ hvc.symm z ∈ (iwahoriPairLevel p Rank.r S v).K := by
    intro z hz
    rw [ParahoricSiegelLift.splitLeviMap_apply]
    refine mul_mem (IwahoriLevelDuality.locGL_mem_levI hvS ?_) (IwahoriLevelDuality.locGL_mem_levI hcS ?_)
    · rw [IwahoriLevelDuality.jIw_v]; exact (Subgroup.mem_prod.1 hz).1
    · rw [IwahoriLevelDuality.jIw_c]; exact hτ _ (Subgroup.mem_prod.1 hz).2
  refine GluedUnitaryLevel.glue _ _ _ pr j (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) hjL _ pB (ParahoricSiegelLift.splitLeviMap v τ hvc.symm) _ hΦ
    (fun g => SiegelLeviProjection₂.exists_mem_siegel_proj_eq v hvc j hj pr hpr pB hpB g) _ _ (MonoidAlgebra.mapDomain (ReindexTransfer.rho _) o₀) _ _ hAx h1'
    (by rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; exact h2) ?_
  have hmin : min (k : ℕ) Rank.r = k := Nat.min_eq_left hkr
  have hmax : max (k : ℕ) Rank.r = Rank.r := Nat.max_eq_right hkr
  have hsub : (k : ℕ) - Rank.r = 0 := Nat.sub_eq_zero_of_le hkr
  rw [hmin, hmax, hsub, Nat.add_sub_cancel, tk_zero_eq_one, monoidAlgebra_mapDomain_smul, MonoidAlgebra.mapDomain_mul, ParahoricSiegelLift.mapDomain_splitLeviMap_inl,
    ParahoricSiegelLift.mapDomain_splitLeviMap_inr]
  simp only [ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
  rw [twistedIwahoriSiegelSatake, aeval_X, Sum.elim_inr, UnitaryCusps.Face.uVar, dif_pos k.2, zero_mul, add_zero, ← Nat.cast_mul, zpow_natCast,
    Units.val_pow_eq_pow_val, ResidueCardinalityCongruence.residueCardUnit_coe_eq_absNorm v hvp, ← MvPolynomial.algebraMap_eq]
  have hc := ResidueCardinalityCongruence.act_smul B ((Ideal.absNorm v.asIdeal : Ol p) ^ ((k : ℕ) * Rank.r)) (hB.2 k)
  have hY := ResidueCardinalityCongruence.dbl_one (R := Ol p) ((localToAdelicGL (cP v)).comp τ) (AutomorphicRepresentationsGL.Iw v Rank.r) (iwahoriPairLevel p Rank.r S v).K
    (fun z hz => IwahoriLevelDuality.locGL_mem_levI hcS (by rw [IwahoriLevelDuality.jIw_c]; exact hτ z hz)) (one_mem _)
  rw [keyEq]
  exact sub_mem hc (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ hY))
end IwahoriReindexGenerator
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel unitaryLocalComponent unitaryProductLevel₂ reindexGL₃ ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace KOneLeviProjection
theorem kone_integralGL {F : Type} [Field F] [NumberField F] (v : Pl F) (m M : ℕ) :
    NormFunctor.IwahoriPowerSubgroup (v := v) m M ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := fun g hg => by
  rw [← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄]; exact NormFunctor.HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ hg.1
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem cast_castAdd_eq_index_inl (a : Fin Rank.r) : Fin.cast (two_mul Rank.r).symm (Fin.castAdd Rank.r a) = ix4 (Sum.inl a) := by
  ext; simp [ix4]
theorem cast_natAdd_eq_index_inr_rev (a : Fin Rank.r) : Fin.cast (two_mul Rank.r).symm (Fin.natAdd Rank.r a) = ix4 (Sum.inr (Fin.rev a)) := by
  ext; simp [ix4]
theorem reindex_component_castAdd_castAdd (v : Pl F) (g : UUa F) (a b : Fin Rank.r) :
    (reFin (unitaryLocalComponent v g)).val (Fin.castAdd Rank.r a) (Fin.castAdd Rank.r b) = AutomorphicRepresentationsGL.ev v (UnitaryLift.mat g (.inl a) (.inl b)) := by
  rw [ReindexTransfer.reFin_val, cast_castAdd_eq_index_inl, cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
theorem reindex_component_natAdd_castAdd (v : Pl F) (g : UUa F) (a b : Fin Rank.r) :
    (reFin (unitaryLocalComponent v g)).val (Fin.natAdd Rank.r a) (Fin.castAdd Rank.r b) =
      AutomorphicRepresentationsGL.ev v (UnitaryLift.mat g (.inr (Fin.rev a)) (.inl b)) := by
  rw [ReindexTransfer.reFin_val, cast_natAdd_eq_index_inr_rev, cast_castAdd_eq_index_inl, UnitaryLevelLeviImage.cmpUU_val_ix4]
theorem prK {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r} (hpr : IsSiegelProjection pr) (v : Pl F) (g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : unitaryLocalComponent v g.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) : localComponentGL v (pr g) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin Rank.r) := by
  obtain ⟨h1, h2⟩ := (UnitaryLevelLeviImage.unitaryComponent_mem_integralGL_iff_norm_entries_le_one v g.1).1 h
  rw [SymplecticTransfer.mem_integralGLSubgroup, ← map_inv, ← map_inv]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [BlockDiagonalLevel.cmp_ent, hpr]; exact h1 _ _
  · rw [BlockDiagonalLevel.cmp_ent, hpr]; exact h2 _ _
theorem map_siegel_level_eq_levelTaylorWiles (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F) (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
    (hS : ∀ v ∈ S₀, UnitaryLift.cP v ≠ v ∧ UnitaryLift.cP v ∈ S₀) (hT : IsTaylorWilesData S₀ M w ϖ u Pq φ τ) (hJ : IsParahoricTaylorWilesLevel S₀ M w J) (hpr : IsSiegelProjection pr) :
    ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K.comap (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (levelTaylorWiles p Rank.r q M S₀ w).K := by
  have hSc : ∀ w, w ∉ S₀ → UnitaryLift.cP w ∉ S₀ := fun w hw hc => hw (by
    have := (hS _ hc).2
    rwa [UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] at this)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [GluedUnitaryLevel.mem_levelTaylorWiles]
    intro v
    by_cases hv : v ∈ S₀
    · unfold GluedUnitaryLevel.taylorWilesLocalLevel; rw [if_pos hv]; exact Subgroup.mem_top _
    have hgv := (GluedUnitaryLevel.mem_unitaryLevel_iff (Λ := Ol p)).1 hg v hv
    by_cases hw : v ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hw
      rw [GluedUnitaryLevel.taylorWilesLocalLevel_self i hv]
      obtain ⟨A, hA, hAe⟩ := ((hJ.1 i _).1 hgv).2.2
      convert hA using 1
      refine Units.ext (Matrix.ext fun a b => ?_)
      rw [hAe, reindex_component_castAdd_castAdd, BlockDiagonalLevel.cmp_ent, hpr]; rfl
    · rw [GluedUnitaryLevel.taylorWilesLocalLevel_of_notMem v hv hw]
      rw [hJ.2 v hv hw] at hgv
      exact prK hpr v g hgv
  · intro k hk
    have hk' := (GluedUnitaryLevel.mem_levelTaylorWiles (p := p)).1 hk
    have kK : ∀ u, u ∉ S₀ → localComponentGL u k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r) := fun u hu => by
      by_cases hw : u ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hw
        have := hk' (w i)
        rw [GluedUnitaryLevel.taylorWilesLocalLevel_self i hu] at this
        exact kone_integralGL _ _ _ this
      · have := hk' u
        rwa [GluedUnitaryLevel.taylorWilesLocalLevel_of_notMem u hu hw] at this
    have hmem : UnitaryLift.mH k ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      show (UnitaryLift.mat (UnitaryLift.mH k)).toBlocks₂₁ = 0
      refine Matrix.ext fun i j => ?_
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr i) (Sum.inl j) = 0
      rw [fromBlocks_apply₂₁]; rfl
    refine ⟨⟨UnitaryLift.mH k, hmem⟩, ?_, ?_⟩
    · show UnitaryLift.mH k ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K
      rw [GluedUnitaryLevel.mem_unitaryLevel_iff]
      intro v hv
      have hkw := SymplecticTransfer.mem_integralGLSubgroup.1 (kK v hv)
      have hkc := SymplecticTransfer.mem_integralGLSubgroup.1 (kK (UnitaryLift.cP v) (hSc v hv))
      have hKU : unitaryLocalComponent v (UnitaryLift.mH k) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
        rw [UnitaryLevelLeviImage.unitaryComponent_mem_integralGL_iff_norm_entries_le_one, ← map_inv]
        exact ⟨UnitaryLevelLeviImage.norm_ev_mat_mH_le_one v k hkw.1 hkc.2,
          UnitaryLevelLeviImage.norm_ev_mat_mH_le_one v k⁻¹ (by rw [map_inv]; exact hkw.2) (by rw [map_inv, inv_inv]; exact hkc.1)⟩
      by_cases hw : v ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hw
        rw [hJ.1 i]
        refine ⟨(ReindexTransfer.mem_integralGL_iff_reindex _ _).1 hKU, fun a b => ?_, localComponentGL (w i) k,
          (by have := hk' (w i); rwa [GluedUnitaryLevel.taylorWilesLocalLevel_self i hv] at this), fun a b => ?_⟩
        · rw [reindex_component_natAdd_castAdd]
          show Valued.v (AutomorphicRepresentationsGL.ev (w i) (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr (Fin.rev a)) (Sum.inl b))) < 1
          rw [fromBlocks_apply₂₁]; simp
        · rw [reindex_component_castAdd_castAdd]
          show _ = AutomorphicRepresentationsGL.ev (w i) (fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl a) (Sum.inl b))
          rw [fromBlocks_apply₁₁]; rfl
      · rw [hJ.2 v hv hw]; exact hKU
    · refine Units.ext (Matrix.ext fun i j => ?_)
      rw [hpr]
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl i) (Sum.inl j) = _
      rw [fromBlocks_apply₁₁]
end KOneLeviProjection
end WeightedShifting
end
end
