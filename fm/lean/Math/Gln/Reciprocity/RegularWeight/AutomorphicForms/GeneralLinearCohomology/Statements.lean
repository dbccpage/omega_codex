import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.AdjointCompatibility
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ)
structure GeneralLinearWeight where
  a : (E →+* ℂ) → Fin N → ℤ
  anti : ∀ τ, Antitone (a τ)
  d : AutomorphicRepresentationsGL.CP E → ℕ
  d' : AutomorphicRepresentationsGL.CP E → ℕ
  ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ
  ξ' : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d' i) ℂ
  hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (AutomorphicRepresentationsGL.coE i)) (ξ i)
  hw' : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (ξ' i)
variable {E N}
abbrev GeneralLinearWeight.δ (l : GeneralLinearWeight E N) : Type := ∀ i, Fin (l.d i) × Fin (l.d' i)
def GeneralLinearWeight.ent (l : GeneralLinearWeight E N) (x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (p q : l.δ) : ℂ :=
  ∏ i, l.ξ i (x i) (p i).1 (q i).1 * l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x i)) (p i).2 (q i).2
def IsWt (a : (E →+* ℂ) → Fin N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) : Prop :=
  ∃ (l : GeneralLinearWeight E N) (e : V ≃ₗ[ℂ] (l.δ → ℂ)), l.a = a ∧ ∀ γ v p,
    e (ρ γ v) p = ∑ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * e v q
def IsAlgebraicWeightRep {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) : Prop :=
  ∃ (R : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (m : ℕ) (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ),
    (∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) ∧
    ∀ γ, W γ = R fun τ => Matrix.GeneralLinearGroup.map τ γ
structure IsProductLevelGL (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) : Prop where
  prod : ∃ J, IsLev J ∧ L.K = prodGL J ∧ ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N)
  ker : ∃ J, IsLev J ∧ (∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ∧ ∀ x : L.K, x.1 ∈ prodGL J → L.χ x = 1
def ActsAsSphericalHeckeOperator {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (v : Pl E) (k : ℕ) (t : T) : Prop :=
  a.op t - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k) ∈ L.ideal
variable (N) in
def IsIsobaricEigensystem (r : ℕ) (S : Finset (Pl E)) (c : Pl E → ℕ → ℂ) : Prop := ∃ B : AutomorphicTensorProduct.Isob E, r ≤ B.card ∧ AutomorphicTensorProduct.rank B = N ∧
  (∀ π ∈ B, (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) ∧
  ∀ v ∉ S, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI B v)
def cohomologyBottomDegree (E : Type) [Field E] [NumberField E] (N : ℕ) : ℕ := Fintype.card (AutomorphicRepresentationsGL.CP E) * (N * (N - 1) / 2)
def lz (E : Type) [Field E] [NumberField E] (N : ℕ) : ℕ := Fintype.card (AutomorphicRepresentationsGL.CP E) * N - 1
def LocEig {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : Cusp E (Fin N)) : Prop :=
  ∀ w, ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : localToAdelicGL w z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y) ∧
    ∀ t z, a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def AllG (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type) [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T],
    L.Act T → Prop) : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : L.Act T), 0 < N → IsWt wt ρ → IsProductLevelGL L S → P E N wt V ρ L S T a
def A2i : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (Pi : Cusp E (Fin N)) (y : ∀ w, (Pi.loc w).Y), Pi.Wt wt →
  (∀ w, y w ≠ 0 ∧ ∀ z (h : localToAdelicGL w z ∈ L.K), (Pi.loc w).π z (y w) = (L.χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y w) →
  ∃ (k : ℕ) (x : coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k), cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N ∧ x ≠ 0 ∧
    ∀ t w z (s : ℂ), a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) z ∈ L.ideal →
      (Pi.loc w).π.asAlgebraHom z (y w) = s • y w → t • x = algebraMap ℂ T s • x
def A2o : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ) (x : coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k),
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ActsAsSphericalHeckeOperator a v j (s v j)) → x ≠ 0 → (∀ t, t • x = algebraMap ℂ T (θ t) • x) →
  ¬ IsIsobaricEigensystem N 2 S (fun v j => θ (s v j)) →
  (cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N) ∧ ∃ Pi : Cusp E (Fin N), Pi.Wt wt ∧ LocEig a θ Pi
def FrN : Prop := AllG fun E _ _ N wt V _ _ ρ L S T _ _ a => ∀ (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ),
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ActsAsSphericalHeckeOperator a v j (s v j)) →
  (¬ IsIsobaricEigensystem N 1 S (fun v j => θ (s v j)) ∨ (¬ IsIsobaricEigensystem N 2 S (fun v j => θ (s v j)) ∧ (k < cohomologyBottomDegree E N ∨ cohomologyBottomDegree E N + lz E N < k))) →
  LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k)
def parJ (R : Type) [CommRing R] (N j : ℕ) : Subgroup (GL (Fin N) R) where
  carrier := {g | g.val.BlockTriangular (fun x => decide (j ≤ x.val)) ∧ (g⁻¹).val.BlockTriangular fun x => decide (j ≤ x.val)}
  one_mem' := ⟨Matrix.blockTriangular_one, by rw [inv_one]; exact Matrix.blockTriangular_one⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, by rw [mul_inv_rev]; exact hb.2.mul ha.2⟩
  inv_mem' ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
def standardParabolic (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) : Subgroup (GL (Fin N) R) := ⨅ j ∈ σ, parJ R N j
abbrev TS (S : Finset (Pl E)) (N : ℕ) : Type := MvPolynomial ({v : Pl E // v ∉ S} × Fin N) ℂ
abbrev principalLevel₂ (N : ℕ) (m : Pl E → ℕ) : Level ℂ (GLa E N) := Level.triv ℂ (prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w))
def IsSph {L : Level ℂ (GLa E N)} {S : Finset (Pl E)} (a : L.Act (TS S N)) : Prop :=
  ∀ p : {v : Pl E // v ∉ S} × Fin N, ActsAsSphericalHeckeOperator a p.1.1 (p.2.val + 1) (MvPolynomial.X p)
def heckeEigensystemOfHom {S : Finset (Pl E)} (θ : TS S N →ₐ[ℂ] ℂ) (v : Pl E) (k : ℕ) : ℂ :=
  if h : v ∉ S ∧ 1 ≤ k ∧ k ≤ N then θ (MvPolynomial.X (⟨v, h.1⟩, ⟨k - 1, by omega⟩)) else 0
variable (E N) in
def ParabolicCohomologyVanishing (r : ℕ) (σ : Finset ℕ) : Prop := ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a : (principalLevel₂ N m).Act (TS S N)) (δ : Type) [Fintype δ]
  [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (θ : TS S N →ₐ[ℂ] ℂ) (k : ℕ), (∀ v ∉ S, m v = 0) → IsSph a → IsAlgebraicWeightRep W →
  ¬ IsIsobaricEigensystem N r S (heckeEigensystemOfHom θ) → LocalisationVanishes (RingHom.ker θ)
    (coefficientCohomology a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype) k)
def SphEx : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (N : ℕ) (L : Level ℂ (GLa E N)) S, IsProductLevelGL L S → (∃ a : L.Act (TS S N), IsSph a) ∧
  ∃ m : Pl E → ℕ, (∀ v ∉ S, m v = 0) ∧ IsProductLevelGL (principalLevel₂ N m) S ∧ ∃ h : (principalLevel₂ N m).K ≤ L.K, ∀ u : (principalLevel₂ N m).K, L.χ ⟨u, h u.2⟩ = 1
def HighestWeightDecomposition : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ N : ℕ, (∀ (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ), IsAlgebraicWeightRep W →
  ∃ (r : ℕ) (l : Fin r → GeneralLinearWeight E N) (p : ∀ j, Matrix (l j).δ δ ℂ) (s : ∀ j, Matrix δ (l j).δ ℂ), ∑ j, s j * p j = 1 ∧ ∀ j γ,
    p j * W γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p j ∧
    W γ * s j = s j * Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
  ∀ l : GeneralLinearWeight E N, (∃ W : GLq E N →* Matrix l.δ l.δ ℂ, IsAlgebraicWeightRep W ∧
      ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
    ∃ (l' : GeneralLinearWeight E N) (P : Matrix l'.δ l.δ ℂ) (P' : Matrix l.δ l'.δ ℂ), l'.a = l.a ∧ P * P' = 1 ∧ P' * P = 1 ∧
      (∀ x, P * Matrix.of (l.ent x) = Matrix.of (l'.ent x) * P) ∧
      ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l'.ξ i k)ᴴ * l'.ξ i k = 1 ∧ (l'.ξ' i k)ᴴ * l'.ξ' i k = 1
def IsSat {S : Finset (Pl E)} {a b : ℕ} (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) : Prop :=
  ∀ v (k : Fin (a + b)), φ (MvPolynomial.X (v, k)) = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k.val + 1,
    MvPolynomial.C ((SymplecticTransfer.qv v.1 : ℂ) ^ (p.1 * (b - p.2))) *
      ((if h : 1 ≤ p.1 ∧ p.1 ≤ a then MvPolynomial.X (v, .inl ⟨p.1 - 1, by omega⟩) else 1) *
        if h : 1 ≤ p.2 ∧ p.2 ≤ b then MvPolynomial.X (v, .inr ⟨p.2 - 1, by omega⟩) else 1)
def SatakeIntegralityIsobaric₂ : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (S : Finset (Pl E)) (a b : ℕ) φ, IsSat (S := S) (a := a) (b := b) φ → 0 < a → 0 < b →
  φ.toRingHom.IsIntegral ∧ ∀ θ' : MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ,
    IsIsobaricEigensystem a 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl)))) →
    IsIsobaricEigensystem b 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr)))) → IsIsobaricEigensystem (a + b) 2 S (heckeEigensystemOfHom (θ'.comp φ))
def blockDiagonalGL {R : Type} [CommRing R] (a b : ℕ) : GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R :=
  (Units.map ((Matrix.reindexAlgEquiv ℤ R finSumFinEquiv).toMulEquiv.toMonoidHom.comp
    { toFun := fun x : Matrix (Fin a) (Fin a) R × Matrix (Fin b) (Fin b) R => Matrix.fromBlocks x.1 0 0 x.2
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun x y => by simp [Matrix.fromBlocks_multiply] })).comp MulEquiv.prodUnits.symm.toMonoidHom
def Levi : Prop := CohIso → PolRes → UnitaryTraceFormula.AllK fun E _ _ => ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) (σ : Finset ℕ) φ
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
  (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
  (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E (a + b) →* Matrix δ δ ℂ), (∀ v ∉ S, m v = 0) → IsSat (S := S) (a := a) (b := b) φ → IsSph A → IsAlgebraicWeightRep W →
  (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  ∃ (δ' : Type) (_ : Fintype δ') (_ : DecidableEq δ') (W' : GLq E a × GLq E b →* Matrix δ' δ' ℂ),
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _)) ∧ ∀ t n,
    (∀ k ≤ n, ∀ x : coefficientCohomology B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) k, φ t • x = 0) →
    ∀ x : coefficientCohomology A (matRep (W.comp (standardParabolic E (a + b) (insert a (σ.image (a + ·)))).subtype))
      ((rationalToAdelicGL₅ E (a + b)).comp (standardParabolic E (a + b) (insert a (σ.image (a + ·)))).subtype) n, t ^ (n + 1) • x = 0
def ParStep : Prop := CohIso → ProdKill → ModuleLyingOver₂ → ResAct → SphEx → SatakeIntegralityIsobaric₂ → Levi → PolRes → UnitaryTraceFormula.AllK fun E _ _ => ∀ N,
  (∀ N' < N, 0 < N' → ∀ σ, ParabolicCohomologyVanishing E N' 1 σ) → ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing E N 2 σ
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicLevelStatements
abbrev RefinedParabolic (E : Type) [Field E] (a b : ℕ) (σ : Finset ℕ) : Subgroup (GL (Fin (a + b)) E) :=
  standardParabolic E (a + b) (insert a (σ.image (a + ·)))
abbrev ParabolicPrincipalLevel₂ (E : CharactersWithLocalConditions.Fld) [NumberField E] (a b : ℕ) (m : Pl E → ℕ) : Subgroup (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) :=
  (principalLevel₂ (E := E) (a + b) m).K.comap (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype
def IsLeviProjection {R : Type} [CommRing R] (a b : ℕ) (p : parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R) : Prop :=
  ∀ g, (∀ i j, (p g).1.val i j = g.1.val (Fin.castAdd b i) (Fin.castAdd b j)) ∧
    ∀ i j, (p g).2.val i j = g.1.val (Fin.natAdd a i) (Fin.natAdd a j)
def LeviProjectionExists : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ), ∃ p, IsLeviProjection (R := R) a b p
def RationalParabolicMapExists : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (a b : ℕ) (σ : Finset ℕ), ∃ ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a,
  ∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1
def HeckeSupportedAwayFrom {E : CharactersWithLocalConditions.Fld} [NumberField E] (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) {T : Type} [CommRing T] [Algebra ℂ T]
    (A : (principalLevel₂ (E := E) (a + b) m).Act T) (a₁ : (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).Act T) : Prop :=
  ∀ s, ∃ y : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a), a₁.op s - y ∈ (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).ideal ∧
    A.op s - MonoidAlgebra.mapDomain (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype y ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
    ∀ h, y.coeff h ≠ 0 → ∀ w ∈ S, localComponentGL w h.1 = 1
def ParabolicCohomologyComparison : Prop := CohIso → UnitaryTraceFormula.AllK fun E _ _ => ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) (σ : Finset ℕ)
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b))) (a₁ : (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).Act (TS S (a + b)))
  (ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E (a + b) →* Matrix δ δ ℂ),
  (∀ v ∉ S, m v = 0) → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → HeckeSupportedAwayFrom S m a b A a₁ → ∀ (t : TS S (a + b)) (n : ℕ),
  (∀ x : coefficientCohomology a₁ (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ι n, t • x = 0) →
  ∀ x : coefficientCohomology A (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ((rationalToAdelicGL₅ E (a + b)).comp (RefinedParabolic E a b σ).subtype) n, t • x = 0
def LeviSatakeAction : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) φ
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
  (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
  (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b), (∀ v ∉ S, m v = 0) → IsLeviProjection a b p → IsSat (S := S) (a := a) (b := b) φ → IsSph A →
  (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  ∃ a₁ : (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).Act (TS S (a + b)), HeckeSupportedAwayFrom S m a b A a₁ ∧ ∀ s,
    B.op (φ s) - MonoidAlgebra.mapDomain p (a₁.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal
def LeviLevelImage : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (a b : ℕ) (m : Pl E → ℕ) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b), IsLeviProjection a b p →
  (ParabolicPrincipalLevel₂ E a b m).map p = (principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K
def UnipotentRadicalTranslations : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (a b : ℕ) (σ : Finset ℕ) (m : Pl E → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : GLq E (a + b) →* Matrix δ δ ℂ) (ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b),
  IsAlgebraicWeightRep W → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → IsLeviProjection a b p →
  ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : RefinedParabolic E a b σ →* GLq E a × standardParabolic E b σ) (sec : GLq E a × standardParabolic E b σ →* RefinedParabolic E a b σ)
    (ad : GLq E a × standardParabolic E b σ →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ)
    (W' : GLq E a × GLq E b →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ),
    AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U ∧
    (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype) x =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (RefinedParabolic E a b σ).subtype (sec x))) ∧
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _))
def UnipotentTranslationsFiniteSupport : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (a b : ℕ) (σ : Finset ℕ) (m : Pl E → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : GLq E (a + b) →* Matrix δ δ ℂ) (ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b),
  {v : Pl E | m v ≠ 0}.Finite → IsAlgebraicWeightRep W → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → IsLeviProjection a b p →
  ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : RefinedParabolic E a b σ →* GLq E a × standardParabolic E b σ) (sec : GLq E a × standardParabolic E b σ →* RefinedParabolic E a b σ)
    (ad : GLq E a × standardParabolic E b σ →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ)
    (W' : GLq E a × GLq E b →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ),
    AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U ∧
    (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype) x =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (RefinedParabolic E a b σ).subtype (sec x))) ∧
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _))
def actComp {𝒢 : Type} [Group 𝒢] {L : Level ℂ 𝒢} {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (B : L.Act T') (φ : T →ₐ[ℂ] T') : L.Act T where
  op s := B.op (φ s)
  mem s := B.mem _
  add s t := by simpa using B.add (φ s) (φ t)
  mul s t := by simpa using B.mul (φ s) (φ t)
  alg s := by simpa using B.alg s
end ParabolicLevelStatements
end AutomorphicCohomology
end
end
section
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralPolynomialFactor
open Polynomial
section pl
variable {R : Type} [CommRing R]
def pl (n : ℕ) (c : ℕ → R) : R[X] := ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ (n - i)
theorem polyOfCoeffs_coeff₂ (n : ℕ) (c : ℕ → R) {i : ℕ} (h : i ≤ n) : (pl n c).coeff (n - i) = c i := by
  rw [pl, finset_sum_coeff, Finset.sum_eq_single i]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro j hj hne
    have hj' := Finset.mem_range.1 hj
    have : n - i ≠ n - j := by omega
    simp [coeff_C_mul, coeff_X_pow, this]
  · intro h'
    exact absurd (Finset.mem_range.2 (by omega)) h'
theorem monic_pl_of_apply_zero_eq_one (n : ℕ) (c : ℕ → R) (h : c 0 = 1) : (pl n c).Monic := by
  have e : pl n c = X ^ n + ∑ i ∈ Finset.range n, C (c (i + 1)) * X ^ (n - (i + 1)) := by
    rw [pl, Finset.sum_range_succ', add_comm]; simp [h]
  rw [e]
  refine monic_X_pow_add ?_
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [finset_sum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
theorem polyOfCoeffs_congr (n : ℕ) {c c' : ℕ → R} (h : ∀ k ≤ n, c k = c' k) : pl n c = pl n c' :=
  Finset.sum_congr rfl fun k hk => by rw [h k (by have := Finset.mem_range.1 hk; omega)]
theorem polyOfCoeffs_map {R' : Type} [CommRing R'] (f : R →+* R') (n : ℕ) (c : ℕ → R) : (pl n c).map f = pl n fun k => f (c k) := by
  simp [pl, Polynomial.map_sum]
theorem polyOfCoeffs_mul (a b : ℕ) (x y : ℕ → R) : pl a x * pl b y = pl (a + b) fun k =>
    ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k, x p.1 * y p.2 := by
  have hm : ∀ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1), p.1 + p.2 ∈ Finset.range (a + b + 1) := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have := Finset.mem_range.1 h1
    have := Finset.mem_range.1 h2
    exact Finset.mem_range.2 (by omega)
  rw [pl, pl, Finset.sum_mul_sum, ← Finset.sum_product', pl, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
  have := Finset.mem_range.1 h3
  have := Finset.mem_range.1 h4
  have e : a + b - k = (a - p.1) + (b - p.2) := by omega
  rw [e, pow_add, map_mul]; ring
end pl
theorem integ_coeff {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (φ : A →+* B) {F : A[X]} (hF : F.Monic)
    {f g : B[X]} (hf : f.Monic) (h : F.map φ = f * g) (n : ℕ) : φ.IsIntegralElem (f.coeff n) := by
  letI : Algebra A B := φ.toAlgebra
  let K := FractionRing B
  have hd : f.map (algebraMap B K) ∣ F.map (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A B K, ← Polynomial.map_map]
    show _ ∣ (F.map φ).map _
    rw [h, Polynomial.map_mul]; exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := (mem_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map K hF (hf.map _) hd)
  have e : ((q.coeff n : integralClosure A K) : K) = algebraMap B K (f.coeff n) := by
    have := congrArg (fun p => p.coeff n) hq
    simpa [coeff_map] using this
  have hi : IsIntegral A (algebraMap B K (f.coeff n)) := e ▸ (q.coeff n).2
  exact (CompatibilityTheory.isIntegral_algebraMap_iff (IsFractionRing.injective B K)).1 hi
theorem choose_add (i j : ℕ) : (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : (i + (j + 1)).choose 2 = (i + j).choose 1 + (i + j).choose 2 := by
      rw [← add_assoc, Nat.choose_succ_succ]
    have e2 : (j + 1).choose 2 = j.choose 1 + j.choose 2 := by rw [Nat.choose_succ_succ]
    rw [e1, e2, ih, Nat.choose_one_right, Nat.choose_one_right]; ring
def dk (q : ℂ) (k : ℕ) : ℂ := (-1) ^ k * q ^ k.choose 2
theorem satakeNormalization_zero (q : ℂ) : dk q 0 = 1 := by simp [dk]
theorem satakeNormalization_ne_zero {q : ℂ} (h : q ≠ 0) (k : ℕ) : dk q k ≠ 0 := by simp [dk, h]
theorem satakeNormalization_add (q : ℂ) (i j b : ℕ) (h : j ≤ b) :
    dk q (i + j) * q ^ (i * (b - j)) = dk q i * q ^ (i * b) * dk q j := by
  have e : i * b = i * j + i * (b - j) := by rw [← Nat.mul_add]; congr 1; omega
  rw [dk, dk, dk, choose_add, e, pow_add (-1 : ℂ), pow_add q, pow_add q, pow_add q]; ring
theorem int_scal {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (c : ℂ) {z : B}
    (h : φ.toRingHom.IsIntegralElem z) : φ.toRingHom.IsIntegralElem (algebraMap ℂ B c * z) := by
  have e : algebraMap ℂ B c = φ.toRingHom (algebraMap ℂ A c) := (φ.commutes c).symm
  rw [e]
  exact RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) h
theorem factor (q : ℂ) (hq : q ≠ 0) {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (a b : ℕ) (t : ℕ → A) (x y : ℕ → B) (ht : t 0 = 1) (hx : x 0 = 1) (hy : y 0 = 1)
    (h : ∀ k ≤ a + b, φ (t k) = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      algebraMap ℂ B (q ^ (p.1 * (b - p.2))) * (x p.1 * y p.2)) :
    (∀ i ≤ a, φ.toRingHom.IsIntegralElem (x i)) ∧ ∀ j ≤ b, φ.toRingHom.IsIntegralElem (y j) := by
  let xx : ℕ → B := fun i => algebraMap ℂ B (dk q i * q ^ (i * b)) * x i
  let yy : ℕ → B := fun j => algebraMap ℂ B (dk q j) * y j
  let zz : ℕ → A := fun k => algebraMap ℂ A (dk q k) * t k
  have mF : (pl (a + b) zz).Monic := monic_pl_of_apply_zero_eq_one _ _ (by simp [zz, satakeNormalization_zero, ht])
  have mx : (pl a xx).Monic := monic_pl_of_apply_zero_eq_one _ _ (by simp [xx, satakeNormalization_zero, hx])
  have my : (pl b yy).Monic := monic_pl_of_apply_zero_eq_one _ _ (by simp [yy, satakeNormalization_zero, hy])
  have key : (pl (a + b) zz).map φ.toRingHom = pl a xx * pl b yy := by
    rw [polyOfCoeffs_map, polyOfCoeffs_mul]
    refine polyOfCoeffs_congr _ fun k hk => ?_
    show φ (algebraMap ℂ A (dk q k) * t k) = _
    rw [map_mul, AlgHom.commutes, h k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have h4 := Finset.mem_range.1 (Finset.mem_product.1 h1).2
    have sc := satakeNormalization_add q p.1 p.2 b (by omega)
    rw [h2] at sc
    show _ = algebraMap ℂ B (dk q p.1 * q ^ (p.1 * b)) * x p.1 * (algebraMap ℂ B (dk q p.2) * y p.2)
    have : algebraMap ℂ B (dk q k) * (algebraMap ℂ B (q ^ (p.1 * (b - p.2))) * (x p.1 * y p.2)) =
        algebraMap ℂ B (dk q k * q ^ (p.1 * (b - p.2))) * (x p.1 * y p.2) := by rw [map_mul]; ring
    rw [this, sc, map_mul _ _ (dk q p.2)]; ring
  have cxx : ∀ i ≤ a, x i = algebraMap ℂ B (dk q i * q ^ (i * b))⁻¹ * (pl a xx).coeff (a - i) := fun i hi => by
    rw [polyOfCoeffs_coeff₂ _ _ hi]
    show _ = _ * (algebraMap ℂ B _ * x i)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (satakeNormalization_ne_zero hq i) (pow_ne_zero _ hq))]; simp
  have cyy : ∀ j ≤ b, y j = algebraMap ℂ B (dk q j)⁻¹ * (pl b yy).coeff (b - j) := fun j hj => by
    rw [polyOfCoeffs_coeff₂ _ _ hj]
    show _ = _ * (algebraMap ℂ B _ * y j)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (satakeNormalization_ne_zero hq j)]; simp
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [cxx i hi]
    exact int_scal φ _ (integ_coeff _ mF mx key _)
  · rw [cyy j hj]
    exact int_scal φ _ (integ_coeff _ mF my (key.trans (mul_comm _ _)) _)
end IntegralPolynomialFactor
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TensorUniformDenominator
section tn
variable {I : Type} [Fintype I] {κ κ' κ'' : I → Type}
def tn (A : ∀ i, Matrix (κ i) (κ' i) ℂ) : Matrix (∀ i, κ i) (∀ i, κ' i) ℂ := of fun p q => ∏ i, A i (p i) (q i)
theorem piKronecker_mul₃ [DecidableEq I] [∀ i, Fintype (κ' i)] [Fintype (∀ i, κ' i)] (A : ∀ i, Matrix (κ i) (κ' i) ℂ) (B : ∀ i, Matrix (κ' i) (κ'' i) ℂ) :
    tn A * tn B = tn fun i => A i * B i := by
  ext p q
  simp only [tn, of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  refine (Finset.sum_congr (by ext x; simp) fun x _ => ?_)
  rw [Finset.prod_mul_distrib]
theorem piKronecker_one₃ [∀ i, DecidableEq (κ i)] [DecidableEq (∀ i, κ i)] : tn (fun i => (1 : Matrix (κ i) (κ i) ℂ)) = 1 := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [tn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [tn, of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
end tn
section rat
variable {T : Type} [Fintype T] {n : ℕ}
def en (x : T → GL (Fin n) ℂ) (z : T × Fin n × Fin n) : ℂ := (x z.1).val z.2.1 z.2.2
def Rat (f : (T → GL (Fin n) ℂ) → ℂ) : Prop := ∃ (m : ℕ) (P : MvPolynomial (T × Fin n × Fin n) ℂ), ∀ x,
  f x * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (en x) P
theorem Rat.mul {f g : (T → GL (Fin n) ℂ) → ℂ} (hf : Rat f) (hg : Rat g) : Rat fun x => f x * g x := by
  obtain ⟨m, P, e⟩ := hf
  obtain ⟨m', P', e'⟩ := hg
  refine ⟨m + m', P * P', fun x => ?_⟩
  rw [map_mul, ← e, ← e', pow_add]; ring
theorem Rat.one : Rat (fun _ => 1 : (T → GL (Fin n) ℂ) → ℂ) := ⟨0, 1, fun x => by simp⟩
theorem Rat.prod {J : Type} (s : Finset J) {f : J → (T → GL (Fin n) ℂ) → ℂ} (h : ∀ j ∈ s, Rat (f j)) : Rat fun x => ∏ j ∈ s, f j x := by
  induction s using Finset.induction_on with
  | empty => simpa using Rat.one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun j hj => h j (by simp [hj]))
def DeterminantPolynomialAt (τ : T) : MvPolynomial (T × Fin n × Fin n) ℂ := Matrix.det (of fun a b => MvPolynomial.X (τ, a, b))
theorem ev_DP (τ : T) (x : T → GL (Fin n) ℂ) : MvPolynomial.eval (en x) (DeterminantPolynomialAt τ) = (x τ).val.det := by
  rw [DeterminantPolynomialAt, RingHom.map_det]
  congr 1
  ext a b
  simp [en]
theorem Rat.bump {f : (T → GL (Fin n) ℂ) → ℂ} {m : ℕ} {P} (e : ∀ x, f x * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (en x) P) (k : ℕ) :
    ∀ x, f x * (∏ τ, (x τ).val.det) ^ (m + k) = MvPolynomial.eval (en x) (P * (∏ τ, DeterminantPolynomialAt τ) ^ k) := fun x => by
  rw [map_mul, map_pow, map_prod, ← e, pow_add]
  simp only [ev_DP]
  ring
theorem Rat.at {d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (h : UnitaryTraceComparison.Wt.Alg ξ) (τ : T) (a b) : Rat fun x => ξ (x τ) a b := by
  obtain ⟨N, Q, e⟩ := h
  refine ⟨N, MvPolynomial.rename (fun p => (τ, p)) (Q a b) * (∏ t ∈ Finset.univ.erase τ, DeterminantPolynomialAt t) ^ N, fun x => ?_⟩
  rw [map_mul, map_pow, map_prod, MvPolynomial.eval_rename, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), mul_pow, ← mul_assoc, e]
  simp only [ev_DP]
  rfl
theorem uni_den {δ : Type} [Fintype δ] {F : δ → δ → (T → GL (Fin n) ℂ) → ℂ} (h : ∀ p q, Rat (F p q)) :
    ∃ (m : ℕ) (P : δ → δ → MvPolynomial (T × Fin n × Fin n) ℂ), ∀ x p q,
      F p q x * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (en x) (P p q) := by
  choose m P e using h
  have le : ∀ p q, m p q ≤ ∑ a, ∑ b, m a b := fun p q =>
    (Finset.single_le_sum (f := fun b => m p b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, m a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
  refine ⟨∑ a, ∑ b, m a b, fun p q => P p q * (∏ τ, DeterminantPolynomialAt τ) ^ (∑ a, ∑ b, m a b - m p q), fun x p q => ?_⟩
  have := Rat.bump (e p q) (∑ a, ∑ b, m a b - m p q) x
  rwa [Nat.add_sub_cancel' (le p q)] at this
end rat
end AutomorphicCohomology.TensorUniformDenominator
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TensorEntries
open AutomorphicCohomology.TensorUniformDenominator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem weight_entries_eq_piKronecker (l : GeneralLinearWeight E N) (x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : Matrix.of (l.ent x) =
    tn fun i => l.ξ i (x i) ⊗ₖ l.ξ' i (GeneralLinearGroup.map (starRingEnd ℂ) (x i)) := rfl
def EmbeddingProductRep (l : GeneralLinearWeight E N) : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix l.δ l.δ ℂ where
  toFun x := tn fun i => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))
  map_one' := by
    simp only [Pi.one_apply, map_one, one_kronecker_one]
    exact piKronecker_one₃
  map_mul' x y := by
    rw [piKronecker_mul₃]
    congr 1
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, mul_kronecker_mul]
theorem map_conj_map_embedding (τ : E →+* ℂ) (γ : GLq E N) : GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map τ γ) =
    GeneralLinearGroup.map (ComplexEmbedding.conjugate τ) γ := Units.ext (by
  ext a b
  simp [ComplexEmbedding.conjugate_coe_eq])
theorem rational_embeddingProductRep (l : GeneralLinearWeight E N) (p q : l.δ) : Rat fun x => EmbeddingProductRep l x p q :=
  Rat.prod _ fun i _ => (Rat.at (l.ξ i) (l.hw i).1 _ _ _).mul (Rat.at (l.ξ' i) (l.hw' i).1 _ _ _)
theorem first (l : GeneralLinearWeight E N) : ∃ W : GLq E N →* Matrix l.δ l.δ ℂ, IsAlgebraicWeightRep W ∧
    ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨m, P, e⟩ := uni_den (F := fun p q x => EmbeddingProductRep l x p q) (rational_embeddingProductRep l)
  let φ : GLq E N →* ((E →+* ℂ) → GL (Fin N) ℂ) := Pi.monoidHom fun τ => GeneralLinearGroup.map τ
  refine ⟨(EmbeddingProductRep l).comp φ, ⟨EmbeddingProductRep l, m, P, fun x p q => e x p q, fun γ => rfl⟩, fun γ => ?_⟩
  rw [weight_entries_eq_piKronecker]
  show tn _ = tn _
  congr 1
theorem second (l : GeneralLinearWeight E N) : ∃ (l' : GeneralLinearWeight E N) (P : Matrix l'.δ l.δ ℂ) (P' : Matrix l.δ l'.δ ℂ), l'.a = l.a ∧ P * P' = 1 ∧ P' * P = 1 ∧
      (∀ x, P * Matrix.of (l.ent x) = Matrix.of (l'.ent x) * P) ∧
      ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l'.ξ i k)ᴴ * l'.ξ i k = 1 ∧ (l'.ξ' i k)ᴴ * l'.ξ' i k = 1 := by
  choose A A' a1 a2 a3 using fun i => UnitaryBaseChange.Wt.ex_P (ξ := l.ξ i) (l.hw i).1
  choose B B' b1 b2 b3 using fun i => UnitaryBaseChange.Wt.ex_P (ξ := l.ξ' i) (l.hw' i).1
  let l' : GeneralLinearWeight E N := ⟨l.a, l.anti, l.d, l.d', fun i => UnitaryBaseChange.Wt.cjH (l.ξ i) (a2 i) (a1 i), fun i => UnitaryBaseChange.Wt.cjH (l.ξ' i) (b2 i) (b1 i),
    fun i => UnitaryBaseChange.Wt.isHW_cjH (a2 i) (a1 i) (l.hw i), fun i => UnitaryBaseChange.Wt.isHW_cjH (b2 i) (b1 i) (l.hw' i)⟩
  have c1 : ∀ i, (A i ⊗ₖ B i) * (A' i ⊗ₖ B' i) = 1 := fun i => by rw [← mul_kronecker_mul, a1, b1, one_kronecker_one]
  have c2 : ∀ i, (A' i ⊗ₖ B' i) * (A i ⊗ₖ B i) = 1 := fun i => by rw [← mul_kronecker_mul, a2, b2, one_kronecker_one]
  refine ⟨l', tn fun i => A i ⊗ₖ B i, tn fun i => A' i ⊗ₖ B' i, rfl, ?_, ?_, fun x => ?_, fun i k hk => ⟨a3 i k hk, b3 i k hk⟩⟩
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [c1]
    exact piKronecker_one₃
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [c2]
    exact piKronecker_one₃
  · rw [weight_entries_eq_piKronecker, weight_entries_eq_piKronecker]
    refine (piKronecker_mul₃ _ _).trans (Eq.trans ?_ (piKronecker_mul₃ _ _).symm)
    congr 1
    funext i
    show _ = (UnitaryBaseChange.Wt.cjH (l.ξ i) (a2 i) (a1 i) (x i) ⊗ₖ UnitaryBaseChange.Wt.cjH (l.ξ' i) (b2 i) (b1 i) _) * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, UnitaryBaseChange.Wt.cjH_apply₂, UnitaryBaseChange.Wt.cjH_apply₂, Matrix.mul_assoc, a2, Matrix.mul_one, Matrix.mul_assoc, b2, Matrix.mul_one]
end AutomorphicCohomology.TensorEntries
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.EmbeddingBijection
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorEntries
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem mk_co (i : AutomorphicRepresentationsGL.CP E) : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding _
theorem emb_bij : Function.Bijective (Sum.elim AutomorphicRepresentationsGL.coE fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ)) := by
  constructor
  · have ne : ∀ i j : AutomorphicRepresentationsGL.CP E, AutomorphicRepresentationsGL.coE i ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE j) := fun i j e => by
      have : i = j := Subtype.ext (by rw [← mk_co i, e, InfinitePlace.mk_conjugate_eq, mk_co])
      subst this
      exact IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) e.symm
    rintro (i | i) (j | j) e
    · exact congrArg _ (Subtype.ext (by rw [← mk_co i, show AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j from e, mk_co]))
    · exact absurd e (ne i j)
    · exact absurd e.symm (ne j i)
    · have : AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j := by
        have e' : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE j) := e
        simpa using congrArg ComplexEmbedding.conjugate e'
      exact congrArg _ (Subtype.ext (by rw [← mk_co i, this, mk_co]))
  · intro τ
    let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
    have hc : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk τ).embedding := rfl
    rcases InfinitePlace.embedding_mk_eq τ with e | e
    · exact ⟨.inl i, by simp [hc, e]⟩
    · exact ⟨.inr i, by simp [hc, e]⟩
variable (E) in
def eT : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E ≃ (E →+* ℂ) := Equiv.ofBijective _ emb_bij
theorem eT_l (i : AutomorphicRepresentationsGL.CP E) : (eT E).symm (AutomorphicRepresentationsGL.coE i) = .inl i := (Equiv.symm_apply_eq _).2 rfl
theorem eT_r (i : AutomorphicRepresentationsGL.CP E) : (eT E).symm (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) = .inr i := (Equiv.symm_apply_eq _).2 rfl
def wOf (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) : GeneralLinearWeight E N where
  a τ := (X ((eT E).symm τ)).a
  anti τ := (X _).anti
  d i := (X (.inl i)).e
  d' i := (X (.inr i)).e
  ξ i := (X (.inl i)).ξ
  ξ' i := (X (.inr i)).ξ
  hw i := by
    show DefiniteUnitaryGroup.IsHighestWeightRep (X ((eT E).symm (AutomorphicRepresentationsGL.coE i))).a _
    rw [eT_l]; exact (X _).hw
  hw' i := by
    show DefiniteUnitaryGroup.IsHighestWeightRep (X ((eT E).symm (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))).a _
    rw [eT_r]; exact (X _).hw
def eta (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) : (∀ t, Fin (X t).e) ≃ (wOf X).δ where
  toFun f i := (f (.inl i), f (.inr i))
  invFun g t := match t with
    | .inl i => (g i).1
    | .inr i => (g i).2
  left_inv f := by
    funext t
    cases t <;> rfl
  right_inv g := rfl
theorem tt_ent (X : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → HighestWeightModel N) {ι : Type} (ε : ι ≃ ∀ t, Fin (X t).e) (x : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ)
    (hx : ∀ i, x (.inr i) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x (.inl i))) (a b : ι) :
    tt X ε x a b = (wOf X).ent (fun i => x (.inl i)) (eta X (ε a)) (eta X (ε b)) := by
  simp only [tt, of_apply, Fintype.prod_sum_type, GeneralLinearWeight.ent, ← Finset.prod_mul_distrib, ← hx]
  rfl
end AutomorphicCohomology.EmbeddingBijection
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HighestWeightPieces
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorEntries AutomorphicCohomology.EmbeddingBijection
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
def pt (γ : GLq E N) : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ := fun t => Matrix.GeneralLinearGroup.map (eT E t) γ
theorem pt_r (γ : GLq E N) (i : AutomorphicRepresentationsGL.CP E) : pt γ (.inr i) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (pt γ (.inl i)) :=
  (map_conj_map_embedding (AutomorphicRepresentationsGL.coE i) γ).symm
theorem piece {δ : Type} [Fintype δ] [DecidableEq δ] {d : ℕ} (ν : δ ≃ Fin d) (W : GLq E N →* Matrix δ δ ℂ)
    (Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hW : ∀ γ, W γ = (Rf (pt γ)).submatrix ν ν) {M : WeilDeligneTheory.Mat d ℂ} (hM : FactorsThroughTensorProduct Rf M) :
    ∃ (l : GeneralLinearWeight E N) (p : Matrix l.δ δ ℂ) (s : Matrix δ l.δ ℂ), s * p = M.submatrix ν ν ∧ ∀ γ,
      p * W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p ∧
      W γ * s = s * Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩ := hM
  let ε' : ι ≃ (wOf X).δ := ε.trans (eta X)
  have te : ∀ γ : GLq E N, Matrix.of ((wOf X).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      (tt X ε (pt γ)).submatrix ε'.symm ε'.symm := fun γ => by
    ext a b
    have := tt_ent X ε (pt γ) (pt_r γ) (ε'.symm a) (ε'.symm b)
    simp only [submatrix_apply, this]
    have ea : ∀ c, eta X (ε (ε'.symm c)) = c := fun c => ε'.apply_symm_apply c
    rw [ea, ea]
    rfl
  refine ⟨wOf X, p.submatrix ε'.symm ν, s.submatrix ν ε'.symm, Matrix.submatrix_mul_equiv _ _ _ _ _, fun γ => ⟨?_, ?_⟩⟩
  · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hp]
  · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hs]
theorem part1 {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (h : IsAlgebraicWeightRep W) :
    ∃ (r : ℕ) (l : Fin r → GeneralLinearWeight E N) (p : ∀ j, Matrix (l j).δ δ ℂ) (s : ∀ j, Matrix δ (l j).δ ℂ), ∑ j, s j * p j = 1 ∧ ∀ j γ,
      p j * W γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p j ∧
      W γ * s j = s j * Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨R0, m, P, hP, hW⟩ := h
  let ν := Fintype.equivFin δ
  let pl : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* ((E →+* ℂ) → GL (Fin N) ℂ) :=
    { toFun := fun x τ => x ((eT E).symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat (Fintype.card δ) ℂ :=
    { toFun := fun x => (R0 (pl x)).submatrix ν.symm ν.symm
      map_one' := by rw [map_one, map_one, Matrix.submatrix_one_equiv]
      map_mul' := fun x y => by rw [map_mul, map_mul, Matrix.submatrix_mul_equiv] }
  have pR : IsRationalProductRep Rf := ⟨m, fun p q => MvPolynomial.rename (fun z => ((eT E).symm z.1, z.2)) (P (ν.symm p) (ν.symm q)), fun x p q => by
    have := hP (pl x) (ν.symm p) (ν.symm q)
    rw [MvPolynomial.eval_rename]
    rw [show ∏ τ, (pl x τ).val.det = ∏ t, (x t).val.det from Equiv.prod_comp (eT E).symm fun t => (x t).val.det] at this
    exact this⟩
  have hW' : ∀ γ, W γ = (Rf (pt γ)).submatrix ν ν := fun γ => by
    have : pl (pt γ) = fun τ => Matrix.GeneralLinearGroup.map τ γ := by
      funext τ
      show Matrix.GeneralLinearGroup.map (eT E ((eT E).symm τ)) γ = _
      rw [Equiv.apply_symm_apply]
    ext a b
    simp [Rf, this, hW]
  obtain ⟨L, hL, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure (dec_poly pR)
  have hj : ∀ j : Fin L.length, FactorsThroughTensorProduct Rf (L.get j) := fun j => hL _ (List.get_mem _ _)
  choose l p s h1 h2 using fun j => piece ν W Rf hW' (hj j)
  refine ⟨L.length, l, p, s, ?_, h2⟩
  have e1 : ∑ j, L.get j = 1 := by rw [← List.sum_ofFn, List.ofFn_get, hsum]
  simp only [h1]
  ext a b
  have := congrFun (congrFun e1 (ν a)) (ν b)
  rw [Matrix.sum_apply] at this ⊢
  simpa [Matrix.one_apply] using this
end HighestWeightPieces
theorem highestWeightDecomposition_holds : HighestWeightDecomposition := fun E _ _ N => ⟨fun δ _ _ W h => HighestWeightPieces.part1 W h, fun l => ⟨TensorEntries.first l, TensorEntries.second l⟩⟩
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LeviReduction
open ParabolicLevelStatements
theorem levi_of (hR : ResAct) (h1 : LeviProjectionExists) (h2 : RationalParabolicMapExists) (h3 : ParabolicCohomologyComparison) (h4 : LeviSatakeAction) (h5 : LeviLevelImage) (h6 : UnipotentTranslationsFiniteSupport) : Levi := by
  intro hC hP E _ _ S m a b σ φ A B δ _ _ W hm hS hA hW hBl hBr
  obtain ⟨p, hp⟩ := h1 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b
  obtain ⟨ι, hι⟩ := h2 E a b σ
  obtain ⟨a₁, hy, hsat⟩ := h4 E S m a b φ A B p hm hp hS hA hBl hBr
  obtain ⟨κ, _, _, π, sec, ad, u, U, W', hab, hW', hl, hr⟩ := h6 E a b σ m δ W ι p (S.finite_toSet.subset fun v hv => by by_contra h; exact hv (hm v h)) hW hι hp
  refine ⟨Finset κ × δ, inferInstance, inferInstance, W', hl, hr, fun t n hkill x => ?_⟩
  have hPol := hP (TS S (a + b)) (RefinedParabolic E a b σ) (GLq E a × standardParabolic E b σ) (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (GLa E a × GLa E b) κ δ ι
    ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U
    (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)) a₁
  rw [h5 E a b m p hp] at hPol
  have hk : ∀ x : coefficientCohomology a₁ (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ι n, t ^ (n + 1) • x = 0 := by
    refine hPol (actComp B φ) t n hab hW' (fun s => hsat s) ?_
    intro k hk y
    obtain ⟨e, he⟩ := hR ℂ (TS S (a + b)) (MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) _ _ _ _
      (actComp B φ) B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) k
    apply e.injective
    rw [he t (φ t) (by simp [actComp]) y, map_zero]
    exact hkill k hk (e y)
  exact h3 hC E S m a b σ A a₁ ι δ W hm hι hy (t ^ (n + 1)) n hk x
end LeviReduction
end AutomorphicCohomology
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RationalParabolicEmbedding
variable {R : Type} [CommRing R] {a b : ℕ}
def blockIndicator (a b : ℕ) : Fin (a + b) → Bool := fun x => decide (a ≤ x.val)
def topLeftBlock₂ (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin a) R := fun i j => M (Fin.castAdd b i) (Fin.castAdd b j)
def bottomRightBlock₂ (M : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R := fun i j => M (Fin.natAdd a i) (Fin.natAdd a j)
theorem low_zero {M : Matrix (Fin (a + b)) (Fin (a + b)) R} (h : M.BlockTriangular (blockIndicator a b)) (i : Fin b) (j : Fin a) :
    M (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  apply h
  have hj : ¬ a ≤ (j : ℕ) := by omega
  simp [blockIndicator, hj]
theorem topLeftBlock_mul_of_blockTriangular (M N : Matrix (Fin (a + b)) (Fin (a + b)) R) (hN : N.BlockTriangular (blockIndicator a b)) :
    topLeftBlock₂ (M * N) = topLeftBlock₂ M * topLeftBlock₂ N := by
  ext i j
  simp only [topLeftBlock₂, Matrix.mul_apply, Fin.sum_univ_add, low_zero hN, mul_zero, Finset.sum_const_zero, add_zero]
theorem bottomRightBlock_mul_of_blockTriangular (M N : Matrix (Fin (a + b)) (Fin (a + b)) R) (hM : M.BlockTriangular (blockIndicator a b)) :
    bottomRightBlock₂ (M * N) = bottomRightBlock₂ M * bottomRightBlock₂ N := by
  ext i j
  simp only [bottomRightBlock₂, Matrix.mul_apply, Fin.sum_univ_add, low_zero hM, zero_mul, Finset.sum_const_zero, zero_add]
theorem topLeftBlock_one_eq_one : topLeftBlock₂ (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 1 := by
  ext i j
  simp [topLeftBlock₂, Matrix.one_apply]
theorem bottomRightBlock_one_eq_one : bottomRightBlock₂ (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 1 := by
  ext i j
  simp [bottomRightBlock₂, Matrix.one_apply]
theorem bt1 (g : parJ R (a + b) a) : g.1.val.BlockTriangular (blockIndicator a b) := g.2.1
theorem bt2 (g : parJ R (a + b) a) : (g.1⁻¹).val.BlockTriangular (blockIndicator a b) := g.2.2
def parabolicDiagonalBlocks (R : Type) [CommRing R] (a b : ℕ) : parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R where
  toFun g := (⟨topLeftBlock₂ g.1.val, topLeftBlock₂ (g.1⁻¹).val, by rw [← topLeftBlock_mul_of_blockTriangular _ _ (bt2 g), Units.mul_inv, topLeftBlock_one_eq_one],
      by rw [← topLeftBlock_mul_of_blockTriangular _ _ (bt1 g), Units.inv_mul, topLeftBlock_one_eq_one]⟩,
    ⟨bottomRightBlock₂ g.1.val, bottomRightBlock₂ (g.1⁻¹).val, by rw [← bottomRightBlock_mul_of_blockTriangular _ _ (bt1 g), Units.mul_inv, bottomRightBlock_one_eq_one],
      by rw [← bottomRightBlock_mul_of_blockTriangular _ _ (bt2 g), Units.inv_mul, bottomRightBlock_one_eq_one]⟩)
  map_one' := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact topLeftBlock_one_eq_one
    · exact bottomRightBlock_one_eq_one
  map_mul' g h := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact topLeftBlock_mul_of_blockTriangular _ _ (bt1 h)
    · exact bottomRightBlock_mul_of_blockTriangular _ _ (bt1 g)
theorem parabolicDiagonalBlocks_spec (R : Type) [CommRing R] (a b : ℕ) : ParabolicLevelStatements.IsLeviProjection a b (parabolicDiagonalBlocks R a b) := fun g => ⟨fun i j => rfl, fun i j => rfl⟩
theorem lvProj : ParabolicLevelStatements.LeviProjectionExists := fun R _ a b => ⟨parabolicDiagonalBlocks R a b, parabolicDiagonalBlocks_spec R a b⟩
theorem blockTriangular_blockIndicator_map {S : Type} [CommRing S] (f : R →+* S) {M : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h : M.BlockTriangular (blockIndicator a b)) : (M.map f).BlockTriangular (blockIndicator a b) := by
  intro i j hij
  simp [Matrix.map_apply, h hij]
theorem coe_mem_maximalParabolic {E : Type} [Field E] {σ : Finset ℕ} (q : ParabolicLevelStatements.RefinedParabolic E a b σ) : q.1 ∈ parJ E (a + b) a := by
  have h := q.2
  simp only [ParabolicLevelStatements.RefinedParabolic, standardParabolic, Subgroup.mem_iInf] at h
  exact h a (Finset.mem_insert_self _ _)
theorem lvIota : ParabolicLevelStatements.RationalParabolicMapExists := by
  intro E _ _ a b σ
  refine ⟨MonoidHom.codRestrict ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E (a + b)).comp (ParabolicLevelStatements.RefinedParabolic E a b σ).subtype) (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) ?_, fun q => rfl⟩
  intro q
  have h := coe_mem_maximalParabolic q
  refine ⟨?_, ?_⟩
  · exact blockTriangular_blockIndicator_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h.1
  · have h2 : ((q.1⁻¹ : GL (Fin (a + b)) E)).val.BlockTriangular (blockIndicator a b) := h.2
    rw [← map_inv]
    exact blockTriangular_blockIndicator_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h2
end RationalParabolicEmbedding
end AutomorphicCohomology
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BlockCongruences
variable {R : Type} [CommRing R] {a b : ℕ}
theorem blk_cc (x : GL (Fin a) R) (y : GL (Fin b) R) (i j : Fin a) :
    (blockDiagonalGL a b (x, y)).val (Fin.castAdd b i) (Fin.castAdd b j) = x.val i j := by
  simp [blockDiagonalGL]; rfl
theorem blockDiagonalGL_castAdd_natAdd (x : GL (Fin a) R) (y : GL (Fin b) R) (i : Fin a) (j : Fin b) :
    (blockDiagonalGL a b (x, y)).val (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [blockDiagonalGL]
theorem blockDiagonalGL_natAdd_castAdd (x : GL (Fin a) R) (y : GL (Fin b) R) (i : Fin b) (j : Fin a) :
    (blockDiagonalGL a b (x, y)).val (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [blockDiagonalGL]
theorem blk_nn (x : GL (Fin a) R) (y : GL (Fin b) R) (i j : Fin b) :
    (blockDiagonalGL a b (x, y)).val (Fin.natAdd a i) (Fin.natAdd a j) = y.val i j := by
  simp [blockDiagonalGL]; rfl
open RationalParabolicEmbedding in
theorem cong_topLeftBlock {E : Type} [Field E] [NumberField E] {w : Pl E} {k : ℕ} {M : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)}
    (h : SymplecticTransfer.Cong w k M) : SymplecticTransfer.Cong w k (topLeftBlock₂ M) := by
  intro i j
  have := h (Fin.castAdd b i) (Fin.castAdd b j)
  simpa [topLeftBlock₂, Matrix.sub_apply, Matrix.one_apply] using this
open RationalParabolicEmbedding in
theorem cong_bottomRightBlock {E : Type} [Field E] [NumberField E] {w : Pl E} {k : ℕ} {M : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)}
    (h : SymplecticTransfer.Cong w k M) : SymplecticTransfer.Cong w k (bottomRightBlock₂ M) := by
  intro i j
  have := h (Fin.natAdd a i) (Fin.natAdd a j)
  simpa [bottomRightBlock₂, Matrix.sub_apply, Matrix.one_apply] using this
theorem cong_blk {E : Type} [Field E] [NumberField E] {w : Pl E} {k : ℕ} {x : Matrix (Fin a) (Fin a) (Fv E w)}
    {y : Matrix (Fin b) (Fin b) (Fv E w)} (hx : SymplecticTransfer.Cong w k x) (hy : SymplecticTransfer.Cong w k y) :
    SymplecticTransfer.Cong w k (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x 0 0 y)) := by
  have h0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ k := by unfold SymplecticTransfer.qv; positivity
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simpa [Matrix.sub_apply, Matrix.one_apply] using hx i j
  · have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [Matrix.sub_apply, Matrix.one_apply, hne] using h0
  · have hne : Fin.natAdd a i ≠ Fin.castAdd b j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simpa [Matrix.sub_apply, Matrix.one_apply, hne] using h0
  · simpa [Matrix.sub_apply, Matrix.one_apply] using hy i j
end BlockCongruences
end AutomorphicCohomology
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (localComponentGL GLa)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LeviImageOfLevel
open RationalParabolicEmbedding BlockCongruences
theorem memJ {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (m : Pl E → ℕ) (g : GLa E N) :
    g ∈ (principalLevel₂ (E := E) N m).K ↔ ∀ w, SymplecticTransfer.Cong w (m w) (localComponentGL w g).val ∧ SymplecticTransfer.Cong w (m w) (localComponentGL w g⁻¹).val := by
  simp only [principalLevel₂, ArithmeticGroupCohomology.Level.triv, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL, map_inv]
theorem blockDiagonalGL_blockTriangular {R : Type} [CommRing R] {a b : ℕ} (x : GL (Fin a) R) (y : GL (Fin b) R) :
    (blockDiagonalGL a b (x, y)).val.BlockTriangular (blockIndicator a b) := by
  intro i j h
  induction i using Fin.addCases with
  | left i =>
    exfalso
    have hi : ¬ a ≤ (i : ℕ) := by have := i.isLt; omega
    simp only [blockIndicator, Fin.val_castAdd, hi, decide_false] at h
    revert h; cases (decide (a ≤ (j : ℕ))) <;> decide
  | right i =>
    induction j using Fin.addCases with
    | left j => exact blockDiagonalGL_natAdd_castAdd x y i j
    | right j =>
      exfalso
      simp [blockIndicator] at h
theorem cmp_blk {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (w : Pl E) (x : GLa E a) (y : GLa E b) :
    (localComponentGL w (blockDiagonalGL a b (x, y))).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (localComponentGL w x).val 0 0 (localComponentGL w y).val) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [ArithmeticGroupCohomology.localComponentGL, blk_cc, blockDiagonalGL_castAdd_natAdd, blockDiagonalGL_natAdd_castAdd, blk_nn]
theorem blk_mem {R : Type} [CommRing R] {a b : ℕ} (x : GL (Fin a) R) (y : GL (Fin b) R) : blockDiagonalGL a b (x, y) ∈ parJ R (a + b) a := by
  refine ⟨blockDiagonalGL_blockTriangular x y, ?_⟩
  have e : (blockDiagonalGL a b (x, y))⁻¹ = blockDiagonalGL a b (x⁻¹, y⁻¹) := by rw [← map_inv]; rfl
  rw [e]; exact blockDiagonalGL_blockTriangular _ _
theorem leviLevelImage_holds : ParabolicLevelStatements.LeviLevelImage := by
  intro E _ _ a b m p hp
  ext ⟨x, y⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod]
  constructor
  · rintro ⟨g, hg, he⟩
    have hg' : g.1 ∈ (principalLevel₂ (E := E) (a + b) m).K := hg
    rw [memJ] at hg'
    have hx : x = (p g).1 := by rw [he]
    have hy : y = (p g).2 := by rw [he]
    have hxi : x⁻¹ = (p g⁻¹).1 := by rw [map_inv, hx]; rfl
    have hyi : y⁻¹ = (p g⁻¹).2 := by rw [map_inv, hy]; rfl
    refine ⟨(memJ m x).2 fun w => ⟨?_, ?_⟩, (memJ m y).2 fun w => ⟨?_, ?_⟩⟩
    · have e : (localComponentGL w x).val = topLeftBlock₂ (localComponentGL w g.1).val := by
        refine Matrix.ext fun i j => ?_; rw [hx]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g).1 i j)
      rw [e]; exact cong_topLeftBlock (hg' w).1
    · have e : (localComponentGL w x⁻¹).val = topLeftBlock₂ (localComponentGL w g.1⁻¹).val := by
        refine Matrix.ext fun i j => ?_; rw [hxi]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g⁻¹).1 i j)
      rw [e]; exact cong_topLeftBlock (hg' w).2
    · have e : (localComponentGL w y).val = bottomRightBlock₂ (localComponentGL w g.1).val := by
        refine Matrix.ext fun i j => ?_; rw [hy]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g).2 i j)
      rw [e]; exact cong_bottomRightBlock (hg' w).1
    · have e : (localComponentGL w y⁻¹).val = bottomRightBlock₂ (localComponentGL w g.1⁻¹).val := by
        refine Matrix.ext fun i j => ?_; rw [hyi]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g⁻¹).2 i j)
      rw [e]; exact cong_bottomRightBlock (hg' w).2
  · rintro ⟨hx, hy⟩
    rw [memJ] at hx hy
    refine ⟨⟨blockDiagonalGL a b (x, y), blk_mem x y⟩, ?_, ?_⟩
    · show blockDiagonalGL a b (x, y) ∈ (principalLevel₂ (E := E) (a + b) m).K
      rw [memJ]
      intro w
      have e : (blockDiagonalGL a b (x, y))⁻¹ = blockDiagonalGL a b (x⁻¹, y⁻¹) := by rw [← map_inv]; rfl
      rw [e, cmp_blk, cmp_blk]
      exact ⟨cong_blk (hx w).1 (hy w).1, cong_blk (hx w).2 (hy w).2⟩
    · refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · refine Matrix.ext fun i j => ?_; rw [(hp _).1 i j]; exact blk_cc x y i j
      · refine Matrix.ext fun i j => ?_; rw [(hp _).2 i j]; exact blk_nn x y i j
end LeviImageOfLevel
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (prodGL localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AdelicIwasawaDecomposition
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem cmp_val (v : Pl E) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (i j) : (localComponentGL v g).val i j = AutomorphicRepresentationsGL.ev v (g.val i j) := rfl
theorem cmp_inj {g h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (e : ∀ v : Pl E, localComponentGL v g = localComponentGL v h) : g = h :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun v => by rw [← cmp_val, ← cmp_val, e])
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin n) (Fv E w))} {g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem glOf (y : ∀ v : Pl E, GL (Fin n) (Fv E v)) (hy : ∀ v, y v ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ∃ k : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), ∀ v, localComponentGL v k = y v := by
  let M : ∀ y : (∀ v : Pl E, Matrix (Fin n) (Fin n) (Fv E v)), (∀ v, SymplecticTransfer.IsIntegralMatrix₃ v (y v)) → Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
    fun y h a b => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => y v a b) (.of_forall fun v => h v a b)
  have e : M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy v)).1) * M _ (fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (hy v)).2) = 1 :=
    Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => by
      rw [← Matrix.map_apply (f := AutomorphicRepresentationsGL.ev v), ← Matrix.map_apply (f := AutomorphicRepresentationsGL.ev v), Matrix.map_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrFun (congrFun (y v).mul_inv a) b
  exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, fun v => Units.ext rfl⟩
theorem uni_par {R : Type} [CommRing R] (j : ℕ) {u : GL (Fin n) R} (h : SymplecticTransfer.UniT u) : u ∈ parJ R n j := by
  have bt : ∀ {u : GL (Fin n) R}, SymplecticTransfer.UniT u → u.val.BlockTriangular (fun x => decide (j ≤ x.val)) := fun {u} h i i' hlt => by
    have hi : i' < i := by
      by_contra hc
      have hc' : i ≤ i' := not_lt.1 hc
      have h1 : j ≤ i.val → j ≤ i'.val := fun h => le_trans h hc'
      have h3 : decide (j ≤ i.val) ≤ decide (j ≤ i'.val) := by
        by_cases h2 : j ≤ i.val
        · simp [h2, h1 h2]
        · simp [h2]
      exact (not_lt.2 h3) hlt
    rw [h i i' hi.le, Matrix.one_apply_ne hi.ne']
  exact ⟨bt h, bt (SymplecticTransfer.UniT.inv h)⟩
theorem torusElement_mem_maximalParabolic (j : ℕ) (v : Pl E) (μ : Fin n → ℤ) : SymplecticTransfer.tμ n v μ ∈ parJ (Fv E v) n j := by
  refine ⟨?_, ?_⟩
  · rw [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]; exact Matrix.blockTriangular_diagonal _
  · rw [← SymplecticTransfer.tμ_neg, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]; exact Matrix.blockTriangular_diagonal _
theorem par_of_cmp {j : ℕ} {p : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ v : Pl E, localComponentGL v p ∈ parJ (Fv E v) n j) :
    p ∈ parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) n j := by
  refine ⟨fun i i' hlt => AutomorphicRepresentationsGL.ext_ev fun v => ?_, fun i i' hlt => AutomorphicRepresentationsGL.ext_ev fun v => ?_⟩
  · have h' : _ ∧ _ := h v
    rw [← cmp_val, h'.1 hlt, map_zero]
  · have h' : _ ∧ _ := h v
    rw [← cmp_val, map_inv, h'.2 hlt, map_zero]
theorem adelic_iwasawa_decomposition (j : ℕ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ∃ p ∈ parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) n j, ∃ k ∈ prodGL (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin n)), g = p * k := by
  choose u μ k hk hu e using fun v : Pl E => SymplecticTransfer.iwasawa_GL (localComponentGL v g)
  obtain ⟨K, hK⟩ := glOf (fun v => (k v)⁻¹) fun v => inv_mem (hk v)
  refine ⟨g * K, par_of_cmp fun v => ?_, K⁻¹, inv_mem (mem_prod.2 fun w => ?_), by simp⟩
  · rw [map_mul, hK, e v, mul_inv_cancel_right]
    exact mul_mem (uni_par j (hu v)) (torusElement_mem_maximalParabolic j v _)
  · rw [hK]; exact inv_mem (hk w)
def SupportedMaximalCompact (S : Finset (Pl E)) : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
  {c | c ∈ prodGL (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ∧ ∀ w ∉ S, localComponentGL w c = 1}
theorem conj_J (m : Pl E → ℕ) {c u : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hc : c ∈ prodGL (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin n)))
    (hu : u ∈ prodGL fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) : c * u * c⁻¹ ∈ prodGL (fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) := by
  refine mem_prod.2 fun w => ?_
  rw [map_mul, map_mul, map_inv]
  exact ((UnitaryTraceFormula.os0 E w n).2.2.2.2.2.1 (m w)).2.2.2 _ (mem_prod.1 hc w) _ (mem_prod.1 hu w)
theorem conj_Cs (S : Finset (Pl E)) (m : Pl E → ℕ) {c u : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hc : c ∈ SupportedMaximalCompact S)
    (hu : u ∈ prodGL fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) :
    c * u * c⁻¹ ∈ prodGL (fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) ∧ c⁻¹ * u * c ∈ prodGL (fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)) := by
  refine ⟨conj_J m hc.1 hu, ?_⟩
  have := conj_J m (inv_mem hc.1) hu
  rwa [inv_inv] at this
theorem comm_Cs {S : Finset (Pl E)} {c h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hc : c ∈ SupportedMaximalCompact S) (hh : ∀ w ∈ S, localComponentGL w h = 1) :
    h * c = c * h := cmp_inj fun w => by
  by_cases hw : w ∈ S
  · simp [hh w hw]
  · simp [hc.2 w hw]
theorem dec (S : Finset (Pl E)) (m : Pl E → ℕ) (hm : ∀ v ∉ S, m v = 0) (j : ℕ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ∃ p ∈ parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) n j, ∃ c ∈ SupportedMaximalCompact (n := n) S, ∃ u ∈ prodGL (fun w : Pl E => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)), g = p * c * u := by
  classical
  obtain ⟨p, hp, k, hk, e⟩ := adelic_iwasawa_decomposition j g
  obtain ⟨c, hc⟩ := glOf (n := n) (fun v => if v ∈ S then localComponentGL v k else 1) fun v => by
    split_ifs
    · exact mem_prod.1 hk v
    · exact one_mem _
  have hcC : c ∈ SupportedMaximalCompact (n := n) S := ⟨mem_prod.2 fun w => by
    rw [hc]; split_ifs
    · exact mem_prod.1 hk w
    · exact one_mem _, fun w hw => by rw [hc]; simp [hw]⟩
  refine ⟨p, hp, c, hcC, c⁻¹ * k, mem_prod.2 fun w => ?_, by rw [e]; group⟩
  rw [map_mul, map_inv, hc]
  by_cases hw : w ∈ S
  · simp [hw]
  · rw [if_neg hw, inv_one, one_mul, hm w hw, (UnitaryTraceFormula.os0 E w n).2.2.2.2.1]
    exact mem_prod.1 hk w
end AdelicIwasawaDecomposition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalSatakeStatements
def CosetAlgebraInjective : Prop := ∀ (G : Type) [Group G] (H K : Subgroup G) (z : MonoidAlgebra ℂ H),
  MonoidAlgebra.mapDomain H.subtype z ∈ (Level.triv ℂ K).ideal → z ∈ (Level.triv ℂ (K.comap H.subtype)).ideal
def LocSat : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (v : Pl E) (m : Pl E → ℕ) (a b : ℕ) (k : Fin (a + b)), m v = 0 →
  ∃ y : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a), (∀ h, y.coeff h ≠ 0 → ∀ w, w ≠ v → localComponentGL w h.1 = 1) ∧
    MonoidAlgebra.mapDomain (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype y -
      ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin (a + b))) (UnitaryTraceFormula.tk v (a + b) (k.val + 1)) ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
    ∀ p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b, ParabolicLevelStatements.IsLeviProjection a b p →
      MonoidAlgebra.mapDomain p y - ∑ q ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with q.1 + q.2 = k.val + 1,
        (SymplecticTransfer.qv v : ℂ) ^ (q.1 * (b - q.2)) •
          ((if 1 ≤ q.1 ∧ q.1 ≤ a then MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
              (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) (UnitaryTraceFormula.tk v a q.1)) else 1) *
            if 1 ≤ q.2 ∧ q.2 ≤ b then MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
              (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin b)) (UnitaryTraceFormula.tk v b q.2)) else 1) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal
end LocalSatakeStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeIdealAction
section gen
variable {G : Type} [Group G]
theorem mem_hecke {L : Level ℂ G} {t : MonoidAlgebra ℂ G} : t ∈ L.hecke ↔ ∀ x ∈ L.ideal, x * t ∈ L.ideal := Iff.rfl
theorem ideal_hecke (L : Level ℂ G) {x : MonoidAlgebra ℂ G} (hx : x ∈ L.ideal) : x ∈ L.hecke :=
  mem_hecke.2 fun z _ => L.ideal.mul_mem_left z hx
theorem hecke_of (L : Level ℂ G) {y y' : MonoidAlgebra ℂ G} (hy : y - y' ∈ L.ideal) (h : y' ∈ L.hecke) : y ∈ L.hecke := by
  have := L.hecke.add_mem h (ideal_hecke L hy)
  simpa using this
theorem cong (L : Level ℂ G) {x x' y y' : MonoidAlgebra ℂ G} (hx : x - x' ∈ L.ideal) (hy : y - y' ∈ L.ideal)
    (h : y ∈ L.hecke) : x * y - x' * y' ∈ L.ideal := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]; exact add_mem (mem_hecke.1 h _ hx) (L.ideal.mul_mem_left _ hy)
theorem smul_mem (L : Level ℂ G) (c : ℂ) {x : MonoidAlgebra ℂ G} (hx : x ∈ L.ideal) : c • x ∈ L.ideal := by
  rw [Algebra.smul_def]; exact L.ideal.mul_mem_left _ hx
theorem suppMul (P : G → Prop) (hm : ∀ a b, P a → P b → P (a * b)) (x y : MonoidAlgebra ℂ G)
    (hx : ∀ g, x.coeff g ≠ 0 → P g) (hy : ∀ g, y.coeff g ≠ 0 → P g) : ∀ g, (x * y).coeff g ≠ 0 → P g := by
  intro g hg
  rw [MonoidAlgebra.coeff_mul_apply_left] at hg
  obtain ⟨h, hh, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have h1 := hx h (Finsupp.mem_support_iff.1 hh)
  have h2 := hy _ (right_ne_zero_of_mul hne)
  simpa using hm _ _ h1 h2
theorem mapDomainAlgHom_mem_trivLevel_ideal {H : Type} [Group H] (f : H →* G) (K' : Subgroup H) (K : Subgroup G) (hK : ∀ k ∈ K', f k ∈ K)
    {z : MonoidAlgebra ℂ H} (hz : z ∈ (Level.triv ℂ K').ideal) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ f z ∈ (Level.triv ℂ K).ideal := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨f k, hK _ k.2⟩, ?_⟩
    rw [map_sub]
    simp [Level.triv, MonoidAlgebra.mapDomain_single]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
variable {T : Type} [CommRing T] [Algebra ℂ T] {L : Level ℂ G} (B : L.Act T)
theorem act_one : B.op 1 - 1 ∈ L.ideal := by simpa [MonoidAlgebra.one_def] using B.alg 1
theorem act_mul {u w : T} {U W : MonoidAlgebra ℂ G} (hu : B.op u - U ∈ L.ideal) (hw : B.op w - W ∈ L.ideal) :
    B.op (u * w) - U * W ∈ L.ideal := by
  have := add_mem (B.mul u w) (cong L hu hw (B.mem w))
  simpa using this
theorem act_smul (c : ℂ) {t : T} {U : MonoidAlgebra ℂ G} (hu : B.op t - U ∈ L.ideal) :
    B.op (algebraMap ℂ T c * t) - c • U ∈ L.ideal := by
  have := act_mul B (B.alg c) hu
  simpa [Algebra.smul_def] using this
theorem act_sum {ι : Type} (s : Finset ι) (f : ι → T) (F : ι → MonoidAlgebra ℂ G) (h : ∀ i ∈ s, B.op (f i) - F i ∈ L.ideal) :
    B.op (∑ i ∈ s, f i) - ∑ i ∈ s, F i ∈ L.ideal := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.alg 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have := add_mem (B.add (f i) (∑ j ∈ s, f j))
      (add_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
    have e : B.op (f i + ∑ j ∈ s, f j) - (F i + ∑ j ∈ s, F j) = B.op (f i + ∑ j ∈ s, f j) - (B.op (f i) + B.op (∑ j ∈ s, f j)) +
      ((B.op (f i) - F i) + (B.op (∑ j ∈ s, f j) - ∑ j ∈ s, F j)) := by abel
    rw [e]; exact this
end gen
end HeckeIdealAction
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LeviSatakeAssembly
open HeckeIdealAction
theorem leviSatakeAction_of (hI : LocalSatakeStatements.CosetAlgebraInjective) (hL : LocalSatakeStatements.LocSat) : ParabolicLevelStatements.LeviSatakeAction := by
  intro E _ _ S m a b φ A B p hm hp hφ hA hBl hBr
  classical
  let ι := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype
  let π := MonoidAlgebra.mapDomainAlgHom ℂ ℂ p
  let P : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a → Prop := fun h => ∀ w ∈ S, localComponentGL w h.1 = 1
  have hPm : ∀ x y, P x → P y → P (x * y) := fun x y hx hy w hw => by
    simp only [Subgroup.coe_mul, map_mul, hx w hw, hy w hw, mul_one]
  have key : ∀ {u v w : MonoidAlgebra ℂ (GLa E a × GLa E b)},
      u - w ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal →
      v - w ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal →
      u - v ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal :=
    fun h1 h2 => by simpa using sub_mem h1 h2
  have gen : ∀ n : {v : Pl E // v ∉ S} × Fin (a + b), ∃ x : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a),
      (∀ h, x.coeff h ≠ 0 → P h) ∧ ι x - A.op (MvPolynomial.X n) ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
      π x - B.op (φ (MvPolynomial.X n)) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
    rintro ⟨v, k⟩
    obtain ⟨x, hs, hd, hsat⟩ := hL E v.1 m a b k (hm v.1 v.2)
    refine ⟨x, fun h hh w hw => hs h hh w (fun e => v.2 (e ▸ hw)), ?_, ?_⟩
    · have h2 := hA (v, k)
      have e : ι x - A.op (MvPolynomial.X (v, k)) = (MonoidAlgebra.mapDomain (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype x -
          ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (a + b))) (UnitaryTraceFormula.tk v.1 (a + b) (k.val + 1))) -
          (A.op (MvPolynomial.X (v, k)) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (a + b))) (UnitaryTraceFormula.tk v.1 (a + b) (k.val + 1))) := by
        simp [ι]
      rw [e]; exact sub_mem hd h2
    · have h3 := hsat p hp
      rw [hφ v k]
      refine key h3 (act_sum B _ _ _ fun q hq => ?_)
      rw [← MvPolynomial.algebraMap_eq]
      refine act_smul B _ (act_mul B ?_ ?_)
      · by_cases hc : 1 ≤ q.1 ∧ q.1 ≤ a
        · rw [dif_pos hc, if_pos hc]
          have := hBl v ⟨q.1 - 1, by omega⟩
          simp only [Nat.sub_add_cancel hc.1] at this
          exact this
        · rw [dif_neg hc, if_neg hc]; exact act_one B
      · by_cases hc : 1 ≤ q.2 ∧ q.2 ≤ b
        · rw [dif_pos hc, if_pos hc]
          have := hBr v ⟨q.2 - 1, by omega⟩
          simp only [Nat.sub_add_cancel hc.1] at this
          exact this
        · rw [dif_neg hc, if_neg hc]; exact act_one B
  have ex : ∀ s, ∃ y : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a),
      (∀ h, y.coeff h ≠ 0 → P h) ∧ ι y - A.op s ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
      π y - B.op (φ s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap ℂ _ c, ?_, ?_, ?_⟩
      · intro h hh w hw
        have : h = 1 := by
          by_contra hne
          apply hh
          simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.coeff_single, Ne.symm hne]
        simp [this]
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq]
        simpa using (principalLevel₂ (E := E) (a + b) m).ideal.neg_mem (A.alg c)
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simpa using (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal.neg_mem (B.alg c)
    | add s t hs ht =>
      obtain ⟨y, h1, h2, h3⟩ := hs
      obtain ⟨z, k1, k2, k3⟩ := ht
      refine ⟨y + z, ?_, ?_, ?_⟩
      · intro h hh
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hh
        by_cases hy : y.coeff h = 0
        · rw [hy, zero_add] at hh; exact k1 h hh
        · exact h1 h hy
      · rw [map_add]
        have e : ι y + ι z - A.op (s + t) = (ι y - A.op s) + (ι z - A.op t) + -(A.op (s + t) - (A.op s + A.op t)) := by abel
        rw [e]; exact add_mem (add_mem h2 k2) (neg_mem (A.add s t))
      · rw [map_add, map_add]
        have e : π y + π z - B.op (φ s + φ t) = (π y - B.op (φ s)) + (π z - B.op (φ t)) +
          -(B.op (φ s + φ t) - (B.op (φ s) + B.op (φ t))) := by abel
        rw [e]; exact add_mem (add_mem h3 k3) (neg_mem (B.add _ _))
    | mul_X s n hs =>
      obtain ⟨y, h1, h2, h3⟩ := hs
      obtain ⟨x, g1, g2, g3⟩ := gen n
      refine ⟨y * x, suppMul P hPm y x h1 g1, ?_, ?_⟩
      · rw [map_mul]
        have e : ι y * ι x - A.op (s * MvPolynomial.X n) = -(A.op (s * MvPolynomial.X n) - A.op s * A.op (MvPolynomial.X n)) +
          (ι y * ι x - A.op s * A.op (MvPolynomial.X n)) := by abel
        rw [e]
        exact add_mem (neg_mem (A.mul _ _)) (cong _ h2 g2 (hecke_of _ g2 (A.mem _)))
      · rw [map_mul, map_mul]
        have e : π y * π x - B.op (φ s * φ (MvPolynomial.X n)) = -(B.op (φ s * φ (MvPolynomial.X n)) -
          B.op (φ s) * B.op (φ (MvPolynomial.X n))) + (π y * π x - B.op (φ s) * B.op (φ (MvPolynomial.X n))) := by abel
        rw [e]
        exact add_mem (neg_mem (B.mul _ _)) (cong _ h3 g3 (hecke_of _ g3 (B.mem _)))
  choose y hy using ex
  have inj : ∀ z, ι z ∈ (principalLevel₂ (E := E) (a + b) m).ideal → z ∈ (Level.triv ℂ (ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m)).ideal :=
    fun z hz => hI _ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (principalLevel₂ (E := E) (a + b) m).K z hz
  have mapQ : ∀ z, z ∈ (Level.triv ℂ (ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m)).ideal → ι z ∈ (principalLevel₂ (E := E) (a + b) m).ideal :=
    fun z hz => mapDomainAlgHom_mem_trivLevel_ideal _ _ (principalLevel₂ (E := E) (a + b) m).K (fun k hk => hk) hz
  have heck : ∀ s, ι (y s) ∈ (principalLevel₂ (E := E) (a + b) m).hecke := fun s => hecke_of _ (hy s).2.1 (A.mem s)
  refine ⟨{ op := y, mem := ?_, add := ?_, mul := ?_, alg := ?_ }, ?_, ?_⟩
  · intro s
    rw [mem_hecke]
    intro z hz
    apply inj
    rw [map_mul]
    exact mem_hecke.1 (heck s) _ (mapQ z hz)
  · intro s t
    apply inj
    rw [map_sub, map_add]
    have e : ι (y (s + t)) - (ι (y s) + ι (y t)) = (ι (y (s + t)) - A.op (s + t)) + (A.op (s + t) - (A.op s + A.op t)) -
      (ι (y s) - A.op s) - (ι (y t) - A.op t) := by abel
    rw [e]
    exact sub_mem (sub_mem (add_mem (hy _).2.1 (A.add s t)) (hy s).2.1) (hy t).2.1
  · intro s t
    apply inj
    rw [map_sub, map_mul]
    have e : ι (y (s * t)) - ι (y s) * ι (y t) = (ι (y (s * t)) - A.op (s * t)) + (A.op (s * t) - A.op s * A.op t) -
      (ι (y s) * ι (y t) - A.op s * A.op t) := by abel
    rw [e]
    exact sub_mem (add_mem (hy _).2.1 (A.mul s t)) (cong _ (hy s).2.1 (hy t).2.1 (heck t))
  · intro c
    apply inj
    rw [map_sub, AlgHom.commutes]
    have e : ι (y (algebraMap ℂ _ c)) - algebraMap ℂ _ c = (ι (y (algebraMap ℂ _ c)) - A.op (algebraMap ℂ _ c)) +
      (A.op (algebraMap ℂ _ c) - algebraMap ℂ _ c) := by abel
    rw [e]
    exact add_mem (hy _).2.1 (A.alg c)
  · intro s
    refine ⟨y s, by simp, ?_, fun h hh w hw => (hy s).1 h hh w hw⟩
    simpa [ι] using (principalLevel₂ (E := E) (a + b) m).ideal.neg_mem (hy s).2.1
  · intro s
    simpa [π] using (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal.neg_mem (hy s).2.2
end LeviSatakeAssembly
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RetractionInjectivity
variable {G : Type} [Group G] (H K : Subgroup G)
open Classical in
def tau (c : G ⧸ K) : H := if hc : ∃ h : H, ((h : G) : G ⧸ K) = c then hc.choose else 1
theorem tau_spec (h : H) : (((tau H K ((h : G) : G ⧸ K)) : G) : G ⧸ K) = ((h : G) : G ⧸ K) := by
  have hc : ∃ h' : H, ((h' : G) : G ⧸ K) = ((h : G) : G ⧸ K) := ⟨h, rfl⟩
  rw [tau, dif_pos hc]; exact hc.choose_spec
def cosetTestFunction (g : G) : MonoidAlgebra ℂ H := MonoidAlgebra.single (tau H K (g : G ⧸ K)) 1
theorem cosetTestFunction_mem : cosetTestFunction H K ∈ (Level.triv ℂ K).sub (MonoidAlgebra ℂ H) := by
  intro k g
  have : ((g * k : G) : G ⧸ K) = (g : G ⧸ K) := QuotientGroup.mk_mul_of_mem g k.2
  simp only [cosetTestFunction, this]
  exact (one_smul ℂ _).symm
def retr (z : MonoidAlgebra ℂ H) : MonoidAlgebra ℂ H := MonoidAlgebra.mapDomain (fun h : H => tau H K ((h : G) : G ⧸ K)) z
theorem transl_test (z : MonoidAlgebra ℂ H) :
    ArithmeticGroupCohomology.transl (MonoidAlgebra ℂ H) (MonoidAlgebra.mapDomain H.subtype z) (cosetTestFunction H K) 1 = retr H K z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [retr, MonoidAlgebra.mapDomain_zero]
  | add x y hx hy =>
    rw [MonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, retr, retr, retr,
      MonoidAlgebra.mapDomain_add]
  | single h c =>
    rw [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single, retr, MonoidAlgebra.mapDomain_single, cosetTestFunction]
    simp
theorem sub_retr (z : MonoidAlgebra ℂ H) : z - retr H K z ∈ (Level.triv ℂ (K.comap H.subtype)).ideal := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [retr, MonoidAlgebra.mapDomain_zero]
  | add x y hx hy =>
    have e : x + y - retr H K (x + y) = (x - retr H K x) + (y - retr H K y) := by
      rw [retr, retr, retr, MonoidAlgebra.mapDomain_add]; abel
    rw [e]; exact add_mem hx hy
  | single h c =>
    set t := tau H K ((h : G) : G ⧸ K) with ht
    have hk : t⁻¹ * h ∈ K.comap H.subtype := by
      have := QuotientGroup.eq.1 (tau_spec H K h)
      show ((t⁻¹ * h : H) : G) ∈ K
      simpa using this
    have e : MonoidAlgebra.single h c - retr H K (MonoidAlgebra.single h c) =
        MonoidAlgebra.single t c * (MonoidAlgebra.single (⟨t⁻¹ * h, hk⟩ : K.comap H.subtype).1 1 -
          MonoidAlgebra.single 1 (((Level.triv ℂ (K.comap H.subtype)).χ ⟨t⁻¹ * h, hk⟩ : ℂˣ) : ℂ)) := by
      rw [retr, MonoidAlgebra.mapDomain_single, ← ht, mul_sub, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single]
      simp [Level.triv]
      exact (mul_one c).symm
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨t⁻¹ * h, hk⟩, rfl⟩)
theorem cosetAlgebraInjective_holds : LocalSatakeStatements.CosetAlgebraInjective := by
  intro G _ H K z hz
  have h0 := (Level.triv ℂ K).mem_sub.1 (cosetTestFunction_mem H K) _ hz
  have h1 : retr H K z = 0 := by rw [← transl_test, h0]; rfl
  have := sub_retr H K z
  rwa [h1, sub_zero] at this
end RetractionInjectivity
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
namespace LeviSatakeFromLocal
theorem leviSatakeAction_of_locSat (h : LocalSatakeStatements.LocSat) : ParabolicLevelStatements.LeviSatakeAction := LeviSatakeAssembly.leviSatakeAction_of RetractionInjectivity.cosetAlgebraInjective_holds h
end LeviSatakeFromLocal
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentRadicalStructureProof
abbrev rx (R : Type) [CommRing R] (a b : ℕ) := Matrix.reindexAlgEquiv ℤ R (finSumFinEquiv (m := a) (n := b))
def nG {R : Type} [CommRing R] {a b : ℕ} (Y : Matrix (Fin a) (Fin b) R) : GL (Fin (a + b)) R where
  val := rx R a b (Matrix.fromBlocks 1 Y 0 1)
  inv := rx R a b (Matrix.fromBlocks 1 (-Y) 0 1)
  val_inv := by rw [← map_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  inv_val := by rw [← map_mul, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
theorem nG_mem_parJ₂ {R : Type} [CommRing R] {a b : ℕ} (Y : Matrix (Fin a) (Fin b) R) : nG Y ∈ parJ R (a + b) a := by
  have key : ∀ Z : Matrix (Fin a) (Fin b) R, (rx R a b (Matrix.fromBlocks 1 Z 0 1)).BlockTriangular (fun x : Fin (a + b) => decide (a ≤ x.val)) := by
    intro Z i j h
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i
    · exfalso
      have hi : ¬ a ≤ i.val := not_le.2 i.2
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, hi, decide_false] at h
      rcases Bool.eq_false_or_eq_true (decide (a ≤ ((finSumFinEquiv j : Fin (a + b)) : ℕ))) with hd | hd <;> rw [hd] at h <;> exact absurd h (by decide)
    · rcases j with j | j
      · simp [Matrix.reindexAlgEquiv_apply]
      · simp at h
  exact ⟨key Y, key (-Y)⟩
def UnipotentTranslationsFiniteSupport : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (a b : ℕ) (σ : Finset ℕ) (m : Pl E → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : GLq E (a + b) →* Matrix δ δ ℂ) (ι : ParabolicLevelStatements.RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b),
  {v : Pl E | m v ≠ 0}.Finite → IsAlgebraicWeightRep W → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → ParabolicLevelStatements.IsLeviProjection a b p →
  ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : ParabolicLevelStatements.RefinedParabolic E a b σ →* GLq E a × standardParabolic E b σ) (sec : GLq E a × standardParabolic E b σ →* ParabolicLevelStatements.RefinedParabolic E a b σ)
    (ad : GLq E a × standardParabolic E b σ →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ)
    (W' : GLq E a × GLq E b →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ),
    AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m) (W.comp (ParabolicLevelStatements.RefinedParabolic E a b σ).subtype) ad u U ∧
    (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype) x =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (ParabolicLevelStatements.RefinedParabolic E a b σ).subtype (sec x))) ∧
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _))
def BoundedSubgroupIsLattice : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : AddSubgroup (κ → ℚ)) (N N' : ℕ), N ≠ 0 → N' ≠ 0 →
  (∀ z : κ → ℤ, (fun k => (N : ℚ) * z k) ∈ L) → (∀ x ∈ L, ∃ z : κ → ℤ, ∀ k, (N' : ℚ) * x k = z k) →
  ∃ b : Module.Basis κ ℝ (κ → ℝ), ∀ y, y ∈ Submodule.span ℤ (Set.range b) ↔ ∃ x ∈ L, y = fun k => (x k : ℝ)
def UnipotentLevelBounds : Prop := UnitaryTraceFormula.AllK fun E _ _ => (∀ (a b : ℕ) (m : Pl E → ℕ) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a), {v : Pl E | m v ≠ 0}.Finite →
    ∃ N N' : ℕ, N ≠ 0 ∧ N' ≠ 0 ∧ ∀ Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E),
      ((∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) → g⁻¹ * ⟨nG Y, nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m) ∧
      (g⁻¹ * ⟨nG Y, nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m → ∀ i j w, ‖AutomorphicRepresentationsGL.ev w ((N' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Y i j)‖ ≤ 1)) ∧
  (∀ (C : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E), C ≠ 0 → ∃ q : E, ∀ w, ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) ∧
  ∀ x : E, (∀ w, ‖AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1) ↔ x ∈ (algebraMap (𝓞 E) E).range
section alg
variable {c κ δ : Type} [Fintype c] [DecidableEq c] [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] {a b : ℕ}
def Dm (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ) : Matrix ((Fin a × Fin b) × c) ((Fin a × Fin b) × c) ℂ :=
  Matrix.blockDiagonal fun τ => Matrix.kroneckerMap (· * ·) (x τ).val ((y τ)⁻¹).val.transpose
theorem blockKroneckerAction_mul (x x' : c → GL (Fin a) ℂ) (y y' : c → GL (Fin b) ℂ) : Dm (x * x') (y * y') = Dm x y * Dm x' y' := by
  simp only [Dm, ← Matrix.blockDiagonal_mul]
  congr 1
  ext1 τ
  simp only [Pi.mul_apply, Units.val_mul, _root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_kronecker_mul]
theorem blockKroneckerAction_one : Dm (1 : c → GL (Fin a) ℂ) (1 : c → GL (Fin b) ℂ) = 1 := by
  simp only [Dm, Pi.one_apply, inv_one, Units.val_one, Matrix.transpose_one, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal_one
def complexifiedBlockAction (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (x : c → GL (Fin a) ℂ) (y : c → GL (Fin b) ℂ) :
    Matrix κ κ ℂ := Pm * Dm x y * Pn
def LeviExteriorRep (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ)
    (h : Pn * Pm = 1) (h' : Pm * Pn = 1) : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ where
  toFun z := Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam (complexifiedBlockAction Pm Pn z.1⁻¹ z.2⁻¹).transpose) (R fun τ => blockDiagonalGL a b (z.1 τ, z.2 τ))
  map_one' := by
    have e : (fun τ : c => blockDiagonalGL a b ((1 : c → GL (Fin a) ℂ) τ, (1 : c → GL (Fin b) ℂ) τ)) = 1 := by
      ext1 τ; exact map_one (blockDiagonalGL a b)
    simp only [e, map_one, Prod.fst_one, Prod.snd_one, inv_one, complexifiedBlockAction, blockKroneckerAction_one, Matrix.mul_one, h', Matrix.transpose_one, UnitaryBaseChange.Lam_one]
    rw [Matrix.one_kronecker_one]
  map_mul' z z' := by
    have e : (fun τ : c => blockDiagonalGL a b ((z * z').1 τ, (z * z').2 τ)) = (fun τ => blockDiagonalGL a b (z.1 τ, z.2 τ)) * fun τ => blockDiagonalGL a b (z'.1 τ, z'.2 τ) := by
      ext1 τ; exact map_mul (blockDiagonalGL a b) (z.1 τ, z.2 τ) (z'.1 τ, z'.2 τ)
    have e2 : (complexifiedBlockAction Pm Pn (z * z').1⁻¹ (z * z').2⁻¹).transpose = (complexifiedBlockAction Pm Pn z.1⁻¹ z.2⁻¹).transpose * (complexifiedBlockAction Pm Pn z'.1⁻¹ z'.2⁻¹).transpose := by
      rw [← Matrix.transpose_mul]
      congr 1
      simp only [complexifiedBlockAction, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, blockKroneckerAction_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pn Pm, h, Matrix.one_mul]
    simp only [e, e2, map_mul, UnitaryBaseChange.Lam_mul]
    rw [Matrix.mul_kronecker_mul]
end alg
def AlgebraicInEachFactor : Prop := ∀ (c κ δ : Type) [Fintype c] [DecidableEq c] [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] (a b : ℕ)
  (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (e : ℕ) (P : δ → δ → MvPolynomial (c × Fin (a + b) × Fin (a + b)) ℂ)
  (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ) (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (h : Pn * Pm = 1) (h' : Pm * Pn = 1),
  (∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ e = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)) →
  (∃ (e₁ : ℕ) (P₁ : Finset κ × δ → Finset κ × δ → MvPolynomial (c × Fin a × Fin a) ℂ), ∀ x p q,
    LeviExteriorRep R Pm Pn h h' (x, 1) p q * (∏ τ, (x τ).val.det) ^ e₁ = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P₁ p q)) ∧
  ∃ (e₂ : ℕ) (P₂ : Finset κ × δ → Finset κ × δ → MvPolynomial (c × Fin b × Fin b) ℂ), ∀ y p q,
    LeviExteriorRep R Pm Pn h h' (1, y) p q * (∏ τ, (y τ).val.det) ^ e₂ = MvPolynomial.eval (fun z => (y z.1).val z.2.1 z.2.2) (P₂ p q)
end UnipotentRadicalStructureProof
end AutomorphicCohomology
end
end
