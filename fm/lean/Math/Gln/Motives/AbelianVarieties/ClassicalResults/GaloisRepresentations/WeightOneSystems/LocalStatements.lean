import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.IwahoriSpherical

set_option autoImplicit false

noncomputable section

open Polynomial Matrix

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry ReciprocityAllWeights.LocalGlobalCompatibility SymmetricPowerDeduction.Loc

def IsFactor {E : Type} [CommRing E] (τ : E →+* ℂ) (q : ℕ) (R : E[X]) (Z : Multiset ℂ) : Prop :=
  ∀ s : ℂ, R.eval₂ τ ((q : ℂ) ^ (-s)) = (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod

structure EulerPolynomialProperties : Prop where
  det (E L : Type) [CommRing E] [Field L] (σ : L ≃+* ℂ) (j : E →+* L) (τ : E →+* ℂ) (q n : ℕ) (M : Matrix (Fin n) (Fin n) L) (U Q) (R : E[X]) : 1 < q → (∀ a, σ (j a) = τ a) →
    FontaineMazurTheory.HasCharpolyOn M U Q → IsFactor τ q R (Q.map σ.toRingHom).roots →
    ∃ keeps : ∀ y ∈ U, M.mulVecLin y ∈ U, ∀ T, (R.map j).eval T = LinearMap.det (1 - T • M.mulVecLin.restrict keeps)
  integral (E : Type) [Field E] (τ : E →+* ℂ) (q : ℕ) (R : E[X]) (Z) : 1 < q → IsFactor τ q R Z → (∀ α ∈ Z, IsIntegral ℤ α) → ∀ i, IsIntegral ℤ (R.coeff i)
  integer (R : ℚ[X]) : (∀ i, IsIntegral ℤ (R.coeff i)) → ∃ Q : ℤ[X], ∀ z : ℂ, aeval z Q = R.eval₂ (algebraMap ℚ ℂ) z ∧ aeval z Q = Q.eval₂ (Int.castRingHom ℂ) z
  reflect (E : Type) [Field E] (τ : E →+* ℂ) (q : ℕ) (R : E[X]) (Z) : 1 < q → IsFactor τ q R Z → (∀ i, IsIntegral ℤ (R.coeff i)) →
    ∃ Q : E[X], (∀ i, IsIntegral ℤ (Q.coeff i)) ∧ Q.map τ = (Z.map (X - C ·)).prod
  weights (h : Multiset ℤ) (n : ℕ) (l : Multiset ℂ) [DecidableEq ℂ] : h.card = n → (∀ a ∈ h, a = 0 ∨ a = 1) → l = h.map (fun a : ℤ => 1 / 2 - (a : ℂ)) →
    h = Multiset.replicate (n - l.count (-1 / 2)) 0 + Multiset.replicate (l.count (-1 / 2)) 1

structure LLocal : Prop where
  back (x : WeilDeligneTheory.Pt) (L : Type) [Field L] (n : ℕ) (ι : ℂ ≃+* L) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P L n) (U) : (V.map ι.symm.toRingHom).Iso U → V.Iso (U.map ι.toRingHom)
  map (x : WeilDeligneTheory.Pt) (n : ℕ) (s : ℂ ≃+* ℂ) (V U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : V.par = U.par → (V.map s.toRingHom).par = (U.map s.toRingHom).par
  unramified (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : IsUnramifiedWeilDeligne V ↔ Unr (l := WeilDeligneTheory.locOf x) V.par
  trivial (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : TrivialOnInertia V ↔ ∀ a ∈ V.par, WeilDeligneTheory.IsUnramifiedIrreducible a.1.1
  spherical (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v) (y : ℝ) : 0 < n →
    (((P.twAbs y).loc v).Sph ↔ (P.loc v).Sph) ∧ (IwahoriSpherical (P.twAbs y) v ↔ IwahoriSpherical P v)
  form (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v) : 0 < n → ((P.loc v).Sph ↔ Unr (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV k v)) (P.par (WeilDeligneTheory.ptV k v))) ∧
    (IwahoriSpherical P v ↔ ∀ a ∈ P.par (WeilDeligneTheory.ptV k v), WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) ∧ ∃ U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ n, U.IsFrobeniusSemisimple ∧ U.par = P.par (WeilDeligneTheory.ptV k v)

structure LExponent : Prop where
  one (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : ∃! a, IsArtinExponent V a
  shift (x : WeilDeligneTheory.Pt) (n m a : ℕ) (y : ℝ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ m) : U.par = shift (l := WeilDeligneTheory.locOf x) y V.par → IsArtinExponent V a → IsArtinExponent U a
  sum (x : WeilDeligneTheory.Pt) (I : Type) [Fintype I] (n : I → ℕ) (m d : ℕ) (a : I → ℕ) (V : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ (n i)) (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ m) :
    U.par = ∑ i, d • (V i).par → (∀ i, IsArtinExponent (V i) (a i)) → IsArtinExponent U (d * ∑ i, a i)

def LConjugate : Prop := ∀ (x : WeilDeligneTheory.Pt) (n a : ℕ) (s : ℂ ≃+* ℂ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n), IsArtinExponent V a → IsArtinExponent (V.map s.toRingHom) a

end AbelianMotives.ClassicalResults₂.WeightOneSystems
