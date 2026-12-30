import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.Covers.Statement

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open LocalLanglandsTheory (Datum)
open Transfer (Grp)
open AllSums (Rep Globalises)

variable {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (J : Qb ≃+* AlgebraicClosure F) {m : ℕ}

def Lies : Prop := ∀ y : k, J y = algebraMap F _ (σ y)
def IsParameter (R : Grp D k → GL (Fin m) ℂ) (χ : Fam F m) : Prop := ∃ ρ : Rep D k m, ρ = R ∧ Globalises σ ρ χ
structure IsGlobal {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (ψ : ∀ i, Fam (E i) (n i))
    (φ : Grp D k →* LGroup ℂ F E n) : Prop where
  cont : Continuous fun z => (φ z).left
  galois (z y) : (φ z).right (J y) = J (D.gal z y)
  entry (i) (t : Emb F (E i)) (K : Fld) [NumberField K] (τ : K ≃+* E i) : (∀ y, t (τ y) = J y) →
    ∃ R : Grp D K → GL (Fin (n i)) ℂ, IsParameter τ R (ψ i) ∧ ∀ z' (z : Grp D k), z'.val = z.val → R z' = (φ z).left i t
def IsNorm (c : ℂ) (ν : Grp D k → ℂ) : Prop := Continuous ν ∧ (∀ z z', ν (z * z') = ν z * ν z') ∧
  ∀ p x a (z : Grp D k), ∀ g ∈ WeilDeligneTheory.WW k (D.prime p x), z = D.loc p x g a → ν z = WeilDeligneTheory.nrm k (D.prime p x) c g
def multiplicity {G : Type} (R : G → GL (Fin m) ℂ) (ν : G → ℂ) : ℕ :=
  Module.finrank ℂ (⨅ g, LinearMap.ker ((R g).val - ν g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ))

end SectionsAndComplements.Close.Gr
