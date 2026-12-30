import Gln.Results.AllFields.Descent.Statement
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Statement

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicTensorProduct (CF Isob)
open Model (Has IsTransport)

section
variable (rec : LocalCorrespondence.Rec) {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

structure Along (σ : k ≃+* K) (e : CF k ≃ CuspidalRepresentation K) : Prop where
  forms : Model.Forms rec σ
  carries (n : ℕ) (h : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (ρ : Rep K n) (c : ρ.Cuspidal) : e (AutomorphicTensorProduct.cf π h) = ⟨⟨n, ρ⟩, c⟩ ↔ Model.Carries σ π ρ
  family (n : ℕ) (ψ : Fam K n) (A : Isob k) : IsFamily rec (A.map e) ψ ↔ Has σ ψ A
  rank (π : CF k) : (e π).1.1 = π.rk
  unitary (π : CF k) : (e π).1.2.Unitary ↔ π.f.Unitary
  satake (π : CF k) (v a) : (e π).1.2.HasSatakeParameters v a ↔ (π.f.loc (AutomorphicRepresentationsGL.plE σ v)).Sph ∧ AutomorphicTensorProduct.sat (π.f.loc (AutomorphicRepresentationsGL.plE σ v)) = a
  algebraic (A : Isob k) : IsAlgebraic rec (A.map e) ↔ IsLAlgebraic A
  product (A B Y : Isob k) : IsProduct rec (A.map e) (B.map e) (Y.map e) ↔ FunctorialOperations.IsProduct A B Y

variable [Algebra F K] (h : f ≤ k) (d : CF f ≃ CuspidalRepresentation F) (e : CF k ≃ CuspidalRepresentation K)
structure Moves : Prop where
  baseChange (A : Isob f) (B : Isob k) : IsBaseChange rec (A.map d) (B.map e) ↔ Transfer.IsBaseChange h A B
  induction (B : Isob k) (A : Isob f) : IsInduction rec (B.map e) (A.map d) ↔ Transfer.IsInduction h B A
  conjugate : ∃ t : Gal(K/F) → k ≃ₐ[ℚ] k, Set.range t = Transfer.aut h ∧ ∀ g (B B' : Isob k), IsConjugate rec g (B.map e) (B'.map e) ↔ B' = BaseChangeAndInduction.cjI (t g).toRingEquiv B
end

def ForData (P : LocalCorrespondence.Rec → Prop) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → P rec
def ForFields (P : LocalCorrespondence.Rec → ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ForData fun rec => ∀ (F : Type) [Field F] [NumberField F], P rec F

def St_along : Prop := ForData fun rec => WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ _ _ _ σ => ∃ e, Along rec σ e
def St_sums : Prop := ForFields Sums
def St_moves : Prop := ForData fun rec => WeilDeligneDictionary.ForAllExtensionModels fun _ _ _ _ _ _ _ _ _ _ _ h s σ => ∀ d e, Along rec s d → Along rec σ e → Moves rec h d e
def St_fields : Prop := WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => (IsGalois F K → CharactersWithLocalConditions.GalOver f k ∧ (IsCyclic Gal(K/F) → ∃ n x y η, AutomorphicRepresentationsGL.CycExt f k n x y η)) ∧
  ∀ θ θ', IsTransport s θ → IsTransport σ θ' → ∀ res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F),
    IsRestriction res ↔ MainClauses.ArithmeticGeometry.IsRestriction h (θ.symm.toMonoidHom.comp (res.comp θ'.toMonoidHom))
def St_gal : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ F _ _ σ => ∀ θ (n : ℕ) (r : Galois F ℂ n) (ψ : Fam F n) A, IsTransport σ θ → Has σ ψ A →
  (Continuous r ∧ ψ.Gal r ↔ Formal.Corresponds (r.comp θ.toMonoidHom) A)
def St_trivial : Prop := (Transfer.ForAll fun f k _ _ h => ∀ ξ : CF f, Transfer.IsBaseChange h {ξ} (ξ.rk • {normPower k 0}) ↔
    ∃ (r : Formal.Rep f ξ.rk) (res : _), Formal.Corresponds r {ξ} ∧ MainClauses.ArithmeticGeometry.IsRestriction h res ∧ r.comp res = 1) ∧
  (∀ (f : Fld) [NumberField f] (χ : CF f) (n : ℕ) (r : Formal.Rep f n), χ.rk = 1 → Formal.Corresponds r {χ} → ∃ η : AutomorphicRepresentationsGL.Hecke f, {χ} = LocalLanglandsTheory.isobaricOfHecke η) ∧
  ∀ (f k : Fld) [NumberField f] [NumberField k] n x y η (C : AutomorphicRepresentationsGL.CycExt f k n x y η), Transfer.IsBaseChange C.le (LocalLanglandsTheory.isobaricOfHecke η) {normPower k 0} ∧
    (∃ t ∈ Transfer.aut C.le, t.toRingEquiv = y) ∧
    ∀ (χ : AutomorphicRepresentationsGL.Hecke f) (A : Isob f), Transfer.IsBaseChange C.le (LocalLanglandsTheory.isobaricOfHecke χ) {normPower k 0} → AutomorphicTensorProduct.twI η A = A → AutomorphicTensorProduct.twI χ A = A
def St_descent : Prop := St_along → St_moves → St_fields → St_gal → St_trivial →
  ForFields fun rec F _ _ => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Descent rec F K
def St_artin : Prop := St_along → St_gal → ForFields ArtinType
def St_fontaineMazur : Prop := ForFields FontaineMazur

def FromModel (F : Type) [Field F] [NumberField F] (At : Places F) : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ, Field.IsChart σ θ →
  ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) C, Continuous ρ → (∀ (T : GL (Fin r) (PadicAlgCl ℓ)) Φ N q, C Φ N q → C (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q) →
    WeightMonodromyEveryPrime.AtEveryPrime (ρ.comp θ.toMonoidHom) C → At ρ C
def St_away : Prop := ∀ (F : Type) [Field F] [NumberField F], FromModel F Away
def St_above : Prop := ∀ (F : Type) [Field F] [NumberField F], FromModel F Above
def St_weight : Prop := ∀ (F : Type) [Field F] [NumberField F] (At : Places F), FromModel F At → WeightMonodromy F At

theorem glue (a : St_along) (s : St_sums) (m : St_moves) (f : St_fields) (g : St_gal) (t : St_trivial) (d : St_descent) (r : St_artin) (z : St_fontaineMazur)
    (x : St_away) (y : St_above) (w : St_weight) : Result :=
  ⟨fun F _ _ => w F _ fun k _ σ θ c ℓ r _ ρ C i j l => ⟨x F k σ θ c ℓ r ρ C i j l, y F k σ θ c ℓ r ρ C i j l⟩,
    fun b ε rec L F _ _ => ⟨⟨s b ε rec L F, d a m f g t b ε rec L F⟩, z b ε rec L F, r a g b ε rec L F⟩⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
