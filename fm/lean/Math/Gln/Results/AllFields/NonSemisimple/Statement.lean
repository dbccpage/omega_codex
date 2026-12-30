import Gln.Results.AllFields.WeilDeligne.Statement
import Gln.Results.AllFields.Rationality.Statement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.Model (Geometric Isobaric Matching)

section
variable {x : LF} {E : Type} [Field E] {n s : ℕ} {d : Fin s → ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)

def Blocks (A : Matrix (Fin n) (Fin n) E) (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) E) : Prop :=
  A.BlockTriangular (fun a => (e.symm a).1) ∧ ∀ i a b, A (e ⟨i, a⟩) (e ⟨i, b⟩) = B i a b

def Filtered (V : WeilDeligne x E n) (U : ∀ i, WeilDeligne x E (d i)) : Prop :=
  ∃ X : GL (Fin n) E, Blocks e (X.val * V.N * X⁻¹.val) (fun i => (U i).N) ∧ ∀ w, Blocks e (X.val * V.ρ w * X⁻¹.val) fun i => (U i).ρ w

def HasPieces {G : Type} [Group G] (ρ : G →* GL (Fin n) E) (τ : ∀ i, G →* GL (Fin (d i)) E) : Prop :=
  ∃ T : GL (Fin n) E, ∀ g, Blocks e (T * ρ g * T⁻¹).val fun i => (τ i g).val

def IsFixedBy (γ : ℂ ≃+* ℂ) (U : LocalCorrespondence.WD x n) : Prop :=
  ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * U.N.map γ ∧ ∀ w, U.ρ w * X.val = X.val * (U.ρ w).map γ

def HasModel (L : IntermediateField ℚ ℂ) (U : LocalCorrespondence.WD x n) : Prop := ∃ V : WeilDeligne x L n, V.IsoAfter (algebraMap L ℂ) 1 U
end

section
variable (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r)

def IsFamilyOfRep (φ : Fam F r) : Prop :=
  (∀ v V, IsWeilDeligneAt ρ v V → V.Semisimplifies ι.toRingHom (φ.fin v)) ∧ ∀ τ, Nonempty ((ψ.inf τ).Equiv (φ.inf τ))

structure IsAutomorphic : Prop where
  own : ∃ (φ : Fam F r) (P : Rep F r), P.Rec rec φ ∧ Matching ι ρ φ ∧ (∀ φ', IsFamilyOfRep ι ρ ψ φ' ↔ φ.Iso φ') ∧
    ∀ (P' : Rep F r) φ', P'.Rec rec φ' → (IsFamilyOfRep ι ρ ψ φ' ↔ P'.IsoTo P.W P.V)
  isobaric : ∃ P : Rep F r, P.Rec rec ψ ∧ ∀ (P' : Rep F r) ψ', P'.Rec rec ψ' → (Isobaric rec ψ' .univ ∧ Matching ι ρ ψ' ↔ P'.IsoTo P.W P.V)
  constituents (P : Rep F r) (φ) : P.Rec rec φ → (Matching ι ρ φ → ∀ v, (φ.fin v).tr = (ψ.fin v).tr) ∧
    (Matching ι ρ φ ↔ ∃ (s : ℕ) (m : Fin s → ℕ) (σ : ∀ i, Rep F (m i)) (h : r = ∑ i, m i), ψ.Sum rec σ ∧ (h ▸ P).Constituent σ)
  series : ∃ (s : ℕ) (d : Fin s → ℕ) (e : _) (τ : ∀ i, _ →* GL (Fin (d i)) _), HasPieces e ρ τ ∧ ∀ i, IsIrreducible (τ i) ∧ IsSemisimple (τ i) ∧
    (∃ w, Field.IsPure ι (τ i) w) ∧ ∃ (π : Rep F (d i)) (χ : _), π.Cuspidal ∧ π.Rec rec χ ∧ Matching ι (τ i) χ ∧ IsCompatible rec ι (τ i) χ
  exact (s : ℕ) (d : Fin s → ℕ) (e) (τ : ∀ i, _ →* GL (Fin (d i)) _) : HasPieces e ρ τ → (∀ i, Geometric (τ i)) ∧
    (∀ v V, IsWeilDeligneAt ρ v V → ∃ U, (∀ i, IsWeilDeligneAt (τ i) v (U i)) ∧ Filtered e V U) ∧
    ∀ χ : ∀ i, Fam F (d i), (∀ i, Isobaric rec (χ i) .univ ∧ Matching ι (τ i) (χ i)) → ∀ v, LocalCorrespondence.WD.IsSum (fun i => (χ i).fin v) 0 (ψ.fin v)
  monodromy (v V) : IsWeilDeligneAt ρ v V → (∀ k, ((ψ.fin v).N ^ k).rank ≤ (V.N ^ k).rank) ∧
    (V.Semisimplifies ι.toRingHom (ψ.fin v) ↔ ∀ k, ((ψ.fin v).N ^ k).rank = (V.N ^ k).rank) ∧
    ∀ π : LocalCorrespondence.Irr (lf v) r, (rec _ _ π).Iso (ψ.fin v) → π.Generic → V.Semisimplifies ι.toRingHom (ψ.fin v)
  agree : IsSemisimple ρ ∨ (∃ w : ℤ, Isobaric rec ψ {-(w : ℝ) / 2, -(w + 1 : ℝ) / 2}) → IsFamilyOfRep ι ρ ψ ψ
  vectors (P : Rep F r) (φ v R) (π : LocalCorrespondence.Irr (lf v) r) : P.Rec rec φ → Matching ι ρ φ → IsRestriction ρ v R → P.Loc v π.π →
    (AutomorphicRepresentationsGL.Fixes π.rp (AutomorphicRepresentationsGL.Iw v r) ↔ IsSemistable R) ∧ (IsFamilyOfRep ι ρ ψ φ → (AutomorphicRepresentationsGL.Fixes π.rp (RamanujanSelberg.KO v r) ↔ IsUnramifiedOrCrystalline R)) ∧
    (Isobaric rec φ .univ → IsUnramifiedOrCrystalline R → AutomorphicRepresentationsGL.Fixes π.rp (RamanujanSelberg.KO v r)) ∧
    ∀ a V Φ, IsWeilDeligne R V → deg Φ = -1 → (WeilDeligneDictionary.Spherical π a ↔ AutomorphicRepresentationsGL.Fixes π.rp (RamanujanSelberg.KO v r) ∧ ((V.ρ Φ).charpoly.map ι.toRingHom).roots = a)

def traceField (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField ℚ ℂ := .adjoin ℚ {z | ∃ v ∉ S, ∃ w, z = (ψ.fin v).tr w}

structure IsRational : Prop where
  finite : FiniteDimensional ℚ (traceField ψ ∅) ∧ (IsTotallyReal (traceField ψ ∅) ∨ IsCMField (traceField ψ ∅))
  cofinite (S) : S.Finite → traceField ψ S = traceField ψ ∅
  hecke (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) (A) : Model.Has σ ψ A → traceField ψ ∅ = RationalityOfParameters.heckeField A
  stabiliser (γ : ℂ ≃+* ℂ) : List.TFAE [∀ a ∈ traceField ψ ∅, γ a = a, ∀ v, IsFixedBy γ (ψ.fin v), Matching (ι.trans γ) ρ ψ]
  models (P : Rep F r) (φ) : P.Rec rec φ → Matching ι ρ φ → (∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ ∀ v, HasModel L (φ.fin v)) ∧
    ∀ v, (φ.fin v).Unr → HasModel (traceField ψ ∅) (φ.fin v)
end

variable (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def Automorphy : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsAutomorphic rec ι ρ ψ

def Rationality : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsRational rec ι ρ ψ

def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Automorphy rec F ∧ Rationality rec F

end SectionsAndComplements.Close.Gs
