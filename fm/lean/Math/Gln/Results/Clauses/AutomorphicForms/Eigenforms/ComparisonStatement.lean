import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Statement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement
import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Gln.GaussianModel.FormsAsCovers.Statement

set_option autoImplicit false

open NumberField Filter

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G Pl IsCuspForm Sat)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI SphI cf)
open GeneralLinearForms.MainStatements₂ (FiniteLevel GaloisRep)
open FiniteCoverTheory.Statement (satake HasExponents IsAlgebraic HasPolynomial polynomial)
open FormsAsCovers.Statement (params)

variable (k : Fld) [NumberField k]

variable {k} in
def HasPolynomials (f : RankTwoForms.Statement.Eigenform k) (r : GaloisRep k ℂ 2) : Prop := ∀ v : Pl k, ¬v.asIdeal ∣ f.level → HasPolynomial r v (polynomial (satake f) 0 v)

structure RankTwo : Prop where
  form (f : RankTwoForms.Statement.Eigenform k) : IsCuspForm f.φ ∧ FiniteLevel (n := 2) f.φ ∧ ∀ v : Pl k, ¬v.asIdeal ∣ f.level → Sat v f.φ (satake f v)
  converse (φ : G k 2 → ℂ) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) : IsCuspForm φ → FiniteLevel φ → (∀ v ∉ S, Sat v φ (a v)) →
    ∃ f : RankTwoForms.Statement.Eigenform k, f.φ = φ ∧ (∀ v : Pl k, v.asIdeal ∣ f.level ↔ v ∈ S) ∧ ∀ v ∉ S, satake f v = a v
  exponents (φ : G k 2 → ℂ) (τ s t) : GeneralLinearForms.MainStatements₂.Spectrum.IsSmooth φ → (HasExponents φ τ s t ↔ RamanujanSelberg.HasInfinitesimalCharacter τ φ {s, t})
  representation (f : RankTwoForms.Statement.Eigenform k) : ∃ σ, (∀ σ', IsVector f.φ σ' ↔ σ' = σ) ∧ (∀ π, HasParameters π (satake f) ↔ π = cf σ two_pos) ∧
    ∀ v : Pl k, ¬v.asIdeal ∣ f.level → (σ.loc v).Sph ∧ AutomorphicTensorProduct.sat (σ.loc v) = satake f v
  back (σ : AutomorphicRepresentationsGL.Cusp k (Fin 2)) : σ.Unitary → ∃ f : RankTwoForms.Statement.Eigenform k, IsVector f.φ σ ∧ (∀ v : Pl k, ¬v.asIdeal ∣ f.level ↔ (σ.loc v).Sph) ∧
    ∀ τ s t, HasExponents f.φ τ s t ↔ σ.inf τ = {s, t}
  artinType (σ : AutomorphicRepresentationsGL.Cusp k (Fin 2)) : σ.Unitary → ((∀ τ, σ.inf τ = {0, 0}) ↔ ∃ f : RankTwoForms.Statement.Eigenform k, IsVector f.φ σ ∧ IsAlgebraic f 0)
  artin (f : RankTwoForms.Statement.Eigenform k) (σ) : IsVector f.φ σ →
    (IsAlgebraic f 0 → ∃ r : GaloisRep k ℂ 2, (Set.range r).Finite ∧ FiniteCoverTheory.Statement.IsIrreducible r ∧ HasPolynomials f r) ∧
    ∀ c r R (h : LocalLanglandsTheory.IsArtin R), IsDualAlong c r R → (HasPolynomials f r ↔ Artin.Corresponds h {cf σ two_pos})
  dual : Artin k 2

variable (n : ℕ)

structure EveryRank (pos : 0 < n) : Prop where
  satake (φ : G k n → ℂ) (v) (α : Fin n → ℂ) : RamanujanBound.Statement.HasSatake v φ α ↔ Sat v φ (Finset.univ.val.map α)
  cusp (φ : G k n → ℂ) : IsCuspForm φ → RamanujanBound.Statement.IsCuspForm φ
  unique (f : FormsOfAllRanks.Statement.Eigenform n k) : ∃! π, HasParameters π (params f)
  equal (f : FormsOfAllRanks.Statement.Eigenform n k) (π) : HasParameters π (params f) → π.rk = n ∧ ∀ v ∉ f.S, SphI {π} v ∧ satI {π} v = params f v
  vector (f : FormsOfAllRanks.Statement.Eigenform n k) (σ) : IsCuspForm f.φ → (HasParameters (cf σ pos) (params f) ↔ IsVector f.φ σ)
  back (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (S : Finset (Pl k)) : σ.Unitary → (∀ v ∉ S, (σ.loc v).Sph) → ∃ f : FormsOfAllRanks.Statement.Eigenform n k, f.S = S ∧ IsCuspForm f.φ ∧ IsVector f.φ σ
  nonempty : ∃ (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (S : Finset (Pl k)), σ.Unitary ∧ ∀ v ∉ S, (σ.loc v).Sph

open GaussianFoundations LanglandsGroupTheory in
def Covers (D : LocalLanglandsTheory.Datum) : Prop := ∀ (f : FormsOfAllRanks.Statement.Eigenform n k) π, HasParameters π (params f) → ∃ ρ : Param.Rep D k n, LocalLanglandsTheory.Irreducible k D (Param.mat ρ) ∧
  (∀ v ∉ f.S, D.Unr (LocalLanglandsTheory.inc k) (Param.mat ρ) v (params f v)) ∧
  (∀ ρ' : Param.Rep D k n, (Param.IsParameter {π} ρ' ↔ ∃ a, ∀ z, ρ' z = a * ρ z * a⁻¹) ∧ (Param.IsParameter {π} ρ' ↔ ∀ᶠ v in cofinite, D.Unr (LocalLanglandsTheory.inc k) (Param.mat ρ') v (params f v))) ∧
  ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N →
    Nonempty (Labels N k) ∧ ∀ Λ : Labels N k, ∃ t : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ,
      (∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (t g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      ∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (t u).1.charpoly.roots = satI {π} v ∧ D.Unr (LocalLanglandsTheory.inc k) (Param.mat ρ) v (t u).1.charpoly.roots

open GaussianFoundations LanglandsGroupTheory in
def DefinitionsAgree : Prop := Words ∧ LocalLanglandsTheory.LanglandsGroup ∧
  (∃ (L : Lin) (_ : World L) (_ : Integers.Large L) (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L ∧ IsAbsolute N) ∧
  ∀ (k : Fld) [NumberField k], RankTwo k ∧ ∀ n pos, EveryRank k n pos ∧ ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → Covers k n D

end MainClauses.ArithmeticGeometry.Eigen
