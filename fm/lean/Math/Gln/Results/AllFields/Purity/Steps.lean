import Gln.Results.AllFields.Purity.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain

namespace MainClauses.ArithmeticGeometry.Purity
open Model (Geometric)
open IntegralRep (Rep)

def St_piece : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r d : ℕ) [Fact ℓ.Prime] (ρ : Rep F ℓ r) (U : Rep F ℓ d), ρ.IsIntegral → (U.IsConstituent ρ → ∃ w, U.IsPiece ρ w) ∧
  ∀ w : ℕ, U.IsPiece ρ w → (∀ ι, Field.IsPure ι (dual U.toHom.toMonoidHom) w) ∧
    (IsSemisimple U.toHom.toMonoidHom ∨ FontaineMazurTheory.IsDeRham U.toHom.toMonoidHom → Geometric U.toHom.toMonoidHom ∧ Geometric (dual U.toHom.toMonoidHom))

def St_arithmetic : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r d : ℕ) [Fact ℓ.Prime] (ρ : Rep F ℓ r) (U : Rep F ℓ d) (w : ℕ), ρ.IsIntegral → U.IsConstituent ρ → ρ.HasWeight U w →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Polynomial E),
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), dual U.toHom.toMonoidHom g = 1) ∧
      ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (dual U.toHom.toMonoidHom g⁻¹).val.charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

def SemisimplificationExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Rep F ℓ r) (c : ρ.Series), ∃ U : Rep F ℓ r, IsSemisimple U.toHom.toMonoidHom ∧
  (∀ g, (U.mat g).charpoly = (ρ.mat g).charpoly) ∧ (∀ g, (ρ.mat g).charpoly = ∏ i, ((c.factor i).mat g).charpoly) ∧ (∀ g, ρ.toHom g = 1 → U.toHom g = 1) ∧
  ((∀ i, Geometric (c.factor i).toHom.toMonoidHom) → Geometric U.toHom.toMonoidHom)

def St_criterion : Prop := SemisimplificationExists → St_piece → ∀ (F : Type) [Field F] [NumberField F], Criterion F
def St_unramified : Prop := SemisimplificationExists → St_arithmetic → St_piece → ∀ (F : Type) [Field F] [NumberField F], Unramified F
def St_pure : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PureSystems ε rec F
def St_systems : Prop := (∀ (F : Type) [Field F] [NumberField F], Criterion F) → St_pure → ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Systems ε rec F
def St_pieces : Prop := St_piece → St_pure → ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Pieces ε rec F

end MainClauses.ArithmeticGeometry.Purity
