import Gln.GaussianModel.RankTwo.Square.FunctionField.Sections

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {ι : Type} [Finite ι]

variable {Q} in
structure Factor.Nearly (F : Q.Factor) (η : ℝ) (A N : L.Sub ι) : Prop where
  neutral : Neutral N
  rk : rk A - η ≤ rk N
  follows : F.Follows η N fun t => Θ.tr t A

def sectionsOf (A : L.Sub ι) : Filter (Q.Factor × L.Sub ι) := comap Prod.fst Q.wide ⊓ ⨅ η > 0, 𝓟 {x | x.1.Nearly η A x.2}

variable {Q} in
def Factor.between (F : Q.Factor) (χ χ' : Posn → ℝ) (X : L.Sub ι) : L.Sub ι := X ⊓ (F.K χ).pow ι ⊔ (F.K χ').pow ι

class Saturated : Prop where
  frequently {ι : Type} [Finite ι] {A : L.Sub ι} {T : Set Site} : Θ.field A → T.Countable → On Tᶜ A → ∃ᶠ x in Q.sectionsOf A, On Tᶜ x.2
  exist {ι : Type} [Finite ι] {A : L.Sub ι} {P : Q.Factor × L.Sub ι → Prop} : Θ.field A → (∀ᶠ x in Q.sectionsOf A, P x) → ∀ᶠ F in Q.wide, ∃ N, P (F, N)
  jets {ι : Type} [Finite ι] {A : L.Sub ι} {ψ} : Θ.field A → Profile ψ →
    Tendsto (fun x : Q.Factor × L.Sub ι => x.1.width * exc x.2 ((x.1.K ψ).pow ι)) (Q.sectionsOf A) (𝓝 (rk A * mass ψ))
  layer {ι : Type} [Finite ι] {A : L.Sub ι} {ε : ℝ} : Θ.field A → 0 < ε → ∀ᶠ α in thin, ∀ χ u, Profile χ → ∀ᶠ x in Q.sectionsOf A,
    x.1.width * dist (x.1.between χ (χ + shift u α) x.2) (x.1.between χ (χ + shift u α) (Θ.tr u A)) ≤ ε * mass α
  clean {ι : Type} [Finite ι] {A : L.Sub ι} {χ Ψ} {ε : ℝ} : Θ.field A → Profile χ → Profile Ψ → χ ≤ Ψ → 0 < ε → ∀ᶠ x in Q.sectionsOf A, ∀ v : L.Place,
    x.1.width * exc (val v (x.2 ⊔ (x.1.K χ).pow ι)) (val v (x.2 ⊔ (x.1.K Ψ).pow ι) ⊔ val v ((x.1.K χ).pow ι)) ≤ ε
  generates {ι : Type} [Finite ι] {A : L.Sub ι} {χ χ' Ψ} {ε : ℝ} : Θ.field A → Profile χ → Profile χ' → Profile Ψ → χ ≤ χ' → χ' ≤ Ψ → 0 < ε →
    ∀ᶠ x in Q.sectionsOf A, ∀ v : L.Place,
      x.1.width * exc (val v (x.1.between χ χ' x.2)) (val v (x.1.between χ Ψ x.2) ⊔ val v ((x.1.K χ').pow ι)) ≤ ε

end RankTwoForms.Square
