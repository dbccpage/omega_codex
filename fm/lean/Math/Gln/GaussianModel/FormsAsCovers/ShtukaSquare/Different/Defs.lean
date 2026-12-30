import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Defs

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent 𝔸 Hodge

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

def Meets (θ C δ : ℝ) (B B' : Set (Label n)) : Prop :=
  ∀ D ≥ (C + C, C + C), S.G (S.im (S.theta (δ, δ)) D) (S.span B θ (C, C) ((δ, δ) + D) ⊔ S.span B' θ (C, C) ((δ, δ) + D)) = 0

def Separates (𝔾 : Subgroup (Label n)) (a : ℕ) (θ : ℝ) (A A' : Set (Label n)) : Prop := ∀ᶠ C in .atTop, ∀ w ∈ Set.Ioc 0 1, ∀ (B B' : Set (Label n)) (F : Set (Label n × Label n)),
  F.Finite → F.Nonempty → F ⊆ 𝔾 ×ˢ 𝔾 →
  (∀ g ∈ F, B.MapsTo (g.1⁻¹ * · * g.2) A ∧ B'.MapsTo (g.1⁻¹ * · * g.2) A') →
  (∀ c c' : Chain n, IsGeneric c → IsGeneric c' → ∃ g ∈ F, height a (g.1.1⁻¹ • c) ≤ w * height a c ∧ height a (g.2.1⁻¹ • c') ≤ w * height a c') →
    S.Meets θ C (C * w) B B'

def HasSeparation (𝔾 : Subgroup (Label n)) (a : ℕ) (θ : ℝ) (β : Set (Label n)) : Prop :=
  ∀ A ⊆ β, ∀ A' ⊆ β, IsCompact A → IsCompact A' → Disjoint A A' → S.Separates 𝔾 a θ A A'

def Glues (θ C : ℝ) {Ω : Type} (A : Ω → Set (Label n)) : Prop := ∀ D ≥ (C, C),
  S.G (.pi .univ fun _ : Ω => S.im (S.theta (C, C)) D) ((S.Γ ((C, C) + D)).map (.pi fun _ => .id) ⊔ .pi .univ fun ω => S.ideal (A ω) θ ((C, C) + D)) = 0

end FormsAsCovers.Blur.Diagonal.Square
