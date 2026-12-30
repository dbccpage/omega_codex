import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {ι α : Type} [Finite ι]

@[simps B s w α] def direction (B : G) (l : Leg × Leg) (z : Qbar) : Problem := ⟨B, l.1, l.2, z⟩

@[simp] theorem direction_sheet (B l z) : (direction B l z).sheet = 0 := rfl

structure Fits (l : Leg × Leg) (w s : ℝ) (m : Member) : Prop where
  pos : 0 < w
  least : w ≤ m.scale 1 * l.2
  ordered : m.scale 1 * l.2 ≤ m.scale 0 * l.1
  greatest : m.scale 0 * l.1 ≤ s

section
variable {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W)

def limitEx (P : Problem) : ℝ := ⨅ z, Y.ex (@Problem.mk P.B P.s P.w z P.arg)

def product [Fintype α] (p : α → Equiv.Perm Site) (m : α → Member) (P : Problem) : L.Sub Unit :=
  univ.sup fun a => perm (p a) (Y.member P (m a))

def UnitDegree : Prop := ∀ ε > 0, ∀ᶠ Λ in atTop, ∀ B, ∀ᶠ l in farLegs, ∀ᶠ ζ : ℕ in atTop,
  |tiltHt (Λ * (l.1 * log ζ)) (Y.val (onLine B l ζ)) / (l.1 * log ζ) - 1 / 2| ≤ ε

def limitRk (A : Qbar → L.Sub ι) : ℝ := limUnder atTop fun ζ : ℕ => rk (A ζ)

variable (W)

def meet (z : Qbar) (ζ : ℕ) : L.Div := -W.size (ζ - z) ⊔ 0

def Regular (A : Qbar → L.Sub ι) (ε δ : ℝ) (z : Qbar) : Prop := ∀ᶠ ζ : ℕ in atTop, distAt ((2 * ε) • meet W z ζ) (A z) (A ζ) ≤ δ

structure IsRational (w s n : ℝ) (A : Qbar → L.Sub ι) : Prop where
  pos : 0 < w
  le : w ≤ s
  nonneg : 0 ≤ n
  regular {h : ℝ} : 0 < h → h ≤ 1 → ∃ T : Finset Qbar, #T ≤ n * (s / w / h ^ 2) ∧ ∀ z ∉ T, Regular W A (h * w) (n * √h) z
  degree {η : ℝ} : 0 < η → ∀ᶠ ζ : ℕ in atTop, ∃ X, Bdl X ∧ dist X (A ζ) ≤ η ∧ ht X ≤ (n * s + η) * log ζ

structure Balanced (X : L.Sub Unit) (r D t Λ : ℝ) : Prop where
  le : tiltHt Λ X ≤ (D + t) * r
  ge {Z} : Bdl Z → (D - t) * r ≤ ht Z + t * exc X Z + D * exc Z X

end

variable {Q : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) (κ : Type) [Finite κ]

def condition (z : Qbar) (ε : ℝ) (X : L.Sub Unit) : L.Sub κ := (𝒜.jet κ z ε).preimage (X.pow κ)

def conditions (A : Qbar → L.Sub Unit) (S : Finset α) (c : α → Qbar) (ε : α → ℝ) : L.Sub κ :=
  S.inf fun j => condition 𝒜 κ (c j) (ε j) (A (c j))

def rankOn [Ranked L] (v : ℝ) (N : L.Sub Unit) (A : Qbar → L.Sub Unit) (S : Finset α) (c : α → Qbar) (ε : α → ℝ) : ℝ :=
  exc (𝒜.polys κ v ⊓ N.pow κ) (conditions 𝒜 κ A S c ε)

structure Jets (S : Finset α) (c : α → Qbar) (ε : α → ℝ) (e : ℝ) : Prop where
  inj : Set.InjOn c S
  pos : 0 < e
  nonneg : ∀ j ∈ S, 0 ≤ ε j
  le : ∀ j ∈ S, ε j ≤ e

end RankTwoForms.Points.Line
