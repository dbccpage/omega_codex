import Gln.GaussianModel.RankTwo.GenericSurface.CoordinateHypotheses

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Equiv
open scoped BigOperators

abbrev Entry (ι : Type) := (Anchor ⊕ ι) × Member

@[ext] structure Rows (ι : Type) where
  B : ι → G
  s : Leg
  w : Leg

variable {ι α : Type} [Finite α] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem Member.leg_le {m : Member} {s w : Leg} {i j} (l : m.scale i * w ≤ m.scale j * s) : ((m.leg i * w : Leg) : ℝ) ≤ (m.leg j * s : Leg) := by
  rwa [Leg.coe_mul, Leg.coe_mul]

def Entry.letter (x : Entry ι) : Letter := (x.1.getLeft?, x.2)

def Rows.row (c : Rows ι) : Anchor ⊕ ι → Problem := Sum.elim (fun a => .ofPoint a.g c.s c.w a.sheet) fun i => ⟨c.B i, c.s, c.w, 0⟩

def Rows.problem (c : Rows ι) (x : Entry ι) : Problem := x.2.problem (c.row x.1)

def successive : ∀ n, Filter (Fin n → ℕ)
  | 0 => pure ![]
  | n + 1 => (successive n).bind fun ζ => map (Fin.snoc ζ) atTop

def genericRows {n} (B : Fin n → G) : Filter (Rows (Fin n)) :=
  farLegs.bind fun l => map (fun ζ => ⟨fun i => B i * upper (ζ i : Adele), l.1, l.2⟩) (successive n)

namespace Planes.Rules
variable (Y : Rules W)

def entry (c : Rows ι) (x : Entry ι) : L.Sub Unit := Y.val (c.problem x)

def surplus (c : Rows ι) (x : Entry ι) : ℝ := Y.ex (c.problem x) - Y.least x.letter

def generic (p : α → Perm Site) (x : α → Entry ι) (K : L.Sub (Σ _ : α, Unit)) : ℝ :=
  ⨆ ξ : Set.Ioi (0 : ℝ), ⨅ c : {c : Rows ι // ∀ a, Y.surplus c (x a) ≤ ξ}, rk (blockOf (Y.entry c.1) p x ⊓ K)

structure HasGeneric : Prop extends Y.HasLimits where
  tendsto_surplus {n} (B : Fin n → G) (x) : Tendsto (Y.surplus · x) (genericRows B) (𝓝 0)
  tendsto_generic {α : Type} [Finite α] {n} (B : Fin n → G) (p : α → Perm Site) (x) {K} : Neutral K →
    Tendsto (fun c => rk (blockOf (Y.entry c) p x ⊓ K)) (genericRows B) (𝓝 (Y.generic p x K))
  generic_le (α : Type) [Finite α] (n) : ∀ ε > 0, ∃ ξ > 0, ∀ (p : α → Perm Site) (x K) (c : Rows (Fin n)), Neutral K →
    (∀ a, Y.surplus c (x a) ≤ ξ) → Y.generic p x K ≤ rk (blockOf (Y.entry c) p x ⊓ K) + ε
  generic_map {α ι κ : Type} [Finite α] (f : ι ↪ κ) (p : α → Perm Site) (x : α → Entry ι) (K) :
    Y.generic p (fun a => ((x a).1.map id f, (x a).2)) K = Y.generic p x K

def HasSamples : Prop := ∀ (α : Type) [Finite α] (p : α → Perm Site) (m : α → Member), ∀ ε > 0, ∃ n > 0, ∃ g : Fin n → G,
  (∀ i a, Y.least (some (g i), m a) ≤ ε) ∧ ∀ R, ∀ᶠ l in farLegs, ∀ K, ∀ᶠ ζ in atTop, ∀ B, Lattices.size B ≤ R →
    𝔼 i, |rk (blockOf (Y.member (.ofPoint (g i) l.1 l.2)) p m ⊓ K) - rk (blockOf (Y.member (onLine B l ζ)) p m ⊓ K)| ≤ ε

end Planes.Rules
end RankTwoForms
