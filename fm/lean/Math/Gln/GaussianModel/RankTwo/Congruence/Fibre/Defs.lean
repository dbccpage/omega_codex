import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.FarSubsystemPairs

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Leaf Leaf.Column
open RankTwoForms.Integers (Model)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {φ : Lattices.Lat → ℝ} (𝓜 : Model S Y Φ) (𝒦 : Kinds φ) (y : ℕ → Heights.Complete.Frame Φ.K Φ.Pt × Φ.K.Mod Unit)

def Orders (A : Φ.Pt → Φ.K.Sub Unit) (X : Marked 𝓜.leaf) (M : Fin 2 → 𝓜.E.Sub Unit) (o : Fin 2 → Lattices.Lat → ℝ) (r b m η : ℝ) : Prop :=
  ∀ Z : Bool → Fin 2 → 𝓜.E.Sub Unit, (∀ k a, On 𝓜.line.sitesᶜ (Z k a) ∧ Z k a ≤ M a) → ∃ n c, Tame n ∧ Tame c ∧ X.HasDegrees n ∧
    (∀ᶠ R in atTop, (∫ g, (r * n g + c g) ∂(Rows.marked R)) ≤ r * b + η * r) ∧
    ∀ k, Integers.Frames.Mostly (η * r) fun g => X.shortOf (𝓜.down (Finset.univ.sup (Z k))) m g - c g -
      ∑ a, Φ.gauss.share (red <| A ·) (𝓜.up (Z k a)) * (m - o a g)

structure Leads extends Bases 𝓜 𝒦 y where
  leads : ℕ → Fin 2 → 𝓜.E.Sub Unit
  off (k j) : On 𝓜.line.sitesᶜ (leads k j)
  generates : ∀ η > 0, ∀ᶠ k in atTop, (1 - η / (𝒦.C k * 𝒦.r k)) * (y k).1.rank ≤
    Φ.gauss.share (fun z => red (A k z)) (𝓜.up (leads k 0 ⊔ leads k 1))
  near : ∀ᶠ k in atTop, ∃ M ≤ ball 0, 𝓜.up (leads k 0) = fib M ∧ len ((basis k).act M) ((y k).2 ⊔ (basis k).act (ball 1)) ≤ (y k).1.κ * (y k).1.rank / 2
  tendsto_κ : Tendsto (fun k => (y k).1.κ) atTop atTop
  le_hull (j) : ∀ η > 0, ∀ᶠ k in atTop, (𝒦.n k ^ 2 - ![∫ Λ, φ Λ ^ 2, 0] j - η) * (𝒦.r k ^ 2 * (y k).1.κ * (y k).1.rank) ≤
    Φ.gauss.hull (𝒦.n k ^ 2 * (𝒦.r k ^ 2 * (y k).1.κ)) (𝓜.up (leads k j)) fun z => red (A k z)
  dim_le : ∀ Λ > 0, ∀ η > 0, ∀ᶠ k in atTop, (Φ.gauss.hull (Λ * (𝒦.r k ^ 2 * (y k).1.κ)) (𝓜.up (leads k 0)) fun z => red (A k z)) ≤
    (𝒦.n k ^ 2 + η) * (𝒦.r k ^ 2 * (y k).1.κ * (y k).1.rank)
  hull_le : toBases.AbsorbsRowProducts leads
  orders : ∀ η > 0, ∀ᶠ k in atTop, ∃ m ∈ Set.Icc (𝒦.C k * 𝒦.r k) (3 * (𝒦.C k * 𝒦.r k)),
    Orders 𝓜 (A k) (X k) (leads k)
      (fun j Λ => 𝒦.C k * 𝒦.r k - 𝒦.n k - 𝒦.r k * ![𝒦.level k, 0] j Λ) (y k).1.rank (𝒦.C k * 𝒦.r k) m η

variable (S Y) in
def HasLeads {𝓢 : Component.Surface Φ.K Φ.Pt} (𝓕 : Heights.Complete.Frames 𝓢) : Prop := ∃ slow, Tendsto slow atTop atTop ∧
  ∀ φ, Descent.IsType φ → (∀ Λ, |φ Λ| ≤ 1 / 4) → ∀ (𝒦 : Kinds φ) (𝒴 : ℕ → Set _), (∀ᶠ k in atTop, 𝒦.C k ≤ slow (𝒦.r k)) →
    (∀ k, 𝒴 k ∈ 𝓕.complete (𝒦.kind k)) → ∃ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) ∧ ∃ 𝓜 : Model S Y Φ, Nonempty (Leads 𝓜 𝒦 y)

end RankTwoForms.Congruence.Fibre
