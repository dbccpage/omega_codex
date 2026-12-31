import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Defs

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent ValuedField Filter Topology Leaf Leaf.Column
open RankTwoForms.Integers (Model DegreeLe)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {φ : Lattices.Lat → ℝ}

variable (𝓜 : Model S Y Φ) (𝒦 : Kinds φ) (y : ℕ → Heights.Complete.Frame Φ.K Φ.Pt × Φ.K.Mod Unit)

structure Bases where
  basis : ℕ → Φ.K.Map Unit Unit
  O : ℕ → Sys Ω
  X : ℕ → Marked 𝓜.leaf
  A : ℕ → Φ.Pt → Φ.K.Sub Unit
  ae (k) : ∀ᶠ z in Φ.gauss.ae, A k z = (basis k).preimage ((y k).1.kernel z)
  valid (k) : (y k).1.Valid
  range (k) : (basis k).range = (y k).1.source
  has : ∀ᶠ k in atTop, 𝓜.Has (O k) (A k) (X k) ∧ (O k).rank = (y k).1.rank
  degree : ∀ᶠ k in atTop, DegreeLe S (O k) 1 (𝒦.n k * 𝒦.r k ^ 2 + 1) ∧ DegreeLe S (O k) 0 (𝒦.C k * 𝒦.r k + 1) ∧ (O k).Over S.const ⊤
  hasDegree : ∃ A, ∀ᶠ k in atTop, (X k).HasDegree (A * (𝒦.C k * 𝒦.r k))
  within (k) : (y k).2 ≲ (basis k).act (ball 0)
  values : ∀ᶠ k in atTop, (Φ.gauss fun z => len (y k).2 ((basis k).act (ball 0) ⊔ sub ((y k).1.kernel z))) ≤ (y k).1.rank / 𝒦.r k ^ 2

variable {𝓜 𝒦 y} in
def Bases.AbsorbsRowProducts (B : Bases 𝓜 𝒦 y) {α : Type} (Z : ℕ → α → 𝓜.E.Sub Unit) : Prop :=
  ∀ (t) {η Λ : ℝ}, 0 < η → 0 ≤ Λ → ∃ γ > 0, ∀ a ≥ γ⁻¹, ∀ b ≥ γ⁻¹, ∀ᶠ p in late, ∀ s, Member.degree s 0 ≤ b → Member.degree s 1 ≤ γ * a →
    ∀ᶠ x : ℕ × ℝ in atTop ×ˢ 𝓝 1, ∀ j, letI κ := a * b * (𝒦.r x.1 ^ 2 * (y x.1).1.κ)
      (sampledSystem₂ (𝓜.up (Z x.1 j)) (fun z => red (B.A x.1 z)) *
        plain (fun z m => red (Φ.value Y.toRules z (m * .of 1 (x.2 * 𝒦.r x.1 ^ 2) * nearTurn t))) (blocksOf p 0 a + s)).hull Φ.gauss (Λ * κ) ≤
          (1 + η) * (κ * (y x.1).1.rank / 2 ^ (blocksOf p 0 a + s).card)

structure Pairs (c : ℝ) extends Bases 𝓜 𝒦 y where
  Z : ℕ → Bool → 𝓜.E.Sub Unit
  lift : ℕ → Φ.K.Sub Unit
  factor : ℕ → ℝ
  red_lift (k) : red (lift k) = 𝓜.up (Z k true)
  near : ∀ᶠ k in atTop, len ((basis k).act (lat (lift k))) ((y k).2 ⊔ (basis k).act (ball 1)) ≤ (y k).1.κ * (y k).1.rank
  rk_le : ∀ᶠ k in atTop, rk (Z k true) ≤ (1 - 3 * c ^ 2) * (𝒦.r k ^ 2 * ((y k).1.κ * (y k).1.rank))
  le_hull (b) : ∀ η > 0, ∀ᶠ k in atTop, letI κ := 𝒦.n k ^ 2 * (𝒦.r k ^ 2 * (y k).1.κ)
    (1 - (cond b (4 * c ^ 2) 0 + η)) * (κ * (y k).1.rank) ≤ Φ.gauss.hull κ (𝓜.up (Z k b)) fun z => red (A k z)
  factor_mem : ∀ᶠ k in atTop, factor k ∈ Set.Icc (1 - 5 * c ^ 2) 1
  typed (A : ℝ) : ∀ η > 0, ∀ᶠ k in atTop, ∀ (x : 𝓜.good) (T : Setting (𝓜.reduction x).K 𝓜.leaf), T.V = (𝓜.reduction x).place → T.O.Linked → 0 ≤ T.ρ →
    𝒦.r k ^ 2 ≤ A * T.V.p → ∃ ν o, Tame ν ∧ T.Sized (X k) (y k).1.rank ν ∧
      T.Typed (X k) (y k).1.rank (fun g => o g - factor k * 𝒦.r k * φ g) η (lat (T.V.emb (𝓜.down (Z k true)))) ∧
      T.Typed (X k) (y k).1.rank o η (lat (T.V.emb (𝓜.down (Z k false)))) ∧ Rows.mean T.𝒰 ν - Rows.mean T.𝒰 o ≤ 𝒦.n k + η
  hull_le : toBases.AbsorbsRowProducts Z

variable (S Y) in
def HasPairs {𝓢 : Component.Surface Φ.K Φ.Pt} (𝓕 : Heights.Complete.Frames 𝓢) (f : Lattices.Form) : Prop := ∃ slow, Tendsto slow atTop atTop ∧
  ∀ᶠ c in 𝓝[>] 0, ∀ (𝒦 : Kinds fun Λ => -c * f.f Λ) (𝒴 : ℕ → Set _), 𝒦.Slow (c ^ 3) slow → (∀ k, 𝒴 k ∈ 𝓕.complete (𝒦.kind k)) →
    ∃ y : ℕ → _, (∀ k, y k ∈ 𝒴 k) ∧ ∃ 𝓜 : Model S Y Φ, Nonempty (Pairs 𝓜 𝒦 y c)

end RankTwoForms.Congruence
