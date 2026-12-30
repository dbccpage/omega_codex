import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter MeasureTheory

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) (𝓝 : ℝ → Samp K P → Prop) (plane : P → Lattices.Lat)

def HasSection (X : Samp K P) (U : Set P) (H ε : ℝ) : Prop := ∃ Y ≤ lat X.source, rk (span Y) ≤ (1 + ε) * w X.rank ∧
  (w.restrict U fun z => len (lat X.source) (Y ⊔ ball H ⊔ sub (X.kernel z))) + (w.restrict Uᶜ fun z => len Y (ball H ⊔ sub (X.kernel z))) ≤ ε * w X.rank

def Spans (R C : Samp K P) (h ε : ℝ) : Prop := ∃ (S : Set Site) (N M A B : _) (_ : HasLim A) (_ : HasLim B), On S N ∧ On Sᶜ M ∧
  (∀ z, On S (A z) ∧ On Sᶜ (B z) ∧ A z ≤ N ∧ B z ≤ M) ∧ sampledSystem₂ N A = R ∧ sampledSystem₂ M B = C ∧ ∃ J ≤ lat (N ⊓ M),
    (w fun z => len J (ball 1 ⊔ sub (A z ⊔ B z))) ≤ ε * w (R * C).rank ∧
    (w fun z => len (lat (N ⊓ M)) (J ⊔ ball h ⊔ sub (A z))) ≤ (1 + ε) * h * w (R * C).rank

def Counts (B : Samp K P) (U : Set Lattices.Lat) (b Λ ζ c d : ℝ) (n : ℕ) (Θ : Finset ℝ) (ε : ℝ) : Prop := ∃ F T, ∃ μ > 0,
  𝓝 ζ F ∧ 𝓝 (d * volume.real U + ε) T ∧ (∀ V ∈ [U, .univ], HasSection w T (plane ⁻¹' V) (d / (1 - volume.real U)) ε) ∧ ∀ θ ∈ Θ,
    b * μ * w (F * B).rank ≤ (F * B).hullAt (w.restrict (plane ⁻¹' U)) θ (Λ * μ) ∧
    (F * B * T ^ n).hullAt (w.restrict (plane ⁻¹' U)) θ (μ / ε) ≤
      (F * B * T ^ n).hullAt (w.restrict (plane ⁻¹' U)) θ (n * d * μ) + c * μ * w (F * B * T ^ n).rank

structure IsBlock (B : Samp K P) (U : Set Lattices.Lat) (D D' Λ η ζ : ℝ) : Prop where
  degree : 𝓝 (D * volume.real U + D' * (1 - volume.real U) + ζ) B
  sections : ∃ R, 𝓝 ζ R ∧ HasSection w (R * B) (plane ⁻¹' U) (D / (1 - volume.real U)) ζ ∧ HasSection w (R * B) (plane ⁻¹' Uᶜ) (D' / volume.real U) ζ
  counts : ∃ c, ∀ d > 0, ∀ n > 0, ∀ Θ : Finset ℝ, (∀ θ ∈ Θ, θ ∈ Set.Ioc 0 1) → ∀ ε > 0,
    Counts w 𝓝 plane B U ((1 - η) * D * volume.real U) (Λ * D) ζ c d n Θ ε

def Spanned (B : Samp K P) (ζ : ℝ) : Prop := ∀ h ∈ Set.Ioc 0 1, ∃ R, 𝓝 ζ R ∧ Spans w R B h ζ

end

section
open Points Descent

def turned (ω : LegTurn) (p : ℝ × ℝ) (a b : ℝ) : Multiset Member :=
  .replicate ⌊a / p.1⌋₊ ((skew p.1 p.2).turn ω) + .replicate ⌊b / p.1⌋₊ ((skew p.1 p.2).mirror.turn ω)

theorem turned_eq (ω p a b) : turned ω p a b = (blocksOf p a b).map (·.turn ω) := by simp [turned, blocksOf, blocks]

theorem degree_turned (ω p a b) : Member.degree (turned ω p a b) = Member.degree (blocksOf p a b) := by ext; simp [turned, blocksOf, blocks]

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  (w : Weight Q.P) (plane : Q.P → Lattices.Lat)

def InProduct (b : ℝ) (X : Samp K Q.P) : Prop := ∃ s, Member.degree s 1 ≤ b ∧ (Q.plain s).Iso X

structure HasColumnBlocks : Prop where
  plain (ω) ⦃U⦄ : MeasurableSet U → volume.real U ∈ Set.Ioo 0 1 → ∀ D > 0, ∀ ζ > 0, ∀ᶠ p in late,
    IsBlock w (InProduct Q) plane (Q.plain (turned ω p 0 D)) U D D 1 ζ ζ
  spanned (ω) : ∀ D > 0, ∀ ζ > 0, ∀ᶠ p in late, Spanned w (InProduct Q) (Q.plain (turned ω p 0 D)) ζ
  cell ⦃U⦄ : MeasurableSet U → volume.real U ∈ Set.Ioo 0 1 → ∀ η > 0, ∃ Λ > 0, ∀ D > 0, ∀ ζ > 0, ∃ B,
    IsBlock w (InProduct Q) plane B U D 0 Λ η ζ ∧ Spanned w (InProduct Q) B ζ

end

variable {I P : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (l : Filter I) (w : I → Weight P) (𝓝 : ∀ i, ℝ → Samp (K i) P → Prop)
  (plane : I → P → Lattices.Lat) (B : ∀ i, Samp (K i) P)

structure AreBlocks (U : Set Lattices.Lat) (D D' Λ η ζ : ℝ) : Prop where
  degree : ∀ᶠ i in l, 𝓝 i (D * volume.real U + D' * (1 - volume.real U) + ζ) (B i)
  sections : ∀ᶠ i in l, ∃ R, 𝓝 i ζ R ∧ HasSection (w i) (R * B i) (plane i ⁻¹' U) (D / (1 - volume.real U)) ζ ∧
    HasSection (w i) (R * B i) (plane i ⁻¹' Uᶜ) (D' / volume.real U) ζ
  counts : ∃ c, ∀ d > 0, ∀ n > 0, ∀ Θ : Finset ℝ, (∀ θ ∈ Θ, θ ∈ Set.Ioc 0 1) → ∀ ε > 0, ∀ᶠ i in l,
    Counts (w i) (𝓝 i) (plane i) (B i) U ((1 - η) * D * volume.real U) (Λ * D) ζ c d n Θ ε

def AreSpanned (ζ : ℝ) : Prop := ∀ h ∈ Set.Ioc 0 1, ∀ᶠ i in l, ∃ R, 𝓝 i ζ R ∧ Spans (w i) R (B i) h ζ

end RankTwoForms.Leaf.Near
