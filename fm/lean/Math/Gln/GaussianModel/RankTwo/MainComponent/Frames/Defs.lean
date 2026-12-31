import Gln.GaussianModel.RankTwo.MainComponent.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance
import Gln.GaussianModel.RankTwo.Points.Cuts.RowFibreFilling
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points

def pair (m : Member × Member) (j k : ℕ) : Multiset Member := .replicate j m.1 + .replicate k m.2

def skewParameterFilter : Filter (ℝ × ℝ) := (𝓝[>] 0).bind fun δ => 𝓝 δ ×ˢ atTop

def skewPairFilter : Filter (Member × Member) := (skewParameterFilter ×ˢ skewParameterFilter).map fun p => (skew p.1.1 p.1.2, (skew p.2.1 p.2.2).mirror)

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {I P : Type}

def _root_.RankTwoForms.Points.Sample.IsPiece (Q : Sample S f) (l : Filter Q.P) (s : Multiset Member) (M : Samp K Q.P) : Prop :=
  ∃ (A B C C' : _) (_ : HasLim A) (_ : HasLim B), sampledSystem₂ ⊤ A = Q.plain s ∧ Tendsto (fun z => dist (B z) (f C ⊓ (A z ⊔ f C'))) l (𝓝 0) ∧
    (sampledSystem₂ (f C) B).Iso M ∧ C' ≤ C

namespace Surface
section
variable (𝓢 : Surface K P) (X : Samp K P)

abbrev ae : Filter P := 𝓢.w.ae ⊔ 𝓢.g.ae

structure Obeys (a b ε : ℝ) : Prop where
  rows {M} : X.Iso M → 𝓢.grids.RowBound M (b + ε)
  columns {M} : X.Iso M → 𝓢.grids.swap.RowBound M (a + ε)
  fills : 𝓢.grids.Fills X (a - ε) (b - ε) ε
  sees : 𝓢.gauss.Sees X (b + ε)

end

variable {Q : Sample S f} (𝓢 : Surface K Q.P) (𝒰 : Ultrafilter I)

structure Piece (s : Multiset Member) (σ : ℝ) (O : Samp K Q.P) : Prop where
  isPiece : Q.IsPiece 𝓢.ae s O
  pos : 0 < σ
  rank (z) : O.rank z = σ * (1 / 2) ^ s.card

def Small (m : Member × Member) (σ η : ℝ) (M : Samp K Q.P) : Prop := ∃ (s σ' O : _) (j k : ℕ), 𝓢.Piece s σ' O ∧ σ ≤ σ' ∧
  (∀ i, Member.degree s i ≤ σ * η) ∧ j * m.1.scale 0 ≤ η ∧ k * m.2.scale 1 ≤ η ∧ (O * Q.plain (pair m j k)).Iso M

structure Slight (m : Member × Member) (ε : ℝ) (M : Samp K Q.P) : Prop where
  fst : m.1.scale 0 ≤ ε
  snd : m.2.scale 1 ≤ ε
  obeys {j k : ℕ} : j * m.1.scale 0 ≤ ε⁻¹ → k * m.2.scale 1 ≤ ε⁻¹ →
    ∀ X ∈ [1, M], 𝓢.Obeys (X * Q.plain (pair m j k)) (k * m.2.scale 1) (j * m.1.scale 0) ε

variable (Q) in
structure Fits (𝓢 : Surface K Q.P) : Prop where
  generic : Q.IsGeneric 𝓢.w
  gauss : Q.IsGeneric 𝓢.g
  separate : Q.Separates 𝓢.w 𝓢.plane
  shallow (s) : (Q.plain s).Steady 𝓢.w
  rows {s t σ O M} : 𝓢.Piece s σ O → (O * Q.plain t).Iso M → 𝓢.grids.RowBound M (Member.degree s 0 / σ + Member.degree t 0)
  sees {s t σ O M} : 𝓢.Piece s σ O → (O * Q.plain t).Iso M → 𝓢.gauss.Sees M (Member.degree s 0 / σ + Member.degree t 0)
  steady {s σ M} : 𝓢.Piece s σ M → ∀ k ≥ 0, ∀ Y ≤ lat M.source, ∃ c, Tendsto (fun z => len Y (twist k (lat M.source) ⊔ sub (M.kernel z))) 𝓢.g.ae (𝓝 c)
  columns (t) : 𝓢.grids.swap.RowBound (Q.plain t) (Member.degree t 1)
  fillsRow_turn (R : ℝ) : ∀ η > 0, ∀ᶠ m in skewParameterFilter, ∀ t (j : ℕ), j * m.1 ≤ R → 𝓢.grids.FillsRow (Q.member ((skew m.1 m.2).turn t) ^ j) (j * m.1) (2 * η) η ∧
    𝓢.grids.swap.FillsRow (Q.member ((skew m.1 m.2).mirror.turn t) ^ j) (j * m.1) (2 * η) η
  slight_turn {ε : ℝ} : 0 < ε → ∃ η > 0, ∀ σ > 0, ∀ᶠ m in skewPairFilter, ∀ t M, 𝓢.Small (m.1.turn t, m.2.turn t) σ η M → 𝓢.Slight (m.1.turn t, m.2.turn t) ε M

variable {𝓢} in
theorem Fits.fillsRow (h : 𝓢.Fits Q) (R : ℝ) : ∀ η > 0, ∀ᶠ m in skewParameterFilter, ∀ j : ℕ, j * m.1 ≤ R → 𝓢.grids.FillsRow (Q.member (skew m.1 m.2) ^ j) (j * m.1) (2 * η) η ∧
    𝓢.grids.swap.FillsRow (Q.member (skew m.1 m.2).mirror ^ j) (j * m.1) (2 * η) η := fun η p =>
  (h.fillsRow_turn R η p).mono fun _ h => by simpa only [Member.turn_zero] using h 0

variable {𝓢} in
theorem Fits.slight (h : 𝓢.Fits Q) {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ σ > 0, ∀ᶠ m in skewPairFilter, ∀ M, 𝓢.Small m σ η M → 𝓢.Slight m ε M :=
  (h.slight_turn p).imp fun _ => .imp_right fun h σ p => (h σ p).mono fun _ h => by simpa only [Member.turn_zero] using h 0

structure Bases (m : I → Member × Member) (M : I → Samp K Q.P) (κ : I → ℝ) : Prop where
  piece (i) : ∃ s σ, 𝓢.Piece s σ (M i)
  pos (i) : 0 < κ i
  slight : ∀ ε > 0, ∀ᶠ i in 𝒰, 𝓢.Slight (m i) ε (M i)
  le_hull : ∀ a > 0, ∀ b > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ j k : ℕ, k * (m i).2.scale 1 ≤ a ∧ j * (m i).1.scale 0 ≤ b ∧
    let X := M i * Q.plain (pair (m i) j k)
    (a * b - ε) * (κ i * 𝓢.w X.rank) ≤ X.hullAt 𝓢.w ε (a * b * κ i)
  hull_le : ∀ a > 0, ∀ b > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ j k : ℕ, a ≤ k * (m i).2.scale 1 ∧ b ≤ j * (m i).1.scale 0 ∧
    let X := M i * Q.plain (pair (m i) j k)
    X.hull 𝓢.w (ε⁻¹ * κ i) ≤ (a * b + ε) * (κ i * 𝓢.w X.rank)
  absorbs : ∃ D : Set Member, Dense D ∧ ∀ s : Multiset Member, (∀ u ∈ s, u ∈ D) → ∀ ε > 0, ∃ C, ∀ a ≥ C, ∀ b ≥ C, ∀ᶠ i in 𝒰,
    ∃ j k : ℕ, a ≤ k * (m i).2.scale 1 ∧ b ≤ j * (m i).1.scale 0 ∧
      let X := M i * Q.plain (pair (m i) j k + s)
      X.hull 𝓢.w (a * b / ε * κ i) ≤ a * b * (1 + ε) * (κ i * 𝓢.w X.rank)

end Surface
end RankTwoForms.Component
