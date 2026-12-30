import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.LowerBound

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {R : Room L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} (t : AffinoidFractionData b R A Y) (Q : Problem K (m + 1) G) {c : Rim}

def level (w : ℝ) (β : Rim →₀ ℝ) (a : ℝ) (z : Pt (m + 1)) : ℝ := low z (pole m w) + baseWeightValuation z.base β + a

variable (c) in
def generic : Filter (Roots ℂ_[ℓ]) := ⨅ x, 𝓟 {y | ‖y - x‖₊ = c.size x}

def mean (X : L.Listing (gauss m) {c}) (h : ∀ j, X.piece j ⊆ Y) (S : L.Fun) (θ : ℝ) : ℝ :=
  ∑ j, X.share (X.leaves j) * ((t.fractionData.cell ((X.point j).1, ⟨_, h j (X.point_mem j).2⟩)).read S).len θ / (R.cut.rank * t.fractionData.rank)

structure Solution (ψ : Pt (m + 1) → ℝ) (S : L.Fun) : Prop extends Ripe A (coords m) t.quality ψ S where
  off : S.On (Q.free ∪ R.far)ᶜ
  cut : L.left R.cut S = S
  new : L.left Q.new S = S

def JetColengthLeCost (ψ : Pt (m + 1) → ℝ) (S : L.Fun) (U : Set (Pt (m + 1))) (C N θ M : ℝ) : Prop := ∀ x : G × Y, x.1 ∈ b.home → x.2.1 ∈ U → ∀ Λ ∈ Q.inst C ((N + 1) * θ) x.1 x.2,
  pair Q.new Λ ((N + 1) * θ) (N * θ - ψ x.2) (R.cut * (t.fractionData.cell x).jets) ((t.fractionData.cell x).read S) ≤ R.cut.rank * t.fractionData.rank * M

variable (R) in
def Roomy : Prop := ∃ T ⊆ R.all, R.cells ⊆ T ∧ R.cut.On T ∧ (R.all \ T).Infinite

variable (b A) in
def HoldsForStageData (p : ∀ {R Y}, AffinoidFractionData b R A Y → Prop) : Prop := ∃ r > 0, ∀ᶠ k in atTop, ∀ Y ⊇ region A (coords m) k, Interior A (coords m) Y →
  ∀ R : Room L, Roomy R → R.cut.rank ≤ r → Disjoint Q.sites (R.all ∪ R.far) → ∀ᶠ t in affinoidFractionFilter b R A Y, p t

variable (Y) in
def stocked (s : Stock L b.home) (c : Rim) : Filter {X : L.Listing (gauss m) {c} // ∀ j, X.piece j ⊆ Y} :=
  comap Subtype.val (lists L {c} ⊓ 𝓟 {X | X.unit = s.unit ∧ ∀ j, X.leaves j ⊆ b.home})

end SteinbergForms.Filling.Chow
