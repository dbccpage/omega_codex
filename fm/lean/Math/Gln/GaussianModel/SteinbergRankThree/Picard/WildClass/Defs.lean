import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.JetDecomposition

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass Stars Filter Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] [Fintype ι]

def count (R : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Profile G) (N : ι → Ω.Sub Unit) : ℝ :=
  exc (R.space ⊓ univ.inf N) (starRelations₂ R L α) / (R.unit * jets L α)

def expected (c : ℝ) (k : G → ℝ) (r : ℝ) (s : ι → ℤˣ) (u : ι → G) : ℝ :=
  (r + Fintype.card ι * c) ^ 2 - ∑ i, ∑ j, (s i : ℤ) * (s j : ℤ) * k (u i * (u j)⁻¹)

variable (Ω G P) in
structure Pair where
  T : Frame Ω G P
  N : ℤˣ → Ω.Sub Unit
  sites : Set Site
  countable : sites.Countable
  subset : T.sites ⊆ sites
  le (s) : N s ≤ T.space
  on_N (s) : On sites (N s)

namespace Pair

variable (A : Pair Ω G P)

structure Apart (R : Frame Ω G P) (g : ι → Equiv.Perm Site) : Prop where
  root (i) : Disjoint R.sites (g i '' A.sites)
  leaves : Pairwise fun i j => Disjoint (g i '' A.sites) (g j '' A.sites)

def counts (frames : Set (Frame Ω G P)) (r : ℝ) (s : ι → ℤˣ) (u : ι → G) (α : ι → Profile G) : Set ℝ := {x | ∃ R ∈ frames, ∃ g, R.width = r ∧
  A.Apart R g ∧ (∑ e : ℤˣ, count R (fun i => (A.T.translate (u i)).move (g i)) α fun i => perm (g i) (A.N (e * s i))) / 2 = x}

end Pair

def Expects (c : ℝ) (k : G → ℝ) (Q : ∀ (ι : Type) [Fintype ι], ℝ → (ι → ℤˣ) → (ι → G) → (ι → Profile G) → Set ℝ → Prop) : Prop :=
  ∀ U : Finset G, ∀ ε > 0, ∃ t ∈ thin G, ∀ (ι : Type) [Fintype ι] (r : ℝ) (s u α), Fintype.card ι < r → (∀ i, u i ∈ U ∧ α i ∈ t) →
    Q ι r s u α (Metric.closedBall (expected c k r s u) (ε * r ^ 2))

def Exact {S : Surface Ω G P} (F : S.Ground) (k : G → ℝ) : Prop := ∃ (A : Pair Ω G P) (c : ℝ), A.T ∈ F.frames ∧ (∀ s, F.const (A.N s)) ∧
  Expects c k fun _ _ r s u α I => ∃ x ∈ A.counts F.frames r s u α, x ∈ I

def WideFramesNearlyContain (frames : Set (Frame Ω G P)) (k : G → ℝ) : Prop := ∃ (A : Frame Ω G P → Pair Ω G P) (c : ℝ), ∃ w > 0, (∀ T, (A T).T = T) ∧
  Expects c k fun _ _ r s u α I => ∀ᶠ t : ℝ in atTop, ∀ T ∈ frames, T.width = t * w → ∀ x ∈ (A T).counts frames (t * r) s u (t • α ·), x / t ^ 2 ∈ I

end SteinbergRankThree.Picard.Wild
