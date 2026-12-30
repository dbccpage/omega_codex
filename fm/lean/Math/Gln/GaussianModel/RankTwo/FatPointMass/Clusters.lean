import Gln.GaussianModel.RankTwo.Points.RandomPointsSample
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Lattices Equiv Finset ValuedField Points

inductive IsTerm {α : Type} : ∀ {ι : Type} [Finite ι], (∀ (L : Lin) [Sited L], (α → L.Sub Unit) → L.Sub ι) → Prop
  | copy (g a) : IsTerm fun _ _ Y => perm g (Y a)
  | top {ι : Type} [Finite ι] : IsTerm (ι := ι) fun _ _ _ => ⊤
  | inf {ι : Type} [Finite ι] {X X'} : IsTerm (ι := ι) X → IsTerm X' → IsTerm fun L _ Y => X L Y ⊓ X' L Y
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : IsTerm X → IsTerm fun L _ Y => (X L Y).map f
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : IsTerm X → IsTerm fun L _ Y => (X L Y).comap f

def kernel {L : Lin} [Sited L] {α : Type} [Fintype α] (p : α → Perm Site) (m : α → Member) (Y : Member → L.Sub Unit) : L.Sub Unit :=
  univ.sup fun a => perm (p a) (Y (m a))

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

structure Cluster (C ρ : ℕ) (δ : ℝ) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  [torsionFree : IsAddTorsionFree K.M]
  f : SitedFieldEmbedding S.const.lin K
  Q : Sample S f
  w : Weight Q.P
  generic : Q.IsGeneric w
  v : Q.P → Weight Q.P
  [isMean (y) : (v y).IsMean]
  share {α : Type} [Fintype α] (p : α → Perm Site) (m : α → Member) {θ : ℝ} (J) : (Pairwise fun a b => Disjoint (p a '' S.sites) (p b '' S.sites)) → 0 < θ →
    (w fun y => (v y).share (fun z => redMod θ (kernel p m (Q.value z))) J) = w.share (fun z => redMod θ (kernel p m (Q.value z))) J
  bezout {α : Type} [Fintype α] (p : α → Perm Site) (m : α → Member) {θ t M Λ : ℝ} (N) : (Pairwise fun a b => Disjoint (p a '' S.sites) (p b '' S.sites)) →
    0 < θ → θ ≤ t → ∑ a, (m a).scale 0 ≤ t → 0 < M → C * ρ * t * M ≤ δ ^ C * θ * Λ →
    (w.hull Λ N fun z => redMod θ (kernel p m (Q.value z))) / Λ ≤
      (w fun y => (v y).hull M N fun z => redMod θ (kernel p m (Q.value z))) / M + δ * (1 / 2) ^ Fintype.card α

attribute [instance] Cluster.tensor Cluster.valued Cluster.torsionFree Cluster.isMean

instance {C ρ δ} (c : Cluster S C ρ δ) : c.w.IsMean := c.generic.isMean

structure Clusters (C ρ : ℕ) (δ : ℝ) where
  ν : Weight (Cluster S C ρ δ)
  isMean : ν.IsMean
  loss {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n : ℕ} (i : α → Fin n) (m : α → Member) (f : Mat ι κ) {X} {ω : α → ℝ} {θ : ℝ} :
    IsTerm X → 0 ≤ ω → 0 < θ → (∀ (L : Lin) [World L] (Y : α → L.Sub Unit), (∀ a, Bdl (Y a) ∧ On S.sites (Y a) ∧ rk (Y a) = 1 / 2) →
      ht (X L Y) - ht (X L Y ⊓ ker f) - ht ((X L Y).map f) ≤ ∑ a, ω a * ht (Y a)) →
    (ν fun c => c.w.pow n fun z =>
      letI V := X c.K fun a => c.Q.value (z (i a)) (m a)
      rk (V.map f) - rk ((redMod θ V).map f)) ≤ C * Real.log ρ / (ρ * θ) * ∑ a, ω a * ((m a).size * size (m a).g)
  near (m : Member) {θ η : ℝ} : 0 < θ → (∀ i, θ ≤ η * m.scale i) → m.scale 1 ≤ η * ρ * m.scale 0 → size m.g ^ 2 * δ ≤ η →
    (ν fun c => c.w fun y => c.v y fun z => dist (redMod θ (c.Q.value z m)) (redMod θ (c.Q.value y m))) ^ C ≤ C * η

def HasClusters : Prop := ∃ C, ∀ ρ ≥ 2, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, Nonempty (Clusters S C ρ δ)

end RankTwoForms.Mass
