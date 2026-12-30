import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex
import Gln.GaussianModel.SteinbergForms.Variety.GroundFields

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K)

variable (n) in
def wt : ℝ →ₗ[ℝ] Filling.Divisor n := .toSpanSingleton ℝ _ (.std n 1)

structure NearUnit (t η : ℝ) (a : Y.Pt → Bop K) : Prop where
  integral : Y.gauss.Integral (wt n t) a
  le : 1 - η ≤ Y.gauss.length 0 1 a

structure Kernels where
  Cell : Type
  thin : Filter Cell
  [neBot : thin.NeBot]
  ν : Cell → ℝ
  Z : Y.Pt → Cell → ∀ t, K.Sub (Fin (Y.dim (wt n t)))
  pos : ∀ᶠ ψ in thin, 0 < ν ψ
  on (y ψ t) : On Y.sites (Z y ψ t)
  le (y ψ t) : Z y ψ t ≤ Y.frame (wt n t)
  stable (y ψ) {s t a} : 0 < s → s ≤ t → Y.Acts (wt n s) (wt n t) a → (Y.act (wt n s) (wt n t) a).image (Z y ψ s) ≤ Z y ψ t
  exc_le {t} : 0 < t → ∀ᶠ ψ in thin, ∀ y, exc (Y.frame (wt n t)) (Z y ψ t) ≤ ν ψ

namespace Kernels

attribute [instance] neBot

variable {Y} (𝒦 : Kernels Y)

def Atom (g m : ℝ) : Prop := ∃ 𝓕 ≤ 𝒦.thin, 𝓕.NeBot ∧ ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ∃ η > 0, ∀ a, NearUnit Y (t - s) η a → Off Y.sites a → ∀ᶠ ψ in 𝓕,
  Y.gauss.mean.prob {y | len ((Y.act (wt n s) (wt n t) a).act (lat (Y.frame (wt n s)))) (twist 1 (lat (Y.frame (wt n t))) ⊔ sub (𝒦.Z y ψ t)) < g * 𝒦.ν ψ} ≤ m

def Values (v : Y.Vertex) (funs : Set (Y.Pt → K.Sub (Unit ⊕ Unit))) : Prop := ∀ (J : Type) [Fintype J] ⦃s t ε : ℝ⦄, 0 < s → s < t → 0 < ε → ∃ δ > 0, ∀ f a : J → Y.Pt → Bop K,
  (∀ j, Off Y.sites (f j) ∧ ∃ F ∈ funs, (∀ y, On Y.sitesᶜ (F y)) ∧ (v.mean fun y => dist (Bop.val (f j y)).graph (F y)) ≤ δ) →
    (∀ j, Y.Acts (wt n s) (wt n t) (a j)) → v.rank (∑ j, f j * a j) ≤ δ →
      ∀ᶠ ψ in 𝒦.thin, (v.mean fun y => exc (Y.act (wt n s) (wt n t) (∑ j, (fun _ => f j y) * a j)).range (𝒦.Z y ψ t)) ≤ ε * 𝒦.ν ψ

structure Over {G : DimGroup} {P : Type} [MulAction G P] {S : Variety K G P} (F : S.Ground) (φ : Y.Pt → P) : Prop where
  exc_eq {t} : 0 < t → ∀ᶠ ψ in 𝒦.thin, ∀ᶠ y in Y.gauss.mean.ae, exc (Y.frame (wt n t)) (𝒦.Z y ψ t) = 𝒦.ν ψ
  diagonal {Q} : Q ∈ F.frames → Disjoint Q.sites Y.sites → ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, ∀ᶠ ψ in 𝒦.thin, ∃ Δ ≤ Y.frame (wt n t) ⊓ Q.space.pow _,
    On (Q.sites ∪ Y.sites) Δ ∧ exc (Y.frame (wt n t) ⊓ Q.space.pow _) Δ ≤ (1 + ε) * 𝒦.ν ψ * rk Q.space ∧
      ∀ᶠ β in G.thin, ∀ᶠ y in Y.gauss.mean.ae, Δ ≤ Y.frame (wt n t) ⊓ (Q.K (φ y) β).pow _ ⊔ 𝒦.Z y ψ t ⊓ Q.space.pow _

end Kernels

end SteinbergForms.Tame
