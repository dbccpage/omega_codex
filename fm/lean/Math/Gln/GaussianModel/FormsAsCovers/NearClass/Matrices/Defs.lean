import Gln.GaussianModel.AllRanks.Variety.AmbientSpace

namespace FormsAsCovers.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety

structure Cells (K F G : Type) [OpField K] [OpField F] where
  ι : Type
  thin : Filter ι
  [neBot : thin.NeBot]
  S : Set Site
  countable : S.Countable
  g : 𝔖
  mul_self : g * g = 1
  disjoint : Disjoint S (g '' S)
  fix : ∀ t ∉ S ∪ g '' S, g t = t
  top : G
  V : G → K
  p : ι → K
  e : ι → F
  lies_V (v) : Lies S (V v)
  lies_p (i) : Lies S (p i)
  lies_e (i) : Lies S (e i)
  idem_V (v) : V v * V v = V v
  idem_p (i) : p i * p i = p i

attribute [instance] Cells.neBot

namespace Cells
variable {K F G : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup G] [PartialOrder G] (C : Cells K F G)

def Small (η : ℝ) (x : C.ι → F) : Prop := ∃ z : K, ‖z‖ ≤ η ∧ ∀ᶠ i in C.thin, ∃ y, ‖x i - y * emb K F z‖ ≤ η * ‖C.p i‖

structure Acts (η : ℝ) (s : F) (γ : K) (d : G) : Prop where
  nonneg : 0 ≤ d
  lies : Lies (C.S ∪ C.g '' C.S)ᶜ s
  lies' : Lies (C.g '' C.S)ᶜ γ
  deg {w} : 0 ≤ w → w + d ≤ C.top → ‖(1 - C.V (w + d)) * γ * C.V w‖ ≤ η
  near {w} : 0 ≤ w → w + d ≤ C.top → C.Small η fun i => (C.e i * emb K F γ - s * C.e i) * emb K F (C.V w)

def pairs (v w : G) : K := C.g • C.V v * C.V w

structure Swaps (i : C.ι) (η : ℝ) (m θ : K) (v w : G) : Prop where
  deg : ‖(1 - C.V (v + w)) * m * C.pairs v w‖ ≤ η * ‖C.p i‖
  acts : C.Small (η * ‖C.p i‖) fun k => (C.e k * emb K F m - C.g • C.e i * C.e k) * emb K F (C.pairs v w)
  symm : ‖(θ * m - C.g • m) * C.pairs v w‖ ≤ η * ‖C.p i‖

structure Symmetric : Prop where
  target (i) : emb K F (C.p i) * C.e i = C.e i
  pos : ∀ᶠ i in C.thin, 0 < ‖C.p i‖
  nonneg {v} : C.V v ≠ 0 → 0 ≤ v
  narrow {u η} : C.V u ≠ 0 → 0 < η → ∃ t w, t + w = u ∧ C.V t ≠ 0 ∧ 0 ≤ w ∧ ‖C.V u‖ ≤ ‖C.V w‖ + η
  faithful {z : K} {c : ℝ} : 0 ≤ c → (∀ᶠ i in C.thin, ‖C.e i * emb K F z‖ ≤ c * ‖C.p i‖) → ‖z‖ ≤ c
  sample {t η} : C.V t ≠ 0 → 0 < η → ∀ᶠ i in C.thin, ∃ c : K, (1 - η) * ‖C.p i‖ ≤ ‖C.e i * emb K F (C.V t * c * C.p i)‖
  swaps (D : Finset (G × G)) {η} : (∀ q ∈ D, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ C.top) → 0 < η →
    ∀ᶠ i in C.thin, ∃ m θ, C.g • C.p i * m = m ∧ ∀ q ∈ D, C.Swaps i η m θ q.1 q.2

def ShareGeRelativeRank : Prop := ∀ t, ∀ η > 0, ∀ᶠ i in C.thin, ∀ z : K, (‖C.V t * z‖ - η) * ‖C.p i‖ ≤ ‖C.V t‖ * ‖C.e i * emb K F (C.V t * z)‖

end Cells
end FormsAsCovers.Near
