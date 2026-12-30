import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FlatForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FamilyLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} (Y : X.Over) {r : ℝ} (pos : 0 < r)
  {h : (convex P).Convex}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "𝐡" => Tests.Space.polar h

abbrev two : Native X :=
  ⟨Y.flat.Cᵐᵒᵖ, Bool → Summit.Free.FreeAmbientModule Y pos, (Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Bool → Summit.Free.FreeAmbientModule Y pos)).comp (Diagonal.PartialClassEmbedding.groundFn Y.flat).toRingHom⟩

abbrev into (k : Bool) := LinearMap.single Y.flat.Cᵐᵒᵖ (fun _ => Summit.Free.FreeAmbientModule Y pos) k

abbrev side (k : Bool) : Module.End Y.flat.Cᵐᵒᵖ (Bool → Summit.Free.FreeAmbientModule Y pos) := into Y pos k ∘ₗ .proj k

abbrev free (v : Deg h) (k : Bool) (D : Deg h) : (two Y pos).Sub := (Summit.Free.rows Y pos (D.1 + v.1)).map (into Y pos k)

structure Joins (U E : P → ℝ) (N : ℕ) (ζ : ℝ≥0) (v : Deg h) (Z : Bool → Deg h → (two Y pos).Sub) (Φ : ℝ × ℝ → (two Y pos).Sub) (k : Bool) : Prop where
  le ⦃a : ℝ × ℝ⦄ ⦃D : Deg h⦄ : 0 ≤ a → D.1 = a.1 • U + a.2 • E + (3 * d : ℝ) • h.1 → Z k D ≤ Φ a ∧ (Φ a).map (side Y pos k) ≤ free Y pos v k D
  onto : ∀ n ≤ N, 𝔤 (free Y pos v k ((n + 3 * d : ℝ) • 𝐡)) ((Φ (n, n)).map (side Y pos k)) ≤ ζ
  ker : ∀ t ∈ Set.Icc (0 : ℝ) N, 𝔤 (Φ (t, t) ⊓ (side Y pos k).ker) (Z (!k) ((t + 3 * d) • 𝐡)) ≤ ζ

def IsPulled (f : X₀.Hom X pull) (z : P₀ → ℝ) (s : X.self.Fn) : Prop :=
  ∃ c : ℕ × ℕ → X₀.F, Tendsto (X₀.self.embed <| c ·) iteratedPairUltrafilter (X₀.self.nearby z) ∧ mk₂ (f.change.hom <| c ·) = s

variable (d) in
def HasRegularLatticePairs [NeZero d] (N : ℕ) (w : ℝ) (K : ℝ≥0) : Prop := ∀ ⦃P P₀ ι κ : Type⦄ [Divisors P] [Divisors P₀] [Nonempty P] ⦃d₀⦄ ⦃X : Summit.Model P d⦄ ⦃X₀ : Summit.Model P₀ d₀⦄ ⦃pull U⦄
  ⦃f : X₀.Hom X pull⦄ ⦃l : Filter ι⦄ ⦃L : ι → Compare.Level X pull U⦄ ⦃Y : ι → X.Over⦄ ⦃E : ∀ i, Bool → (Y i).Cx (L i).H⦄ ⦃R⦄ ⦃h : ι → (convex P).Convex⦄
  (dom : ∀ i, (h i).1 ∈ Deg (L i).H) ⦃T : ∀ i, Diagonal.PartialClassEmbedding.Test (X.self.all.axes (h i))⦄ ⦃g : ∀ i, κ → Deg (h i)⦄ ⦃𝔅 : (P → ℝ) → Set X.self.Fn⦄ ⦃ζ s : ℝ≥0⦄, Diagonal.IsLarge U →
  (∀ i, (h i).1 = (L i).p.1 ∧ 0 ≤ (L i).Z.1 ∧ (T i).IsPlain ∧ (T i).γ = (convex P).polar (h i)) → (∀ᶠ i in l, ∀ j, (g i j).1 ∈ (L i).D ∧ 0 ≤ (g i j).1) →
  (∀ᶠ i in l, ∀ e > (0 : ℝ), ∀ s ∈ 𝔅 (e • (L i).Z.1), s ∈ X.self.secs (e • (L i).Z.1) ∧ IsPulled f (e • (L i).z.1) s) →
  (∀ k, Compare.IsSmooth l L w (E · k)) → Compare.Akin f l L w ζ (fun i k => Transport.Frame.rowsOf (E i k)) R → (∀ᶠ i in l, ∀ k, Transport.size (L i).p (E i k) ≤ s) →
  ∀ η > 0, ∃ (m : ℝ≥0) (r : ι → ℝ) (pos : ∀ i, 0 < r i), ∀ᶠ δ in 𝓝[>] 0, ∃ (v : ∀ i, Deg (h i)) (Z : ∀ i, Bool → Deg (h i) → (two (Y i) (pos i)).Sub) (Φ : _),
    Diagonal.IsSlowFamily 𝔅 U l (L · |>.Z.1) h (fun i => two (Y i) (pos i)) N ↑(m + m) Φ ∧ ∀ᶠ i in l, IsConvex (v i).1 ∧ (v i).1 ∈ Set.Icc 0 (h i).1 ∧ ∀ k,
      (two (Y i) (pos i)).Quotient (T i) (g i) N δ m η (K * s) (free (Y i) (pos i) (v i) k) (Z i k) (testOf (T i) ((E i k).obj.chi <| down (dom i) ·)) ∧
      Joins (Y i) (pos i) U (L i).Z.1 N (ζ + η) (v i) (Z i) (Φ i) k

end FormsAsCovers.Summit.Robustness.RegularPairs
