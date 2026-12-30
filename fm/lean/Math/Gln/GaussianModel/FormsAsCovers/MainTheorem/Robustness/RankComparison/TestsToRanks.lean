import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.TwistDecreasesRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.QuotientsToComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SmallSubmodules

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open scoped NNReal

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ}

variable {o K n : ℕ} {m : Mover X} {θ : Twister X} {η x c ζ s r : ℝ}

variable (o K n m θ η x c ζ s r) in
def Compared {L : Level X pull U} {𝕋 : EvenSiteBaseChange X.self} {V : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {φ : X.self.all.Alg L.H →+* Module.End 𝕋.base.Cᵐᵒᵖ V} (G : Sub (X.self.all.deg L.H) φ)
    [∀ S, HasLengths (G.mod S)] (N : Bool → Sub (X.self.all.deg L.H) φ) (t : Test L.H) : Prop := ∃ (J : Sub (X.self.all.deg L.H) φ) (T : Twister X → Built L 𝕋),
  (∀ j ∈ Set.Icc 1 n, ∀ k, (∀ S ∈ [N k, J ⊔ N k], len ((G.sp S).obj (j • L.p)) ≤ s) ∧ Rk (J.row (j • L.p)) ((N k).row (j • L.p)) ≤ .ofReal ζ) ∧
    (∀ θ, (T θ).ComplexesOfQuotients η x c o K fun k => spaces ((m.turn θ).obj (G.mod (J ⊔ N k)))) ∧ letI v k := Transport.value t ((tw _ _ (-((2 * d + 3) • L.p))).obj ((T θ).Q k)); |v true - v false| ≤ r

theorem eventually_tame (y : ℝ) {ε} (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioc 0 1 ∧ y * θ ^ (1 : ℝ) ≤ ε :=
  .and (Ioc_mem_nhdsGT one_pos) (((Products.Rough.tendsto_rpow (by simp) y).mono_left nhdsWithin_le_nhds).eventually_le_const p)

variable {𝒰 : Ultrafilter ι} {L : ι → Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {C₀ : ℝ}

variable (𝒰 L 𝕋 C₀ o K) in
structure TestRanks (t : ∀ i, Test (L i).H) where
  ρ : Bool → (∀ i, (own (Exact.ample_level (L i) (𝕋 i).base.flat) (kind _ _ (L i).D)).Mod) → ℝ
  rank (b : Bool) : Ranks.IsRank 𝒰 K (ρ b)
  reads (b : Bool) : ModuleRankFunction.Reads (𝕋 := 𝕋) (H := (L · |>.H)) ⟨fun i => Exact.ample_level (L i) _, fun i => kind _ _ (L i).D, K, ρ b, rank b, fun _ => rfl⟩ C₀ o
    (fun i => Exact.frame _ (Exact.ample_level (L i) _)) (cond b t (-t))

variable {t : ∀ i, Test (L i).H} (μ : TestRanks o K 𝒰 L 𝕋 C₀ t)

abbrev TestRanks.meter (b : Bool) : ModuleRankFunction 𝒰 (fun i => (𝕋 i).base.flat) (L · |>.H) := ⟨fun i => Exact.ample_level (L i) _, fun i => kind _ _ (L i).D, K, μ.ρ b, μ.rank b, fun _ => rfl⟩

variable (d K c) in
def rankComparisonConstantCost : ℝ := (10 * K ^ 2 + 2 * reward d K) * 2 + (2 * K ^ 2 + K) * (3 * c) + 1

variable {z : Fin (d + 1) → ℂ} (sharp : ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : IsAmple (Y.all.rich H) k), IsSharp (Y.all.rich H) k C₀ z (Exact.frame Y am))
  (pos : 0 < η)
include sharp pos

set_option maxHeartbeats 600000 in
theorem TestRanks.near {T : ∀ i, Built (L i) (𝕋 i)} {W : ∀ i, Bool → GrMod (X.self.all.deg (L i).H) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ)}
    (all : ∀ᶠ i : ι in 𝒰, (T i).ComplexesOfQuotients η x c o K (W i)) (k)
    (old : ∀ᶠ i : ι in 𝒰, ∀ j ≤ last d K, len ((W i k).obj ((j + 1 + (d + 1)) • (L i).p)) ≤ s) (b) :
    ∀ᶠ i : ι in 𝒰, |(μ.meter b).final (W · k) - Transport.value (cond b t (-t) i) ((tw _ _ (-((2 * d + 3) • (L i).p))).obj ((T i).Q k))| ≤ rankComparisonConstantCost d K c * η := by
  refine (ModuleRankFunction.final_near (μ.meter b) (μ.reads b) (E := (T · |>.E)) (S := (T · |>.S k)) (Q := (T · |>.Q k)) (M := (W · k)) (m := s) (η := 2 * η) (e := 3 * (c * η))
    (fun ε p => (eventually_tame (2 * (2 * ((d + 1) * cost d o) * c) * x) p).mono fun y l => all.mono fun i o => ⟨o.has k, (Exact.gaugeOf_le (o.below k) (L i).ample.nef l.1).trans
      ((mul_le_mul_of_nonneg_left (o.tame y l.1) (mul_nonneg zero_le_two (o.below k).nonneg)).trans ((mul_assoc ..).ge.trans l.2))⟩) pos
    ((all.and old).mono fun i ⟨o, l⟩ => ⟨o.linked k, o.close k, isProbe_of_isFine_of_isPart (sharp ..) o.fine.2 (let ⟨⟨_, t, p⟩, q⟩ := o.quot k; ⟨.quot .base t p.2, q⟩),
      fun j p => by rw [← add_smul, ← add_smul]; exact l j p⟩)).mono fun _ l => l.trans_eq ?_
  dsimp only [rankComparisonConstantCost]; ring

set_option maxHeartbeats 800000 in
theorem TestRanks.compare {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)] {φ : ∀ i, X.self.all.Alg (L i).H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)}
    {G : ∀ i, Sub (X.self.all.deg (L i).H) (φ i)} [∀ i S, HasLengths ((G i).mod S)] {N : ∀ i, Bool → Sub (X.self.all.deg (L i).H) (φ i)} (fin : ∀ i, (G i).IsFinite) (nn : 0 ≤ ζ)
    (large : last d K + (3 * K ^ 2 + 4 * reward d K) + 1 + (d + 1) ≤ n) (h : ∀ᶠ i : ι in 𝒰, Compared o K n m θ η x c ζ s r (G i) (N i) (t i)) (b) :
    letI σ k := (μ.meter b).final fun i => m.turn.moved.obj ((G i).sp (N i k))
    |σ true - σ false| ≤ r + 2 * (3 * (rankComparisonConstantCost d K c * η) + n * (n * ζ)) := by
  have _ i : Nonempty (Sub (X.self.all.deg (L i).H) (φ i)) := ⟨G i⟩
  obtain ⟨J, h⟩ := Filter.skolem.1 h
  obtain ⟨T, h⟩ := Filter.skolem.1 h
  have rank (b) := (μ.meter b).isRank_final (L · |>.ample) (fun i => kind _ (L i).H ∅) large
  have sp (i S) : (G i).sp S = spaces ((G i).mod S) := (fin i).sp_eq _
  have fit (k) {S : ∀ i, _} (o : ∀ i, S i ∈ [N i k, J i ⊔ N i k]) : Ranks.IsFit 𝒰 (L := fun i => stage (𝕋 i) (L i).ample (kind _ (L i).H ∅)) n fun i => (G i).sp (S i) :=
    ⟨s, h.mono fun i h j l => ⟨(h.1 j (Finset.mem_Icc.1 l) k).1 _ (o i), nofun⟩⟩
  choose f drop using fun k i => exists_drop (fin i) (N i k) (J i)
  have first (k) := (m.turn.isRank (rank b) fun _ => rfl).near (η := n * ζ) (f k) (fit k (by simp)) (fit k (by simp))
    (h.mono fun i h => (Finset.sum_le_card_nsmul _ _ ζ fun j l => drop k i nn (h.1 j (Finset.mem_Icc.1 l) k).2).trans_eq (by simp))
  have second (k) : ∀ᶠ i : ι in 𝒰, |(μ.meter b).final (fun i => m.turn.moved.obj ((G i).sp (J i ⊔ N i k))) -
      cond b 1 (-1) * Transport.value (t i) ((tw _ _ (-((2 * d + 3) • (L i).p))).obj ((T i θ).Q k))| ≤ 3 * (rankComparisonConstantCost d K c * η) := by
    have near (θ) := μ.near (s := s) sharp pos (h.mono fun _ h => h.2.1 θ) k (h.mono fun i h j l => by
      rw [Mover.len_obj, ← len_spaces, ← sp]; exact (h.1 _ ⟨by omega, by omega⟩ k).1 _ (by simp))
    have turn (b) := rank_turn m θ (rank b) (M := fun i => (G i).mod (J i ⊔ N i k)) (by simpa only [sp] using fit k (S := fun i => J i ⊔ N i k) (by simp))
    filter_upwards [near θ true, near θ false, near (.even X) true, near (.even X) false] with i h₁ h₂ h₃ h₄
    cases b <;> simp only [sp, abs_le, cond, Transport.value, Pi.neg_apply, LinearMap.neg_apply] at h₁ h₂ h₃ h₄ ⊢ <;>
      constructor <;> linarith only [h₁, h₂, h₃, h₄, turn true, turn false]
  obtain ⟨i, ⟨-, -, main⟩, p, q⟩ := (h.and ((second true).and (second false))).exists
  have u := first true; have v := first false
  cases b <;> simp only [abs_le, cond] at main p q u v ⊢ <;> constructor <;> linarith only [main, p, q, u, v]

end FormsAsCovers.Summit.Robustness.Compare
