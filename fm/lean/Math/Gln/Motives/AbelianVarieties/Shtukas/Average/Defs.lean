import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open scoped ENNReal

class TameFlagLaws : Prop where
  Index_tame_of_inCap : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {b : ℝ}, (∀ᶠ i in I.𝒰, (y i ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))))) → I.Tame y
  Index_tame_zero : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)], I.Tame fun i => (0 : GaussianFoundations.Flag (L i))
  Tame_add₄ : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)}, I.Tame y → I.Tame z → I.Tame fun i => (y i + z i : GaussianFoundations.Flag _)
  Index_Tame_dil : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {t : I → ℝ} {B : ℝ}, I.Tame y → (∀ᶠ i in I.𝒰, t i ≤ B) → I.Tame fun i => ((t i : ℝ) • y i)
  Index_Tame_push : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {L' : I → Type} [∀ i, CompleteLattice (L' i)] [∀ i, GaussianFoundations.RankLattice (L' i)] [∀ i, CompleteSpace (L' i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {f : ∀ i, GaussianFoundations.Flag.Map (L i) (L' i)},
    I.Tame y → (∀ i, (f i).IsSpec) → I.Tame fun i => GaussianFoundations.Flag.map (y i) (f i)
  Index_tame_of_approx : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)},
    (∀ ε > 0, ∃ z, I.Tame z ∧ ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) → I.Tame y
  Index_Tame_dist_of_d1 : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)}, I.Tame y → I.Tame z →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, dist₁ (y i) (z i) ≤ δ * √(I.U i) → dist (y i) (z i) ≤ ε * √(I.U i)
  Index_Tame_move : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} {y : ∀ i, (S i).Flag (Ω i)},
    I.Tame y → ∀ e : ∀ i, Ω i ≃ Ω' i, I.Tame fun i => (S i).move (e i) (y i)
  Index_Tame_oplus : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
    {y : ∀ i, (S i).Flag (Ω i)} {z : ∀ i, (S i).Flag (Ω' i)}, I.Tame y → I.Tame z → I.Tame fun i => (S i).oplus (y i) (z i)
  Index_Tame_along : ∀ {I : Index} {S : I → System} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, (S i).Flag (X i)}, I.Tame y → ∀ j : ∀ i, X i →+ X' i, I.Tame fun i => (S i).along (j i) (y i)
  Index_tame_chart : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {ι : I → Type} [∀ i, Finite (ι i)]
    {q : ∀ i, ι i → Setoid (Ω i)} {c : ∀ i, ι i → ℝ} {B : ℝ}, (∀ᶠ i in I.𝒰, IsChart (q i)) →
    (∀ᶠ i in I.𝒰, ‖(S i).chart (q i) (c i)‖ ^ 2 ≤ B * I.U i) → I.Tame fun i => (S i).chart (q i) (c i)

section
variable [TameFlagLaws]

theorem Index.tame_of_inCap : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {b : ℝ}, (∀ᶠ i in I.𝒰, (y i ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))))) → I.Tame y :=
  @TameFlagLaws.Index_tame_of_inCap _

theorem Index.tame_zero : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)], I.Tame fun i => (0 : GaussianFoundations.Flag (L i)) :=
  @TameFlagLaws.Index_tame_zero _

theorem Index.Tame.tame_add₃ : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)}, I.Tame y → I.Tame z → I.Tame fun i => (y i + z i) :=
  @TameFlagLaws.Tame_add₄ _

theorem Index.Tame.dil : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {t : I → ℝ} {B : ℝ}, I.Tame y → (∀ᶠ i in I.𝒰, t i ≤ B) → I.Tame fun i => ((t i : ℝ) • y i) :=
  @TameFlagLaws.Index_Tame_dil _

theorem Index.Tame.push : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {L' : I → Type} [∀ i, CompleteLattice (L' i)] [∀ i, GaussianFoundations.RankLattice (L' i)] [∀ i, CompleteSpace (L' i)] {y : ∀ i, GaussianFoundations.Flag (L i)} {f : ∀ i, GaussianFoundations.Flag.Map (L i) (L' i)},
    I.Tame y → (∀ i, (f i).IsSpec) → I.Tame fun i => GaussianFoundations.Flag.map (y i) (f i) :=
  @TameFlagLaws.Index_Tame_push _

theorem Index.tame_of_approx : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)},
    (∀ ε > 0, ∃ z, I.Tame z ∧ ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) → I.Tame y :=
  @TameFlagLaws.Index_tame_of_approx _

theorem Index.Tame.dist_of_d1 : ∀ {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)}, I.Tame y → I.Tame z →
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in I.𝒰, dist₁ (y i) (z i) ≤ δ * √(I.U i) → dist (y i) (z i) ≤ ε * √(I.U i) :=
  @TameFlagLaws.Index_Tame_dist_of_d1 _

theorem Index.Tame.move : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} {y : ∀ i, (S i).Flag (Ω i)},
    I.Tame y → ∀ e : ∀ i, Ω i ≃ Ω' i, I.Tame fun i => (S i).move (e i) (y i) :=
  @TameFlagLaws.Index_Tame_move _

theorem Index.Tame.oplus : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
    {y : ∀ i, (S i).Flag (Ω i)} {z : ∀ i, (S i).Flag (Ω' i)}, I.Tame y → I.Tame z → I.Tame fun i => (S i).oplus (y i) (z i) :=
  @TameFlagLaws.Index_Tame_oplus _

theorem Index.Tame.along : ∀ {I : Index} {S : I → System} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, (S i).Flag (X i)}, I.Tame y → ∀ j : ∀ i, X i →+ X' i, I.Tame fun i => (S i).along (j i) (y i) :=
  @TameFlagLaws.Index_Tame_along _

theorem Index.tame_chart : ∀ {I : Index} {S : I → System} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {ι : I → Type} [∀ i, Finite (ι i)]
    {q : ∀ i, ι i → Setoid (Ω i)} {c : ∀ i, ι i → ℝ} {B : ℝ}, (∀ᶠ i in I.𝒰, IsChart (q i)) →
    (∀ᶠ i in I.𝒰, ‖(S i).chart (q i) (c i)‖ ^ 2 ≤ B * I.U i) → I.Tame fun i => (S i).chart (q i) (c i) :=
  @TameFlagLaws.Index_tame_chart _

end

class HeightAverageLaws : Prop extends TameFlagLaws where
  Flag_height_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω], W.height (0 : W.Flag Ω) = 0
  Flag_height_eq_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω), W.height y = 0 ↔ ∀ t, W.ht (Ω := Ω) (y t) = 0
  Flag_height_chart : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {ι : Type} [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ), IsChart q → W.height (W.chart q c) = 0
  Flag_height_whole : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (b : ℝ), W.height (W.whole Ω b) = 0
  Flag_height_quotient : ∀ (W : HeightedPlaceSystem) {X : Type} [AddCommGroup X] [Finite X] (D : AddSubgroup X), W.height (W.quot D) = 0
  Flag_height_transport : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} (e : Ω ≃ Ω') (y : W.Flag Ω), W.height (W.move e y) = W.height y
  Flag_height_along : ∀ (W : HeightedPlaceSystem) {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') (y : W.Flag X),
    W.height (W.along j y) ≤ W.height y
  Flag_height_smul : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (t : ℝ) (y : W.Flag Ω), W.height ((t : ℝ) • y) = .ofReal t * W.height y
  Flag_height_shift : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (t : ℝ), W.height (GaussianFoundations.Flag.shift y t) = W.height y
  Flag_height_clip_le : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (a b : ℝ), W.height (clip y a b) ≤ W.height y
  Flag_height_submodular : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω), W.height (y ⊓ z) + W.height (y ⊔ z) ≤ W.height y + W.height z
  Flag_height_add_le : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω), W.height (y + z) ≤ W.height y + W.height z
  Flag_height_directSum : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] (y : W.Flag Ω) (z : W.Flag Ω'),
    W.height (W.oplus y z) ≤ W.height y + W.height z
  Flag_height_lowerSemicontinuous : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω], LowerSemicontinuous (W.height : W.Flag Ω → _)
  Flag_exists_finite_approx : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y : W.Flag Ω} {a b ε : ℝ}, (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → 0 < ε →
    ∃ z : W.Flag Ω, (z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) ∧ (Set.range (⇑z)).Finite ∧ (∀ t, W.ht (Ω := Ω) (z t) ≠ ∞) ∧
      W.height z ≠ ∞ ∧ W.height z ≤ W.height y ∧ dist y z ≤ ε
  Flag_antitone_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Antitone fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)
  Flag_monotone_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Monotone fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)
  Flag_monotone_distOne : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Monotone fun Δ => dist₁ ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)
  Flag_tendsto_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Tendsto (fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (dist ((W.red ω 0).flag y) ((W.red ω 0).flag z)))
  Flag_tendsto_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Tendsto (fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (GaussianFoundations.Flag.pair ((W.red ω 0).flag y) ((W.red ω 0).flag z)))
  Flag_measurable_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z)
  Flag_measurable_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => dist ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z)
  Flag_measurable_distOne : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => dist₁ ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z)
  Flag_pair_neutral : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {y z : W.Flag Ω},
    W.height y = 0 → W.height z = 0 → GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) = GaussianFoundations.Flag.pair y z
  Flag_liouville_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : W.Flag Ω} {a b a' b' : ℝ} {Δ : W.Place → ℝ},
    (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → (z ∈ Set.Icc (GaussianFoundations.Flag.const a') (GaussianFoundations.Flag.const b')) → Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) - GaussianFoundations.Flag.pair y z)) ≤
      .ofReal (b' - a') * W.height y + .ofReal (b - a) * W.height z
  Flag_average_transport : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {Ω' : Type} (e : Ω ≃ Ω'), w.Marks C →
    W.avg w s (fun v => W.move e (C v)) = W.move e (W.avg w s C)
  Flag_average_mono : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → C v ≤ C' v) → W.avg w s C ≤ W.avg w s C'
  Flag_len_average : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C →
    GaussianFoundations.Flag.mean (W.avg w s C) = ∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law
  Flag_average_shift : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {c : AlgebraicPrime → ℝ}, 0 < s → w.Marks C → w.Marks c →
    W.avg w s (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (W.avg w s C) (∫ v, c v ∂w.law)
  Flag_average_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ}, W.avg w s (fun _ => (0 : W.Flag Ω)) = 0
  Flag_average_mem_interval : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {a b : ℝ}, 0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))) → (W.avg w s C ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))
  Flag_posPart_average : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} (t : ℝ), 0 < s → w.Marks C → w.Marks C' →
    GaussianFoundations.Flag.excess (W.avg w s C') (W.avg w s C) t ≤ ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t ∂w.law
  Flag_distOne_average : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w.Marks C' →
    dist₁ (W.avg w s C) (W.avg w s C') ≤ ∫ v, dist₁ (C v) (C' v) ∂w.law
  Flag_dist_average_sq : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w.Marks C' →
    dist (W.avg w s C) (W.avg w s C') ^ 2 ≤ ∫ v, dist (C v) (C' v) ^ 2 ∂w.law
  Flag_dist_average_le : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {B : ℝ}, 0 < s → w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → dist (C v) (C' v) ≤ B) → dist (W.avg w s C) (W.avg w s C') ≤ B
  Flag_average_directSum : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {w : Weight} {s : ℝ}
    {C : AlgebraicPrime → W.Flag Ω} {C' : AlgebraicPrime → W.Flag Ω'}, w.Marks C → w.Marks C' →
    W.avg w s (fun v => W.oplus (C v) (C' v)) = W.oplus (W.avg w s C) (W.avg w s C')
  Flag_average_dilate : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} (C : AlgebraicPrime → W.Flag Ω) {t : ℝ}, 0 < s → 0 < t →
    W.avg w s (fun v => ((t : ℝ) • C v)) = ((t : ℝ) • W.avg w (t * s) C)
  Flag_average_chart : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {ι : Type} [Finite ι] {q : ι → Setoid Ω} {c : AlgebraicPrime → ι → ℝ},
    0 < s → IsChart q → w.Marks c → W.avg w s (fun v => W.chart q (c v)) = W.chart q fun k => ∫ v, c v k ∂w.law
  Flag_le_pair_average : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {z : W.Flag Ω} {H : ℝ}, 0 < s → w.Marks C →
    0 ≤ H → W.height z ≤ .ofReal H → (∫ v, GaussianFoundations.Flag.pair (C v) z ∂w.law) - H / s ≤ GaussianFoundations.Flag.pair (W.avg w s C) z
  Flag_dist_average_const : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {z : W.Flag Ω} {H : ℝ}, 0 < s → 0 ≤ H → W.height z ≤ .ofReal H →
    dist (W.avg w s fun _ => z) z ^ 2 ≤ 2 * H / s
  Flag_height_average : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {b : ℝ}, 0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) → W.height (W.avg w s C) ≤ .ofReal (4 * s * b ^ 2)
  Flag_distOne_average_local : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {b Δ : ℝ}, 0 < s → 0 < b →
    w.Marks C → w.Marks C' → (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ 2 * s * b * w.d v ≤ Δ) →
    dist₁ (W.avg w s C) (W.avg w s C') ≤
      100 * √(b * ∫ ω, dist₁ ((W.red ω Δ).flag (C (W.pri ω))) ((W.red ω Δ).flag (C' (W.pri ω))) ∂W.weighted w)
  Flag_dist_average_scale : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {s' B : ℝ} {C : AlgebraicPrime → W.Flag Ω}, 0 < s → 0 < s' → w.Marks C →
    (∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) → dist (W.avg w s C) (W.avg w s' C) ≤ 2 * B * |Real.log (s' / s)|
  Flag_average_reweight : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s →
    (∀ v, ((w.d v : ℝ) • C v) = ((w'.d v : ℝ) • C' v)) → W.avg w s C = W.avg w' s C'
  Flag_distOne_average_weight : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w'.Marks C' →
    dist₁ (W.avg w s C) (W.avg w' s C') ≤ ∫ v, dist ((w.d v : ℝ) • C v) ((w'.d v : ℝ) • C' v)
  Fibre_generic_finer : ∀ (W : HeightedPlaceSystem) {I : Index} (φ : W.Fibre I), (W.generic I).Finer φ
  Fibre_finer_of_le : ∀ (W : HeightedPlaceSystem) {I : Index} (ω : I → W.Place) {Δ Δ' : I → ℝ} (C : ℝ), 0 ≤ C → (∀ᶠ i in I.𝒰, Δ' i ≤ C * Δ i) →
    (W.fibre I ω Δ).Finer (W.fibre I ω Δ')
  Fibre_Finer_same : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)}, φ.Finer ψ → φ.Same y z → ψ.Same y z
  Fibre_Finer_pairing_le : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)}, φ.Finer ψ → I.Tame y → I.Tame z → φ.pairing y z ≤ ψ.pairing y z
  Fibre_Finer_mor : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}, φ.Finer ψ → φ.Mor Y Y' f → ψ.Mor Y Y' f
  Fibre_Finer_bdd : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    [Module.Finite R M] [Module.Finite R M'] {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ},
    φ.Finer ψ → φ.Bdd Y Y' f a → ψ.Bdd Y Y' f a
  Fibre_Finer_state : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)},
    φ.Finer ψ → φ.State Y → ψ.State Y
  Fibre_Finer_rk_le : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {X' : I → Type} [∀ i, AddCommGroup (X' i)], φ.Finer ψ → φ.State Y → ∀ f : ∀ i, X i →+ X' i, ψ.rk Y f ≤ φ.rk Y f
  Fibre_Finer_rk_id : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)},
    φ.Finer ψ → φ.State Y → ψ.rk Y (fun _ => .id _) = φ.rk Y fun _ => .id _
  Fibre_Finer_box : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {D : ∀ i, AddSubgroup (X i)}, φ.Finer ψ → φ.State Y → ψ.Box Y D → φ.Box Y D
  Fibre_Finer_isLattice : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {χ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M}, φ.Finer ψ → ψ.Finer χ → φ.IsLattice Y → χ.IsLattice Y → ψ.IsLattice Y
  Fibre_Finer_isLattice_of_rk : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M}, φ.Finer ψ → φ.IsLattice Y → (∀ n t : I → ℕ, I.Modulus n → t ≤ n →
      φ.rk (fun i => Y i (n i) (t i)) (fun i => Res.down R M (n i) (t i)) ≤
      ψ.rk (fun i => Y i (n i) (t i)) fun i => Res.down R M (n i) (t i)) → ψ.IsLattice Y
  Flag_same_of_sameAt : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ : I → ℝ}, W.SameAt ω Δ y z → (W.fibre I ω Δ).Same y z
  Flag_sameAt_of_same : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ Δ' : I → ℝ}, (W.fibre I ω Δ).Same y z →
    (∀ c > 0, ∀ᶠ i in I.𝒰, Δ' i ≤ c * Δ i) → W.SameAt ω Δ' y z
  Flag_same_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place},
    (W.fibre I ω 0).Same y z ↔ (W.atZero ω).Same (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i))
  Flag_pairing_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place},
    (W.fibre I ω 0).pairing y z = (W.atZero ω).pairing (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i))
  Flag_morphism_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place},
    (W.fibre I ω 0).Mor Y Y' f ↔ (W.atZero ω).Mor (fun i => (W.red (ω i) 0).flag (Y i)) (fun i => (W.red (ω i) 0).flag (Y' i)) f
  Flag_state_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {Y : ∀ i, W.Flag (X i)} {ω : I → W.Place}, (W.fibre I ω 0).State Y → (W.atZero ω).State (fun i => (W.red (ω i) 0).flag (Y i))
  Flag_rank_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {Y : ∀ i, W.Flag (X i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place},
    (W.fibre I ω 0).rk Y f = (W.atZero ω).rk (fun i => (W.red (ω i) 0).flag (Y i)) f
  Flag_light_of_neutral : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Light y H
  Flag_light_congr : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → (W.generic I).Same y z → W.Light z H
  Flag_light_transport : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type}, W.Light y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Light (fun i => W.move (e i) (y i)) H
  Flag_light_along : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ}, W.Light y H → ∀ j : ∀ i, X i →+ X' i, W.Light (fun i => W.along (j i) (y i)) H
  Flag_light_dilate : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → ∀ t : ℝ, W.Light (fun i => ((t : ℝ) • y i)) H
  Flag_light_add : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → W.Light z H → W.Light (fun i => (y i + z i)) H
  Flag_light_directSum : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ},
    W.Light y H → W.Light z H → W.Light (fun i => W.oplus (y i) (z i)) H
  Flag_low_of_neutral : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Low y H
  Flag_low_congr : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → (W.generic I).Same y z → W.Low z H
  Flag_low_transport : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type}, W.Low y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Low (fun i => W.move (e i) (y i)) H
  Flag_low_along : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ}, W.Low y H → ∀ j : ∀ i, X i →+ X' i, W.Low (fun i => W.along (j i) (y i)) H
  Flag_low_dilate : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → ∀ t : ℝ, W.Low (fun i => ((t : ℝ) • y i)) H
  Flag_low_add : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → W.Low z H → W.Low (fun i => (y i + z i)) H
  Flag_low_directSum : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ},
    W.Low y H → W.Low z H → W.Low (fun i => W.oplus (y i) (z i)) H
  Flag_light_mono : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ} {C : ℝ}, W.Light y H → 0 < C → (∀ᶠ i in I.𝒰, H i ≤ C * H' i) → W.Light y H'
  Flag_heightLE_of_light : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → W.HeightLE y H
  Flag_light_of_heightLE : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ}, W.HeightLE y H → (∀ ε > 0, ∀ᶠ i in I.𝒰, H i ≤ ε * H' i) → W.Light y H'
  Flag_light_of_low : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ}, W.Low y s → W.Light y s
  Flag_low_of_light : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ}, (∀ m, I.HasSize m 0 → W.Light y fun i => s i / m i) → W.Low y s
  Flag_low_mono : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s s' : I → ℝ}, W.Low y s → (∀ᶠ i in I.𝒰, 0 < s' i) →
    I.Negligible (fun i => s i / s' i) → W.Low y s'
  PlaceMass_above : ∀ {W : HeightedPlaceSystem} {I : Index} (p : I → ℕ) {s : I → ℝ}, (∀ᶠ i in I.𝒰, 0 < s i) → W.Load (fun i => W.above (p i)) s s
  PlaceMass_weighted : ∀ {W : HeightedPlaceSystem} {I : Index} {w : I → Weight} {Δ H : I → ℝ},
    (∀ᶠ i in I.𝒰, 0 < H i ∧ ∀ v, H i * (w i).d v ≤ Δ i) → W.Load (fun i => W.weighted (w i)) Δ H
  PlaceMass_pairing : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z
  PlaceMass_pair_at : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ ε > 0, Tendsto (fun i =>
      μ i {ω | GaussianFoundations.Flag.pair (y i) (z i) + ε * I.U i < GaussianFoundations.Flag.pair ((W.red ω (Δ i)).flag (y i)) ((W.red ω (Δ i)).flag (z i))}) I.𝒰 (𝓝 0)
  PlaceMass_pairing_all : ∀ {W : HeightedPlaceSystem} {I : Index} {α : I → Type} {A : ∀ i, Finset (α i)} {Ω : ∀ i, α i → Type} [∀ i a, Finite (Ω i a)] [∀ i a, Nonempty (Ω i a)]
    {y z : ∀ i a, W.Flag (Ω i a)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → I.Negligible (fun i => (A i).card) →
    (∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (I.Tame fun i => y i (a i)) ∧ (I.Tame fun i => z i (a i)) ∧
      W.Low (fun i => y i (a i)) H ∧ W.Low (fun i => z i (a i)) H) →
    ∀ᶠ ω in I.nearly μ, ∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (W.fibre I ω Δ).pairing (fun i => y i (a i)) (fun i => z i (a i)) =
      (W.generic I).pairing (fun i => y i (a i)) fun i => z i (a i)
  PlaceMass_rank : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    {Y : ∀ i, W.Flag (X i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → (W.generic I).State Y → W.Light Y H →
    ∀ f : ∀ i, X i →+ X' i, ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).rk Y f = (W.generic I).rk Y f
  PlaceMass_box : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → (W.generic I).Box Y D → W.Light Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Box Y D
  PlaceMass_isLattice : ∀ {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : I → W.Boxes R M} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → W.LowLattice Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).IsLattice Y
  PlaceMass_same : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Same y z) → (W.generic I).Same y z
  PlaceMass_morphism : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame Y → I.Tame Y' → W.Light Y H → W.Light Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Mor Y Y' f) → (W.generic I).Mor Y Y' f
  PlaceMass_bounded : ∀ {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    W.LowLattice Y H → W.LowLattice Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Bdd Y Y' f a) → (W.generic I).Bdd Y Y' f a
  Marking_tame_average : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → I.Tame (fun i => W.avg (w i) (s i) (C i))
  Marking_light_average : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    W.Light (fun i => W.avg (w i) (s i) (C i)) fun i => s i * I.U i
  Flag_light_average_const : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {y : ∀ i, W.Flag (Ω i)}, W.Light y s → (∀ᶠ i in I.𝒰, 0 < s i) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) fun _ => y i) y
  Marking_same_average : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Same (fun i => C i (v i)) (fun i => C' i (v i))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i))
  Marking_morphism_average : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Mor (fun i => C i (v i)) (fun i => C' i (v i)) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f
  Marking_same_average_local : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w C' →
    (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Same (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i)))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i))
  Marking_morphism_average_local : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Mor (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i))) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f
  Marking_size_average : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {n : I → ℕ} {P : ∀ i, ℕ → W.L (Ω i)},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ i in I.𝒰, (∀ k < n i, W.ht (P i k) = 0) ∧ (Finset.range (n i)).sup (P i) = ⊤ ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (P i k) = 1 ∧
      ∀ v t (X : W.L (Ω i)), (w i).d v ≠ 0 → X = (C' i v) t → W.ht X = 0 ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (X ⊓ P i k) = GaussianFoundations.rk X) →
    (∀ b ≥ 1, ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ ε > 0, ∀ᶠ i in I.𝒰,
      let v := W.pri (ω i); let r := W.red (ω i) (b * √(I.U i) * s i * (w i).d v)
      gradedFlagDist (n i) (fun k => r.sub ((Finset.range k).sup (P i))) (r.flag (C i v)) (r.flag (C' i v)) ≤ ε * √(I.U i)) →
    ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖W.avg (w i) (s i) (C i)‖ ≤ ‖W.avg (w i) (s i) (C' i)‖ + ε * √(I.U i)
  Marking_same_scale₂ : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {s' : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    Tendsto (fun i => s' i / s i) I.𝒰 (𝓝 1) → (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s' i) (C i))
  Marking_same_weight₂ : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {w' : I → Weight} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w' C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ ε > 0, ∀ᶠ i in I.𝒰, ∫ v, dist (((w i).d v : ℝ) • C i v) (((w' i).d v : ℝ) • C' i v) ≤ ε * √(I.U i)) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w' i) (s i) (C' i))
  Marking_state_average : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {b : ℝ}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → 0 < b →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧
      (W.generic I).Mor (fun i => C i (v i)) (fun i => W.whole (X i) (-b)) fun _ => .id _) → (W.generic I).State (fun i => W.avg (w i) (s i) (C i))
  Marking_rank_average_le : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {f : ∀ i, X i →+ X' i} {a : ℝ},
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → I.Sample X → (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).rk (fun i => C i (v i)) f ≤ a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) f ≤ a
  Marking_rank_average_id : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {a : ℝ}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧ (W.generic I).rk (fun i => C i (v i)) (fun _ => .id _) = a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) (fun _ => .id _) = a

section
variable [HeightAverageLaws]

theorem HeightedPlaceSystem.height_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω], W.height (0 : W.Flag Ω) = 0 :=
  @HeightAverageLaws.Flag_height_zero _

theorem HeightedPlaceSystem.height_eq_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω), W.height y = 0 ↔ ∀ t, W.ht (Ω := Ω) (y t) = 0 :=
  @HeightAverageLaws.Flag_height_eq_zero _

theorem HeightedPlaceSystem.height_chart : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {ι : Type} [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ), IsChart q → W.height (W.chart q c) = 0 :=
  @HeightAverageLaws.Flag_height_chart _

theorem HeightedPlaceSystem.height_whole : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (b : ℝ), W.height (W.whole Ω b) = 0 :=
  @HeightAverageLaws.Flag_height_whole _

theorem HeightedPlaceSystem.height_quot : ∀ (W : HeightedPlaceSystem) {X : Type} [AddCommGroup X] [Finite X] (D : AddSubgroup X), W.height (W.quot D) = 0 :=
  @HeightAverageLaws.Flag_height_quotient _

theorem HeightedPlaceSystem.height_move : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} (e : Ω ≃ Ω') (y : W.Flag Ω), W.height (W.move e y) = W.height y :=
  @HeightAverageLaws.Flag_height_transport _

theorem HeightedPlaceSystem.height_along : ∀ (W : HeightedPlaceSystem) {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') (y : W.Flag X),
    W.height (W.along j y) ≤ W.height y :=
  @HeightAverageLaws.Flag_height_along _

theorem HeightedPlaceSystem.height_dil : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (t : ℝ) (y : W.Flag Ω), W.height ((t : ℝ) • y) = .ofReal t * W.height y :=
  @HeightAverageLaws.Flag_height_smul _

theorem HeightedPlaceSystem.height_shift : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (t : ℝ), W.height (GaussianFoundations.Flag.shift y t) = W.height y :=
  @HeightAverageLaws.Flag_height_shift _

theorem HeightedPlaceSystem.height_clip_le₂ : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (a b : ℝ), W.height (clip y a b) ≤ W.height y :=
  @HeightAverageLaws.Flag_height_clip_le _

theorem HeightedPlaceSystem.height_submod : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω), W.height (y ⊓ z) + W.height (y ⊔ z) ≤ W.height y + W.height z :=
  @HeightAverageLaws.Flag_height_submodular _

theorem HeightedPlaceSystem.height_add_le₂ : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω), W.height (y + z) ≤ W.height y + W.height z :=
  @HeightAverageLaws.Flag_height_add_le _

theorem HeightedPlaceSystem.height_oplus : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] (y : W.Flag Ω) (z : W.Flag Ω'),
    W.height (W.oplus y z) ≤ W.height y + W.height z :=
  @HeightAverageLaws.Flag_height_directSum _

theorem HeightedPlaceSystem.height_lowerSemicontinuous₂ : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω], LowerSemicontinuous (W.height : W.Flag Ω → _) :=
  @HeightAverageLaws.Flag_height_lowerSemicontinuous _

theorem HeightedPlaceSystem.exists_finite : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y : W.Flag Ω} {a b ε : ℝ}, (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → 0 < ε →
    ∃ z : W.Flag Ω, (z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) ∧ (Set.range (⇑z)).Finite ∧ (∀ t, W.ht (Ω := Ω) (z t) ≠ ∞) ∧
      W.height z ≠ ∞ ∧ W.height z ≤ W.height y ∧ dist y z ≤ ε :=
  @HeightAverageLaws.Flag_exists_finite_approx _

theorem HeightedPlaceSystem.antitone_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Antitone fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) :=
  @HeightAverageLaws.Flag_antitone_pair _

theorem HeightedPlaceSystem.monotone_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Monotone fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) :=
  @HeightAverageLaws.Flag_monotone_dist _

theorem HeightedPlaceSystem.monotone_d1 : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Monotone fun Δ => dist₁ ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) :=
  @HeightAverageLaws.Flag_monotone_distOne _

theorem HeightedPlaceSystem.tendsto_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Tendsto (fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (dist ((W.red ω 0).flag y) ((W.red ω 0).flag z))) :=
  @HeightAverageLaws.Flag_tendsto_dist _

theorem HeightedPlaceSystem.tendsto_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω),
    Tendsto (fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (GaussianFoundations.Flag.pair ((W.red ω 0).flag y) ((W.red ω 0).flag z))) :=
  @HeightAverageLaws.Flag_tendsto_pair _

theorem HeightedPlaceSystem.measurable_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) :=
  @HeightAverageLaws.Flag_measurable_pair _

theorem HeightedPlaceSystem.measurable_dist : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => dist ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) :=
  @HeightAverageLaws.Flag_measurable_dist _

theorem HeightedPlaceSystem.measurable_d1 : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ}, Measurable Δ →
    Measurable fun ω => dist₁ ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) :=
  @HeightAverageLaws.Flag_measurable_distOne _

theorem HeightedPlaceSystem.pair_neutral : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {y z : W.Flag Ω},
    W.height y = 0 → W.height z = 0 → GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) = GaussianFoundations.Flag.pair y z :=
  @HeightAverageLaws.Flag_pair_neutral _

theorem HeightedPlaceSystem.liouville_pair : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : W.Flag Ω} {a b a' b' : ℝ} {Δ : W.Place → ℝ},
    (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → (z ∈ Set.Icc (GaussianFoundations.Flag.const a') (GaussianFoundations.Flag.const b')) → Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) - GaussianFoundations.Flag.pair y z)) ≤
      .ofReal (b' - a') * W.height y + .ofReal (b - a) * W.height z :=
  @HeightAverageLaws.Flag_liouville_pair _

theorem HeightedPlaceSystem.avg_move : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {Ω' : Type} (e : Ω ≃ Ω'), w.Marks C →
    W.avg w s (fun v => W.move e (C v)) = W.move e (W.avg w s C) :=
  @HeightAverageLaws.Flag_average_transport _

theorem HeightedPlaceSystem.avg_mono : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → C v ≤ C' v) → W.avg w s C ≤ W.avg w s C' :=
  @HeightAverageLaws.Flag_average_mono _

theorem HeightedPlaceSystem.len_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C →
    GaussianFoundations.Flag.mean (W.avg w s C) = ∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law :=
  @HeightAverageLaws.Flag_len_average _

theorem HeightedPlaceSystem.avg_shift : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {c : AlgebraicPrime → ℝ}, 0 < s → w.Marks C → w.Marks c →
    W.avg w s (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (W.avg w s C) (∫ v, c v ∂w.law) :=
  @HeightAverageLaws.Flag_average_shift _

theorem HeightedPlaceSystem.avg_zero : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ}, W.avg w s (fun _ => (0 : W.Flag Ω)) = 0 :=
  @HeightAverageLaws.Flag_average_zero _

theorem HeightedPlaceSystem.inCap_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {a b : ℝ}, 0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))) → (W.avg w s C ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) :=
  @HeightAverageLaws.Flag_average_mem_interval _

theorem HeightedPlaceSystem.call_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} (t : ℝ), 0 < s → w.Marks C → w.Marks C' →
    GaussianFoundations.Flag.excess (W.avg w s C') (W.avg w s C) t ≤ ∫ v, GaussianFoundations.Flag.excess (C' v) (C v) t ∂w.law :=
  @HeightAverageLaws.Flag_posPart_average _

theorem HeightedPlaceSystem.d1_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w.Marks C' →
    dist₁ (W.avg w s C) (W.avg w s C') ≤ ∫ v, dist₁ (C v) (C' v) ∂w.law :=
  @HeightAverageLaws.Flag_distOne_average _

theorem HeightedPlaceSystem.dist_avg_sq : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w.Marks C' →
    dist (W.avg w s C) (W.avg w s C') ^ 2 ≤ ∫ v, dist (C v) (C' v) ^ 2 ∂w.law :=
  @HeightAverageLaws.Flag_dist_average_sq _

theorem HeightedPlaceSystem.dist_avg_le : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {B : ℝ}, 0 < s → w.Marks C → w.Marks C' →
    (∀ v, w.d v ≠ 0 → dist (C v) (C' v) ≤ B) → dist (W.avg w s C) (W.avg w s C') ≤ B :=
  @HeightAverageLaws.Flag_dist_average_le _

theorem HeightedPlaceSystem.avg_oplus : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {w : Weight} {s : ℝ}
    {C : AlgebraicPrime → W.Flag Ω} {C' : AlgebraicPrime → W.Flag Ω'}, w.Marks C → w.Marks C' →
    W.avg w s (fun v => W.oplus (C v) (C' v)) = W.oplus (W.avg w s C) (W.avg w s C') :=
  @HeightAverageLaws.Flag_average_directSum _

theorem HeightedPlaceSystem.avg_dil : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} (C : AlgebraicPrime → W.Flag Ω) {t : ℝ}, 0 < s → 0 < t →
    W.avg w s (fun v => ((t : ℝ) • C v)) = ((t : ℝ) • W.avg w (t * s) C) :=
  @HeightAverageLaws.Flag_average_dilate _

theorem HeightedPlaceSystem.avg_chart : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {ι : Type} [Finite ι] {q : ι → Setoid Ω} {c : AlgebraicPrime → ι → ℝ},
    0 < s → IsChart q → w.Marks c → W.avg w s (fun v => W.chart q (c v)) = W.chart q fun k => ∫ v, c v k ∂w.law :=
  @HeightAverageLaws.Flag_average_chart _

theorem HeightedPlaceSystem.le_pair_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {z : W.Flag Ω} {H : ℝ}, 0 < s → w.Marks C →
    0 ≤ H → W.height z ≤ .ofReal H → (∫ v, GaussianFoundations.Flag.pair (C v) z ∂w.law) - H / s ≤ GaussianFoundations.Flag.pair (W.avg w s C) z :=
  @HeightAverageLaws.Flag_le_pair_average _

theorem HeightedPlaceSystem.dist_avg_const : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {z : W.Flag Ω} {H : ℝ}, 0 < s → 0 ≤ H → W.height z ≤ .ofReal H →
    dist (W.avg w s fun _ => z) z ^ 2 ≤ 2 * H / s :=
  @HeightAverageLaws.Flag_dist_average_const _

theorem HeightedPlaceSystem.height_avg : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C : AlgebraicPrime → W.Flag Ω} {b : ℝ}, 0 < s → w.Marks C →
    (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))) → W.height (W.avg w s C) ≤ .ofReal (4 * s * b ^ 2) :=
  @HeightAverageLaws.Flag_height_average _

theorem HeightedPlaceSystem.d1_avg_local : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} {b Δ : ℝ}, 0 < s → 0 < b →
    w.Marks C → w.Marks C' → (∀ v, w.d v ≠ 0 → (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) ∧ 2 * s * b * w.d v ≤ Δ) →
    dist₁ (W.avg w s C) (W.avg w s C') ≤
      100 * √(b * ∫ ω, dist₁ ((W.red ω Δ).flag (C (W.pri ω))) ((W.red ω Δ).flag (C' (W.pri ω))) ∂W.weighted w) :=
  @HeightAverageLaws.Flag_distOne_average_local _

theorem HeightedPlaceSystem.dist_avg_scale : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {s' B : ℝ} {C : AlgebraicPrime → W.Flag Ω}, 0 < s → 0 < s' → w.Marks C →
    (∀ v, w.d v ≠ 0 → ‖C v‖ ≤ B) → dist (W.avg w s C) (W.avg w s' C) ≤ 2 * B * |Real.log (s' / s)| :=
  @HeightAverageLaws.Flag_dist_average_scale _

theorem HeightedPlaceSystem.avg_reweight : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s →
    (∀ v, ((w.d v : ℝ) • C v) = ((w'.d v : ℝ) • C' v)) → W.avg w s C = W.avg w' s C' :=
  @HeightAverageLaws.Flag_average_reweight _

theorem HeightedPlaceSystem.d1_avg_weight : ∀ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Weight} {s : ℝ} {w' : Weight} {C C' : AlgebraicPrime → W.Flag Ω}, 0 < s → w.Marks C → w'.Marks C' →
    dist₁ (W.avg w s C) (W.avg w' s C') ≤ ∫ v, dist ((w.d v : ℝ) • C v) ((w'.d v : ℝ) • C' v) :=
  @HeightAverageLaws.Flag_distOne_average_weight _

theorem HeightedPlaceSystem.generic_finer : ∀ (W : HeightedPlaceSystem) {I : Index} (φ : W.Fibre I), (W.generic I).Finer φ :=
  @HeightAverageLaws.Fibre_generic_finer _

theorem HeightedPlaceSystem.fibre_finer : ∀ (W : HeightedPlaceSystem) {I : Index} (ω : I → W.Place) {Δ Δ' : I → ℝ} (C : ℝ), 0 ≤ C → (∀ᶠ i in I.𝒰, Δ' i ≤ C * Δ i) →
    (W.fibre I ω Δ).Finer (W.fibre I ω Δ') :=
  @HeightAverageLaws.Fibre_finer_of_le _

theorem Fibre.Finer.same : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)}, φ.Finer ψ → φ.Same y z → ψ.Same y z :=
  @HeightAverageLaws.Fibre_Finer_same _

theorem Fibre.Finer.pairing_le : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)}, φ.Finer ψ → I.Tame y → I.Tame z → φ.pairing y z ≤ ψ.pairing y z :=
  @HeightAverageLaws.Fibre_Finer_pairing_le _

theorem Fibre.Finer.mor : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}, φ.Finer ψ → φ.Mor Y Y' f → ψ.Mor Y Y' f :=
  @HeightAverageLaws.Fibre_Finer_mor _

theorem Fibre.Finer.bdd : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    [Module.Finite R M] [Module.Finite R M'] {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ},
    φ.Finer ψ → φ.Bdd Y Y' f a → ψ.Bdd Y Y' f a :=
  @HeightAverageLaws.Fibre_Finer_bdd _

theorem Fibre.Finer.state : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)},
    φ.Finer ψ → φ.State Y → ψ.State Y :=
  @HeightAverageLaws.Fibre_Finer_state _

theorem Fibre.Finer.rk_le : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {X' : I → Type} [∀ i, AddCommGroup (X' i)], φ.Finer ψ → φ.State Y → ∀ f : ∀ i, X i →+ X' i, ψ.rk Y f ≤ φ.rk Y f :=
  @HeightAverageLaws.Fibre_Finer_rk_le _

theorem Fibre.Finer.rk_id : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)},
    φ.Finer ψ → φ.State Y → ψ.rk Y (fun _ => .id _) = φ.rk Y fun _ => .id _ :=
  @HeightAverageLaws.Fibre_Finer_rk_id _

theorem Fibre.Finer.box : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {D : ∀ i, AddSubgroup (X i)}, φ.Finer ψ → φ.State Y → ψ.Box Y D → φ.Box Y D :=
  @HeightAverageLaws.Fibre_Finer_box _

theorem Fibre.Finer.isLattice : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {χ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M}, φ.Finer ψ → ψ.Finer χ → φ.IsLattice Y → χ.IsLattice Y → ψ.IsLattice Y :=
  @HeightAverageLaws.Fibre_Finer_isLattice _

theorem Fibre.Finer.isLattice_of_rk : ∀ {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M}, φ.Finer ψ → φ.IsLattice Y → (∀ n t : I → ℕ, I.Modulus n → t ≤ n →
      φ.rk (fun i => Y i (n i) (t i)) (fun i => Res.down R M (n i) (t i)) ≤
      ψ.rk (fun i => Y i (n i) (t i)) fun i => Res.down R M (n i) (t i)) → ψ.IsLattice Y :=
  @HeightAverageLaws.Fibre_Finer_isLattice_of_rk _

theorem HeightedPlaceSystem.SameAt.same : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ : I → ℝ}, W.SameAt ω Δ y z → (W.fibre I ω Δ).Same y z :=
  @HeightAverageLaws.Flag_same_of_sameAt _

theorem HeightedPlaceSystem.sameAt_of_same : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ Δ' : I → ℝ}, (W.fibre I ω Δ).Same y z →
    (∀ c > 0, ∀ᶠ i in I.𝒰, Δ' i ≤ c * Δ i) → W.SameAt ω Δ' y z :=
  @HeightAverageLaws.Flag_sameAt_of_same _

theorem HeightedPlaceSystem.same_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place},
    (W.fibre I ω 0).Same y z ↔ (W.atZero ω).Same (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i)) :=
  @HeightAverageLaws.Flag_same_zero _

theorem HeightedPlaceSystem.pairing_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place},
    (W.fibre I ω 0).pairing y z = (W.atZero ω).pairing (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i)) :=
  @HeightAverageLaws.Flag_pairing_zero _

theorem HeightedPlaceSystem.mor_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place},
    (W.fibre I ω 0).Mor Y Y' f ↔ (W.atZero ω).Mor (fun i => (W.red (ω i) 0).flag (Y i)) (fun i => (W.red (ω i) 0).flag (Y' i)) f :=
  @HeightAverageLaws.Flag_morphism_zero _

theorem HeightedPlaceSystem.state_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {Y : ∀ i, W.Flag (X i)} {ω : I → W.Place}, (W.fibre I ω 0).State Y → (W.atZero ω).State (fun i => (W.red (ω i) 0).flag (Y i)) :=
  @HeightAverageLaws.Flag_state_zero _

theorem HeightedPlaceSystem.rk_zero : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {Y : ∀ i, W.Flag (X i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place},
    (W.fibre I ω 0).rk Y f = (W.atZero ω).rk (fun i => (W.red (ω i) 0).flag (Y i)) f :=
  @HeightAverageLaws.Flag_rank_zero _

theorem HeightedPlaceSystem.Light.of_neutral : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Light y H :=
  @HeightAverageLaws.Flag_light_of_neutral _

theorem HeightedPlaceSystem.Light.congr : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → (W.generic I).Same y z → W.Light z H :=
  @HeightAverageLaws.Flag_light_congr _

theorem HeightedPlaceSystem.Light.move : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type}, W.Light y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Light (fun i => W.move (e i) (y i)) H :=
  @HeightAverageLaws.Flag_light_transport _

theorem HeightedPlaceSystem.Light.along : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ}, W.Light y H → ∀ j : ∀ i, X i →+ X' i, W.Light (fun i => W.along (j i) (y i)) H :=
  @HeightAverageLaws.Flag_light_along _

theorem HeightedPlaceSystem.Light.dil : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → ∀ t : ℝ, W.Light (fun i => ((t : ℝ) • y i)) H :=
  @HeightAverageLaws.Flag_light_dilate _

theorem HeightedPlaceSystem.Light.light_add₂ : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → W.Light z H → W.Light (fun i => (y i + z i)) H :=
  @HeightAverageLaws.Flag_light_add _

theorem HeightedPlaceSystem.Light.oplus : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ},
    W.Light y H → W.Light z H → W.Light (fun i => W.oplus (y i) (z i)) H :=
  @HeightAverageLaws.Flag_light_directSum _

theorem HeightedPlaceSystem.Low.of_neutral : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, (∀ᶠ i in I.𝒰, W.height (y i) = 0) → W.Low y H :=
  @HeightAverageLaws.Flag_low_of_neutral _

theorem HeightedPlaceSystem.Low.congr : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → (W.generic I).Same y z → W.Low z H :=
  @HeightAverageLaws.Flag_low_congr _

theorem HeightedPlaceSystem.Low.move : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ} {Ω' : I → Type}, W.Low y H → ∀ e : ∀ i, Ω i ≃ Ω' i, W.Low (fun i => W.move (e i) (y i)) H :=
  @HeightAverageLaws.Flag_low_transport _

theorem HeightedPlaceSystem.Low.along : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {y : ∀ i, W.Flag (X i)} {H : I → ℝ}, W.Low y H → ∀ j : ∀ i, X i →+ X' i, W.Low (fun i => W.along (j i) (y i)) H :=
  @HeightAverageLaws.Flag_low_along _

theorem HeightedPlaceSystem.Low.dil : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → ∀ t : ℝ, W.Low (fun i => ((t : ℝ) • y i)) H :=
  @HeightAverageLaws.Flag_low_dilate _

theorem HeightedPlaceSystem.Low.low_add₃ : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Low y H → W.Low z H → W.Low (fun i => (y i + z i)) H :=
  @HeightAverageLaws.Flag_low_add _

theorem HeightedPlaceSystem.Low.oplus : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {Ω' : I → Type} [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y : ∀ i, W.Flag (Ω i)} {z : ∀ i, W.Flag (Ω' i)} {H : I → ℝ},
    W.Low y H → W.Low z H → W.Low (fun i => W.oplus (y i) (z i)) H :=
  @HeightAverageLaws.Flag_low_directSum _

theorem HeightedPlaceSystem.Light.mono : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ} {C : ℝ}, W.Light y H → 0 < C → (∀ᶠ i in I.𝒰, H i ≤ C * H' i) → W.Light y H' :=
  @HeightAverageLaws.Flag_light_mono _

theorem HeightedPlaceSystem.Light.heightLE : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H : I → ℝ}, W.Light y H → W.HeightLE y H :=
  @HeightAverageLaws.Flag_heightLE_of_light _

theorem HeightedPlaceSystem.HeightLE.light : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {H H' : I → ℝ}, W.HeightLE y H → (∀ ε > 0, ∀ᶠ i in I.𝒰, H i ≤ ε * H' i) → W.Light y H' :=
  @HeightAverageLaws.Flag_light_of_heightLE _

theorem HeightedPlaceSystem.Low.light : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ}, W.Low y s → W.Light y s :=
  @HeightAverageLaws.Flag_light_of_low _

theorem HeightedPlaceSystem.low_of_light : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s : I → ℝ}, (∀ m, I.HasSize m 0 → W.Light y fun i => s i / m i) → W.Low y s :=
  @HeightAverageLaws.Flag_low_of_light _

theorem HeightedPlaceSystem.Low.mono : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y : ∀ i, W.Flag (Ω i)} {s s' : I → ℝ}, W.Low y s → (∀ᶠ i in I.𝒰, 0 < s' i) →
    I.Negligible (fun i => s i / s' i) → W.Low y s' :=
  @HeightAverageLaws.Flag_low_mono _

theorem HeightedPlaceSystem.load_above : ∀ {W : HeightedPlaceSystem} {I : Index} (p : I → ℕ) {s : I → ℝ}, (∀ᶠ i in I.𝒰, 0 < s i) → W.Load (fun i => W.above (p i)) s s :=
  @HeightAverageLaws.PlaceMass_above _

theorem HeightedPlaceSystem.load_weighted : ∀ {W : HeightedPlaceSystem} {I : Index} {w : I → Weight} {Δ H : I → ℝ},
    (∀ᶠ i in I.𝒰, 0 < H i ∧ ∀ v, H i * (w i).d v ≤ Δ i) → W.Load (fun i => W.weighted (w i)) Δ H :=
  @HeightAverageLaws.PlaceMass_weighted _

theorem HeightedPlaceSystem.Load.pairing : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).pairing y z = (W.generic I).pairing y z :=
  @HeightAverageLaws.PlaceMass_pairing _

theorem HeightedPlaceSystem.Load.pair_at : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → ∀ ε > 0, Tendsto (fun i =>
      μ i {ω | GaussianFoundations.Flag.pair (y i) (z i) + ε * I.U i < GaussianFoundations.Flag.pair ((W.red ω (Δ i)).flag (y i)) ((W.red ω (Δ i)).flag (z i))}) I.𝒰 (𝓝 0) :=
  @HeightAverageLaws.PlaceMass_pair_at _

theorem HeightedPlaceSystem.Load.pairing_all : ∀ {W : HeightedPlaceSystem} {I : Index} {α : I → Type} {A : ∀ i, Finset (α i)} {Ω : ∀ i, α i → Type} [∀ i a, Finite (Ω i a)] [∀ i a, Nonempty (Ω i a)]
    {y z : ∀ i a, W.Flag (Ω i a)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → I.Negligible (fun i => (A i).card) →
    (∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (I.Tame fun i => y i (a i)) ∧ (I.Tame fun i => z i (a i)) ∧
      W.Low (fun i => y i (a i)) H ∧ W.Low (fun i => z i (a i)) H) →
    ∀ᶠ ω in I.nearly μ, ∀ a : ∀ i, α i, (∀ i, a i ∈ A i) → (W.fibre I ω Δ).pairing (fun i => y i (a i)) (fun i => z i (a i)) =
      (W.generic I).pairing (fun i => y i (a i)) fun i => z i (a i) :=
  @HeightAverageLaws.PlaceMass_pairing_all _

theorem HeightedPlaceSystem.Load.rk : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    {Y : ∀ i, W.Flag (X i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → (W.generic I).State Y → W.Light Y H →
    ∀ f : ∀ i, X i →+ X' i, ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).rk Y f = (W.generic I).rk Y f :=
  @HeightAverageLaws.PlaceMass_rank _

theorem HeightedPlaceSystem.Load.box : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, W.Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → (W.generic I).Box Y D → W.Light Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Box Y D :=
  @HeightAverageLaws.PlaceMass_box _

theorem HeightedPlaceSystem.Load.isLattice : ∀ {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : I → W.Boxes R M} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H → W.LowLattice Y H → ∀ᶠ ω in I.nearly μ, (W.fibre I ω Δ).IsLattice Y :=
  @HeightAverageLaws.PlaceMass_isLattice _

theorem HeightedPlaceSystem.Load.same : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame y → I.Tame z → W.Light y H → W.Light z H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Same y z) → (W.generic I).Same y z :=
  @HeightAverageLaws.PlaceMass_same _

theorem HeightedPlaceSystem.Load.mor : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    I.Tame Y → I.Tame Y' → W.Light Y H → W.Light Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Mor Y Y' f) → (W.generic I).Mor Y Y' f :=
  @HeightAverageLaws.PlaceMass_morphism _

theorem HeightedPlaceSystem.Load.bdd : ∀ {W : HeightedPlaceSystem} {I : Index} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} {μ : I → Measure W.Place} {Δ H : I → ℝ}, W.Load μ Δ H →
    W.LowLattice Y H → W.LowLattice Y' H → (∃ᶠ ω in I.nearly μ, (W.fibre I ω Δ).Bdd Y Y' f a) → (W.generic I).Bdd Y Y' f a :=
  @HeightAverageLaws.PlaceMass_bounded _

theorem HeightedPlaceSystem.Marking.tame_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → I.Tame (fun i => W.avg (w i) (s i) (C i)) :=
  @HeightAverageLaws.Marking_tame_average _

theorem HeightedPlaceSystem.Marking.light_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    W.Light (fun i => W.avg (w i) (s i) (C i)) fun i => s i * I.U i :=
  @HeightAverageLaws.Marking_light_average _

theorem HeightedPlaceSystem.Light.avg_const : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {y : ∀ i, W.Flag (Ω i)}, W.Light y s → (∀ᶠ i in I.𝒰, 0 < s i) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) fun _ => y i) y :=
  @HeightAverageLaws.Flag_light_average_const _

theorem HeightedPlaceSystem.Marking.same_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Same (fun i => C i (v i)) (fun i => C' i (v i))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) :=
  @HeightAverageLaws.Marking_same_average _

theorem HeightedPlaceSystem.Marking.mor_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).Mor (fun i => C i (v i)) (fun i => C' i (v i)) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f :=
  @HeightAverageLaws.Marking_morphism_average _

theorem HeightedPlaceSystem.Marking.same_avg_local : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w C' →
    (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Same (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i)))) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) :=
  @HeightAverageLaws.Marking_same_average_local _

theorem HeightedPlaceSystem.Marking.mor_avg_local : ∀ {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {w : I → Weight} {s : I → ℝ} {Δ : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {C' : ∀ i, AlgebraicPrime → W.Flag (X' i)} {f : ∀ i, X i →+ X' i},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i ∧ ∀ v, s i * (w i).d v * I.U i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => W.weighted (w i), (W.fibre I ω Δ).Mor (fun i => C i (W.pri (ω i))) (fun i => C' i (W.pri (ω i))) f) →
    (W.generic I).Mor (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s i) (C' i)) f :=
  @HeightAverageLaws.Marking_morphism_average_local _

theorem HeightedPlaceSystem.Marking.size_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)} {n : I → ℕ} {P : ∀ i, ℕ → W.L (Ω i)},
    W.Marking w C → W.Marking w C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ i in I.𝒰, (∀ k < n i, W.ht (P i k) = 0) ∧ (Finset.range (n i)).sup (P i) = ⊤ ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (P i k) = 1 ∧
      ∀ v t (X : W.L (Ω i)), (w i).d v ≠ 0 → X = (C' i v) t → W.ht X = 0 ∧ ∑ k ∈ .range (n i), GaussianFoundations.rk (X ⊓ P i k) = GaussianFoundations.rk X) →
    (∀ b ≥ 1, ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ ε > 0, ∀ᶠ i in I.𝒰,
      let v := W.pri (ω i); let r := W.red (ω i) (b * √(I.U i) * s i * (w i).d v)
      gradedFlagDist (n i) (fun k => r.sub ((Finset.range k).sup (P i))) (r.flag (C i v)) (r.flag (C' i v)) ≤ ε * √(I.U i)) →
    ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖W.avg (w i) (s i) (C i)‖ ≤ ‖W.avg (w i) (s i) (C' i)‖ + ε * √(I.U i) :=
  @HeightAverageLaws.Marking_size_average _

theorem HeightedPlaceSystem.Marking.same_scale : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {s' : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    Tendsto (fun i => s' i / s i) I.𝒰 (𝓝 1) → (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w i) (s' i) (C i)) :=
  @HeightAverageLaws.Marking_same_scale₂ _

theorem HeightedPlaceSystem.Marking.same_weight : ∀ {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {w : I → Weight} {s : I → ℝ} {w' : I → Weight} {C C' : ∀ i, AlgebraicPrime → W.Flag (Ω i)}, W.Marking w C → W.Marking w' C' → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ ε > 0, ∀ᶠ i in I.𝒰, ∫ v, dist (((w i).d v : ℝ) • C i v) (((w' i).d v : ℝ) • C' i v) ≤ ε * √(I.U i)) →
    (W.generic I).Same (fun i => W.avg (w i) (s i) (C i)) (fun i => W.avg (w' i) (s i) (C' i)) :=
  @HeightAverageLaws.Marking_same_weight₂ _

theorem HeightedPlaceSystem.Marking.state_avg : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {b : ℝ}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → 0 < b →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧
      (W.generic I).Mor (fun i => C i (v i)) (fun i => W.whole (X i) (-b)) fun _ => .id _) → (W.generic I).State (fun i => W.avg (w i) (s i) (C i)) :=
  @HeightAverageLaws.Marking_state_average _

theorem HeightedPlaceSystem.Marking.rk_avg_le : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {f : ∀ i, X i →+ X' i} {a : ℝ},
    W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) → I.Sample X → (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).rk (fun i => C i (v i)) f ≤ a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) f ≤ a :=
  @HeightAverageLaws.Marking_rank_average_le _

theorem HeightedPlaceSystem.Marking.rk_avg_id : ∀ {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {w : I → Weight} {s : I → ℝ} {C : ∀ i, AlgebraicPrime → W.Flag (X i)} {a : ℝ}, W.Marking w C → (∀ᶠ i in I.𝒰, 0 < s i) →
    (∀ᶠ v in I.nearly fun i => (w i).law, (W.generic I).State (fun i => C i (v i)) ∧ (W.generic I).rk (fun i => C i (v i)) (fun _ => .id _) = a) →
    (W.generic I).rk (fun i => W.avg (w i) (s i) (C i)) (fun _ => .id _) = a :=
  @HeightAverageLaws.Marking_rank_average_id _

end

end ShtukaTheory
