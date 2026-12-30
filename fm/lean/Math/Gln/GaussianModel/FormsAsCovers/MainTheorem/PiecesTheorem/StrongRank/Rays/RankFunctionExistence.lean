import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Ranks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

variable (d) in
def opened : ℕ := ((eventually_gt_atTop 0).and (exists_final (d + 1) (delay d))).exists.choose

set_option maxHeartbeats 1600000 in
theorem exists_meters (d K : ℕ) [NeZero d] : ∃ J C : ℕ, K ≤ J ∧ ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ (𝒰 : Ultrafilter ι) ⦃H H' : ι → _⦄ (𝕋 : ι → EvenSiteBaseChange Y)
    ⦃h : ∀ i, Deg (H i)⦄ ⦃p : ∀ i, Deg (H' i)⦄ ⦃ε⦄ ⦃D : ι → _⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i))
    (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))], ε ∈ Set.Icc 0 1 → (∀ i, IsAmple (X.line.self.all.rich (H' i)) (p i)) →
    (∀ᶠ i in 𝒰, (∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i).1) ∧ AreSmall X.line.self (D i) ((N : ℝ)⁻¹ • p i)) →
    ∃ σ : (∀ i, Transport.Test (H' i)) → Ground H 𝕋 → ℝ,
      (∀ t, Transport.Deep X.line 𝒰 t D p 1 → IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N (σ t) ∧ IsMeter 𝒰 (opened d) (followed d J) (fun i => (s i).toCircleProduct (T i)) h p D t (σ t)) ∧
      ∀ ⦃M : Ground H 𝕋⦄ ⦃Γ⦄ ⦃D' : ι → _⦄ ⦃η m⦄, 0 < η → IsUniform 𝒰 h N Γ → (∀ᶠ i in 𝒰, D i ⊆ D' i) → (∀ᶠ i in 𝒰, AreSmall X.line.self (D' i) ((N : ℝ)⁻¹ • p i) ∧
        Values.Covers (Γ i) (zeroSlices (D' i)) (h i) N η (M i) ∧ ∀ n ∈ Set.Icc 1 N, len ((M i).obj (n • h i)) + η ≤ m) →
      ∃ Q, IsTrue 𝒰 (𝕋 := lines 𝕋) p D' C (3 * N * m) Q ∧ (∀ᶠ i in 𝒰, ∃ M' Γ', IsProduct ((s i).toCircleProduct (T i)) (h i) J (N * η) (N * m) (M i) M' ∧
          IsConverted Γ' (p i) (D' i) K (C * (N * (η + ε * m))) (M'.twist (delay d • p i)) (Q i)) ∧
        ∀ t, Transport.Deep X.line 𝒰 t D p 1 → (∀ᶠ i in 𝒰, |σ t M - Transport.value (t i ∘ₗ shift (-(delay d • p i))) (Q i)| ≤ N ^ 2 * (η + ε * m)) ∧
          ∀ a ≥ 0, Transport.Deep X.line 𝒰 t D' p a → |σ t M| ≤ N ^ 2 * (η + (ε + a) * m) := by
  obtain ⟨n, (same : n = opened d), n0, final⟩ := (fun {p : ℕ → Prop} (k : ∃ n, p n) => (⟨_, rfl, k.choose_spec⟩ : ∃ n, n = k.choose ∧ p n))
    ((eventually_gt_atTop 0).and (exists_final (d + 1) (delay d))).exists
  rw [← same]
  obtain ⟨C, true⟩ := final_true (d + 1) n (delay d) K
  obtain ⟨J, true, J0, wide⟩ := (true.and ((eventually_gt_atTop (n + K + C)).and (eventually_ge_atTop (last (d + 1) n + (3 * n ^ 2 + 4 * reward (d + 1) n) + 1 + (d + 1 + 1) + delay d)))).exists
  refine ⟨J, C, by omega, ?_⟩
  filter_upwards [Prime.StrongRankDescent.exists_descent d J, eventually_ge_atTop (3 * J + 1)] with N main l P ι _ X Y 𝒰 H H' 𝕋 h p ε D s T am κ _ _ ⟨ε0, ε1⟩ am' small
  have less {i D} {k : ℕ} (p0 : 0 < k) (le : k ≤ N) (s : AreSmall X.line.self D ((N : ℝ)⁻¹ • p i)) := small_of_le s (am' i).nef (inv_anti₀ (Nat.cast_pos.2 p0) (Nat.cast_le.2 le))
  choose! σ spec using fun t => final (𝕋 := lines 𝕋) (t := t) am' (small.mono fun _ k => less n0 (by omega) k.2)
  have rank t k := (spec t k).isRank am' (fun _ => kind _ _ ∅) wide
  obtain ⟨down, low, near⟩ := main 𝒰 𝕋 s T am am' κ ε0 (small.mono fun i k => k.1.imp fun δ => .imp_right fun k => by rw [← (s i).polar, ← (s i).mid]; exact fun _ => k _)
  refine ⟨down ∘ σ, fun t k => (low _ (rank t k)).imp_right (⟨_, _, spec t k, ·⟩), fun M Γ D' η m pos u sub cover => ?_⟩
  obtain ⟨M', Γ', u, near, has⟩ := near pos u (cover.mono fun _ => .imp_left (less (by omega) (by omega)))
  have le : η ≤ m := let ⟨_, k⟩ := cover.exists; (le_add_of_nonneg_left (len_nonneg _)).trans (k.2.2 1 ⟨le_rfl, by omega⟩)
  have := pos.trans_le le; have : 0 < N := by omega
  obtain ⟨Q, x, z, y⟩ := true (𝕋 := lines 𝕋) (m := 3 * N * m) am' (small.mono fun _ => And.left) (by positivity) u (has.mono fun i k => ⟨k.1, fun n l => by grw [k.2.1 n l, le, ε1]; linarith⟩)
  replace l : (3 * J + 1 : ℝ) * N ≤ N ^ 2 := by rw [sq]; gcongr; exact mod_cast l
  refine ⟨Q, x, (has.and z).mono fun i ⟨k, _, _, z⟩ => ⟨_, _, k.2.2, z⟩, fun t k => ⟨(y (spec t k) sub).1.mono fun i e => ?_, fun a a0 deep => ?_⟩⟩
  · refine (abs_sub_le ..).trans ((add_le_add (near _ (rank t k)) e).trans ?_)
    grw [← l, show C ≤ J by omega, ← sub_nonneg]; ring_nf; positivity
  refine (le_add_of_sub_left_le ((abs_sub_abs_le_abs_sub ..).trans (near _ (rank t k)))).trans ?_
  grw [(y (spec t k) sub).2 a a0 deep, ← l, ← sub_nonneg]; ring_nf; positivity

end FormsAsCovers.Summit.Prime.Rays
