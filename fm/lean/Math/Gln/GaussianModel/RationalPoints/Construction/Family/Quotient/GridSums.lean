import Gln.GaussianModel.RationalPoints.Construction.Instability.PieceInstability

namespace GaussianFoundations.Points.Construction
open Finset SlopeInstability MeasureTheory
open scoped ENNReal
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d : α → ℝ} {Y Y' : α} {g I θ : ℝ}

structure Spread (C : α → Prop) (d : α → ℝ) (Y Y' : α) (g I : ℝ) : Prop where
  mean : d Y' - d Y = g * (rk Y' - rk Y)
  nonneg : 0 ≤ I
  le : pieceMeanSquareSlope C (tilt d g) Y Y' ≤ .ofReal I

private theorem exists_samples {F : ℝ → ℝ≥0∞} (a : Antitone F) (n : 0 ≤ I) (h : ∫⁻ u in Set.Ioi 0, F u ≤ .ofReal I) (pos : 0 < θ) :
    ∃ f : ℕ → ℝ, (∀ m, ∑ i ∈ range m, f i ≤ I / θ) ∧ ∀ (i : ℕ) r, .ofReal r ≤ F (θ * (i + 1)) → r ≤ f i := by
  have s (m : ℕ) : (∑ i ∈ range m, F (θ * (i + 1))) * .ofReal θ ≤ ∫⁻ u in Set.Ioc 0 (θ * m), F u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, add_mul, Nat.cast_succ, ← Set.Ioc_union_Ioc_eq_Ioc (b := θ * m) (by positivity) (by linarith),
        lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
      exact add_le_add ih (le_trans (by simp [mul_add]) (setLIntegral_mono' measurableSet_Ioc fun _ h => a h.2))
  have t (m : ℕ) : ∑ i ∈ range m, F (θ * (i + 1)) ≤ .ofReal (I / θ) := by
    rw [ENNReal.ofReal_div_of_pos pos, ENNReal.le_div_iff_mul_le (by simp [pos]) (by simp)]
    exact (s m).trans ((lintegral_mono_set Set.Ioc_subset_Ioi_self).trans h)
  have fin (i : ℕ) : F (θ * (i + 1)) ≠ ⊤ := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top (by simp) (t (i + 1))) i (by simp)
  exact ⟨fun i => (F (θ * (i + 1))).toReal, fun m => (ENNReal.toReal_sum fun i _ => fin i).ge.trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (t m)), fun i _ => (ENNReal.ofReal_le_iff_le_toReal (fin i)).1⟩

namespace Spread
variable (h : Spread C d Y Y' g I)
include h

private theorem half : (∫⁻ u in Set.Ioi 0, SlopeInstability.above C (tilt d g) Y Y' u) + ∫⁻ u in Set.Iic 0, SlopeInstability.below C (tilt d g) Y Y' u ≤ .ofReal I :=
  le_trans (by rw [pieceMeanSquareSlope, two_mul]; exact le_self_add) h.le

theorem above (pos : 0 < θ) : ∃ f : ℕ → ℝ, (∀ m, ∑ i ∈ range m, f i ≤ I / θ) ∧
    ∀ (i : ℕ) S, C S → Y ≤ S → S ≤ Y' → d S - d Y - (g + θ * (i + 1)) * (rk S - rk Y) ≤ f i :=
  (exists_samples antitone_above h.nonneg (le_self_add.trans h.half) pos).imp fun _ k => ⟨k.1, fun i S c l l' =>
    k.2 i _ (le_iSup₂_of_le S ⟨c, l, l'⟩ (ENNReal.ofReal_le_ofReal (by simp only [tilt]; linarith)))⟩

theorem below (pos : 0 < θ) : ∃ f : ℕ → ℝ, (∀ m, ∑ i ∈ range m, f i ≤ I / θ) ∧
    ∀ (i : ℕ) S, C S → Y ≤ S → S ≤ Y' → d S - d Y' + (g - θ * (i + 1)) * (rk Y' - rk S) ≤ f i := by
  refine (exists_samples (F := fun u => SlopeInstability.below C (tilt d g) Y Y' (-u)) (fun _ _ l => monotone_below (neg_le_neg l)) h.nonneg
    (le_trans ?_ (le_add_self.trans h.half)) pos).imp fun _ k => ⟨k.1, fun i S c l l' =>
      k.2 i _ (le_iSup₂_of_le S ⟨c, l, l'⟩ (ENNReal.ofReal_le_ofReal (by simp only [tilt]; linarith)))⟩
  rw [← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb measurableEmbedding_neg _ (.Iic (0 : ℝ))]
  exact lintegral_mono_set fun u m => by simpa using le_of_lt m

theorem le_sqrt {S} (c : C S) (l : Y ≤ S) (l' : S ≤ Y') : d S - d Y - g * (rk S - rk Y) ≤ 2 * √(I * (rk Y' - rk Y)) := by
  obtain rfl | lt := l.eq_or_lt
  · simp
  have r := sub_pos.2 (rk_strictMono lt)
  generalize e : d S - d Y - g * (rk S - rk Y) = x
  obtain n | p := le_or_gt x 0
  · exact n.trans (by positivity)
  obtain ⟨θ, pos, rfl⟩ : ∃ θ > 0, x = 2 * (θ * (rk S - rk Y)) := ⟨x / 2 / (rk S - rk Y), by positivity, by field_simp⟩
  obtain ⟨f, a, b⟩ := h.above pos
  have : θ * (rk S - rk Y) * θ ≤ I := (le_div_iff₀ pos).1 (by have := a 1; have := b 0 S c l l'; simp only [sum_range_one, Nat.cast_zero] at *; linarith)
  gcongr 2 * ?_
  exact Real.le_sqrt_of_sq_le (by nlinarith [rk_mono l', h.nonneg])

end Spread

theorem sum_by_parts {Ω : Type*} [DecidableEq Ω] {x R : Finset Ω → ℝ} {f E : ℕ → ℝ} (pos : 0 ≤ θ) (A : Finset Ω)
    (step : ∀ S ⊆ A, ∀ u ∈ A, u ∉ S → x S - x (insert u S) ≤ f #S + θ * (#S + 1) * (R S - R (insert u S))) (le : ∀ S ⊆ A, R S ≤ E #S) :
    x ∅ - x A + θ * #A * R A ≤ ∑ i ∈ range #A, f i + θ * ∑ i ∈ range #A, E i := by
  refine induction_on' A (by simp) fun u S m l n ih => ?_
  simp only [card_insert_of_notMem n, sum_range_succ, Nat.cast_succ]
  linarith [step S l u m n, mul_le_mul_of_nonneg_left (le S l) pos]

end GaussianFoundations.Points.Construction
