import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.RankConcavity
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open CategoryTheory Limits Pretriangulated Triangles Real Set Topology

variable {T : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [IsTriangulated T]

def Angles.tail {C : Type*} [Triangles C] (σ : Angles C) (β : ℝ) (E : C) : ℝ := σ.above β E + σ.below (-β) E

structure Twice (σ : Angles (Cls T)) (K : ℝ) (M : ℝ → ℝ → ℝ) where
  (ρ ρ' : Rank T)
  K_nonneg : 0 ≤ K
  M_nonneg (β c) : 0 ≤ M β c
  inj {X Y : T} (f : X ⟶ Y) : ρ.rk (𝟙 X) ≤ ρ.rk f + K * σ.below (-(1 / 2)) (cone f)
  inj' {X Y : T} (f : X ⟶ Y) : ρ'.rk (𝟙 X) ≤ ρ'.rk f + K * σ.below (-(1 / 2)) (cone f)
  rk_one (X : T) : ρ.rk (𝟙 X) = σ.h (-(Real.pi / 2)) (cls X)
  rk_le (X : T) : ρ.rk (𝟙 X) ≤ K * σ.above (-2) (cls X)
  rk_id (X : T) : |ρ.rk (𝟙 X) - (σ.Z (cls X)).re| ≤ K * σ.tail (1 / 2) (cls X)
  rk_id' (X : T) : |ρ'.rk (𝟙 X) - ((σ.Z (cls X)).re + (σ.Z (cls X)).im)| ≤ K * σ.tail (1 / 2) (cls X)
  low {β c} {X Y : T} (f : X ⟶ Y) : |β| ≤ 1 / 3 → 1 + β + |β| / 10 < c → ρ'.rk f ≤ c * ρ.rk f + M β c * σ.above β (cls X)
  high {β c} {X Y : T} (f : X ⟶ Y) : |β| ≤ 1 / 3 → c < 1 + β - |β| / 10 → c * ρ.rk f ≤ ρ'.rk f + M β c * σ.below β (cls Y)

def Rank.times (ρ : Rank T) {c : ℝ} (p : 0 ≤ c) : Rank T where
  rk f := c * ρ.rk f
  nonneg f := mul_nonneg p (ρ.nonneg f)
  exact m := by rw [← ρ.exact m, mul_add]
  rk_zero := by simp
  rk_desc m g := by rw [ρ.rk_desc m, mul_add]

private theorem sin_le_mul_cos {β : ℝ} (h : |β| ≤ 1 / 3) : 0 < cos β ∧ sin β ≤ (β + |β| / 10) * cos β := by
  have s : β ^ 2 ≤ 1 / 9 := by nlinarith [sq_abs β, abs_nonneg β]
  have c : 17 / 18 ≤ cos β := by linarith [one_sub_sq_div_two_le_cos (x := β)]
  refine ⟨by linarith, ?_⟩
  obtain p | p := le_or_gt 0 β
  · nlinarith [abs_of_nonneg p, sin_le p]
  · have t := le_tan (neg_nonneg.2 p.le) (by linarith [neg_le_abs β, one_le_pi_div_two])
    rw [tan_eq_sin_div_cos, sin_neg, cos_neg, le_div_iff₀ (by linarith)] at t
    nlinarith [abs_nonneg β]

private theorem exists_slope (β c : ℝ) : ∃ M ≥ 0, |β| ≤ 1 / 3 → β + |β| / 10 < c → ∀ x d w : ℝ, 0 ≤ x →
    (∀ η ∈ Ioc (0 : ℝ) (1 / 4), √2 / 2 * (cos (β + η) * d - sin (β + η) * x) ≤ 3 * (w / η)) → d ≤ c * x + M * w := by
  by_cases h : |β| ≤ 1 / 3 ∧ β + |β| / 10 < c
  swap
  · exact ⟨0, le_rfl, fun a b => (h ⟨a, b⟩).elim⟩
  obtain ⟨p, l⟩ := sin_le_mul_cos h.1
  have e : ∀ᶠ η in 𝓝 0, 0 < cos (β + η) ∧ sin (β + η) < c * cos (β + η) :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using l.trans_lt (mul_lt_mul_of_pos_right h.2 p)))
  obtain ⟨η, ⟨p, l⟩, q, u⟩ := ((e.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  refine ⟨3 / η / (√2 / 2 * cos (β + η)), by positivity, fun _ _ x d w z k => le_of_mul_le_mul_left ?_ (show 0 < √2 / 2 * cos (β + η) by positivity)⟩
  rw [mul_add, ← mul_assoc _ _ w, mul_div_cancel₀ _ (by positivity)]
  linear_combination k η ⟨q, u⟩ + √2 / 2 * x * l.le

theorem exists_twice : ∃ K M, ∀ (T : Type) [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] [IsTriangulated T] (σ : Angles (Cls T)), σ.HasCuts → Nonempty (Twice σ K M) := by
  choose M pM hM using exists_slope
  refine ⟨√2 * 4, fun β c => M β (c - 1) + M (-β) (1 - c), fun T _ _ _ _ _ _ _ σ H => ?_⟩
  have := pi_gt_three
  have := pi_lt_d2
  have q : (1 / 4 : ℝ) ∈ Ioc 0 1 := by norm_num
  have two := mul_self_sqrt zero_le_two
  have big {w : ℝ} (p : 0 ≤ w) : w ≤ √2 * w := le_mul_of_one_le_left p one_lt_sqrt_two.le
  have inj {X Y : T} (f : X ⟶ Y) (s) (l : s ≤ -(π / 4)) : (H.rank s).rk (𝟙 X) ≤ (H.rank s).rk f + 4 * σ.below (-(1 / 2)) (cone f) := by
    linarith [H.rank_id_le s f, σ.h_le_below_div (cone f) (t := s - π) (θ := -(1 / 2)) q (by linarith)]
  have near (X : T) (s) (l : -(π / 2) ≤ s) (u : s ≤ -(π / 4)) : |(H.rank s).rk (𝟙 X) + σ.lin s (cls X)| ≤ 4 * σ.tail (1 / 2) (cls X) := by
    have a := σ.abs_χ_sub_le_above_div (cls X) (t := s + π) (θ := 1 / 2) q (by linarith)
    have b := σ.abs_χ_le_below_div (cls X) (t := s) (θ := -(1 / 2)) q (by linarith)
    rw [σ.lin_add_pi, sub_neg_eq_add] at a
    rw [H.rank_id, Angles.h, Angles.tail, add_assoc]
    exact (abs_add_le ..).trans (by linarith)
  refine ⟨H.rank (-(π / 2)), (H.rank (-(π / 4))).times (sqrt_nonneg 2), by positivity, fun _ _ => add_nonneg (pM ..) (pM ..), fun f => ?_, fun f => ?_,
    H.rank_id _, fun X => ?_, fun X => ?_, fun X => ?_, fun {β c} {X Y : T} f b l => ?_, fun {β c X Y} f b l => ?_⟩ <;> try simp only [Rank.times]
  · linarith [inj f (-(π / 2)) (by linarith), big (σ.below_nonneg (-(1 / 2)) (cone f))]
  · linear_combination √2 * inj f _ le_rfl
  · linarith [H.rank_id (-(π / 2)) X, σ.h_le_above_div (cls X) (t := -(π / 2)) (θ := -2) q (by linarith), big (σ.above_nonneg (-2) (cls X))]
  · have k := near X _ le_rfl (by linarith)
    refine le_trans (le_of_eq ?_) (k.trans (by linarith [big ((abs_nonneg _).trans k)]))
    simp [Angles.lin, sub_eq_add_neg]
  · have k := mul_le_mul_of_nonneg_left (near X _ (by linarith) le_rfl) (abs_nonneg √2)
    rw [← abs_mul, abs_of_nonneg (sqrt_nonneg 2), ← mul_assoc, Angles.lin, sin_neg, cos_neg, sin_pi_div_four, cos_pi_div_four] at k
    convert k using 2
    linear_combination ((σ.Z (cls X)).re + (σ.Z (cls X)).im) / 2 * two
  · have k := hM β (c - 1) b (by linarith) _ (√2 * (H.rank (-(π / 4))).rk f - (H.rank (-(π / 2))).rk f) (σ.above β (cls X))
      ((H.rank (-(π / 2))).nonneg f) fun η ⟨p, u⟩ => by
        obtain ⟨_, _⟩ := abs_le.1 b
        have k := H.rank_low f (a := β + η - π) (b := -(π / 2)) (c := -(π / 4)) (β := β) (by linarith) (by linarith) (by linarith) ⟨p, by linarith⟩
          (by linarith)
        simp only [sin_sub, cos_sub, sin_neg, cos_neg, sin_pi, cos_pi, sin_pi_div_four, cos_pi_div_four, sin_pi_div_two, cos_pi_div_two] at k
        linear_combination k + cos (β + η) * (H.rank (-(π / 4))).rk f / 2 * two
    linarith [mul_nonneg (pM (-β) (1 - c)) (σ.above_nonneg β (cls X))]
  · have k := hM (-β) (1 - c) (by rwa [abs_neg]) (by linarith [abs_neg β]) _ ((H.rank (-(π / 2))).rk f - √2 * (H.rank (-(π / 4))).rk f)
      (σ.below β (cls Y)) ((H.rank (-(π / 2))).nonneg f) fun η ⟨p, u⟩ => by
        obtain ⟨_, _⟩ := abs_le.1 b
        have k := H.rank_high f (a := -(π / 2)) (b := -(π / 4)) (c := -(-β + η)) (β := β) (by linarith) (by linarith) (by linarith) ⟨p, by linarith⟩
          (by linarith)
        simp only [sin_sub, sin_neg, cos_neg, sin_pi_div_four, cos_pi_div_four, sin_pi_div_two, cos_pi_div_two] at k
        linear_combination k - cos (-β + η) * (H.rank (-(π / 4))).rk f / 2 * two
    linarith [mul_nonneg (pM β (c - 1)) (σ.below_nonneg β (cls Y))]

end SteinbergRankThree.Picard.Slices
