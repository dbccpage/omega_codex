import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.ScaleInvariance

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓈 : Scale V) {X G : Sys Ω} {N A A' K : Ω.Sub Unit} {v w η Λ Λ' U ε : ℝ} {p : Sys Ω × ℝ}

def padUltrafilter (v : ℝ) : Ultrafilter (Sys Ω × ℝ) := if h : 0 < v then @Ultrafilter.of _ (𝓈.pads v) (𝓈.pads_neBot h) else pure (1, 1)

theorem saturating_pads_le_pads (h : 0 < v) : padUltrafilter 𝓈 v ≤ 𝓈.pads v := by
  have := 𝓈.pads_neBot h
  simpa [padUltrafilter, h] using Ultrafilter.of_le _

theorem eventually_padUltrafilter_over (v : ℝ) : ∀ᶠ p : Sys Ω × ℝ in padUltrafilter 𝓈 v, p.1.Over V.const V.field ∧ 0 < p.2 := by
  by_cases h : 0 < v
  exacts [saturating_pads_le_pads 𝓈 h (𝓈.eventually_pad h), by simp [padUltrafilter, h]]

def fill (v : ℝ) (X : Sys Ω) (Λ : ℝ) : ℝ := limUnder (padUltrafilter 𝓈 v).1 fun p => (p.1 * X).raw V.const (p.2 * Λ) / (p.2 * p.1.rank)

structure Guides (v U ε : ℝ) (p : Sys Ω × ℝ) : Prop where
  «over» : p.1.Over V.const V.field
  pos : 0 < p.2
  le {X K : Sys Ω} {Λ} : V.const X.source → K.IsSub V.const (p.1 * X) → Λ ∈ Icc 0 U →
    p.2 * (p.1.rank * (fill 𝓈 v X Λ - ε * X.rank) - fill 𝓈 v K Λ) ≤ (p.1 * X).size - K.size

variable (V) in
theorem eventually_width (z : 0 < w) : ∀ᶠ η in 𝓝[>] 0, ∀ 𝓈 : Scale V, ∀ᶠ p in 𝓈.pads η, 𝓈.Width p.1 w := by
  obtain ⟨C, c⟩ := Scale.pad_width V
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const z)] with η n l 𝓈
  exact (c 𝓈 η n).mono fun _ h => 𝓈.width_mono h l

variable {𝓈}

section
variable (x : V.const X.source) (l : 0 ≤ Λ)
include x l

theorem eventually_raw_div_mem_Icc (v) : ∀ᶠ p : Sys Ω × ℝ in padUltrafilter 𝓈 v, (p.1 * X).raw V.const (p.2 * Λ) / (p.2 * p.1.rank) ∈ Icc 0 (Λ * X.rank) := by
  filter_upwards [eventually_padUltrafilter_over 𝓈 v] with p ⟨o, k⟩
  have z := mul_pos k o.pos
  refine ⟨div_nonneg (Sys.unnormalised_nonneg (by positivity)) z.le, (div_le_iff₀ z).2 ?_⟩
  exact (Sys.raw_le_mul_rank (Sys.source_mem_mul o.source x) (by positivity)).trans_eq (by rw [Sys.rank_mul]; ring)

theorem tendsto_fill (v) : Tendsto (fun p : Sys Ω × ℝ => (p.1 * X).raw V.const (p.2 * Λ) / (p.2 * p.1.rank)) (padUltrafilter 𝓈 v) (𝓝 (fill 𝓈 v X Λ)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((padUltrafilter 𝓈 v).map _) (eventually_raw_div_mem_Icc x l v)).imp fun _ h => h.2)

theorem fill_mem (v) : fill 𝓈 v X Λ ∈ Icc 0 (Λ * X.rank) := isClosed_Icc.mem_of_tendsto (tendsto_fill x l v) (eventually_raw_div_mem_Icc x l v)

theorem le_fill {c : ℝ} (z : 0 < v) (h : ∀ᶠ p in 𝓈.pads v, p.2 * p.1.rank * c ≤ (p.1 * X).raw V.const (p.2 * Λ)) : c ≤ fill 𝓈 v X Λ :=
  ge_of_tendsto (tendsto_fill x l v) <| by
    filter_upwards [eventually_padUltrafilter_over 𝓈 v, saturating_pads_le_pads 𝓈 z h] with p ⟨o, k⟩ h using (le_div_iff₀' (mul_pos k o.pos)).2 h

theorem fill_mono (le : Λ ≤ Λ') : fill 𝓈 v X Λ ≤ fill 𝓈 v X Λ' :=
  le_of_tendsto_of_tendsto (tendsto_fill x l v) (tendsto_fill x (l.trans le) v) <| by
    filter_upwards [eventually_padUltrafilter_over 𝓈 v] with p ⟨o, k⟩
    have := o.pos
    gcongr

theorem tendsto_hull (v) : Tendsto (fun p : Sys Ω × ℝ => X.rank * ((p.1 * X).hull V.const (p.2 * Λ) / p.2)) (padUltrafilter 𝓈 v) (𝓝 (fill 𝓈 v X Λ)) := by
  refine (tendsto_fill x l v).congr' ?_
  filter_upwards [eventually_padUltrafilter_over 𝓈 v] with p ⟨o, k⟩
  rw [← mul_div_assoc, mul_comm p.1, Sys.rank_mul_hull_mul x o (by positivity)]; ring

end

theorem deficit_anti (n : V.const N) (l : 0 ≤ Λ) (le : A ≤ A') (v) : Λ * exc N A' - fill 𝓈 v (sys N A') Λ ≤ Λ * exc N A - fill 𝓈 v (sys N A) Λ := by
  have t (A) := (tendsto_hull (𝓈 := 𝓈) (X := sys N A) (Sys.source_mem_sys.2 n) l v).const_sub (Λ * exc N A)
  refine le_of_tendsto_of_tendsto (t _) (t _) ?_
  filter_upwards [eventually_padUltrafilter_over 𝓈 v] with p ⟨o, k⟩
  simp only [Sys.rank_sys, mul_comm p.1]
  linear_combination (norm := (apply le_of_eq; field)) Sys.deficit_mul_quot n o (mul_nonneg k.le l) le / p.2

variable [Complete Ω]

theorem fill_le_mul (g : V.const G.source) (x : V.const X.source) (l : 0 ≤ Λ) (v) : G.rank * fill 𝓈 v X Λ ≤ fill 𝓈 v (G * X) Λ := by
  refine le_of_tendsto_of_tendsto ((tendsto_fill x l v).const_mul _) (tendsto_fill (Sys.source_mem_mul g x) l v) ?_
  filter_upwards [eventually_padUltrafilter_over 𝓈 v] with p ⟨o, k⟩
  have := o.pos
  grw [mul_comm G, ← mul_assoc p.1, ← Sys.unnormalizedHull_le_mul V.polarised_const_rich (Sys.source_mem_mul o.source x) g (by positivity)]
  exact le_of_eq (by ring)

namespace Guides
variable (h : Guides 𝓈 v U ε p) (x : V.const X.source) (l : Λ ∈ Icc 0 U)
include h x l

theorem minimiser (e : sys N A = p.1 * X) (m : IsMinimiser V.const (p.2 * Λ) N A K) :
    p.2 * (p.1.rank * (fill 𝓈 v X Λ - ε * X.rank) + (Λ * exc K A - fill 𝓈 v (sys K A) Λ)) ≤ (p.1 * X).raw V.const (p.2 * Λ) := by
  have := h.le x (e ▸ Sys.isSub_sys m.mem m.le A) l
  rw [← e, Sys.size_sys, Sys.size_sys] at this
  rw [← e, Sys.raw_sys_eq_unnormalisedHull, m.eq, excess_eq_rank_sub_rank_inf₂ N, inf_eq_right.2 m.le]
  linarith

theorem le_rawHull_of_fill : p.2 * p.1.rank * (fill 𝓈 v X Λ - ε * X.rank) ≤ (p.1 * X).raw V.const (p.2 * Λ) := by
  have m := isMinimiser (Sys.source_mem_mul h.over.source x) (mul_nonneg h.pos.le l.1) (p.1 * X).kernel
  have b := (fill_mem (𝓈 := 𝓈) (X := sys _ (p.1 * X).kernel) (Sys.source_mem_sys.2 m.mem) l.1 v).2
  rw [Sys.rank_sys] at b
  linarith [h.minimiser x l (Sys.sys_source _) m, mul_le_mul_of_nonneg_left b h.pos.le]

end Guides

variable (sharp : V.IsSharp)
include sharp

theorem exists_ratio (U) (e : 0 < ε) : ∃ δ > 0, ∀ 𝓈 : Scale V, ∀ η > 0, ∀ v ∈ Ioc 0 (δ * η), (∀ᶠ p in 𝓈.pads η, Guides 𝓈 v U ε p) ∧
    ∀ G, 𝓈.Width G (δ * η) → ∀ X : Sys Ω, V.const X.source → ∀ Λ ∈ Icc 0 U, fill 𝓈 v (G * X) Λ ≤ G.rank * (fill 𝓈 η X Λ + ε * X.rank) := by
  obtain ⟨a, a0, small⟩ := exists_pos_mul_lt e U
  obtain ⟨δ, d, h⟩ := Scale.stable sharp a0
  refine ⟨δ, d, fun 𝓈 η n v ⟨v0, le⟩ => ?_⟩
  replace h := h 𝓈 (v / η) ⟨by positivity, (div_le_iff₀ n).2 le⟩ η n
  rw [div_mul_cancel₀ _ n.ne'] at h
  have err {Λ} (l : Λ ∈ Icc 0 U) : a * Λ ≤ ε := by nlinarith [l.2]
  constructor
  · filter_upwards [h 1 (𝓈.width_mono 𝓈.width_one (by positivity)), 𝓈.eventually_pad n] with p h ⟨o, k⟩
    refine ⟨o, k, fun {X K Λ} x s l => ?_⟩
    have r := o.pos
    obtain z | z := X.rank_nonneg.eq_or_lt'
    · grw [(fill_mem x l.1 v).2, ← (fill_mem s.source l.1 v).1, z, s.size_le]; simp
    refine le_of_tendsto (((((tendsto_hull x l.1 v).sub_const _).const_mul _).sub (tendsto_hull s.source l.1 v)).const_mul _) ?_
    filter_upwards [saturating_pads_le_pads 𝓈 v0 h] with q h
    have := (h ⟨x, trivial, z⟩ s l.1).trans (add_le_add_left (add_le_add_right (err l) _) _)
    simp only [mul_one, Sys.rank_mul] at this
    generalize Sys.hull (q.1 * X) _ _ / _ = b, Sys.hull (q.1 * K) _ _ / _ = c at this ⊢
    linear_combination (norm := (apply le_of_eq; field)) p.2 * p.1.rank * X.rank * this
  intro G g X x Λ l
  have og := 𝓈.width_over g
  refine ge_of_tendsto (((tendsto_hull x l.1 η).add_const _).const_mul _) ?_
  filter_upwards [saturating_pads_le_pads 𝓈 n (h G g), eventually_padUltrafilter_over 𝓈 η] with p h o
  refine le_of_tendsto (tendsto_hull (Sys.source_mem_mul og.source x) l.1 v) ?_
  filter_upwards [saturating_pads_le_pads 𝓈 v0 h, eventually_padUltrafilter_over 𝓈 v] with q h ⟨oq, k⟩
  have := (Variety.Controls.hull_le h o ⟨oq.mul og, k⟩ x l.1 a0.le).trans (add_le_add_right (err l) _)
  rw [Sys.rank_mul, ← mul_assoc q.1]
  linarith [mul_le_mul_of_nonneg_left this (mul_nonneg G.rank_nonneg X.rank_nonneg)]

theorem eventually_guides (U) (e : 0 < ε) (n : 0 < η) : ∀ᶠ v in 𝓝[>] 0, ∀ 𝓈 : Scale V, ∀ᶠ p in 𝓈.pads η, Guides 𝓈 v U ε p := by
  obtain ⟨δ, d, h⟩ := exists_ratio sharp U e
  filter_upwards [Ioc_mem_nhdsGT (mul_pos d n)] with v m 𝓈 using (h 𝓈 η n v m).1

theorem exists_absorbs (l : 0 ≤ Λ) (e : 0 < ε) (n : 0 < η) : ∃ w > 0, ∀ 𝓈 : Scale V, ∀ v ∈ Ioc 0 w, ∀ G, 𝓈.Width G w → ∀ X : Sys Ω, V.const X.source →
    fill 𝓈 v (G * X) Λ ≤ G.rank * (fill 𝓈 η X Λ + ε * X.rank) :=
  have ⟨_, d, h⟩ := exists_ratio sharp Λ e
  ⟨_, mul_pos d n, fun 𝓈 v m G g X x => (h 𝓈 η n v m).2 G g X x Λ ⟨l, le_rfl⟩⟩

open Finset in
theorem eventually_plateau (J : ℕ) (U) (e : 0 < ε) (z : 0 < w) {P : ℝ → Prop} (good : ∀ᶠ v in 𝓝[>] 0, P v) :
    ∀ᶠ v in 𝓝[>] 0, ∀ (𝓈 : Scale V) (X : Sys Ω), V.const X.source → ∀ u : ℕ → ℝ, (∀ j < J, u j ∈ Set.Icc 0 U) → ∃ v' p, P v' ∧ 𝓈.Width p.1 w ∧ Guides 𝓈 v' U ε p ∧
      (∀ Y : Sys Ω, V.const Y.source → ∀ Λ ∈ Set.Icc 0 U, fill 𝓈 v Y Λ ≤ fill 𝓈 v' Y Λ + ε * Y.rank) ∧
        ∀ j < J, (p.1 * X).raw V.const (p.2 * u j) ≤ p.2 * p.1.rank * (fill 𝓈 v' X (u j) + ε * X.rank) := by
  obtain ⟨a, a0, small⟩ := exists_pos_mul_lt e (J + 1)
  have ae : a ≤ ε := by nlinarith [J.cast_nonneg (α := ℝ)]
  obtain ⟨δ₀, d, ratio⟩ := exists_ratio sharp U a0
  obtain ⟨δ, d0, d1, le⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ δ₀ := ⟨_, lt_min one_pos d, min_le_left .., min_le_right ..⟩
  have mem {η v} (n : 0 < η) (m : v ∈ Set.Ioc 0 (δ * η)) : v ∈ Set.Ioc 0 (δ₀ * η) := ⟨m.1, m.2.trans (by gcongr)⟩
  have mono {𝓈 η v} (n : 0 < η) (m : v ∈ Set.Ioc 0 (δ * η)) := (ratio 𝓈 η n v (mem n m)).2 1 (𝓈.width_mono 𝓈.width_one (by positivity))
  simp only [Sys.rank_one, one_mul] at mono
  obtain ⟨η, (n : 0 < η), good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (good.and (eventually_width V z))
  replace good (i : ℕ) := @good (δ ^ i * η) ⟨by positivity, mul_le_of_le_one_left n.le (pow_le_one₀ d0.le d1)⟩
  obtain ⟨I, large⟩ := exists_nat_gt (J * U / a)
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ * (δ ^ (I + 1) * η) by positivity)] with v m 𝓈 X x u hu
  have r := X.rank_nonneg
  let f (i : ℕ) := ∑ j ∈ range J, fill 𝓈 (δ ^ i * η) X (u j)
  obtain ⟨i, hi, flat⟩ : ∃ i ∈ range (I + 1), f i - f (i + 1) ≤ a * X.rank := by
    refine exists_le_of_sum_le (by simp) ?_
    have lo : 0 ≤ f (I + 1) := sum_nonneg fun j m => (fill_mem x (hu j (mem_range.1 m)).1 _).1
    have hi : f 0 ≤ ∑ _ ∈ range J, U * X.rank := sum_le_sum fun j m => by
      grw [(fill_mem x (hu j (mem_range.1 m)).1 _).2, (hu j (mem_range.1 m)).2]
    simp only [sum_range_sub', sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hi ⊢
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ a0).1 large).le r, mul_nonneg a0.le r]
  have pos : 0 < δ ^ i * η := by positivity
  have next : δ ^ (i + 1) * η ∈ Set.Ioc 0 (δ * (δ ^ i * η)) := ⟨by positivity, le_of_eq (by ring)⟩
  have each (j) (m : j ∈ range J) : ∀ᶠ p : Sys Ω × ℝ in padUltrafilter 𝓈 (δ ^ i * η),
      (p.1 * X).raw V.const (p.2 * u j) / (p.2 * p.1.rank) ≤ fill 𝓈 (δ ^ (i + 1) * η) X (u j) + ε * X.rank := by
    have l := (hu j (mem_range.1 m)).1
    obtain z | z := r.eq_or_lt'
    · exact (eventually_raw_div_mem_Icc x l _).mono fun _ h => h.2.trans (by simpa [z] using (fill_mem x l _).1)
    refine (tendsto_fill x l _).eventually_le_const ?_
    have := single_le_sum (fun j m => sub_nonneg.2 (mono (𝓈 := 𝓈) pos next X x _ (hu j (mem_range.1 m)))) m
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
    linarith [mul_lt_mul_of_pos_right small z, mul_pos a0 z]
  obtain ⟨p, each, width, g⟩ := (((eventually_all_finset _).2 each).and (saturating_pads_le_pads 𝓈 pos (((good i).2 𝓈).and (ratio 𝓈 _ pos _ (mem pos next)).1))).exists
  have k := g.pos
  have := g.over.pos
  refine ⟨_, p, (good (i + 1)).1, width, ⟨g.over, k, fun {Y _ _} y s l => le_trans (by have := Y.rank_nonneg; gcongr) (g.le y s l)⟩, fun Y y Λ l => ?_,
    fun j l => (div_le_iff₀' (by positivity)).1 (each j (mem_range.2 l))⟩
  have := Y.rank_nonneg
  grw [← ae]
  exact mono (by positivity) ⟨m.1, by grw [m.2, pow_le_pow_of_le_one d0.le d1 (show i + 1 ≤ I + 1 from mem_range.1 hi)]⟩ Y y Λ l

theorem eventually_solid (z : 0 < w) {y : ℝ} (l : y < 1) : 
    ∀ᶠ s in 𝓝[>] 0, ∀ 𝓈 : Scale V, ∀ v > 0, ∃ ξ, 𝓈.Width ξ w ∧ y * s ^ 2 * ξ.rank ≤ fill 𝓈 v ξ (s ^ 2) := by
  obtain ⟨C, c⟩ := Scale.pad_width V
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const z)]
    with s (s0 : 0 < s) le 𝓈 v v0
  obtain ⟨n, h, n0⟩ := ((𝓈.eventually_pad_pow sharp (sub_pos.2 l) (div_pos v0 s0)).and (eventually_gt_atTop 0)).exists
  have p : 0 < s / n := by positivity
  have := 𝓈.pads_neBot p
  obtain ⟨m, h, c⟩ := ((h s s0).and (c 𝓈 _ p)).exists
  have pow (j : ℕ) : 𝓈.Width (m.1 ^ j) (j * (C * (s / n))) := by
    induction j with
    | zero => simpa using 𝓈.width_one
    | succ j i => simpa [pow_succ, add_mul] using 𝓈.width_mul i c
  have o := 𝓈.width_over (pow n)
  rw [div_mul_cancel₀ _ s0.ne'] at h
  refine ⟨_, 𝓈.width_mono (pow n) (le_trans (le_of_eq (by field)) le), le_fill o.source (sq_nonneg s) v0 ?_⟩
  filter_upwards [h, 𝓈.eventually_pad v0] with q h ⟨oq, _⟩
  rw [(oq.mul o).raw_eq_rank_mul_hull]
  exact le_trans (by rw [Sys.rank_mul]; linarith) (mul_le_mul_of_nonneg_left h (oq.mul o).pos.le)

end SteinbergRankThree.Hodge.Minkowski
