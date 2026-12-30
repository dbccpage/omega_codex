import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.LongCutBounds
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.SubsystemDimensions

noncomputable section

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family
open Riemann (plain over_plain)

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V) {W X Y Z G K O R S T : ℕ → Sys Ω} {σ τ ρ : ℝ} {k : ℕ → ℕ} {i j : ℕ}

structure Pencil (W : ℕ → Sys Ω) : Prop where
  «over» : 𝓕.Over W
  size : ∀ᶠ n in 𝓕.𝒰, (W n).size = 2 * (W n).rank

structure Cuts (W : ℕ → Sys Ω) (k : ℕ → ℕ) (i : ℕ) (X S : ℕ → Sys Ω) (σ : ℝ) : Prop where
  pencil : Pencil 𝓕 W
  whole : 𝓕.Over X
  long : ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, Long V.const (W n) (i * k n) (δ / k n * (X n).rank) (X n) (S n)
  share : Tendsto (fun n => (S n).rank / ((W n).rank ^ (i * k n) * (X n).rank)) 𝓕.𝒰 (𝓝 σ)

def Has (W : ℕ → Sys Ω) (k : ℕ → ℕ) (i : ℕ) (X : ℕ → Sys Ω) (σ : ℝ) : Prop := ∃ O S τ, 𝓕.Null O ∧ Cuts 𝓕 W k i (O * X) S τ ∧ σ ≤ τ

variable {𝓕}

theorem Pencil.exists_zero (w : Pencil 𝓕 W) (k i) (x : 𝓕.Over X) : ∃ S, Cuts 𝓕 W k i X S 0 := by
  choose S z h using fun n => Pads.exists_zero V.const (W n) (i * k n) (X n)
  exact ⟨S, w, x, fun δ d => .of_forall fun n => (h n).mono (by have := (X n).rank_nonneg; positivity), by simp [z]⟩

theorem Pencil.cuts (w : Pencil 𝓕 W) (k) (x : 𝓕.Over X) : Cuts 𝓕 W k 0 X X 1 :=
  ⟨w, x, fun _ _ => by simpa [Long] using (HasShare.refl x).sub, by simpa using (HasShare.refl x).share⟩

private theorem mul_div_le {δ : ℝ} (d : 0 ≤ δ) (k : ℕ) : k * (δ / k) ≤ δ := by
  rw [mul_div_left_comm]; exact mul_le_of_le_one_right d (div_self_le_one _)

private theorem share_le [Complete Ω] {δ} (d : 0 < δ) (w : Pencil 𝓕 W) (x : 𝓕.Over X)
    (h : ∀ᶠ n in 𝓕.𝒰, Long V.const (W n) (i * k n) (δ / k n * (X n).rank) (X n) (S n)) :
    ∀ᶠ n in 𝓕.𝒰, (S n).rank / ((W n).rank ^ (i * k n) * (X n).rank) ∈ Set.Icc 0 (1 + i * δ) := by
  filter_upwards [w.over, w.size, x, h] with n w s x h
  have := w.pos; have := x.pos; have := (S n).rank_nonneg
  have a := h.rawHull_le_rank_pow_mul V.polarised_const_rich x.source w.source s (source_pow w.source 0) zero_le_one
  have b : (S n).raw V.const 1 = 1 * (S n).rank := unnormalisedHull_of_le_one h.source zero_le_one le_rfl
  simp only [pow_zero, mul_one, one_mul, Sys.rank_one, b, Nat.cast_mul] at a
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  linear_combination a + (W n).rank ^ (i * k n) * (Sys.raw_le_mul_rank x.source zero_le_one + i * (X n).rank * mul_div_le d.le (k n))

theorem Pencil.exists_cuts [Complete Ω] {P : ℕ → Sys Ω → Prop} (w : Pencil 𝓕 W) (x : 𝓕.Over X)
    (h : ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, ∃ S, Long V.const (W n) (i * k n) (δ / k n * (X n).rank) (X n) S ∧ P n S) :
    ∃ S σ, Cuts 𝓕 W k i X S σ ∧ ∀ᶠ n in 𝓕.𝒰, P n (S n) := by
  obtain ⟨S, s⟩ := exists_diagonal_pos h fun {_ _ n _} _ l h => ⟨h.1.mono (by have := (X n).rank_nonneg; gcongr), h.2⟩
  simp only [eventually_and] at s
  exact ⟨S, _, ⟨w, x, fun δ d => (s δ d).1, 𝓕.tendsto_lim (share_le one_pos w x (s 1 one_pos).1)⟩, (s 1 one_pos).2⟩

namespace Cuts
variable (h : Cuts 𝓕 W k i X S σ)
include h

theorem pos : ∀ᶠ n in 𝓕.𝒰, 0 < (W n).rank ∧ 0 < (X n).rank := (h.pencil.over.and h.whole).mono fun _ h => ⟨h.1.pos, h.2.pos⟩

theorem isSub : ∀ᶠ n in 𝓕.𝒰, (S n).IsSub V.const (X n * plain (W n) ^ (i * k n)) := by
  filter_upwards [h.long 1 one_pos, h.pencil.over] with n h w using h.isSub w.source

theorem sourced : 𝓕.Sourced S := h.isSub.mono fun _ h => h.source

theorem nonneg : 0 ≤ σ := ge_of_tendsto h.share (h.pos.mono fun n ⟨_, _⟩ => div_nonneg (S n).rank_nonneg (by positivity))

theorem «over» (p : 0 < σ) : 𝓕.Over S := by
  filter_upwards [h.isSub, h.whole, h.pencil.over, h.share.eventually_const_lt p] with n s x w p
  exact s.over (x.mul ((over_plain w _).pow _)) ((S n).rank_nonneg.lt_of_ne' fun z => by simp [z] at p)

theorem mul_right (y : 𝓕.Over Y) : Cuts 𝓕 W k i (X * Y) (S * Y) σ := by
  refine ⟨h.pencil, h.whole.mul y, fun δ d => ?_, h.share.congr' (y.mono fun n y => ?_)⟩
  · filter_upwards [h.long δ d, y] with n h y using by simpa [mul_assoc] using h.mul y.source
  · simp [← mul_assoc, mul_div_mul_right _ _ y.pos.ne']

theorem mul_left (y : 𝓕.Over Y) : Cuts 𝓕 W k i (Y * X) (Y * S) σ := by simpa only [mul_comm] using h.mul_right y

theorem left (s : 𝓕.HasShare X Y τ) (y : 𝓕.Over Y) : Cuts 𝓕 W k i Y S (σ * τ) := by
  refine ⟨h.pencil, y, fun δ d => ?_, (h.share.mul s.share).congr' (h.pos.mono fun n ⟨_, _⟩ => by field_simp)⟩
  filter_upwards [h.long δ d, s.sub] with n h s using (h.left s).mono (by grw [s.rank_le])

theorem right (s : 𝓕.HasShare T S τ) : Cuts 𝓕 W k i X T (τ * σ) := by
  refine ⟨h.pencil, h.whole, fun δ d => ?_, (s.share.mul h.share).congr' (s.sub.mono fun n s => ?_)⟩
  · filter_upwards [h.long δ d, s.sub] with n h s using h.right s
  obtain z | z := eq_or_ne (S n).rank 0
  exacts [by simp [(s.rank_le.trans z.le).antisymm (T n).rank_nonneg], div_mul_div_cancel₀ z]

theorem hasShare (h' : Cuts 𝓕 W k i X R τ) (s : ∀ᶠ n in 𝓕.𝒰, (S n).IsSub V.const (R n)) : σ ≤ τ ∧ (0 < τ → 𝓕.HasShare S R (σ / τ)) := by
  refine ⟨le_of_tendsto_of_tendsto h.share h'.share ?_, fun p => ⟨s, (h.share.div h'.share p.ne').congr' ?_⟩⟩ <;>
    filter_upwards [h.pos, s] with n ⟨_, _⟩ s
  exacts [by grw [s.rank_le], div_div_div_cancel_right₀ (by positivity) ..]

variable [Complete Ω]

theorem le_one : σ ≤ 1 := le_of_forall_pos_le_add fun ε e => by
  have d : 0 < ε / (i + 1) := by positivity
  refine (le_of_tendsto h.share ((share_le d h.pencil h.whole (h.long _ d)).mono fun _ h => h.2)).trans ?_
  field_simp
  linarith

theorem trans (h' : Cuts 𝓕 W k j S T τ) : Cuts 𝓕 W k (j + i) X T (τ * σ) := by
  refine ⟨h.pencil, h.whole, fun δ d => ?_, (h'.share.mul h.share).congr' ?_⟩
  · filter_upwards [h.long δ d, h'.long _ (half_pos d), h.pos, h.share.eventually_le_const (h.le_one.trans_lt one_lt_two)] with n a b ⟨_, _⟩ s
    rw [div_le_iff₀ (by positivity)] at s
    rw [add_mul]
    exact a.trans (b.mono (by linear_combination δ / 2 / k n * s))
  · filter_upwards [h.pos, h'.pos] with n ⟨_, _⟩ ⟨_, _⟩
    rw [add_mul, pow_add]
    field_simp

theorem sup (h' : Cuts 𝓕 W k i X T τ) (p : 0 < τ) :
    ∃ R ρ, Cuts 𝓕 W k i X R ρ ∧ σ ≤ ρ ∧ τ ≤ ρ ∧ 𝓕.HasShare S R (σ / ρ) ∧ 𝓕.HasShare T R (τ / ρ) := by
  obtain ⟨R, ρ, r, s⟩ := h.pencil.exists_cuts (i := i) (k := k) (P := fun n R => (S n).IsSub V.const R ∧ (T n).IsSub V.const R) h.whole fun δ d => by
    filter_upwards [h.long _ (half_pos d), h'.long _ (half_pos d)] with n a b
    exact (a.sup b).imp fun _ h => ⟨h.1.mono (le_of_eq (by ring)), h.2⟩
  obtain ⟨a, a'⟩ := h.hasShare r (eventually_and.1 s).1
  obtain ⟨b, b'⟩ := h'.hasShare r (eventually_and.1 s).2
  exact ⟨R, ρ, r, a, b, a' (p.trans_le b), b' (p.trans_le b)⟩

theorem words (h' : Cuts 𝓕 W k i (K * X) Z τ) (s : 𝓕.HasShare K Y ρ) (y : 𝓕.Over Y) :
    ∃ R θ, Cuts 𝓕 W k i (Y * X) R θ ∧ ρ * τ + (1 - ρ) * σ ≤ θ := by
  obtain ⟨R, θ, r, l⟩ := h.pencil.exists_cuts (i := i) (k := k) (P := fun n R => (Z n).rank + ((Y n).rank - (K n).rank) * (S n).rank ≤ R.rank)
      (y.mul h.whole) fun δ d => by
    filter_upwards [h.long _ (half_pos d), h'.long _ (half_pos d), s.sub, y, h.whole] with n a b s y x
    refine (a.words s y.source x.source b).imp fun _ h => ⟨h.1.mono ?_, h.2⟩
    have := x.pos
    simp only [Pi.mul_apply, Sys.rank_mul]
    linear_combination δ / 2 / k n * (X n).rank * s.rank_le
  refine ⟨R, θ, r, le_of_tendsto_of_tendsto ((s.share.mul h'.share).add ((s.share.const_sub 1).mul h.share)) r.share ?_⟩
  filter_upwards [l, h.pos, h'.pos, y] with n l ⟨_, x⟩ ⟨_, p⟩ y
  simp only [Pi.mul_apply, Sys.rank_mul] at p ⊢
  have := y.pos
  have := pos_of_mul_pos_left p x.le
  field_simp
  linarith

omit h in
theorem covers (h : Cuts 𝓕 W k (i + 1) X S 1) (t : Tendsto k 𝓕.𝒰 atTop) : 𝓕.Covers X (S * (fun n => W n ^ k n) ^ i) := by
  obtain ⟨a, b, a1, b0, mean, lt⟩ : ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ a + b = 2 * (a * b) ∧ a ^ i * b ^ (i + 1) < 1 := by
    obtain ⟨x, p, e⟩ : ∃ x : ℝ, 0 < x ∧ x * (2 * i + 2) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
    have l : 0 < 1 - x := by nlinarith [mul_nonneg p.le i.cast_nonneg]
    refine ⟨(1 - x)⁻¹, (1 + x)⁻¹, (one_le_inv₀ l).2 (by linarith), by positivity, by field_simp; ring, ?_⟩
    rw [inv_pow, inv_pow, ← mul_inv, pow_succ, ← mul_assoc, ← mul_pow, show (1 - x) * (1 + x) = 1 + -x ^ 2 by ring]
    refine inv_lt_one_of_one_lt₀ ?_
    grw [← one_add_mul_le_pow (by nlinarith)]
    linear_combination x * (1 + x) / 2 * e + (p + pow_pos p 2) / 2 + pow_pos p 3
  intro ε e
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).comp t
  obtain ⟨δ, d, e'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (4 * i + 2) = ε := ⟨_, by positivity, div_mul_cancel₀ ε (by positivity)⟩
  filter_upwards [h.long δ d, h.whole, h.pencil.over, h.pencil.size, h.over one_pos,
    (((h.share.const_sub 1).abs).add (small.mul h.share)).eventually_le_const (u := ε / 2) (by simpa)] with n l x w two s q M m Λ p
  have := x.pos; have := w.pos; have := m.pos
  have o := s.top.mul (m.mul (w.top.pow (i * k n)))
  have r := l.raw_mul_pow_le_chernoff V.polarised_const_rich x.source w.source two m.source p a1 b0 mean (by positivity) (i * k n)
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp] at q ⊢
  rw [← pow_mul', mul_right_comm, mul_assoc]
  obtain ⟨u, v⟩ : ∃ u, (S n).rank = u * ((W n).rank ^ ((i + 1) * k n) * (X n).rank) := ⟨_, (div_mul_cancel₀ _ (by positivity)).symm⟩
  rw [v, mul_div_cancel_right₀ _ (by positivity)] at q
  rw [o.raw_eq_rank_mul_hull, (x.top.mul m).raw_eq_rank_mul_hull] at r
  simp only [Sys.rank_mul, Sys.rank_pow, v] at r
  push_cast at r
  have r : u * (S n * (M * W n ^ (i * k n))).hull V.const Λ ≤
      (X n * M).hull V.const Λ + (2 * i + 1) * Λ * (k n * (δ / k n)) + (a ^ i * b ^ (i + 1)) ^ k n * u * Λ :=
    le_of_mul_le_mul_left (a := (W n).rank ^ ((i + 1) * k n + i * k n) * (X n).rank * M.rank) (by linear_combination r) (by positivity)
  linear_combination r + Λ * q + (2 * i + 1) * Λ * mul_div_le d.le (k n) + Λ / 2 * e' +
    mul_le_mul (le_abs_self (1 - u)) (o.hull_le p) (Sys.hull_nonneg p) (abs_nonneg _)

end Cuts

theorem slow_cuts {X S : ℕ → ℕ → Sys Ω} {σ : ℕ → ℝ} (h : ∀ᶠ j in atTop, Cuts 𝓕 W 1 (i * j) (X j) (S j) (σ j)) :
    ∀ᶠ k in 𝓕.slow, ∀ τ, Tendsto (σ ∘ k) 𝓕.𝒰 (𝓝 τ) → Cuts (𝓕.scale k) W k i (fun n => X (k n) n) (fun n => S (k n) n) τ := by
  have : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, Long V.const (W n) (i * j) (1 / j / j * (X j n).rank) (X j n) (S j n) ∧
      dist ((S j n).rank / ((W n).rank ^ (i * j) * (X j n).rank)) (σ j) < 1 / j := by
    filter_upwards [h, eventually_gt_atTop 0] with j h p
    simpa using (h.long (1 / j / j) (by positivity)).and (Metric.tendsto_nhds.1 h.share (1 / j) (by positivity))
  obtain ⟨_, ⟨w, s⟩, -⟩ := h.exists
  filter_upwards [slow_of_eventually this, slow_tendsto, Over.diagonal (h.mono fun _ h => h.whole)] with k h t x τ l
  replace t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  refine ⟨⟨w, s⟩, x, fun δ d => ?_, l.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ h => (dist_comm ..).trans_le h.2.le) t)⟩
  filter_upwards [h, t.eventually_le_const d] with n h t using h.1.mono (by have := (X (k n) n).rank_nonneg; gcongr; exact t)

namespace Has

theorem mono (h : Has 𝓕 W k i X σ) (l : τ ≤ σ) : Has 𝓕 W k i X τ := let ⟨O, S, ρ, o, h, s⟩ := h; ⟨O, S, ρ, o, h, l.trans s⟩
theorem of_cuts (h : Cuts 𝓕 W k i X S σ) : Has 𝓕 W k i X σ := ⟨1, S, σ, .one, by simpa, le_rfl⟩
theorem zero (w : Pencil 𝓕 W) (x : 𝓕.Over X) : Has 𝓕 W k i X 0 := of_cuts (w.exists_zero k i x).choose_spec

theorem mul_right (h : Has 𝓕 W k i X σ) (y : 𝓕.Over Y) : Has 𝓕 W k i (X * Y) σ :=
  let ⟨O, _, ρ, o, h, s⟩ := h
  ⟨O, _, ρ, o, mul_assoc O X Y ▸ h.mul_right y, s⟩

theorem within (h : Has 𝓕 W k i X σ) (s : Within 𝓕 X Y 1) (y : 𝓕.Over Y) : Has 𝓕 W k i Y σ := by
  obtain ⟨⟨O, S, ρ, o, h, l⟩, P, p, s⟩ := And.intro h s
  exact ⟨O * P, S, ρ, o.mul p, by simpa [mul_assoc] using h.left (s.mul_left o.over) (o.over.mul (p.over.mul y)), l⟩

variable [Complete Ω]

theorem mul (h : Has 𝓕 W k i X σ) (h' : Has 𝓕 W k j Y τ) (p : 0 ≤ τ) : Has 𝓕 W k (j + i) (X * Y) (τ * σ) := by
  obtain ⟨⟨O, S, ρ, o, h, l⟩, P, T, θ, q, h', l'⟩ := And.intro h h'
  suffices ∃ R, Cuts 𝓕 W k (j + i) (O * X * (P * Y)) R (θ * ρ) from
    let ⟨R, r⟩ := this; ⟨O * P, R, _, o.mul q, mul_mul_mul_comm O X P Y ▸ r, by have := h.nonneg; grw [l, l']⟩
  obtain rfl | z := h.nonneg.eq_or_lt
  · simpa using h.pencil.exists_zero k _ (h.whole.mul h'.whole)
  · exact ⟨_, (h.mul_right h'.whole).trans (h'.mul_left (h.over z))⟩

theorem pow (h : Has 𝓕 W k i X 1) (w : Pencil 𝓕 W) : ∀ j : ℕ, Has 𝓕 W k (j * i) (X ^ j) 1
  | 0 => by simpa using of_cuts (w.cuts k .one)
  | j + 1 => by simpa [add_mul, pow_succ'] using h.mul (pow h w j) zero_le_one

theorem words {s s' c t : ℝ} (a : Has 𝓕 W k i X s) (a' : Has 𝓕 W k i (X * G) s') (b : Has 𝓕 W k j Y c) (b' : Has 𝓕 W k j (Y * G) t)
    (g : 𝓕.Over G) (c0 : 0 ≤ c) (le : c ≤ t) : Has 𝓕 W k (j + i) (X * G * Y) (s * (t - c) + s' * c) := by
  obtain z | z := le_or_gt s 0
  · exact (a'.mul b c0).mono (by nlinarith)
  obtain ⟨⟨O, S, σ, o, a, l₁⟩, O', S', σ', o', a', l₂⟩ := And.intro a a'
  obtain ⟨⟨P, T, τ, p, b, l₃⟩, P', T', τ', p', b', l₄⟩ := And.intro b b'
  have z' := z.trans_le l₁
  replace a := a.mul_left o'.over
  replace a' := a'.mul_left o.over
  replace b' := (b'.mul_left p.over).mul_left (a.over z')
  rw [show O * (O' * (X * G)) = O' * (O * X) * G by ac_rfl] at a'
  rw [show O' * S * (P * (P' * (Y * G))) = O' * S * G * (P' * (P * Y)) by ac_rfl] at b'
  obtain ⟨R, ρ, r, l₅, l₆, -, u⟩ := a'.sup (a.mul_right g) z'
  have pos := z'.trans_le l₆
  obtain ⟨Z, θ, h, l⟩ := (b.mul_left p'.over).words b' u (r.over pos)
  refine ⟨O' * O * (P' * P), Z, θ * ρ, (o'.mul o).mul (p'.mul p), ?_, ?_⟩
  · convert (r.mul_right (p'.over.mul b.whole)).trans h using 1; ac_rfl
  · field_simp at l
    nlinarith [mul_le_mul_of_nonneg_left l₃ (sub_nonneg.2 l₆), mul_le_mul_of_nonneg_left l₁ (sub_nonneg.2 le)]

theorem diagonal {X : ℕ → ℕ → Sys Ω} (h : ∀ δ > 0, ∀ᶠ j in atTop, Has 𝓕 W 1 (i * j) (X j) (σ - δ)) :
    ∀ᶠ k in 𝓕.slow, Has (𝓕.scale k) W k i (fun n => X (k n) n) σ := by
  obtain ⟨a, h⟩ := exists_diagonal_pos (A := fun _ => (ℕ → Sys Ω) × (ℕ → Sys Ω) × ℝ) (l := atTop)
    (p := fun δ j a => 𝓕.Null a.1 ∧ Cuts 𝓕 W 1 (i * j) (a.1 * X j) a.2.1 a.2.2 ∧ σ - δ ≤ a.2.2)
    (fun δ d => (h δ d).mono fun _ ⟨O, S, τ, h⟩ => ⟨(O, S, τ), h⟩) fun _ l h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  simp only [eventually_and] at h
  obtain ⟨o, c, -⟩ := h 1 one_pos
  filter_upwards [Null.diagonal o, slow_cuts c, slow_tendsto] with k o s t
  have l := 𝓕.tendsto_lim ((t.eventually c).mono fun _ c => ⟨c.nonneg, c.le_one⟩)
  exact ⟨_, _, _, o.scale k, s _ l, le_of_forall_sub_le fun δ d => ge_of_tendsto l (t.eventually (h δ d).2.2)⟩

end Has
end SteinbergRankThree.Hodge.Pads
