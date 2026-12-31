import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace GaussianFoundations.Points.Construction.Transport
open Filter Topology Finset

structure Tail (φ : ℝ → ℝ) (δ E : ℝ) : Prop where
  nonneg (y) : 0 ≤ φ y
  le (y) : φ y ≤ δ
  up {y : ℝ} (m) : 0 ≤ y → ∑ i ∈ range m, φ (y + i) ≤ E
  down {y : ℝ} (m) : y ≤ 0 → ∑ i ∈ range m, φ (y - i) ≤ E

variable {φ φ₀ φ₁ φ₂ : ℝ → ℝ} {δ δ₀ δ₁ δ₂ E E₀ E₁ E₂ ε : ℝ}

theorem Tail.bound_nonneg (h : Tail φ δ E) : 0 ≤ δ := (h.nonneg 0).trans (h.le 0)
theorem Tail.sum_nonneg (h : Tail φ δ E) : 0 ≤ E := h.up 0 le_rfl

theorem Tail.tendsto (h : Tail φ δ E) (y : ℝ) : Tendsto (fun m : ℕ => φ (y + m)) atTop (𝓝 0) := by
  obtain ⟨n, l⟩ := exists_nat_ge (-y)
  refine (tendsto_add_atTop_iff_nat n).1 ((summable_of_sum_range_le (fun _ => h.nonneg _) fun m => h.up (y := y + n) m (by linarith)).tendsto_atTop_zero.congr fun m => ?_)
  push_cast; ring_nf

theorem run_le (R : ℕ → ℝ) {c : ℕ → ℝ} (m) (h : ∀ i < m, R i ≤ R (i + 1) + c i) : R 0 ≤ R m + ∑ i ∈ range m, c i := by
  rw [← sub_le_iff_le_add', ← sum_range_sub']; exact sum_le_sum fun i l => sub_le_iff_le_add'.2 (h i (mem_range.1 l))

theorem run_le_mul (R : ℕ → ℝ) {c : ℝ} (m : ℕ) (h : ∀ i, R i ≤ R (i + 1) + c) : R 0 ≤ R m + m * c := by simpa using run_le R m fun i _ => h i

def volume (x y z : ℝ) : ℝ := x * y + y * z + z * x

theorem descend (t₀ : Tail φ₀ δ₀ E₀) (t₁ : Tail φ₁ δ₁ E₁) (t₂ : Tail φ₂ δ₂ E₂) (r : ℝ) {x y z : ℝ} (p₀ : 0 ≤ y + z) (p₁ : 0 ≤ x + z) (a b c : ℕ) (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ → ℕ → ℕ → ℝ) (X Y Z : ℝ), X = x + a + m → Y = y + b + m → Z = z + c →
      (∀ i j l : ℕ, R i j l ≤ R (i + 1) j l + (r * max (Y - j + (Z - l)) 0 + φ₀ (Y - j + (Z - l)))) →
      (∀ i j l : ℕ, R i j l ≤ R i (j + 1) l + (r * max (X - i + (Z - l)) 0 + φ₁ (X - i + (Z - l)))) →
      (∀ l : ℕ, R 0 0 l ≤ R 0 0 (l + 1) + (r * max (X + Y) 0 + φ₂ (X + Y))) →
        R 0 0 0 - r * volume X Y Z ≤ R (a + m) (b + m) c - r * volume x y z + (E₀ + E₁ + ε) := by
  have lim := ((((t₂.tendsto (x + a + (y + b))).comp (tendsto_id.atTop_add_atTop tendsto_id)).const_mul (c : ℝ)).add
    ((t₀.tendsto (y + b + z)).const_mul (a : ℝ))).add ((t₁.tendsto (x + z)).const_mul (b : ℝ))
  filter_upwards [lim.eventually_lt_const (u := ε) (by simpa), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-(x + y))] with m small large
  rintro R _ _ _ rfl rfl rfl s₀ s₁ s₂
  have n (i : ℕ) : (0 : ℝ) ≤ i := i.cast_nonneg
  have fix {R R' u : ℝ} {φ : ℝ → ℝ} (h : R ≤ R' + (r * max u 0 + φ u)) (v) (e : u = v) (p : 0 ≤ v) : R ≤ R' + (r * v + φ v) := by rwa [e, max_eq_left p] at h
  have h₂ := run_le_mul (R 0 0) c fun l => fix (s₂ l) (x + a + (y + b) + (m + m : ℕ)) (by push_cast; ring) (by push_cast; linarith [n a, n b, n m])
  have h₀ := run_le_mul (R · 0 c) a fun i => fix (s₀ i 0 c) (y + b + z + m) (by push_cast; ring) (by linarith [n b, n m])
  have h₁ := run_le_mul (R a · c) b fun j => fix (s₁ a j c) (x + z + m) (by ring) (by linarith [n m])
  have alt (d : ℕ) : ∀ i, i + d = m → R (a + i) (b + i) c - r * volume (x + d) (y + d) z ≤ R (a + m) (b + m) c - r * volume x y z +
      (∑ i ∈ range d, φ₀ (y + z + 1 + i) + ∑ i ∈ range d, φ₁ (x + z + i)) := by
    induction d with
    | zero => rintro _ rfl; simp
    | succ d ih =>
      intro i e
      have u := fix (s₀ (a + i) (b + i) c) (y + z + 1 + d) (by rw [← e]; push_cast; ring) (by linarith [n d])
      have v := fix (s₁ (a + i + 1) (b + i) c) (x + z + d) (by rw [← e]; push_cast; ring) (by linarith [n d])
      have := ih (i + 1) (by omega)
      simp only [sum_range_succ, volume, ← add_assoc, Nat.cast_succ] at this ⊢; linarith
  have := alt m 0 (zero_add m)
  simp only [volume, add_zero, Function.comp, id, Nat.cast_add] at this small h₂ ⊢
  linarith [t₀.up (y := y + z + 1) m (by linarith), t₁.up m p₁]

theorem exhaust (t₀ : Tail φ₀ δ₀ E₀) (t₁ : Tail φ₁ δ₁ E₁) (R : ℕ → ℕ → ℝ) {r x y : ℝ} (a m : ℕ) (p₀ : y ≤ 0) (p₁ : x ≤ a)
    (s₀ : ∀ i j : ℕ, R i j ≤ R (i + 1) j + (r * max (y - j) 0 + φ₀ (y - j))) (s₁ : ∀ i j : ℕ, R i j ≤ R i (j + 1) + (r * max (x - i) 0 + φ₁ (x - i))) :
    R 0 0 ≤ R (a + m) m + (a * δ₀ + E₀ + E₁) := by
  have n (i : ℕ) : (0 : ℝ) ≤ i := i.cast_nonneg
  replace s₀ (i j : ℕ) : R i j ≤ R (i + 1) j + φ₀ (y - j) := by simpa [max_eq_right (by linarith [n j] : y - j ≤ 0)] using s₀ i j
  have h₀ := run_le_mul (R · 0) a fun i => (s₀ i 0).trans (add_le_add le_rfl (t₀.le _))
  have h₁ := run_le (fun i => R (a + i) i) (c := fun i => φ₀ (y - i) + φ₁ (x - a - 1 - i)) m fun i _ => by
    have := s₁ (a + i + 1) i
    rw [show x - (a + i + 1 : ℕ) = x - a - 1 - i by push_cast; ring, max_eq_right (by linarith [n i])] at this
    rw [← add_assoc a]; linarith [s₀ (a + i) i]
  rw [sum_add_distrib, add_zero] at h₁
  linarith [t₀.down m p₀, t₁.down (y := x - a - 1) m (by linarith)]

theorem exists_shares {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ} {D : α → ℕ → ℝ} {C : ℝ} (low : ∀ j < n, ∃ b, ∀ᶠ a in l, b ≤ D a j)
    (sum : ∀ᶠ a in l, ∑ j ∈ range n, D a j ≤ C) (pos : 0 < ε) : ∃ K : ℕ → ℝ, ∑ j ∈ range n, K j ≤ C + ε ∧ ∀ j < n, ∃ᶠ a in l, D a j ≤ K j := by
  choose! b low using low
  obtain ⟨u, le⟩ := Ultrafilter.exists_le l
  have (j) (m : j < n) : ∃ d, Tendsto (D · j) u (𝓝 d) := by
    refine ((isCompact_Icc (a := b j) (b := b j + (C - ∑ i ∈ range n, b i))).ultrafilter_le_nhds' (u.map (D · j)) (le ?_)).imp fun _ h => h.2
    filter_upwards [(eventually_all_finset (range n)).2 fun i m => low i (mem_range.1 m), sum] with a low sum
    have := single_le_sum (fun i m => sub_nonneg.2 (low i m)) (mem_range.2 m)
    exact ⟨low j (mem_range.2 m), by rw [sum_sub_distrib] at this; linarith⟩
  choose! d lim using this
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt pos (n : ℝ)
  refine ⟨(d · + η), ?_, fun j m => ((lim j m).eventually_le_const (lt_add_of_pos_right _ p)).frequently.filter_mono le⟩
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact add_le_add (le_of_tendsto (tendsto_finsetSum _ fun j m => lim j (mem_range.1 m)) (le sum)) small.le

end GaussianFoundations.Points.Construction.Transport
