import Mathlib

namespace SteinbergRankThree.Picard.Modules.Count

open Filter Topology

variable {U : Set (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} {p e : ℕ × ℕ}

structure Region (U : Set (ℕ × ℕ)) : Prop where
  succ {q : ℕ × ℕ} : q ∈ U → q + 1 ∈ U
  enter (q : ℕ × ℕ) : ∀ᶠ n : ℕ in atTop, q + n ∈ U

def steps : Set (ℕ × ℕ) := {(1, 0), (0, 1)}

theorem swap_mem (m : e ∈ steps) : e.swap ∈ steps ∧ e + e.swap = 1 := by rcases m with rfl | rfl <;> simp [steps, Prod.ext_iff]

def inner (U : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {p ∈ U | ∀ e ∈ steps, p + e ∈ U}

namespace Region

variable (r : Region U)

include r

theorem add (m : p ∈ U) : ∀ n : ℕ, p + n ∈ U
  | 0 => by simpa
  | n + 1 => by simpa [add_assoc] using r.succ (add m n)

protected theorem inner : Region (inner U) where
  succ {p} m := ⟨r.succ m.1, fun e s => add_right_comm p e 1 ▸ r.succ (m.2 e s)⟩
  enter p := (r.enter p).and <| (Set.toFinite {(1, 0), (0, 1)}).eventually_all.2 fun e _ => by simpa only [add_right_comm p e] using r.enter (p + e)

theorem affine {a b : ℝ} (h : ∀ p ∈ U, fwdDiff (1, 0) f p = a) (k : ∀ p ∈ U, fwdDiff (0, 1) f p = b) : ∃ c, ∀ p ∈ inner U, f p = c + a * p.1 + b * p.2 := by
  let g (p : ℕ × ℕ) := f p - a * p.1 - b * p.2
  have s {p e} (m : p ∈ U) (s : e ∈ steps) : g (p + e) = g p := by
    have := h p m; have := k p m
    rcases s with rfl | rfl <;> simp [g, fwdDiff] at * <;> linarith
  have d {p} (m : p ∈ inner U) (n : ℕ) : g (p + n) = g p := by
    induction n with
    | zero => simp
    | succ n ih =>
      have m := r.inner.add m n
      rw [← ih, ← s m.1 (.inl rfl), ← s (m.2 _ (.inl rfl)) (.inr rfl)]; rfl
  have t (p : ℕ × ℕ) : ∀ᶠ n : ℕ in atTop, g (p + n) = g n := by
    have q {p e} (m : e ∈ steps) (h : ∀ᶠ n : ℕ in atTop, g (p + n) = g n) : ∀ᶠ n : ℕ in atTop, g (p + e + n) = g n := by
      filter_upwards [h, r.enter p] with n h k using by rw [add_right_comm, s k m, h]
    obtain ⟨x, y⟩ := p
    induction x with
    | succ x ih => exact q (.inl rfl) ih
    | zero => induction y with
      | zero => simp [Prod.mk_zero_zero]
      | succ y ih => exact q (.inr rfl) ih
  obtain ⟨_, m⟩ := (r.inner.enter 0).exists
  generalize (0 + _ : ℕ × ℕ) = o at m
  refine ⟨g o, fun p k => ?_⟩
  obtain ⟨n, x, y⟩ := ((t p).and (t o)).exists
  rw [← d m n, y, ← x, d k]; ring

theorem quadratic (h : ∀ p ∈ U, ∀ a ∈ steps, ∀ b ∈ steps, ∀ c ∈ steps, fwdDiff a (fwdDiff b (fwdDiff c f)) p = 0) :
    ∃ A B C a b c : ℝ, ∀ p ∈ inner^[3] U, f p = c + a * p.1 + b * p.2 + (A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2) := by
  have two {b c} (m : b ∈ steps) (n : c ∈ steps) := r.affine (fun p k => h p k _ (.inl rfl) b m c n) fun p k => h p k _ (.inr rfl) b m c n
  simp only [zero_mul, add_zero] at two
  obtain ⟨A, hA⟩ := two (.inl rfl) (.inl rfl)
  obtain ⟨B, hB⟩ := two (.inr rfl) (.inl rfl)
  obtain ⟨C, hC⟩ := two (.inr rfl) (.inr rfl)
  obtain ⟨a, ha⟩ := r.inner.affine hA hB
  obtain ⟨b, hb⟩ := r.inner.affine (a := B) (fun p m => by rw [← hB p m]; simp only [fwdDiff, add_right_comm p (0, 1)]; ring) hC
  obtain ⟨c, hc⟩ := r.inner.inner.affine (f := fun p => f p - (A / 2 * p.1 ^ 2 + B * p.1 * p.2 + C / 2 * p.2 ^ 2)) (a := a - A / 2) (b := b - C / 2)
    (fun p m => by have := ha p m; simp [fwdDiff] at this ⊢; linarith) fun p m => by have := hb p m; simp [fwdDiff] at this ⊢; linarith
  exact ⟨_, _, _, _, _, c, fun p m => sub_eq_iff_eq_add.1 (hc p m)⟩

theorem quadratic_of_nonneg (h : ∀ p ∈ U, ∀ a ∈ steps, ∀ b ∈ steps, ∀ c ∈ steps, 0 ≤ fwdDiff a (fwdDiff b (fwdDiff c f)) p)
    (z : ∀ p ∈ U, fwdDiff 1 (fwdDiff 1 (fwdDiff 1 f)) p ≤ 0) :
    ∃ A B C a b c : ℝ, ∀ p ∈ inner^[6] U, f p = c + a * p.1 + b * p.2 + (A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2) := by
  have le {U g} (h : ∀ p ∈ U, ∀ e ∈ steps, (0 : ℝ) ≤ fwdDiff e g p) {p e} (m : p ∈ inner U) (s : e ∈ steps) : fwdDiff e g p ≤ fwdDiff 1 g p := by
    have := h _ (m.2 e s) _ (swap_mem s).1
    simp only [fwdDiff, add_assoc, (swap_mem s).2] at *; linarith
  have rot (a b c : ℕ × ℕ) (p) : fwdDiff a (fwdDiff b (fwdDiff c f)) p = fwdDiff b (fwdDiff c (fwdDiff a f)) p := by
    simp only [fwdDiff, add_right_comm _ a b, add_right_comm _ a c]; ring
  have one {p a b c} (m : p ∈ inner U) (x : a ∈ steps) (y : b ∈ steps) (z : c ∈ steps) := (le (fun p m a x => h p m a x b y c z) m x).trans_eq (rot ..)
  have h₁ {c} (z : c ∈ steps) (p) (m : p ∈ inner U) (b) (y : b ∈ steps) := (h p m.1 c z b y c z).trans (one m z y z)
  have two {p b c} (m : p ∈ inner (inner U)) (y : b ∈ steps) (z : c ∈ steps) := (le (h₁ z) m y).trans_eq (rot ..)
  refine r.inner.inner.inner.quadratic fun p m a x b y c w => (h p m.1.1.1 a x b y c w).antisymm' ?_
  exact (one m.1.1 x y w).trans <| (two m.1 y w).trans <| (le (fun p m c z => (h₁ z p m.1 c z).trans (two m z z)) m w).trans (z p m.1.1.1)

theorem extend {U'} (r' : Region U') (h : ∀ p ∈ U, fwdDiff 1 f p = 0) (z : ∀ p ∈ U', f p = 0) (p) (m : p ∈ U) : f p = 0 := by
  obtain ⟨n, k⟩ := (r'.enter p).exists
  refine Eq.trans (n.rec (motive := fun n : ℕ => f p = f (p + n)) (by simp) fun n e => ?_) (z _ k)
  exact e.trans (sub_eq_zero.1 (h _ (r.add m n))).symm

theorem quadratic_of_subset {U'} (r' : Region U') (l : U' ⊆ U) (h : ∀ p ∈ U', ∀ a ∈ steps, ∀ b ∈ steps, ∀ c ∈ steps, 0 ≤ fwdDiff a (fwdDiff b (fwdDiff c f)) p)
    (z : ∀ p ∈ U, fwdDiff 1 (fwdDiff 1 (fwdDiff 1 f)) p = 0) :
    ∃ A B C a b c : ℝ, ∀ p ∈ U, f p = c + a * p.1 + b * p.2 + (A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2) := by
  obtain ⟨A, B, C, a, b, c, e⟩ := r'.quadratic_of_nonneg h fun p m => (z p (l m)).le
  have s : Region (inner^[6] U') := r'.inner.inner.inner.inner.inner.inner
  have d {g : ℕ × ℕ → ℝ} (h : ∀ p ∈ inner^[6] U', g p = 0) (p) (m : p ∈ inner^[6] U') : fwdDiff 1 g p = 0 := by rw [fwdDiff, h p m, h _ (s.succ m), sub_self]
  replace e (p m) := sub_eq_zero.2 (e p m)
  refine ⟨A, B, C, a, b, c, fun p m => sub_eq_zero.1 (r.extend s (r.extend s (r.extend s (fun p m => ?_) (d (d e))) (d e)) e p m)⟩
  have := z p m
  simp [fwdDiff] at this ⊢; linarith

end Region

theorem leading {g : ℕ → ℝ} {a b c q : ℝ} (h : ∀ n > 0, g n = c + b * n + a * n ^ 2) (t : Tendsto (fun n => g n / n ^ 2) atTop (𝓝 q)) : a = q := by
  have i := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using tendsto_nhds_unique_of_eventuallyEq ((((i.pow 2).const_mul c).add (i.const_mul b)).add_const a) t
    ((eventually_gt_atTop 0).mono fun n p => by simp only [h n p]; field_simp)

end SteinbergRankThree.Picard.Modules.Count
