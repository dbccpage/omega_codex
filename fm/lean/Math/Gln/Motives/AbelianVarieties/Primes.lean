import Mathlib

noncomputable section
namespace AbelianMotives
open Filter Topology Set

def logPrime (p : Nat.Primes) : ℝ := Real.log p.val

def pWeight (p : Nat.Primes) : ℝ := logPrime p / p.val

theorem logPrime_pos (p : Nat.Primes) : 0 < logPrime p := p.2.log_pos

theorem exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val := Real.exp_log (Nat.cast_pos.2 p.2.pos)

theorem pWeight_pos (p : Nat.Primes) : 0 < pWeight p := div_pos (logPrime_pos p) (Nat.cast_pos.2 p.2.pos)

theorem tendsto_logPrime : Tendsto logPrime cofinite atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.comp <|
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite

theorem finite_logPrime_le (b : ℝ) : {p | logPrime p ≤ b}.Finite := by
  simpa using eventually_cofinite.1 (tendsto_logPrime.eventually_gt_atTop b)

open Classical in
def logWindow (x : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : {p | logPrime p - x ∈ s}.Finite then h.toFinset else ∅

theorem mem_of_mem_logWindow {x : ℝ} {s : Set ℝ} {p : Nat.Primes} (h : p ∈ logWindow x s) : logPrime p - x ∈ s := by
  rw [logWindow] at h
  split_ifs at h <;> simp_all

theorem mem_logWindow {x : ℝ} {s : Set ℝ} (hs : BddAbove s) {p : Nat.Primes} : p ∈ logWindow x s ↔ logPrime p - x ∈ s := by
  obtain ⟨b, hb⟩ := hs
  have : {p | logPrime p - x ∈ s}.Finite :=
    (finite_logPrime_le (b + x)).subset fun p h => sub_le_iff_le_add.1 (hb h)
  simp [logWindow, this]

theorem eventually_logWindow {s : Set ℝ} (hs : BddBelow s) {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ x in atTop, ∀ p ∈ logWindow x s, P p := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ((eventually_cofinite.1 h).image logPrime).bddAbove
  filter_upwards [eventually_gt_atTop (b - a)] with x hx p hp
  by_contra n
  linarith [ha (mem_of_mem_logWindow hp), hb ⟨p, n, rfl⟩]

def LogDensity (w : Nat.Primes → ℝ) (d : ℝ) : Prop := ∀ ⦃a b : ℝ⦄ ⦃s : Set ℝ⦄, a ≤ b → Ioo a b ⊆ s → s ⊆ Icc a b →
  Tendsto (fun x => ∑ p ∈ logWindow x s, w p) atTop (𝓝 ((b - a) * d))

namespace LogDensity
variable {w w' : Nat.Primes → ℝ} {a b d : ℝ}

theorem tendsto_Icc (h : LogDensity w d) (ab : a ≤ b) :
    Tendsto (fun x => ∑ p ∈ logWindow x (Icc a b), w p) atTop (𝓝 ((b - a) * d)) :=
  h ab Ioo_subset_Icc_self subset_rfl

theorem tendsto_Ioc (h : LogDensity w d) (ab : a ≤ b) :
    Tendsto (fun x => ∑ p ∈ logWindow x (Ioc a b), w p) atTop (𝓝 ((b - a) * d)) :=
  h ab Ioo_subset_Ioc_self Ioc_subset_Icc_self

theorem tendsto_Ico (h : LogDensity w d) (ab : a ≤ b) :
    Tendsto (fun x => ∑ p ∈ logWindow x (Ico a b), w p) atTop (𝓝 ((b - a) * d)) :=
  h ab Ioo_subset_Ico_self Ico_subset_Icc_self

theorem tendsto_Ioo (h : LogDensity w d) (ab : a ≤ b) :
    Tendsto (fun x => ∑ p ∈ logWindow x (Ioo a b), w p) atTop (𝓝 ((b - a) * d)) :=
  h ab subset_rfl Ioo_subset_Icc_self

theorem congr (h : LogDensity w d) (e : w =ᶠ[cofinite] w') : LogDensity w' d := fun _ _ _ ab l u =>
  (h ab l u).congr' <| (eventually_logWindow (bddBelow_Icc.mono u) e).mono fun _ k => Finset.sum_congr rfl k

theorem const_mul (h : LogDensity w d) (c : ℝ) : LogDensity (fun p => c * w p) (c * d) := fun _ _ _ ab l u => by
  simpa only [Finset.mul_sum, mul_left_comm c] using (h ab l u).const_mul c

end LogDensity
end AbelianMotives
