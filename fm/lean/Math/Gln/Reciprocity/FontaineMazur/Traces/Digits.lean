import Mathlib

noncomputable section

open Real
open scoped Pointwise

namespace FontaineMazurTheory.Traces

structure Digits (ℓ n : ℕ) where
  k : ℕ
  le : k ≤ n
  set : Set (ZMod (ℓ ^ n))
  zero_mem : 0 ∈ set
  existsUnique : ∀ u, ∃! s, s ∈ set ∧ (ℓ : ZMod (ℓ ^ n)) ^ k ∣ u - s

namespace Digits

variable {ℓ n : ℕ} (S : Digits ℓ n) {u u' z : ZMod (ℓ ^ n)}

def primePowerIdeal₂ : Ideal (ZMod (ℓ ^ n)) := Ideal.span {(ℓ : ZMod (ℓ ^ n)) ^ S.k}

def low (u : ZMod (ℓ ^ n)) : ZMod (ℓ ^ n) := (S.existsUnique u).choose

def top (u : ZMod (ℓ ^ n)) : ZMod (ℓ ^ n) := u - S.low u

def diff : Set (ZMod (ℓ ^ n)) := S.set - S.set

def logCardTops : ℝ := ((n : ℝ) - S.k) * log ℓ

def carries (K : Set (ZMod (ℓ ^ n))) : Set (ZMod (ℓ ^ n)) := S.primePowerIdeal₂ ∩ (S.diff + S.diff + K)

def carry (K : Set (ZMod (ℓ ^ n))) : ℝ := log (S.carries K).ncard

def spread (a : ZMod (ℓ ^ n)) (S' : Digits ℓ n) : ℝ :=
  S'.k * log ℓ - log {z ∈ S'.diff | a * z ∈ S.diff}.ncard

theorem mem_primePowerIdeal_iff_pow_dvd : z ∈ S.primePowerIdeal₂ ↔ (ℓ : ZMod (ℓ ^ n)) ^ S.k ∣ z := Ideal.mem_span_singleton

theorem low_mem (u) : S.low u ∈ S.set := (S.existsUnique u).choose_spec.1.1

theorem top_mem (u) : S.top u ∈ S.primePowerIdeal₂ := S.mem_primePowerIdeal_iff_pow_dvd.2 (S.existsUnique u).choose_spec.1.2

@[simp] theorem low_add_top (u) : S.low u + S.top u = u := add_sub_cancel ..

theorem low_eq {s} (hs : s ∈ S.set) (h : u - s ∈ S.primePowerIdeal₂) : S.low u = s :=
  ((S.existsUnique u).choose_spec.2 s ⟨hs, S.mem_primePowerIdeal_iff_pow_dvd.1 h⟩).symm

theorem low_of_mem (h : u ∈ S.set) : S.low u = u := S.low_eq h (by simp)

theorem low_eq_zero_of_mem_highDigitSet (h : z ∈ S.primePowerIdeal₂) : S.low z = 0 := S.low_eq S.zero_mem (by simpa)

theorem top_eq_self_of_mem_highDigitSet (h : z ∈ S.primePowerIdeal₂) : S.top z = z := by
  rw [top, S.low_eq_zero_of_mem_highDigitSet h, sub_zero]

theorem low_add_of_mem_highDigitSet (u) (h : z ∈ S.primePowerIdeal₂) : S.low (u + z) = S.low u :=
  S.low_eq (S.low_mem u) (by rw [add_sub_right_comm]; exact add_mem (S.top_mem u) h)

theorem top_add_of_mem_highDigitSet (u) (h : z ∈ S.primePowerIdeal₂) : S.top (u + z) = S.top u + z := by
  rw [top, S.low_add_of_mem_highDigitSet u h, add_sub_right_comm, top]

theorem low_eq_low : S.low u = S.low u' ↔ u - u' ∈ S.primePowerIdeal₂ := by
  refine ⟨fun h => ?_, fun h => by simpa using S.low_add_of_mem_highDigitSet u' h⟩
  simpa [top, h] using sub_mem (S.top_mem u) (S.top_mem u')

theorem sub_mem_diff (h : u ∈ S.set) (h' : u' ∈ S.set) : u - u' ∈ S.diff := Set.sub_mem_sub h h'

theorem mem_diff_of_mem (h : u ∈ S.set) : u ∈ S.diff := by simpa using S.sub_mem_diff h S.zero_mem

theorem zero_mem_diff : 0 ∈ S.diff := S.mem_diff_of_mem S.zero_mem

theorem neg_mem_diff (h : u ∈ S.diff) : -u ∈ S.diff := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  simpa using S.sub_mem_diff hb ha

theorem top_add_add_sub_mem {K} (u u') (h : z ∈ K) :
    S.top (u + u' + z) - S.top u - S.top u' ∈ S.carries K := by
  refine ⟨sub_mem (sub_mem (S.top_mem _) (S.top_mem _)) (S.top_mem _), ?_⟩
  convert Set.add_mem_add (Set.add_mem_add (S.sub_mem_diff (S.low_mem u) (S.low_mem (u + u' + z)))
    (S.mem_diff_of_mem (S.low_mem u'))) h using 1
  simp only [top]
  ring

theorem top_add_sub_mem {K} (u) (h : z ∈ K) : S.top (u + z) - S.top u ∈ S.carries K := by
  simpa [S.top_eq_self_of_mem_highDigitSet (Ideal.zero_mem _)] using S.top_add_add_sub_mem u 0 h

theorem carry_nonneg (K) : 0 ≤ S.carry K := log_natCast_nonneg _

theorem logCardTops_nonneg : 0 ≤ S.logCardTops :=
  mul_nonneg (sub_nonneg.2 (mod_cast S.le)) (log_natCast_nonneg _)

theorem logCardTops_le : S.logCardTops ≤ n * log ℓ :=
  mul_le_mul_of_nonneg_right (by simp) (log_natCast_nonneg _)

def split : ZMod (ℓ ^ n) ≃ S.set × S.primePowerIdeal₂ where
  toFun u := (⟨_, S.low_mem u⟩, ⟨_, S.top_mem u⟩)
  invFun x := x.1 + x.2
  left_inv := S.low_add_top
  right_inv x := by
    have : S.low (x.1 + x.2) = x.1 := S.low_eq x.1.2 (by simp)
    ext <;> simp [this, top]

theorem exists_subset {k : ℕ} (le : k ≤ n) {T : Set (ZMod (ℓ ^ n))} (zero : 0 ∈ T)
    (h : ∀ u, ∃ s ∈ T, (ℓ : ZMod (ℓ ^ n)) ^ k ∣ u - s) : ∃ S : Digits ℓ n, S.k = k ∧ S.set ⊆ T := by
  let cls := Ideal.Quotient.mk (Ideal.span {(ℓ : ZMod (ℓ ^ n)) ^ k})
  have key (u s) : cls u = cls s ↔ (ℓ : ZMod (ℓ ^ n)) ^ k ∣ u - s :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have ex (c) : ∃ s ∈ T, cls s = c ∧ (c = 0 → s = 0) := by
    obtain rfl | ne := eq_or_ne c 0
    · exact ⟨0, zero, map_zero _, fun _ => rfl⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨s, hs, d⟩ := h u
    exact ⟨s, hs, ((key u s).2 d).symm, fun e => (ne e).elim⟩
  choose f mem eq fz using ex
  refine ⟨⟨k, le, Set.range f, ⟨0, fz 0 rfl⟩, fun u => ⟨f (cls u), ⟨⟨_, rfl⟩, (key ..).1 (eq _).symm⟩, ?_⟩⟩,
    rfl, Set.range_subset_iff.2 mem⟩
  rintro _ ⟨⟨c, rfl⟩, d⟩
  rw [(key ..).2 d, eq]

variable [NeZero ℓ]

theorem card_highDigitSet : Nat.card S.primePowerIdeal₂ = ℓ ^ (n - S.k) := by
  have : ∀ z, z ∈ S.primePowerIdeal₂ ↔ z ∈ AddSubgroup.zmultiples ((ℓ ^ S.k : ℕ) : ZMod (ℓ ^ n)) := fun z => by
    rw [mem_primePowerIdeal_iff_pow_dvd, AddSubgroup.mem_zmultiples_iff, dvd_def, ZMod.intCast_surjective.exists]
    simp [eq_comm, mul_comm]
  rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_zmultiples,
    ZMod.addOrderOf_coe _ (NeZero.ne _), Nat.gcd_eq_right (pow_dvd_pow _ S.le),
    Nat.pow_div S.le (NeZero.pos ℓ)]

theorem card_set : Nat.card S.set = ℓ ^ S.k := by
  have := Nat.card_congr S.split
  rw [Nat.card_prod, card_highDigitSet, Nat.card_zmod] at this
  refine Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos ℓ) (n - S.k)) ?_
  rw [← this, ← pow_add, Nat.add_sub_cancel' S.le]

theorem log_card_highDigitSet : log (Nat.card S.primePowerIdeal₂) = S.logCardTops := by
  simp [card_highDigitSet, logCardTops, Nat.cast_sub S.le]

theorem log_ncard_mono {α : Type*} [Finite α] {s t : Set α} (h : s ⊆ t) :
    log s.ncard ≤ log t.ncard := by
  obtain e | pos := s.ncard.eq_zero_or_pos
  · simpa [e] using log_natCast_nonneg _
  · exact log_le_log (mod_cast pos) (mod_cast Set.ncard_le_ncard h)

theorem carry_mono {K K' : Set (ZMod (ℓ ^ n))} (h : K ⊆ K') : S.carry K ≤ S.carry K' :=
  log_ncard_mono (Set.inter_subset_inter_right _ (Set.add_subset_add_left h))

theorem carry_le_logCardTops (K) : S.carry K ≤ S.logCardTops :=
  (log_ncard_mono Set.inter_subset_left).trans S.log_card_highDigitSet.le

end Digits

end FontaineMazurTheory.Traces
