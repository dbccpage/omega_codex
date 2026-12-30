import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RankTwoForms.Heights
open Filter Topology Points Set Real
variable {ζ ζ' δ δ' σ r L : ℝ} {a b : Fin 2 → ℝ} {s t : Multiset Member}

private theorem sum_nn {f : Member → ℝ} (h : ∀ m, 0 < f m) (s : Multiset Member) : 0 ≤ (s.map f).sum :=
  Multiset.sum_nonneg (by simpa using fun m _ => (h m).le)

private theorem min_pos (m : Member) : 0 < min (m.sizeIn 0) (m.sizeIn 1) :=
  have := m.skew_nonneg; lt_min (mul_pos (m.pos 0) (by positivity)) (mul_pos (m.pos 1) (by positivity))

namespace Plain

theorem nonneg (h : Plain ζ δ a s) : 0 ≤ ζ := (abs_nonneg _).trans (h.degree 0)

theorem mono (h : Plain ζ δ a s) (l : ζ ≤ ζ') (d : δ ≤ δ' := by rfl) : Plain ζ' δ' a s :=
  ⟨h.main, fun m k i => (h.scale_le m k i).trans d, fun i => (h.degree i).trans l, h.skew.trans l⟩

theorem sum_le (h : Plain ζ δ a s) (i) : (s.map (·.scale i)).sum ≤ a i + ζ := by linarith [le_of_abs_le (h.degree i)]
theorem le_sum (h : Plain ζ δ a s) (i) : a i - ζ ≤ (s.map (·.scale i)).sum := by linarith [neg_le_of_abs_le (h.degree i)]

theorem near (h : Plain ζ δ a s) (l : ∀ i, ζ + |a i - b i| ≤ ζ') : Plain ζ' δ b s :=
  ⟨h.main, h.scale_le, fun i => (abs_sub_le _ (a i) _).trans (by linarith [l i, h.degree i]), by linarith [h.skew, l 0, abs_nonneg (a 0 - b 0)]⟩

protected theorem zero : Plain 0 δ 0 0 := by constructor <;> simp

protected theorem add (h : Plain ζ δ a s) (k : Plain ζ' δ b t) : Plain (ζ + ζ') δ (a + b) (s + t) where
  main m x := (Multiset.mem_add.1 x).elim (h.main m) (k.main m)
  scale_le m x := (Multiset.mem_add.1 x).elim (h.scale_le m) (k.scale_le m)
  degree i := by simpa [add_sub_add_comm] using (abs_add_le ..).trans (add_le_add (h.degree i) (k.degree i))
  skew := by simpa using add_le_add h.skew k.skew

protected theorem nsmul (h : Plain ζ δ a s) : ∀ n : ℕ, Plain (n * ζ) δ (n • a) (n • s)
  | 0 => by simpa using .zero
  | n + 1 => by simpa only [succ_nsmul, Nat.cast_succ, add_mul, one_mul] using (h.nsmul n).add h

theorem part (h : Plain ζ δ a (s + t)) (l : ζ ≤ ζ') (k : ∀ i, |(s.map (·.scale i)).sum - b i| ≤ ζ') : Plain ζ' δ b s :=
  ⟨fun m x => h.main m (by simp [x]), fun m x => h.scale_le m (by simp [x]), k, by
    have := h.skew; simp only [Multiset.map_add, Multiset.sum_add] at this; linarith [sum_nn min_pos t]⟩

protected theorem sub (h : Plain ζ δ a (s + t)) (k : Plain ζ' δ b s) : Plain (ζ + ζ') δ (a - b) t :=
  (add_comm s t ▸ h).part (by linarith [k.nonneg]) fun i => by
    refine le_of_eq_of_le ?_ ((abs_sub ..).trans (add_le_add (h.degree i) (k.degree i)))
    congr 1; simp; ring

theorem split (h : Plain ζ δ a s) : ∃ t : Fin 2 → Multiset Member, s = t 0 + t 1 ∧ ∀ i, Plain (2 * ζ) δ (Pi.single i (a i)) (t i) := by
  obtain ⟨t, t', rfl, p, p'⟩ : ∃ t t', s = t + t' ∧ (∀ m ∈ t, m.scale 1 ≤ m.scale 0) ∧ ∀ m ∈ t', m.scale 0 ≤ m.scale 1 :=
    ⟨_, _, (Multiset.filter_add_not (fun m : Member => m.scale 1 ≤ m.scale 0) s).symm, by simp, by simp +contextual [le_of_lt]⟩
  have key (t : Multiset Member) (i) (p : ∀ m ∈ t, ∀ k, m.scale i ≤ m.scale k) : (t.map (·.scale i)).sum ≤ (t.map fun m => min (m.sizeIn 0) (m.sizeIn 1)).sum :=
    Multiset.sum_map_le_sum_map _ _ fun m x => by
      have this (k) : m.scale i ≤ m.sizeIn k := (p m x k).trans (le_mul_of_one_le_right (m.pos k).le (by linarith [m.skew_nonneg]))
      exact le_min (this 0) (this 1)
  have := key t 1 (by simpa); have := key t' 0 (by simpa)
  have := sum_nn (·.pos 1) t; have := sum_nn (·.pos 0) t'; have := h.nonneg
  have k := h.skew; have d := h.degree
  simp only [Multiset.map_add, Multiset.sum_add, Fin.forall_fin_two, abs_le] at k d
  refine ⟨![t, t'], rfl, Fin.forall_fin_two.2 ⟨h.part (by linarith) ?_, (add_comm t t' ▸ h).part (by linarith) ?_⟩⟩ <;>
    simp [abs_le] <;> and_intros <;> linarith

theorem exists_part_single {i A} (h : Plain ζ δ (Pi.single i A) s) (d : 0 ≤ δ) (l : σ ∈ Icc 0 A) : ∃ t t', s = t + t' ∧ Plain (ζ + δ) δ (Pi.single i σ) t := by
  have z := h.nonneg
  obtain ⟨t, t', rfl, k⟩ : ∃ t t', s = t + t' ∧ |(t.map (·.scale i)).sum - σ| ≤ ζ + δ := by
    have q : σ ≤ (s.map (·.scale i)).sum + ζ := by have := h.le_sum i; simp at this; linarith [l.2]
    replace h := h.scale_le
    induction s using Multiset.induction with
    | empty => exact ⟨0, 0, rfl, by simp [abs_of_nonneg l.1] at q ⊢; linarith⟩
    | cons m s ih =>
      by_cases c : σ ≤ (s.map (·.scale i)).sum + ζ
      · obtain ⟨t, t', rfl, k⟩ := ih c fun m x => h m (by simp [x])
        exact ⟨t, m ::ₘ t', by simp, k⟩
      · have := h m (by simp) i
        exact ⟨m ::ₘ s, 0, by simp, by simp [abs_le] at q ⊢; constructor <;> linarith⟩
  refine ⟨t, t', rfl, h.part (by linarith) fun n => ?_⟩
  obtain rfl | c := eq_or_ne n i
  · simpa
  · have := h.sum_le n
    simp [c, abs_of_nonneg (sum_nn (·.pos n) t)] at this ⊢; linarith [sum_nn (·.pos n) t']

theorem exists_part (h : Plain ζ δ a s) (d : 0 ≤ δ) (l : ∀ i, b i ∈ Icc 0 (a i)) : ∃ t t', s = t + t' ∧ Plain (4 * ζ + 2 * δ) δ b t := by
  obtain ⟨s, rfl, p⟩ := h.split
  choose t t' e k using fun i => (p i).exists_part_single d (l i)
  refine ⟨t 0 + t 1, t' 0 + t' 1, by rw [e, e]; abel, ((k 0).add (k 1)).near fun i => ?_⟩
  fin_cases i <;> simp <;> linarith

theorem total_le (h : Plain ζ δ a s) (l : 0 ≤ L) (k : ∀ m ∈ s, m.skew ≤ L) : Member.total s ≤ (a 0 + a 1 + 2 * ζ) * (1 + L) :=
  calc _ ≤ (s.map fun m => (m.scale 0 + m.scale 1) * (1 + L)).sum := Multiset.sum_map_le_sum_map _ _ fun m x => by
        have := m.pos 0; have := m.pos 1; unfold Member.size; gcongr; exact k m x
    _ ≤ _ := by rw [Multiset.sum_map_mul_right, Multiset.sum_map_add]; gcongr ?_ * _; linarith [h.sum_le 0, h.sum_le 1]

end Plain

theorem skew_blocks {n n'} (d : 0 < δ) (o : 1 ≤ r) : ∀ m ∈ blocks δ r n n', m.skew = log r := by
  have p : 0 < δ / r := by positivity
  intro m x
  obtain x | x := Multiset.mem_add.1 x <;> obtain rfl := Multiset.eq_of_mem_replicate x <;>
    simp [Member.skew, d, p, d.ne', log_nonneg o, div_div_cancel_left']

theorem plain_blocks (d : 0 < δ) (o : 1 ≤ r) (n n' : ℕ) : Plain ((n + n') * δ * ((1 + log r) / r)) δ ![n * δ, n' * δ] (blocks δ r n n') := by
  have p : 0 < δ / r := by positivity
  have l := div_le_self d.le o
  have q : δ / r ≤ δ / r * (1 + log r) := le_mul_of_one_le_right p.le (by linarith [log_nonneg o])
  have k := skew_blocks (n := 1) (n' := 1) d o
  simp [blocks] at k
  have h : Plain (δ / r * (1 + log r)) δ ![δ, 0] {skew δ r} := by
    constructor <;> simp [d, p, l, q, Member.sizeIn, k, p.le.trans q, abs_of_pos p]
  have h' : Plain (δ / r * (1 + log r)) δ ![0, δ] {(skew δ r).mirror} := by
    constructor <;> simp [d, p, l, q, Member.sizeIn, k, p.le.trans q, abs_of_pos p]
  convert (h.nsmul n).add (h'.nsmul n') using 1
  · ring
  · simp
  · simp [blocks, Multiset.nsmul_singleton]

theorem exists_plain (z : 0 < ζ) : ∃ L ≥ 1, ∀ H > 0, ∀ δ > 0, ∀ a : Fin 2 → ℝ, (∀ i, a i ∈ Icc 0 H) →
    ∃ s, Plain (ζ * H / L) δ a s ∧ (∀ m ∈ s, m.skew ≤ L) ∧ Member.total s ≤ 8 * L * H := by
  wlog z' : ζ ≤ 1
  · exact (this one_pos le_rfl).imp fun L ⟨l, h⟩ => ⟨l, fun H p δ d a k => (h H p δ d a k).imp fun s h => ⟨h.1.mono (by gcongr; linarith), h.2⟩⟩
  obtain ⟨L, l, h⟩ := ((eventually_ge_atTop 1).and ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually_le_const (show 0 < ζ / 8 by positivity))).exists
  refine ⟨L, l, fun H p δ d a k => ?_⟩
  obtain ⟨ε, e, e₁, e₂⟩ : ∃ ε > 0, ε ≤ δ ∧ ε ≤ ζ * H / L / 2 := ⟨_, lt_min d (by positivity), min_le_left .., min_le_right ..⟩
  have o : 1 ≤ exp L := one_le_exp (by linarith)
  have lo (i) : ⌊a i / ε⌋₊ * ε ≤ a i := (le_div_iff₀ e).1 (Nat.floor_le (div_nonneg (k i).1 e.le))
  have hi (i) : a i < (⌊a i / ε⌋₊ + 1) * ε := (div_lt_iff₀ e).1 (Nat.lt_floor_add_one _)
  have q : (⌊a 0 / ε⌋₊ + ⌊a 1 / ε⌋₊) * ε * ((1 + L) / exp L) ≤ ζ * H / L / 2 :=
    calc _ ≤ 2 * H * ((L + L) / exp L) := by gcongr ?_ * ((?_ + _) / _); linarith [lo 0, lo 1, (k 0).2, (k 1).2]
      _ = 4 * H / L * (L ^ 2 * exp (-L)) := by rw [exp_neg]; field_simp; ring
      _ ≤ 4 * H / L * (ζ / 8) := by gcongr
      _ = _ := by ring
  have P : Plain (ζ * H / L) δ a (blocks ε (exp L) ⌊a 0 / ε⌋₊ ⌊a 1 / ε⌋₊) := ((plain_blocks e o ..).mono le_rfl e₁).near <| by
    simp [abs_of_nonpos (sub_nonpos.2 (lo _))]; constructor <;> linarith [hi 0, hi 1]
  have S : ∀ m ∈ blocks ε (exp L) ⌊a 0 / ε⌋₊ ⌊a 1 / ε⌋₊, m.skew ≤ L := fun m x => by simp [skew_blocks e o m x]
  refine ⟨_, P, S, (P.total_le (by linarith) S).trans ?_⟩
  have : ζ * H / L ≤ H := (div_le_self (by positivity) l).trans (mul_le_of_le_one_left p.le z')
  calc _ ≤ 4 * H * (L + L) := by gcongr ?_ * (?_ + _); linarith [(k 0).2, (k 1).2]
    _ = _ := by ring

end RankTwoForms.Heights
