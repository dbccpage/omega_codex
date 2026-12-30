import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open Filter MeasureTheory Topology Finset
open scoped ENNReal Classical

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (b : ℕ+) {G H : Set (ℕ+ × Ω)} {δ ε : ℝ≥0∞} {n : ℕ}

def MostlyOn (n : ℕ) (δ : ℝ≥0∞) (G : Set (ℕ+ × Ω)) : Prop :=
  ∀ e, ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ v, ∑ i ∈ range n, (if (e * b ^ i, v) ∈ G then 0 else 1) ≤ f v) ∧ ∫⁻ v, f v ∂μ ≤ n * δ

def Mostly (δ : ℝ≥0∞) (G : Set (ℕ+ × Ω)) : Prop := ∃ n ≠ 0, MostlyOn μ b n δ G

variable {μ b}

theorem MostlyOn.mul (h : MostlyOn μ b n δ G) : ∀ m, MostlyOn μ b (n * m) δ G
  | 0, _ => ⟨0, measurable_const, by simp⟩
  | m + 1, e => by
    obtain ⟨⟨f, a, l, i⟩, g, a', l', i'⟩ := And.intro (h.mul m e) (h (e * b ^ (n * m)))
    refine ⟨fun v => f v + g v, a.add a', fun v => ?_, ?_⟩
    · rw [Nat.mul_succ, sum_range_add]; exact add_le_add (l v) (by simpa only [pow_add, mul_assoc] using l' v)
    · grw [lintegral_add_left a, i, i', Nat.mul_succ, Nat.cast_add, add_mul]

theorem Mostly.univ : Mostly μ b δ .univ := ⟨1, one_ne_zero, fun _ => ⟨0, measurable_const, by simp⟩⟩

theorem Mostly.mono (l : δ ≤ ε) (s : G ⊆ H) : Mostly μ b δ G → Mostly μ b ε H
  | ⟨n, z, h⟩ => ⟨n, z, fun e => (h e).imp fun _ ⟨a, k, i⟩ =>
    ⟨a, fun v => (sum_le_sum fun _ _ => by split_ifs with a b b <;> first | exact (a (s b)).elim | simp).trans (k v), i.trans (by gcongr)⟩⟩

theorem Mostly.inter : Mostly μ b δ G → Mostly μ b ε H → Mostly μ b (δ + ε) (G ∩ H)
  | ⟨n, y, h⟩, ⟨m, z, k⟩ => ⟨n * m, mul_ne_zero y z, fun e => by
    obtain ⟨⟨f, a, l, i⟩, g, a', l', i'⟩ := And.intro (h.mul m e) ((mul_comm m n ▸ k.mul n) e)
    refine ⟨fun v => f v + g v, a.add a', fun v => le_trans ?_ (add_le_add (l v) (l' v)), by grw [lintegral_add_left a, i, i', mul_add]⟩
    rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => by split_ifs <;> simp_all⟩

theorem eventually_mostly [IsProbabilityMeasure μ] {T : Type*} {l : Filter T} {G : T → Set (ℕ+ × Ω)}
    (h : ∀ c : Fin (n + 1) → ℕ, c.Injective → ∀ η > 0, ∀ᶠ θ in l, ∀ e, μ {v | ∀ a, (e * b ^ c a, v) ∉ G θ} ≤ η) (p : 0 < δ) :
    ∀ᶠ θ in l, Mostly μ b δ (G θ) := by
  obtain ⟨m, z, big⟩ := ENNReal.exists_nat_pos_mul_gt (b := n + 1) p.ne' (by simp)
  obtain ⟨η, q, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card (Fin (n + 1) ↪ range m) * m) (b := 1) (by finiteness) one_ne_zero
  filter_upwards [eventually_all.2 fun c : Fin (n + 1) ↪ range m => h _ (Subtype.val_injective.comp c.injective) η (mod_cast q)] with θ h
  refine ⟨m, z.ne', fun e => ?_⟩
  obtain ⟨E, sub, meas, eq⟩ := exists_measurable_superset μ (⋃ c : Fin (n + 1) ↪ range m, {v | ∀ a, (e * b ^ (c a).1, v) ∉ G θ})
  refine ⟨fun v => n + E.indicator (fun _ => (m : ℝ≥0∞)) v, (measurable_const.indicator meas).const_add _, fun v => ?_, le_trans ?_ big.le⟩
  · rw [← sum_coe_sort]
    simp only [sum_ite, sum_const_zero, sum_const, nsmul_one, zero_add]
    by_cases k : v ∈ E
    · rw [Set.indicator_of_mem k]; exact le_add_left (Nat.cast_le.2 ((card_le_univ _).trans (by simp)))
    refine le_add_right (Nat.cast_le.2 (not_lt.1 fun lt => k (sub ?_)))
    obtain ⟨c, s⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (n + 1)) ((Fintype.card_fin _).trans_le lt)
    exact Set.mem_iUnion.2 ⟨c, fun a => (mem_filter.1 (s ⟨a, rfl⟩)).2⟩
  rw [lintegral_add_left measurable_const, lintegral_indicator_const meas, lintegral_const, measure_univ, mul_one, eq]
  simp only [Function.comp_apply] at h
  grw [measure_iUnion_fintype_le, sum_le_card_nsmul _ _ (η : ℝ≥0∞) fun c _ => h c e, ← small, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Mostly.frequently {P : Set Ω} {𝓕 : Filter ℕ+} [𝓕.NeBot] (stable : Tendsto (· * b) 𝓕 𝓕) :
    Mostly μ b δ {x | x.2 ∈ P → x ∈ G} → ∃ᶠ e in 𝓕, μ P ≤ μ {v | (e, v) ∈ G} + δ
  | ⟨n, z, h⟩, bad => by
    obtain ⟨e, bad⟩ := ((range n).eventually_all.2 fun i _ => (stable.iterate i).eventually bad).exists
    obtain ⟨f, a, l, int⟩ := h e
    choose E sub meas eq using fun i : ℕ => exists_measurable_superset μ {v | (e * b ^ i, v) ∈ G}
    have m i : Measurable ((E i).indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator (meas i)
    have k := mul_meas_ge_le_lintegral (μ := μ) (f := fun v => ∑ i ∈ range n, (E i).indicator 1 v + f v) ((measurable_fun_sum _ fun i _ => m i).add a) n
    rw [lintegral_add_right _ a, lintegral_finsetSum _ fun i _ => m i] at k
    obtain ⟨i, mem, le⟩ := ENNReal.exists_le_of_sum_le (nonempty_range_iff.2 z) (f := fun _ => μ P) (g := fun i => μ (E i) + δ) <| by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← lintegral_indicator_one (meas _)]
      grw [← int, ← k]; gcongr
      refine fun v p => le_trans ?_ (add_le_add le_rfl (l v))
      rw [← sum_add_distrib]
      refine le_trans (by simp) (card_nsmul_le_sum _ _ 1 fun i _ => ?_)
      split_ifs with g
      exacts [by simp [sub i (g p)], le_add_self]
    exact bad i mem (by simpa [eq] using le)

theorem exists_scales [IsFiniteMeasure μ] {P : Set Ω} (pos : μ P ≠ 0) {𝓕 : Filter ℕ+} [𝓕.NeBot] (stable : Tendsto (· * b) 𝓕 𝓕) {J : Type} [Countable J]
    {T : Type} (Q : J → T → Set (ℕ+ × Ω)) (h : ∀ j, ∀ δ > 0, ∃ θ, Mostly μ b δ (Q j θ)) :
    ∃ (𝒮 : Ultrafilter ℕ+) (𝓖 : Filter (ℕ+ × Ω)), 𝒮 ≤ 𝓕 ∧ (∀ᶠ x in 𝓖, x.2 ∈ P) ∧ (∀ G, (∀ δ > 0, Mostly μ b δ G) → G ∈ 𝓖) ∧ (∀ j, ∃ θ, Q j θ ∈ 𝓖) ∧
      ∀ G ∈ 𝓖, ∀ᶠ e in 𝒮, μ P / 2 ≤ μ {v | (e, v) ∈ G} := by
  have p := ENNReal.half_pos (ENNReal.half_pos pos).ne'
  obtain ⟨δ, q, sum⟩ := ENNReal.exists_pos_sum_of_countable' p.ne' J
  choose θ h using fun j => h j _ (q j)
  let sure : Filter (ℕ+ × Ω) := ⟨{G | ∀ δ > 0, Mostly μ b δ G}, fun _ _ => .univ, fun h s δ p => (h δ p).mono le_rfl s,
    fun h k δ p => ENNReal.add_halves δ ▸ (h _ (ENNReal.half_pos p.ne')).inter (k _ (ENNReal.half_pos p.ne'))⟩
  let 𝓖 := sure ⊓ (⨅ j, 𝓟 (Q j (θ j))) ⊓ 𝓟 {x | x.2 ∈ P}
  have all (t : Finset J) : Mostly μ b (∑ j ∈ t, δ j) (⋂ j ∈ t, Q j (θ j)) := by
    induction t using Finset.induction with
    | empty => simpa using Mostly.univ
    | insert j t n i => simpa [n] using (h j).inter i
  have mono : Monotone fun G : Set (ℕ+ × Ω) => {e | μ P / 2 ≤ μ {v | (e, v) ∈ G}} := fun _ _ s e l =>
    le_trans (α := ℝ≥0∞) l (measure_mono (Set.preimage_mono (f := Prod.mk e) s))
  have : NeBot (𝓕 ⊓ 𝓖.lift' fun G => {e | μ P / 2 ≤ μ {v | (e, v) ∈ G}}) := inf_neBot_iff_frequently_right.2 fun m => by
    obtain ⟨G, g, s⟩ := (mem_lift'_sets mono).1 m
    obtain ⟨U, u, V, v, sub⟩ := mem_inf_iff_superset.1 (mem_inf_principal.1 g)
    obtain ⟨t, fin, l⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 v
    lift t to Finset J using fin
    have := ((u _ p).inter (all t)).mono (ε := μ P / 2) (by grw [ENNReal.sum_le_tsum, sum, ENNReal.add_halves]) ((Set.inter_subset_inter_right _ l).trans sub)
    exact (Mostly.frequently (P := P) (G := G) stable this).mono fun e l => s ((ENNReal.sub_half (measure_ne_top μ P)).ge.trans (tsub_le_iff_right.2 l))
  obtain ⟨𝒮, le⟩ := @Ultrafilter.exists_le _ _ this
  exact ⟨𝒮, 𝓖, le.trans inf_le_left, mem_inf_of_right (mem_principal_self _), fun _ h => mem_inf_of_left (mem_inf_of_left h),
    fun j => ⟨_, mem_inf_of_left (mem_inf_of_right (mem_iInf_of_mem j (mem_principal_self _)))⟩, fun _ g => le (mem_inf_of_right (mem_lift' g))⟩

end SteinbergForms.GroundFieldExtension
