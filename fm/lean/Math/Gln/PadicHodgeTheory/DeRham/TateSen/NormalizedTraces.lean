import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Fields
import Gln.PadicHodgeTheory.DeRham.TateSen.Matrices
import Gln.PadicHodgeTheory.DeRham.TateSen.FiniteLevelTraces

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

structure IsTrace (n : ℕ) (R : ExtendedRobbaField p → ExtendedRobbaField p) : Prop where
  mem : ∀ x ∈ CyclotomicLimitField p, R x ∈ CyclotomicLayerField₂ p (n + 1)
  id : ∀ a ∈ CyclotomicLayerField₂ p (n + 1), R a = a
  add : ∀ x ∈ CyclotomicLimitField p, ∀ y ∈ CyclotomicLimitField p, R (x + y) = R x + R y
  mul : ∀ a ∈ CyclotomicLayerField₂ p (n + 1), ∀ x ∈ CyclotomicLimitField p, R (a * x) = a * R x
  zero : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ CyclotomicLayerField₂ p (N + 1), R (CyclotomicTeichmullerRobba p (N + 2) ^ i * a) = 0
  norm_le : ∀ x ∈ CyclotomicLimitField p, ‖R x‖ ≤ p * ‖x‖

namespace TraceAux

open Filter Topology

variable {n : ℕ} {R : ExtendedRobbaField p → ExtendedRobbaField p}

theorem U_le {x : ExtendedRobbaField p} (h : x ∈ U p n) : x ∈ CyclotomicLimitField p := cyclotomicLevel_le_cyclotomicLimit _ h.choose_spec

theorem tendsto_trace (h : IsTrace n R) {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLimitField p) {b : ℕ → ExtendedRobbaField p} (hb : ∀ j, b j ∈ CyclotomicLimitField p)
    (lim : Tendsto b atTop (𝓝 x)) : Tendsto (fun j => R (b j)) atTop (𝓝 (R x)) := by
  have z : Tendsto (fun j => R (b j - x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => h.norm_le _ (sub_mem (hb j) hx)) ?_
    simpa using (lim.sub_const x).norm.const_mul (p : ℝ)
  have e : ∀ j, R (b j) = R (b j - x) + R x := fun j => by
    rw [← h.add _ (sub_mem (hb j) hx) _ hx, sub_add_cancel]
  rw [funext e]
  simpa using z.add_const (R x)

theorem trace_sum (h : IsTrace n R) {N : ℕ} (le : n ≤ N) {a : ℕ → ExtendedRobbaField p} (ha : ∀ i, a i ∈ CyclotomicLayerField₂ p (N + 1)) :
    R (∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (N + 2) ^ i * a i) = R (a 0) := by
  have : ∀ m, m < p → R (∑ i ∈ Finset.range (m + 1), CyclotomicTeichmullerRobba p (N + 2) ^ i * a i) = R (a 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro lt
      rw [Finset.sum_range_succ, h.add _ (cyclotomicLevel_le_cyclotomicLimit (N + 1) (sum_mem ha _)) _
        (cyclotomicLevel_le_cyclotomicLimit (N + 1) (mul_mem (pow_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) _) (cyclotomicLevel_le_succ _ (ha _)))), ih (by omega),
        h.zero N _ le (Nat.not_dvd_of_pos_of_lt m.succ_pos lt) _ (ha _), add_zero]
  have pos := p_pos (p := p)
  have := this (p - 1) (by omega)
  rwa [Nat.sub_add_cancel pos] at this

theorem level (h : IsTrace n R) {k : ℕ} {γ : PadicAbsoluteGaloisGroup₃ p} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 2 ≤ n)
    {m : ℕ} {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + m + 1)) :
    R (γ • x) = γ • R x ∧ 𝐪 ^ 3 * ‖x - R x‖ ≤ t p (n + m) * ‖γ • x - x‖ := by
  induction m generalizing x with
  | zero =>
    rw [h.id _ hx, h.id _ (smul_mem_cyclotomicLayerField γ hx), sub_self, norm_zero, mul_zero]
    exact ⟨rfl, mul_nonneg (t_pos _).le (norm_nonneg _)⟩
  | succ m ih =>
    obtain ⟨a, ha, rfl⟩ := exists_sum_eq (n := n + m) hx
    obtain ⟨b, hb, b₀, low, e⟩ := exists_smul_sum hγ two (by omega) ha
    obtain ⟨ih₁, ih₂⟩ := ih (ha 0)
    rw [e, trace_sum h (Nat.le_add_right n m) ha, trace_sum h (Nat.le_add_right n m) hb, b₀]
    refine ⟨ih₁, ?_⟩
    have key : ∀ i < p, t p (n + m) * ‖b i - a i‖ ≤ t p (n + m + 1) *
        ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + m + 2) ^ i * b i - ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + m + 2) ^ i * a i‖ := by
      intro i lt
      have := norm_coeff_le' (a := fun i => b i - a i) (fun i => sub_mem (hb i) (ha i)) lt
      simpa only [mul_sub, Finset.sum_sub_distrib] using this
    change _ ≤ t p (n + m + 1) * _
    generalize t p (n + m + 1) *
      ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + m + 2) ^ i * b i - ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + m + 2) ^ i * a i‖
        = C at key ⊢
    have q3 : 0 < 𝐪 ^ 3 := pow_pos q_pos 3
    have h₀ : ‖a 0 - R (a 0)‖ ≤ C / 𝐪 ^ 3 := (le_div_iff₀' q3).2 (ih₂.trans (b₀ ▸ key 0 p_pos))
    rw [← le_div_iff₀' q3, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 p_pos), pow_zero, one_mul,
      add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₀ ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans h₀) fun i hi => ?_
    obtain ⟨ne, lt⟩ := Finset.mem_erase.1 hi
    have lt := Finset.mem_range.1 lt
    rw [norm_mul, norm_pow, norm_cyclotomicTeichmullerRobba₃ (n + m + 1), one_pow, one_mul, le_div_iff₀' q3]
    refine le_trans ?_ (key i lt)
    rw [pow_succ, mul_assoc]
    refine mul_le_mul ?_ (low i (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) lt))
      (mul_nonneg q_pos.le (norm_nonneg _)) (t_pos _).le
    exact (pow_le_of_le_one q_pos.le q_lt_one.le two_ne_zero).trans (q_le_t _)

theorem limit (h : IsTrace n R) {k : ℕ} {γ : PadicAbsoluteGaloisGroup₃ p} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 2 ≤ n)
    {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLimitField p) : R (γ • x) = γ • R x ∧ 𝐪 ^ 3 * ‖x - R x‖ ≤ ‖γ • x - x‖ := by
  obtain ⟨b, hb, lim⟩ := exists_seq n hx
  have cont : Continuous fun y : ExtendedRobbaField p => γ • y := continuous_robbaMap _
  have l₁ := tendsto_trace h hx (fun j => U_le (hb j)) lim
  have l₂ : Tendsto (fun j => γ • b j) atTop (𝓝 (γ • x)) := (cont.tendsto x).comp lim
  have l₃ := tendsto_trace h (smul_mem_cyclotomicLimit γ hx) (fun j => smul_mem_cyclotomicLimit γ (U_le (hb j))) l₂
  have lev := fun j => level h hγ two le (hb j).choose_spec
  constructor
  · rw [funext fun j => (lev j).1] at l₃
    exact tendsto_nhds_unique l₃ ((cont.tendsto _).comp l₁)
  · exact le_of_tendsto_of_tendsto' ((lim.sub l₁).norm.const_mul _) (l₂.sub lim).norm fun j =>
      (lev j).2.trans (mul_le_of_le_one_left (norm_nonneg _) (t_lt_one _).le)

end TraceAux

theorem exists_sum_eq {n : ℕ} {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLayerField₂ p (n + 2)) :
    ∃ a : ℕ → ExtendedRobbaField p, (∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) ∧ x = ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i :=
  TraceAux.exists_sum_eq h
theorem norm_coeff_le {n : ℕ} {a : ℕ → ExtendedRobbaField p} (h : ∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (lt : i < p) :
    ‖a i‖ * ‖CyclotomicTeichmullerRobba p (n + 2) - 1‖ ^ (p - 1) ≤ ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i‖ :=
  TraceAux.norm_coeff_le h lt
theorem exists_isTrace (n : ℕ) : ∃ R : ExtendedRobbaField p → ExtendedRobbaField p, IsTrace n R := by
  obtain ⟨R, hR⟩ := TraceAux.exists_extend (Nat.cast_pos.2 TraceAux.p_pos) (TraceAux.finiteLevelTrace_lipschitz (p := p) n)
  have eq : ∀ x ∈ TraceAux.U p n, R x = TraceAux.trU n x := fun x hx =>
    tendsto_nhds_unique (hR x (fun _ => x) (fun _ => hx) tendsto_const_nhds) tendsto_const_nhds
  refine ⟨R, fun x hx => ?_, fun a ha => ?_, fun x hx y hy => ?_, fun a ha x hx => ?_,
    fun N i le cop a ha => ?_, fun x hx => ?_⟩
  · obtain ⟨b, hb, lim⟩ := TraceAux.exists_seq n hx
    exact (Subalgebra.isClosed_topologicalClosure _).mem_of_tendsto (hR x b hb lim)
      (.of_forall fun j => TraceAux.finiteLevelTrace_mem (hb j))
  · rw [eq a ⟨0, ha⟩, TraceAux.finiteLevelTrace_eq (m := 0) ha, TraceAux.tr]
  · obtain ⟨b, hb, lb⟩ := TraceAux.exists_seq n hx
    obtain ⟨c, hc, lc⟩ := TraceAux.exists_seq n hy
    have := hR _ _ (fun j => (TraceAux.finiteLevelTrace_add (hb j) (hc j)).1) (lb.add lc)
    rw [funext fun j => (TraceAux.finiteLevelTrace_add (hb j) (hc j)).2] at this
    exact tendsto_nhds_unique this ((hR x b hb lb).add (hR y c hc lc))
  · obtain ⟨b, hb, lb⟩ := TraceAux.exists_seq n hx
    have := hR _ _ (fun j => (TraceAux.finiteLevelTrace_mul ha (hb j)).1) (lb.const_mul a)
    rw [funext fun j => (TraceAux.finiteLevelTrace_mul ha (hb j)).2] at this
    exact tendsto_nhds_unique this ((hR x b hb lb).const_mul a)
  · rw [eq _ (TraceAux.finiteLevelTrace_pow_mul_eq_zero le cop ha).1, (TraceAux.finiteLevelTrace_pow_mul_eq_zero le cop ha).2]
  · obtain ⟨b, hb, lb⟩ := TraceAux.exists_seq n hx
    exact le_of_tendsto_of_tendsto' (hR x b hb lb).norm (lb.norm.const_mul _) fun j => TraceAux.norm_finiteLevelTrace_le (hb j)
theorem IsTrace.tateSen {n k : ℕ} {R : ExtendedRobbaField p → ExtendedRobbaField p} (h : IsTrace n R) {γ : PadicAbsoluteGaloisGroup₃ p} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k)
    (two : 2 ≤ k) (le : k + 2 ≤ n) : TateSen (CyclotomicLimitField p).toSubring (CyclotomicLayerField₂ p (n + 1)).toSubring
      (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) := by
  have one := TraceAux.one_lt_p (p := p)
  refine ⟨one_le_pow₀ one.le, Subalgebra.isClosed_topologicalClosure _, cyclotomicLevel_le_cyclotomicLimit n, TraceAux.norm_smul_B γ,
    fun x hx => smul_mem_cyclotomicLimit γ hx, h.mem, h.id, h.add, fun a ha x hx => ⟨h.mul a ha x hx, ?_⟩,
    fun x hx => (TraceAux.limit h hγ two le hx).1, fun x hx => (h.norm_le x hx).trans ?_, fun x hx z => ?_⟩
  · rw [mul_comm, h.mul a ha x hx, mul_comm]
  · exact mul_le_mul_of_nonneg_right (le_self_pow₀ one.le three_ne_zero) (norm_nonneg _)
  · have := (TraceAux.limit h hγ two le hx).2
    rw [z, sub_zero, inv_pow, inv_mul_le_iff₀ (by positivity)] at this
    exact this

end DeRhamLocal
