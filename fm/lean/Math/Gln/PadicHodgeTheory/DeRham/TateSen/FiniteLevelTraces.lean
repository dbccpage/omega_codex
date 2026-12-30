import Gln.PadicHodgeTheory.DeRham.TateSen.PowerBasis

noncomputable section

namespace DeRhamLocal.TraceAux

open Filter Topology

theorem exists_extend {A : Type} [NormedAddCommGroup A] [CompleteSpace A] {D : Set A} {f : A → A} {C : ℝ}
    (pos : 0 < C) (lip : ∀ a ∈ D, ∀ b ∈ D, ‖f a - f b‖ ≤ C * ‖a - b‖) :
    ∃ R : A → A, ∀ (x : A) (b : ℕ → A), (∀ j, b j ∈ D) → Tendsto b atTop (𝓝 x) →
      Tendsto (fun j => f (b j)) atTop (𝓝 (R x)) := by
  have : ∀ x, ∃ y, ∀ b : ℕ → A, (∀ j, b j ∈ D) → Tendsto b atTop (𝓝 x) →
      Tendsto (fun j => f (b j)) atTop (𝓝 y) := by
    intro x
    by_cases h : ∃ a : ℕ → A, (∀ j, a j ∈ D) ∧ Tendsto a atTop (𝓝 x)
    · obtain ⟨a, ha, lim⟩ := h
      have : CauchySeq fun j => f (a j) := by
        refine Metric.cauchySeq_iff.2 fun ε he => ?_
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 lim.cauchySeq _ (div_pos he pos)
        refine ⟨N, fun u hu v hv => ?_⟩
        have h2 := hN u hu v hv
        rw [dist_eq_norm] at h2 ⊢
        exact (lip _ (ha u) _ (ha v)).trans_lt ((lt_div_iff₀' pos).1 h2)
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete this
      refine ⟨y, fun b hb lb => ?_⟩
      have z : Tendsto (fun j => f (b j) - f (a j)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun j => lip _ (hb j) _ (ha j)) ?_
        simpa using (lb.sub lim).norm.const_mul C
      simpa using z.add hy
    · exact ⟨0, fun b hb lb => absurd ⟨b, hb, lb⟩ h⟩
  choose R hR using this
  exact ⟨R, hR⟩

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem p_pos : 0 < p := (Fact.out : p.Prime).pos

open Classical in
def psi (n : ℕ) (x : ExtendedRobbaField p) : ExtendedRobbaField p := if h : x ∈ CyclotomicLayerField₂ p (n + 2) then (exists_sum_eq h).choose 0 else 0

theorem sum_mem {n : ℕ} {a : ℕ → ExtendedRobbaField p} (h : ∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) (s : Finset ℕ) :
    ∑ i ∈ s, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i ∈ CyclotomicLayerField₂ p (n + 2) :=
  Subalgebra.sum_mem _ fun i _ => mul_mem (pow_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) _) (cyclotomicLevel_le_succ _ (h i))

theorem psi_sum {n : ℕ} {a : ℕ → ExtendedRobbaField p} (h : ∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) :
    psi n (∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i) = a 0 := by
  have m := sum_mem h (Finset.range p)
  rw [psi, dif_pos m]
  obtain ⟨hb, e⟩ := (exists_sum_eq m).choose_spec
  set b := (exists_sum_eq m).choose
  have h1 := norm_coeff_le (a := fun i => b i - a i) (fun i => sub_mem (hb i) (h i)) p_pos
  simp only [mul_sub, Finset.sum_sub_distrib, ← e, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h1 (pow_pos (t_pos _) _)))

theorem psi_mem {n : ℕ} {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLayerField₂ p (n + 2)) : psi n x ∈ CyclotomicLayerField₂ p (n + 1) := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_eq h
  rw [psi_sum ha]; exact ha 0

theorem psi_single {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (lt : i < p) :
    psi n (CyclotomicTeichmullerRobba p (n + 2) ^ i * a) = if 0 = i then a else 0 := by
  have := psi_sum (n := n) (a := fun j => if j = i then a else 0) fun j => by
    split_ifs
    · exact h
    · exact zero_mem _
  simpa [lt] using this

theorem psi_id {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) : psi n a = a := by
  simpa using psi_single h p_pos

theorem psi_zero {n : ℕ} {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (cop : ¬ p ∣ i) :
    psi n (CyclotomicTeichmullerRobba p (n + 2) ^ i * a) = 0 := by
  have e : CyclotomicTeichmullerRobba p (n + 2) ^ i * a = CyclotomicTeichmullerRobba p (n + 2) ^ (i % p) * (CyclotomicTeichmullerRobba p (n + 1) ^ (i / p) * a) := by
    rw [← cyclotomicTeichmullerRobba_succ_pow₂ (n + 1), ← pow_mul, ← mul_assoc, ← pow_add, Nat.mod_add_div]
  rw [e, psi_single (mul_mem (pow_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) _) h) (Nat.mod_lt _ p_pos), if_neg]
  exact fun z => cop (Nat.dvd_of_mod_eq_zero z.symm)

theorem psi_add {n : ℕ} {x y : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + 2)) (hy : y ∈ CyclotomicLayerField₂ p (n + 2)) :
    psi n (x + y) = psi n x + psi n y := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_eq hx
  obtain ⟨b, hb, rfl⟩ := exists_sum_eq hy
  rw [psi_sum ha, psi_sum hb, ← psi_sum (a := fun i => a i + b i) fun i => add_mem (ha i) (hb i)]
  simp only [mul_add, Finset.sum_add_distrib]

theorem psi_mul {n : ℕ} {c x : ExtendedRobbaField p} (hc : c ∈ CyclotomicLayerField₂ p (n + 1)) (hx : x ∈ CyclotomicLayerField₂ p (n + 2)) :
    psi n (c * x) = c * psi n x := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_eq hx
  rw [psi_sum ha, ← psi_sum (a := fun i => c * a i) fun i => mul_mem hc (ha i)]
  simp only [Finset.mul_sum, mul_left_comm c]

theorem norm_coeff_le' {n : ℕ} {a : ℕ → ExtendedRobbaField p} (h : ∀ i, a i ∈ CyclotomicLayerField₂ p (n + 1)) {i : ℕ} (lt : i < p) :
    t p n * ‖a i‖ ≤ t p (n + 1) * ‖∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (n + 2) ^ i * a i‖ := by
  rw [t_eq_mul n]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (norm_coeff_le h lt) (t_pos (n + 1)).le)

theorem norm_psi {n : ℕ} {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + 2)) : t p n * ‖psi n x‖ ≤ t p (n + 1) * ‖x‖ := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_eq hx
  rw [psi_sum ha]
  exact norm_coeff_le' ha p_pos

def tr (n : ℕ) : ℕ → ExtendedRobbaField p → ExtendedRobbaField p
  | 0, x => x
  | m + 1, x => tr n m (psi (n + m) x)

theorem tr_mem {n m : ℕ} {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLayerField₂ p (n + m + 1)) : tr n m x ∈ CyclotomicLayerField₂ p (n + 1) := by
  induction m generalizing x with
  | zero => exact h
  | succ m ih => exact ih (psi_mem h)

theorem tr_add {n m : ℕ} {x y : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + m + 1)) (hy : y ∈ CyclotomicLayerField₂ p (n + m + 1)) :
    tr n m (x + y) = tr n m x + tr n m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => rw [tr, tr, tr, psi_add (n := n + m) hx hy, ih (psi_mem (n := n + m) hx) (psi_mem (n := n + m) hy)]

theorem tr_mul {n m : ℕ} {c x : ExtendedRobbaField p} (hc : c ∈ CyclotomicLayerField₂ p (n + 1)) (hx : x ∈ CyclotomicLayerField₂ p (n + m + 1)) :
    tr n m (c * x) = c * tr n m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [tr, tr, psi_mul (cyclotomicLevel_mono₂ (Nat.le_add_right n m) hc) hx, ih (psi_mem hx)]

theorem norm_tr {n m : ℕ} {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + m + 1)) : t p n * ‖tr n m x‖ ≤ t p (n + m) * ‖x‖ := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih => exact (ih (psi_mem hx)).trans (norm_psi hx)

theorem tr_eq {n m l : ℕ} (le : m ≤ l) {x : ExtendedRobbaField p} (hx : x ∈ CyclotomicLayerField₂ p (n + m + 1)) : tr n l x = tr n m x := by
  induction le with
  | refl => rfl
  | step le ih => rw [tr, psi_id (cyclotomicLevel_mono₂ (Nat.add_le_add_left le n) hx), ih]

variable (p) in
def U (n : ℕ) : Set (ExtendedRobbaField p) := {x | ∃ m, x ∈ CyclotomicLayerField₂ p (n + m + 1)}

theorem exists_common {n : ℕ} {x y : ExtendedRobbaField p} (hx : x ∈ U p n) (hy : y ∈ U p n) :
    ∃ m, x ∈ CyclotomicLayerField₂ p (n + m + 1) ∧ y ∈ CyclotomicLayerField₂ p (n + m + 1) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨l, hl⟩ := hy
  exact ⟨m + l, cyclotomicLevel_mono₂ (by omega) hm, cyclotomicLevel_mono₂ (by omega) hl⟩

theorem exists_seq (n : ℕ) {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLimitField p) :
    ∃ b : ℕ → ExtendedRobbaField p, (∀ j, b j ∈ U p n) ∧ Tendsto b atTop (𝓝 x) := by
  refine mem_closure_iff_seq_limit.1 (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨m, b, hb, le⟩ := exists_mem_cyclotomicLayerField_norm_sub_le h (half_pos pos)
  exact ⟨b, ⟨m, cyclotomicLevel_mono₂ (by omega) hb⟩, by rw [dist_eq_norm]; linarith⟩

open Classical in
def trU (n : ℕ) (x : ExtendedRobbaField p) : ExtendedRobbaField p := if h : x ∈ U p n then tr n h.choose x else 0

theorem finiteLevelTrace_eq {n m : ℕ} {x : ExtendedRobbaField p} (h : x ∈ CyclotomicLayerField₂ p (n + m + 1)) : trU n x = tr n m x := by
  have u : x ∈ U p n := ⟨m, h⟩
  rw [trU, dif_pos u, ← tr_eq (Nat.le_add_right _ m) u.choose_spec, tr_eq (Nat.le_add_left _ _) h]

theorem finiteLevelTrace_mem {n : ℕ} {x : ExtendedRobbaField p} (h : x ∈ U p n) : trU n x ∈ CyclotomicLayerField₂ p (n + 1) := by
  obtain ⟨m, h⟩ := h
  rw [finiteLevelTrace_eq h]; exact tr_mem h

theorem finiteLevelTrace_add {n : ℕ} {x y : ExtendedRobbaField p} (hx : x ∈ U p n) (hy : y ∈ U p n) :
    x + y ∈ U p n ∧ trU n (x + y) = trU n x + trU n y := by
  obtain ⟨m, hx, hy⟩ := exists_common hx hy
  exact ⟨⟨m, add_mem hx hy⟩, by rw [finiteLevelTrace_eq hx, finiteLevelTrace_eq hy, finiteLevelTrace_eq (add_mem hx hy), tr_add hx hy]⟩

theorem finiteLevelTrace_mul {n : ℕ} {c x : ExtendedRobbaField p} (hc : c ∈ CyclotomicLayerField₂ p (n + 1)) (hx : x ∈ U p n) :
    c * x ∈ U p n ∧ trU n (c * x) = c * trU n x := by
  obtain ⟨m, hx⟩ := hx
  have := mul_mem (cyclotomicLevel_mono₂ (Nat.le_add_right n m) hc) hx
  exact ⟨⟨m, this⟩, by rw [finiteLevelTrace_eq hx, finiteLevelTrace_eq this, tr_mul hc hx]⟩

theorem norm_finiteLevelTrace_le {n : ℕ} {x : ExtendedRobbaField p} (hx : x ∈ U p n) : ‖trU n x‖ ≤ p * ‖x‖ := by
  obtain ⟨m, hx⟩ := hx
  rw [finiteLevelTrace_eq hx, ← inv_mul_le_iff₀ (one_pos.trans one_lt_p)]
  exact (mul_le_mul_of_nonneg_right (q_le_t n) (norm_nonneg _)).trans
    ((norm_tr hx).trans (mul_le_of_le_one_left (norm_nonneg _) (t_lt_one _).le))

theorem finiteLevelTrace_lipschitz (n : ℕ) : ∀ a ∈ U p n, ∀ b ∈ U p n, ‖trU n a - trU n b‖ ≤ p * ‖a - b‖ := by
  intro a ha b hb
  obtain ⟨m, ha', hb'⟩ := exists_common ha hb
  have u : a - b ∈ U p n := ⟨m, sub_mem ha' hb'⟩
  have := (finiteLevelTrace_add u hb).2
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
  exact norm_finiteLevelTrace_le u

theorem finiteLevelTrace_pow_mul_eq_zero {n N i : ℕ} (le : n ≤ N) (cop : ¬ p ∣ i) {a : ExtendedRobbaField p} (h : a ∈ CyclotomicLayerField₂ p (N + 1)) :
    CyclotomicTeichmullerRobba p (N + 2) ^ i * a ∈ U p n ∧ trU n (CyclotomicTeichmullerRobba p (N + 2) ^ i * a) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  have mem : CyclotomicTeichmullerRobba p (n + m + 2) ^ i * a ∈ CyclotomicLayerField₂ p (n + (m + 1) + 1) :=
    mul_mem (pow_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) _) (cyclotomicLevel_le_succ _ h)
  refine ⟨⟨m + 1, mem⟩, ?_⟩
  rw [finiteLevelTrace_eq mem, tr, psi_zero h cop, tr_eq (Nat.zero_le m) (zero_mem _), tr]

theorem norm_smul_B (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaField p) : ‖g • b‖ = ‖b‖ := norm_robbaMap _ b

theorem exists_smul_cyclotomicTeichmullerRobba_pow_eq {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (h : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (n : ℕ) {i : ℕ} (cop : ¬ p ∣ i) :
    ∃ η ∈ CyclotomicLayerField₂ p (n + 2), ‖η - 1‖ = t p (n + 1) ∧ γ • CyclotomicTeichmullerRobba p (n + 2 + k) ^ i = η * CyclotomicTeichmullerRobba p (n + 2 + k) ^ i := by
  obtain ⟨v, hv, -, n₁, -, e⟩ := exists_smul_cyclotomicTeichmullerInterval_pow_eq h n cop
  refine ⟨1 + (CyclotomicTeichmullerRobba p (n + 2) - 1) * res p v,
    add_mem (one_mem _) (mul_mem (sub_mem (cyclotomicTeichmullerRobba_mem_layerField₃ _) (one_mem _)) hv.1), ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_mul, n₁, mul_one, t]
  · have := congrArg (res p) e
    rw [smul_eq_robbaIntervalMap, res_robbaIntervalMap, ← smul_eq_robbaMap] at this
    simpa only [CyclotomicTeichmullerRobba, map_pow, map_mul, map_add, map_sub, map_one] using this

theorem norm_twist {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (h : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (j : ℕ) {η a : ExtendedRobbaField p}
    (hη : ‖η - 1‖ = t p (j + 2)) (ha : a ∈ CyclotomicLayerField₂ p (j + 1 + k + 1)) : ‖η * γ • a - a‖ = t p (j + 2) * ‖a‖ := by
  by_cases z : a = 0
  · simp [z]
  have pos : 0 < ‖a‖ := norm_pos_iff.2 z
  obtain ⟨ζ, -, hζ, e⟩ := exists_smul_cyclotomicTeichmullerRobba_pow_eq h j (i := 1) (by simpa using (Fact.out : p.Prime).ne_one)
  have h1 := norm_smul_sub_le γ ha
  rw [pow_one, show j + 2 + k = j + 1 + k + 1 by omega] at e
  rw [e, ← sub_one_mul, norm_mul, hζ, norm_cyclotomicTeichmullerRobba₃, mul_one, t_eq_mul (j + 1)] at h1
  have h2 : t p (j + 2) ^ (p - 1) < t p (j + 1 + k) := (t_pow_le _).trans_lt (t_strictMono (by omega))
  have h3 : ‖γ • a - a‖ < t p (j + 2) * ‖a‖ := by
    refine lt_of_mul_lt_mul_right (h1.trans_lt ?_) (t_pos (j + 1 + k)).le
    rw [mul_assoc, mul_comm]
    exact mul_lt_mul_of_pos_left h2 (mul_pos (t_pos _) pos)
  have h4 : ‖(η - 1) * γ • a‖ = t p (j + 2) * ‖a‖ := by rw [norm_mul, hη, norm_smul_B]
  rw [← h4] at h3 ⊢
  rw [show η * γ • a - a = (γ • a - a) + (η - 1) * γ • a by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h3.ne, max_eq_right h3.le]

theorem exists_smul_sum {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (h : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) {N : ℕ} (le : k + 1 ≤ N)
    {a : ℕ → ExtendedRobbaField p} (ha : ∀ i, a i ∈ CyclotomicLayerField₂ p (N + 1)) : ∃ b : ℕ → ExtendedRobbaField p, (∀ i, b i ∈ CyclotomicLayerField₂ p (N + 1)) ∧ b 0 = γ • a 0 ∧
      (∀ i, ¬ p ∣ i → 𝐪 * ‖a i‖ ≤ ‖b i - a i‖) ∧
      γ • ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (N + 2) ^ i * a i = ∑ i ∈ Finset.range p, CyclotomicTeichmullerRobba p (N + 2) ^ i * b i := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 + k := ⟨N - 1 - k, by omega⟩
  have : ∀ i, ∃ η ∈ CyclotomicLayerField₂ p (j + 1 + k + 1), (p ∣ i → η = 1) ∧ (¬ p ∣ i → ‖η - 1‖ = t p (j + 2) ∧
      γ • CyclotomicTeichmullerRobba p (j + 1 + k + 2) ^ i = η * CyclotomicTeichmullerRobba p (j + 1 + k + 2) ^ i) := by
    intro i
    by_cases d : p ∣ i
    · exact ⟨1, one_mem _, fun _ => rfl, fun c => absurd d c⟩
    · obtain ⟨η, m, hη, e⟩ := exists_smul_cyclotomicTeichmullerRobba_pow_eq h (j + 1) d
      rw [show j + 1 + 2 + k = j + 1 + k + 2 by omega] at e
      exact ⟨η, cyclotomicLevel_mono₂ (m := j + 2) (by omega) m, fun c => absurd c d, fun _ => ⟨hη, e⟩⟩
  choose η m h₀ h₁ using this
  refine ⟨fun i => η i * γ • a i, fun i => mul_mem (m i) (smul_mem_cyclotomicLayerField γ (ha i)), ?_, fun i c => ?_, ?_⟩
  · simp only [h₀ 0 (dvd_zero p), one_mul]
  · rw [norm_twist h two j (h₁ i c).1 (ha i)]
    exact mul_le_mul_of_nonneg_right (q_le_t _) (norm_nonneg _)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp only [h₀ 0 (dvd_zero p), one_mul, pow_zero]
    · rw [smul_mul', (h₁ i (Nat.not_dvd_of_pos_of_lt pos (Finset.mem_range.1 hi))).2]
      ring

end DeRhamLocal.TraceAux
