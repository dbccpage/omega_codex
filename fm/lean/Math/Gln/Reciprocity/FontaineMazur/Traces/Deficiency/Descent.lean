import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Spectrum

noncomputable section

open Finset Real Filter Topology

namespace FontaineMazurTheory.Traces.Deficiency.Spectrum

variable (S : Spectrum)

theorem test_mem (c : ℝ) :
    (fun t : ℕ × ℕ => (test fun i => c * S.β t.1 i ^ t.2 : ℂ)) ∈ S.W ^ 2 := by
  convert Submodule.sum_mem _ fun m (hm : m ∈ range (Fintype.card S.I)) => Submodule.pow_mem_pow _
    (S.W.smul_mem ((c : ℂ) ^ (m + 1)) (S.elem_mem (m + 1) (mem_range.1 hm))) 2 using 1
  ext t
  rw [test, Finset.sum_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => ?_
  obtain ⟨q, hq⟩ := Algebra.mem_bot.1 <| Deficiency.elem_mem (⊥ : Subalgebra ℚ ℂ)
    (z := (S.β t.1 · ^ t.2)) (fun k _ => by simpa only [pow_mul] using S.rational t.1 (t.2 * k)) (m + 1)
  rw [Complex.ofReal_pow, ← Complex.mul_conj', elem_mul]
  simp [← hq, sq]

theorem exists_transfer : ∃ C : ℕ, ∀ᶠ n : ℝ in atTop, ∀ U, n ≤ U → U ^ C ≤ exp (n / 4) →
    ∃ exceptions : Finset ℕ, #exceptions ≤ U ^ C ∧ ∀ {q j : ℕ} {T : ℝ} (ignored : Finset ℕ),
      S.Good q → q ∉ exceptions → 1 ≤ j → exp (n / 2) ≤ (q : ℝ) ^ j → (q : ℝ) ^ j ≤ exp n → 0 < T →
      #ignored ≤ exp (n / 4) → (∀ p, S.Good p → p ∉ ignored → (q : ℝ) ^ j ≤ 3 * p → p ≤ (q : ℝ) ^ j →
        (Fintype.card S.I + 1) * T ≤ S.b p ∧ S.b p ≤ U ^ 2 * T) → T / n ≤ S.b q ^ j := by
  obtain ⟨C, predict⟩ := S.predictable
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Fintype.card S.I * (2 ^ Fintype.card S.I) ^ 2 := ⟨_, rfl⟩
  refine ⟨(4 * Fintype.card S.I + 3) * C, ?_⟩
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (4 * K)] with n four large U nU small
  have one : 1 ≤ U := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = U * ((U ^ 2) ^ Fintype.card S.I) ^ 2 := ⟨_, rfl⟩
  have IwahoriPowerModule : 1 ≤ M := 
    hM ▸ one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ one)))
  rw [pow_mul, show U ^ (4 * Fintype.card S.I + 3) = U * U * M by rw [hM]; ring] at small ⊢
  have room : 4 * n * M ≤ U * U * M := by gcongr; linarith
  have nM : n ≤ n * M := by nlinarith
  obtain ⟨exceptions, few, predict⟩ := predict (U * U * M) (by linarith)
  refine ⟨exceptions, few, fun {q j T} ignored good hq hj ge le ParameterPos card bounds => ?_⟩
  by_contra! low
  obtain ⟨d, dge, dle⟩ : ∃ d : ℕ, n * M ≤ d ∧ d ≤ 2 * (n * M) :=
    ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  let Θ (t : ℕ × ℕ) := test fun i => (T⁻¹ : ℝ) * S.β t.1 i ^ t.2
  have norm (p j i) : ‖(T⁻¹ : ℝ) * S.β p i ^ j‖ = ‖S.β p i‖ ^ j / T := by
    simp [abs_of_pos ParameterPos, inv_mul_eq_div]
  have mem : (fun t => (((1 - Θ t / M) ^ d : ℝ) : ℂ)) ∈ S.W ^ (2 * d) := by
    rw [pow_mul]
    convert Submodule.pow_mem_pow _ (sub_mem (Submodule.pow_mem_pow _ S.one_mem 2)
      (Submodule.smul_mem _ (M : ℂ)⁻¹ (S.test_mem T⁻¹))) d using 1
    ext t
    simp [Θ, div_eq_inv_mul]
  have upper := predict (A := exp (-n)) ignored good hq hj (le.trans (by gcongr; linarith)) mem
    (by push_cast; linarith) (exp_nonneg _)
    (by grw [card, small, ← ge, ← exp_add]; gcongr; linarith) fun p good' hp ge' le' => by
      obtain ⟨above, below⟩ := bounds p good' hp ge' le'
      obtain ⟨i, hi⟩ := S.exists_eq p
      have h₁ : 1 ≤ Θ (p, 1) := one_le_test (i := i) (by
        rwa [norm, pow_one, hi, Complex.norm_of_nonneg (S.b_nonneg p), le_div_iff₀ ParameterPos])
      have h₂ : Θ (p, 1) ≤ M := by
        refine (test_le (y := U ^ 2) (by positivity) (fun i => ?_)
          fun m hm => pow_le_pow_right₀ (one_le_pow₀ one) hm).trans ?_
        · rw [norm, pow_one, div_le_iff₀ ParameterPos]; exact (S.norm_le p i).trans below
        · rw [← hK, hM]; gcongr; linarith
      have : 0 ≤ 1 - Θ (p, 1) / M := sub_nonneg.2 (div_le_one_of_le₀ h₂ (by positivity))
      rw [Complex.norm_of_nonneg (by positivity)]
      grw [one_sub_le_exp_neg, ← exp_nat_mul, mul_neg, ← h₁, ← dge]
      apply le_of_eq; field_simp
  have tiny : Θ (q, j) ≤ (4 * n)⁻¹ := by
    refine (test_le (y := n⁻¹) (by positivity) (fun i => ?_) fun m _ => pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) m.succ_ne_zero).trans ?_
    · grw [norm, S.norm_le, low]; apply le_of_eq; field_simp
    · rw [← hK]; field_simp; linarith
  have nonneg : 0 ≤ Θ (q, j) := test_nonneg _
  have half : d * (Θ (q, j) / M) ≤ 2⁻¹ := by grw [tiny, dle]; field_simp; norm_num
  have bernoulli := one_add_mul_sub_le_pow (a := 1 - Θ (q, j) / M) (by nlinarith) d
  grw [Complex.norm_real, ← Real.le_norm_self, small, ← exp_add, show n / 4 + -n ≤ -1 by linarith] at upper
  linarith [exp_neg_one_lt_half]

theorem exists_step : ∃ C : ℕ, ∀ᶠ n : ℝ in atTop, ∀ ϑ, log n / n ≤ ϑ → C * ϑ ≤ 1 / 4 → S.Mostly n ϑ →
    #(S.below (n / 2) (· ^ (S.θ - (ϑ + 4 * (log n / n))))) ≤ exp (C * (ϑ * n)) := by
  obtain ⟨C, transfer⟩ := S.exists_transfer
  refine ⟨C, ?_⟩
  filter_upwards [transfer, eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop
    (log (Fintype.card S.I + 1) + log 3 * S.θ)] with n transfer one large ϑ ge le mostly
  have npos : 0 < n := by linarith
  have gpos : 0 ≤ log n / n := div_nonneg (log_nonneg one) npos.le
  have ϑpos := gpos.trans ge
  have θpos := S.θ_nonneg
  rw [div_le_iff₀ npos] at ge
  obtain ⟨exceptions, few, transfer⟩ := transfer (exp (ϑ * n)) ((log_le_iff_le_exp npos).1 ge)
    (by rw [← exp_nat_mul]; gcongr; nlinarith)
  grw [exp_nat_mul, ← few]
  refine Nat.cast_le.2 (card_le_card fun q hq => by_contra fun outside => ?_)
  obtain ⟨small, good, low⟩ := mem_below.1 hq
  obtain ⟨j, hj, above, below⟩ := S.exists_pow good (half_pos npos).le
  replace below : (q : ℝ) ^ j ≤ exp n := below.trans (by grw [small, ← exp_add, add_halves])
  replace low := pow_lt_pow_left₀ low (S.b_nonneg q) (Nat.one_le_iff_ne_zero.1 hj)
  obtain ⟨x, hx⟩ : ∃ x, (q : ℝ) ^ j = exp x := ⟨_, (exp_log (pow_pos (S.pos good) j)).symm⟩
  have high := transfer (T := exp (x * (S.θ - ϑ) - log n)) _ good outside hj above below (exp_pos _)
    mostly fun p good' hp ge' le' => by
      have ppos := S.pos good'
      have h₁ := le_of_notMem hp good' (le'.trans below)
      have h₂ := S.le_rpow good'
      rw [hx] at ge' le' below
      rw [← le_log_iff_exp_le (by positivity), log_mul (by simp) ppos.ne'] at ge'
      rw [← log_le_iff_le_exp ppos] at le'
      rw [exp_le_exp] at below
      refine ⟨le_trans ?_ h₁, h₂.trans ?_⟩
      · rw [← exp_log (Nat.cast_add_one_pos _), ← exp_add, rpow_def_of_pos ppos, exp_le_exp]
        nlinarith
      · rw [sq, ← exp_add, ← exp_add, rpow_def_of_pos ppos, exp_le_exp]
        nlinarith
  have lt := log_lt_log (by positivity) (high.trans_lt low)
  rw [rpow_pow_comm q.cast_nonneg, hx, ← exp_mul, log_div (exp_ne_zero _) npos.ne', log_exp, log_exp] at lt
  rw [hx, exp_le_exp] at above
  nlinarith [div_mul_cancel₀ (log n) npos.ne']

variable {S}

theorem card_below_rpow_mono {n n' ϑ ϑ' : ℝ} (le : n ≤ n') (ge : ϑ' ≤ ϑ) :
    (#(S.below n (· ^ (S.θ - ϑ))) : ℝ) ≤ #(S.below n' (· ^ (S.θ - ϑ'))) :=
  card_below_mono le fun _ hx _ => rpow_le_rpow_of_exponent_le hx.le (by linarith)

theorem eventually_mul_log_div_le (C : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, C * (log n / n) ≤ ε :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C).eventually_le_const (by simpa)

theorem Nearly.eventually_mostly (h : S.Nearly) : ∀ᶠ n in atTop, S.Mostly n (13 * (log n / n)) := by
  obtain ⟨C, step⟩ := S.exists_step
  have small := eventually_mul_log_div_le C (show (0 : ℝ) < 1 / 208 by norm_num)
  filter_upwards [eventually_forall_ge_atTop.2 step, eventually_forall_ge_atTop.2 small,
    eventually_ge_atTop 16] with n₀ step small large
  have gpos {n : ℝ} (le : n₀ ≤ n) : 0 < log n / n := div_pos (log_pos (by linarith)) (by linarith)
  let P (n : ℝ) := S.Mostly n (log n₀ / n₀ + 12 * (log n / n))
  have down {n n' : ℝ} (le : n₀ ≤ n) (two : 2 * n ≤ n') (four : n' ≤ 4 * n) (h : P n') : P n := by
    have le' : n₀ ≤ n' := by linarith
    have npos : 0 < n := by linarith
    have bound : C * (log n₀ / n₀ + 12 * (log n' / n')) ≤ 1 / 16 := by
      linarith [small _ le_rfl, small _ le']
    have decay : log n' / n' ≤ 3 / 4 * (log n / n) := by
      have h₁ := log_le_log (by linarith) four
      have h₂ := log_le_log (by norm_num) (show (4 : ℝ) * 4 ≤ n by linarith)
      rw [log_mul (by simp) (by positivity)] at h₁ h₂
      have := log_nonneg (show 1 ≤ n by linarith)
      calc _ ≤ 3 / 2 * log n / (2 * n) := by gcongr; linarith
        _ = _ := by ring
    refine ((card_below_rpow_mono (by linarith) (by linarith)).trans
      (step n' le' _ (by linarith [gpos le_rfl, gpos le']) (by linarith) h)).trans ?_
    gcongr
    nlinarith
  obtain ⟨n₁, far, start⟩ := frequently_atTop.1 (h _ (gpos le_rfl)) (2 * n₀)
  replace start : P n₁ :=
    (card_below_rpow_mono le_rfl (by linarith [gpos (show n₀ ≤ n₁ by linarith)])).trans start
  have all (k : ℕ) : ∀ n, n₀ ≤ n → 2 * n ≤ n₁ → n₁ ≤ n + k → P n := by
    induction k with
    | zero => intro n _ _ h; push_cast at h; linarith
    | succ k ih =>
      intro n le two near
      push_cast at near
      obtain four | four := le_total n₁ (4 * n)
      · exact down le two four start
      · exact down le le_rfl (by linarith) (ih _ (by linarith) (by linarith) (by linarith))
  exact (card_below_rpow_mono le_rfl (by linarith)).trans
    (all ⌈n₁⌉₊ n₀ le_rfl far (by linarith [Nat.le_ceil n₁]))

variable (S) in
def FewPrimesBelow (f : ℝ → ℝ → ℝ) : Prop := ∃ C : ℕ, ∀ᶠ y in atTop, #(S.below y (f y)) ≤ y ^ C

theorem Nearly.few_primes_deficiency_inv (h : S.Nearly) : S.FewPrimesBelow fun y p => (1 - y⁻¹) * p ^ S.θ := by
  obtain ⟨C, step⟩ := S.exists_step
  have cube := tendsto_pow_atTop (α := ℝ) three_ne_zero
  refine ⟨39 * C, ?_⟩
  filter_upwards [cube.eventually step, cube.eventually h.eventually_mostly,
    cube.eventually (eventually_mul_log_div_le C (show (0 : ℝ) < 1 / 52 by norm_num)),
    eventually_mul_log_div_le 51 one_pos, eventually_ge_atTop 2] with y step mostly small small' two
  have ypos : 0 < y := by linarith
  have gpos : 0 ≤ log (y ^ 3) / y ^ 3 :=
    div_nonneg (log_nonneg (one_le_pow₀ (by linarith))) (by positivity)
  refine ((card_below_mono (by nlinarith [show 4 ≤ y ^ 2 by nlinarith]) fun x one le => ?_).trans
    (step _ (by linarith) (by linarith) mostly)).trans_eq ?_
  · have xpos : 0 < x := by linarith
    rw [sub_eq_neg_add S.θ, rpow_add xpos]
    gcongr
    rw [rpow_def_of_pos xpos, mul_neg]
    grw [← one_sub_le_exp_neg, (log_le_iff_le_exp xpos).2 le]
    gcongr
    calc _ = 51 * (log y / y) * y⁻¹ := by rw [log_pow]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) small'
  · rw [← exp_log (pow_pos ypos (39 * C)), log_pow, log_pow]
    congr 1
    push_cast; field_simp; ring

end FontaineMazurTheory.Traces.Deficiency.Spectrum
