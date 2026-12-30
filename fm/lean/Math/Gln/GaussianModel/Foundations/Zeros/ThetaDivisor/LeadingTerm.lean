import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.TraceDeterminant

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces.Trace
open Finset Function Filter Topology Polynomial

def binom (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, p => p 0
  | n + 1, p => (1 - x) * binom x n p + x * binom x n fun s => p (s + 1)

theorem binom_add (x n) (p q : ℕ → ℝ) : (binom x n fun s => p s + q s) = binom x n p + binom x n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => simp only [binom, ih]; ring

theorem binom_mul (x n) (c : ℝ) (p : ℕ → ℝ) : (binom x n fun s => c * p s) = c * binom x n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [binom, ih]; ring

theorem binom_zero (x n) : (binom x n fun _ => 0) = 0 := by simpa using binom_mul x n 0 0

theorem binom_choose (x n j) : (binom x n fun s => s.choose j) = n.choose j * x ^ j := by
  induction n generalizing j with
  | zero => cases j <;> simp [binom]
  | succ n ih =>
    cases j with
    | zero => have := ih 0; simp_all [binom]
    | succ j => simp only [binom, Nat.choose_succ_succ', Nat.cast_add, binom_add, ih]; ring

theorem sum_powerset_eq_binom (x : ℝ) (L : Finset ℕ) (p : ℕ → ℝ) :
    ∑ S ∈ L.powerset, (∏ l ∈ L, if l ∈ S then x else 1 - x) * p S.card = binom x L.card p := by
  induction L using Finset.induction_on generalizing p with
  | empty => simp [binom]
  | insert l L hl ih =>
    rw [sum_powerset_insert hl, card_insert_of_notMem hl, binom, ← ih, ← ih, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun S hS => ?_ <;> have h : l ∉ S := by grind
    · rw [prod_insert hl, ite_eq_right h, mul_assoc]
    · rw [prod_insert hl, ite_eq_left (mem_insert_self ..), card_insert_of_notMem h, mul_assoc]
      congr 2
      exact prod_congr rfl (by grind)

def chooseP (j : ℕ) : ℝ[X] := C (j.factorial : ℝ)⁻¹ * descPochhammer ℝ j

theorem eval_chooseP (j s : ℕ) : (chooseP j).eval (s : ℝ) = s.choose j := by
  simp [chooseP, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, j.factorial_ne_zero]

theorem natDegree_chooseP (j) : (chooseP j).natDegree ≤ j :=
  (natDegree_C_mul_le ..).trans (descPochhammer_natDegree ..).le

theorem coeff_chooseP (j) : (chooseP j).coeff j = (j.factorial : ℝ)⁻¹ := by
  have := (monic_descPochhammer ℝ j).coeff_natDegree
  simp_all [chooseP]

theorem tendsto_eval_div {p : ℝ[X]} {k : ℕ} (h : p.natDegree ≤ k) :
    Tendsto (fun n : ℕ => p.eval (n : ℝ) / n ^ k) atTop (𝓝 (p.coeff k)) := by
  have H := (tendsto_finsetSum (range k) fun i hi => ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (mem_range.1 hi)).comp
    tendsto_natCast_atTop_atTop).const_mul (p.coeff i)).add_const (p.coeff k)
  simp only [mul_zero, sum_const_zero, zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [eval_eq_sum_range' (Nat.lt_succ_of_le h), sum_range_succ, add_div, sum_div, mul_div_assoc, hn]

theorem exists_binom (x : ℝ) (k : ℕ) (p : ℝ[X]) (h : p.natDegree ≤ k) : ∃ q : ℝ[X], q.natDegree ≤ k ∧
    q.coeff k = x ^ k * p.coeff k ∧ ∀ n, (binom x n fun s => p.eval (s : ℝ)) = q.eval (n : ℝ) := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, h, by simp, fun n => ?_⟩
    rw [eq_C_of_natDegree_le_zero h]
    simpa using (binom_mul x n (p.coeff 0) _).trans (congrArg _ (binom_choose x n 0))
  | succ k ih =>
    obtain ⟨c, hc⟩ : ∃ c, c * (chooseP (k + 1)).coeff (k + 1) = p.coeff (k + 1) :=
      ⟨_, div_mul_cancel₀ _ (by rw [coeff_chooseP]; positivity)⟩
    have hd (c : ℝ) := (natDegree_C_mul_le c _).trans (natDegree_chooseP (k + 1))
    obtain ⟨q, hq, -, e⟩ := ih (p - C c * chooseP (k + 1))
      (natDegree_le_pred (n := k + 1) ((natDegree_sub_le_iff_left (hd c)).2 h) (by simp [hc]))
    refine ⟨q + C (x ^ (k + 1) * c) * chooseP (k + 1), natDegree_add_le_of_degree_le (by omega) (hd _), ?_, fun n => ?_⟩
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), coeff_C_mul, zero_add, mul_assoc, hc]
    · rw [eval_add, ← e]
      simp only [eval_sub, eval_C_mul, eval_chooseP]
      simp only [sub_eq_add_neg, ← neg_mul, binom_add, binom_mul, binom_choose]
      ring

theorem coeff_nonneg_of_binom {x : ℝ} {k : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ k)
    (H : ∀ n, 0 ≤ binom x n fun s => p.eval (s : ℝ)) : 0 ≤ x ^ k * p.coeff k := by
  obtain ⟨q, hq, hc, e⟩ := exists_binom x k p h
  exact hc ▸ ge_of_tendsto' (tendsto_eval_div hq) fun n => div_nonneg (e n ▸ H n) (by positivity)

variable {A : Type*} [Ring A] [Algebra ℝ A] (T : Trace A) (f f' : A) (k : ℕ) (b : ℝ)

def star (a : ℝ) (S V : Finset ℕ) (i j : ℕ) : A :=
  if i < k then
    if i ∈ V then if i = j then a • 1 else if j ∈ S ∧ k ≤ j then f' else 0
    else if j < k then f' * f else 0
  else if i = j then (if i ∈ S then b else 1 + b) • 1 else if i ∈ S ∧ j < k then f else 0

def coefs (h : A) : ℕ → Finset ℕ → ℝ
  | 0, V => T.det (range k \ V) fun _ _ => h
  | j + 1, V => ∑ i ∈ V, coefs h j (V.erase i)

theorem coefs_card (h : A) {j : ℕ} {V : Finset ℕ} (hV : V.card = j) :
    T.coefs k h j V = j.factorial * T.det (range k) fun _ _ => h := by
  induction j generalizing V with
  | zero => simp_all [coefs]
  | succ j ih =>
    rw [coefs, sum_congr rfl fun i hi => ih (by simp [hi, hV])]
    simp [hV, Nat.factorial_succ, mul_assoc]

def starP (h : A) (a : ℝ) (V : Finset ℕ) (s : ℕ) : ℝ :=
  ∑ j ∈ range (V.card + 1), T.coefs k h j V * (-b⁻¹) ^ j * (s.choose j * a ^ (V.card - j))

theorem starP_succ (h a V s) :
    T.starP k b h a V (s + 1) = T.starP k b h a V s - b⁻¹ * ∑ i ∈ V, T.starP k b h a (V.erase i) s := by
  have e : ∑ i ∈ V, T.starP k b h a (V.erase i) s =
      ∑ j ∈ range V.card, T.coefs k h (j + 1) V * (-b⁻¹) ^ j * (s.choose j * a ^ (V.card - (j + 1))) := by
    simp only [coefs, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp only [starP, ← card_erase_add_one hi, Nat.add_sub_add_right]
  rw [e, starP, starP, sum_range_succ', sum_range_succ', add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ', Nat.cast_add]; ring
  · simp

theorem det_star_centres (a S) {V : Finset ℕ} (hV : V ⊆ range k) :
    T.det (range k) (star f f' k b a S V) = a ^ V.card * T.det (range k \ V) fun _ _ => f' * f := by
  suffices H : ∀ U ⊆ V, T.det (U ∪ range k \ V) (star f f' k b a S V) =
      a ^ U.card * T.det (range k \ V) fun _ _ => f' * f by rw [← H V subset_rfl, union_sdiff_of_subset hV]
  intro U hU
  induction U using Finset.induction_on with
  | empty => simpa using T.det_congr (by grind [star])
  | insert c U hc ih =>
    have h1 : c ∈ V := by grind
    have h2 : c < k := by grind
    rw [insert_union, T.det_insert_of_zero (by grind) (by grind [star]), ih (by grind), card_insert_of_notMem hc]
    simp [star, h1, h2, T.one]
    ring

theorem det_star (hb : b ≠ 0) (a S) {V L : Finset ℕ} (hV : V ⊆ range k) (hL : ∀ l ∈ L, k ≤ l) :
    T.det (range k ∪ L) (star f f' k b a S V) =
      (∏ l ∈ L, if l ∈ S then b else 1 + b) * T.starP k b (f' * f) a V (L ∩ S).card := by
  induction L using Finset.induction_on generalizing V with
  | empty => simp [T.det_star_centres f f' k b a S hV, starP, sum_range_succ', coefs, mul_comm]
  | insert l L hl ih =>
    obtain ⟨hk, hL⟩ := (forall_mem_insert ..).1 hL
    have hl' : l ∉ range k ∪ L := by grind
    have ht : T.t (star f f' k b a S V l l) = if l ∈ S then b else 1 + b := by
      rw [star, ite_eq_right hk.not_gt, ite_eq_left rfl, map_smul, T.one, smul_eq_mul, mul_one]
    rw [union_insert, prod_insert hl]
    by_cases hS : l ∈ S
    swap
    · rw [T.det_insert_of_zero hl' (by clear * - hS hk hl'; grind [star]), ht, ih hV hL, insert_inter_of_notMem hS, mul_assoc]
    have h1 : ∀ i ∈ V, T.det (range k ∪ L) (update (star f f' k b a S V) i fun j =>
        star f f' k b a S V i l * star f f' k b a S V l j) = _ := fun i hi =>
      (T.det_congr fun u _ v hv => by
        have hv : l ≠ v := fun e => hl' (e ▸ hv)
        by_cases e : u = i <;> simp [e, star, hi, mem_range.1 (hV hi), ((mem_range.1 (hV hi)).trans_le hk).ne,
          hS, hk, hk.not_gt, hv]).trans (ih ((erase_subset i V).trans hV) hL)
    rw [T.det_insert hl', ht, ih hV hL, der, ← sum_subset (hV.trans subset_union_left), sum_congr rfl h1, ← mul_sum,
      insert_inter_of_mem hS, card_insert_of_notMem (by simp [hl]), starP_succ, ite_eq_left hS]
    · field_simp
    · intro i hi hiV
      have : star f f' k b a S V i l = 0 := by clear * - hi hiV hk hl'; grind [star]
      exact T.det_eq_zero hi (by simp [this])

theorem det_const_nonneg (ν : ℝ) (H : ∀ b > 0, ∃ d : ℝ, ∀ L : Finset ℕ, (∀ l ∈ L, k ≤ l) →
    0 ≤ ∑ S ∈ L.powerset, (-1) ^ S.card * T.det (range k ∪ L) (star f f' k b (d - S.card * ν) S (range k))) :
    0 ≤ T.det (range k) fun _ _ => f' * f := by
  let F (b : ℝ) := ∑ j ∈ range (k + 1), T.coefs k (f' * f) j (range k) / j.factorial * (b * ν) ^ (k - j)
  have key : ∀ b > 0, 0 ≤ F b := by
    intro b hb
    obtain ⟨d, hd⟩ := H b hb
    have h1 : (C (-ν) * X + C d).natDegree ≤ 1 := natDegree_linear_le
    have h2 (j) := (natDegree_pow_le_of_le (k - j) h1).trans_eq (mul_one _)
    refine (coeff_nonneg_of_binom (x := -b) (k := k) (p := ∑ j ∈ range (k + 1),
      C (T.coefs k (f' * f) j (range k) * (-b⁻¹) ^ j) * (chooseP j * (C (-ν) * X + C d) ^ (k - j))) ?_ ?_).trans_eq ?_
    · exact natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le ..).trans
        ((natDegree_mul_le_of_le (natDegree_chooseP j) (h2 j)).trans (by clear * - hj; grind))
    · intro n
      obtain ⟨L, hL, rfl⟩ : ∃ L : Finset ℕ, (∀ l ∈ L, k ≤ l) ∧ L.card = n := ⟨Ico k (k + n), by simp +contextual⟩
      rw [← sum_powerset_eq_binom]
      refine (hd L hL).trans_eq (sum_congr rfl fun S hS => ?_)
      have hS := inter_eq_right.2 (mem_powerset.1 hS)
      rw [T.det_star f f' k b hb.ne' _ _ subset_rfl hL, ← mul_assoc, hS]
      congr 1
      · rw [show (-1 : ℝ) ^ S.card = ∏ l ∈ L, if l ∈ S then -1 else 1 by simp [hS], ← prod_mul_distrib]
        exact prod_congr rfl fun l _ => by split_ifs <;> ring
      · rw [starP, card_range, eval_finsetSum]
        refine sum_congr rfl fun j _ => ?_
        simp only [eval_mul, eval_C, eval_chooseP, eval_pow, eval_add, eval_X]
        ring
    · rw [finsetSum_coeff, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have e := coeff_mul_add_eq_of_natDegree_le (natDegree_chooseP j) (h2 j)
      have e' := coeff_pow_of_natDegree_le (m := k - j) h1
      have hk : j + (k - j) = k := by clear * - hj; grind
      rw [mul_one] at e'
      rw [hk] at e
      rw [coeff_C_mul, e, e', coeff_chooseP, show (-b) ^ k = (-b) ^ j * (-b) ^ (k - j) by rw [← pow_add, hk],
        ← neg_mul_neg b, mul_pow, ← inv_neg, inv_pow, show (C (-ν) * X + C d : ℝ[X]).coeff 1 = -ν by simp]
      have : (-b) ^ j ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp
  have h0 : 0 ≤ F 0 := ge_of_tendsto (((by fun_prop : Continuous F).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) key)
  refine h0.trans_eq ?_
  simp only [F]
  rw [sum_range_succ, sum_eq_zero fun j hj => by simp [Nat.sub_ne_zero_of_lt (mem_range.1 hj)],
    T.coefs_card _ _ (card_range k)]
  simp [k.factorial_ne_zero]

end GaussianFoundations.Zeros.ThetaDivisorTraces.Trace
