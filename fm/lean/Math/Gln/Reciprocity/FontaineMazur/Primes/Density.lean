import Mathlib

noncomputable section

open Real Filter Topology Finset

namespace FontaineMazurTheory.Primes

def between (X Y : ℝ) : Finset ℕ := (Icc ⌈X⌉₊ ⌊Y⌋₊).filter Nat.Prime

def outside (bad : Finset ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ := if p ∈ bad then 0 else a p

structure HasDensity (a : ℕ → ℝ) (δ θ : ℝ) : Prop where
  density_pos : 0 < δ
  saving_pos : 0 < θ
  saving_le : θ ≤ 1 / 2
  nonneg : ∀ p, 0 ≤ a p
  le_one : ∀ p, a p ≤ 1
  bound : ∃ C > 0, ∀ X Y : ℝ, 0 < X → X ≤ Y →
    |∑ p ∈ between X Y, log p / p * a p - δ * log (Y / X)| ≤ C * X ^ (-θ)

variable {X Y X' Y' δ θ : ℝ} {p : ℕ} {s : Finset ℕ} {a b : ℕ → ℝ}

@[simp] theorem mem_between : p ∈ between X Y ↔ p.Prime ∧ X ≤ p ∧ p ≤ Y := by
  by_cases hp : p.Prime
  · simp [between, hp, Nat.le_floor_iff' hp.ne_zero]
  · simp [between, hp]

theorem mem_between_exp {u v : ℝ} :
    p ∈ between (exp u) (exp v) ↔ p.Prime ∧ u ≤ log p ∧ log p ≤ v := by
  refine mem_between.trans (and_congr_right fun hp => ?_)
  have pos : (0 : ℝ) < p := mod_cast hp.pos
  rw [le_log_iff_exp_le pos, log_le_iff_le_exp pos]

@[gcongr] theorem between_mono (hX : X' ≤ X) (hY : Y ≤ Y') : between X Y ⊆ between X' Y' := by
  intro p
  simp only [mem_between]
  exact fun ⟨hp, h, h'⟩ => ⟨hp, hX.trans h, h'.trans hY⟩

theorem between_eq_empty (h : Y < X) : between X Y = ∅ :=
  eq_empty_of_forall_notMem fun p hp => by
    rw [mem_between] at hp
    linarith [hp.2.1, hp.2.2]

theorem weight_nonneg (p : ℕ) : 0 ≤ log p / p := by positivity

theorem log_le_two_mul_sqrt (hX : 0 ≤ X) : log X ≤ 2 * √X := by
  have := log_le_rpow_div hX one_half_pos
  rw [← sqrt_eq_rpow] at this
  linarith

theorem weight_le (hX : 0 < X) (le : X ≤ p) : log p / p ≤ 2 / √X :=
  calc log p / p ≤ 2 * √p / p := by grw [log_le_two_mul_sqrt p.cast_nonneg]
    _ = 2 / √p := by rw [mul_div_assoc, sqrt_div_self', mul_one_div]
    _ ≤ _ := by gcongr

theorem sum_le_add_of_subset_union {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {t t' : Finset ℕ}
    (h : ∀ p ∈ s, p ∈ t ∨ p ∈ t') : ∑ p ∈ s, f p ≤ ∑ p ∈ t, f p + ∑ p ∈ t', f p := by
  rw [← sum_union_inter]
  exact le_add_of_le_of_nonneg
    (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_union.2 (h p hp)) fun p _ _ => hf p)
    (sum_nonneg fun p _ => hf p)

theorem sum_log_le (hY : 0 ≤ Y) (h : ∀ p ∈ s, p.Prime ∧ p ≤ Y) : ∑ p ∈ s, log p ≤ 7 / 5 * Y :=
  calc _ ≤ Chebyshev.theta Y := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => log_natCast_nonneg p
        obtain ⟨prime, le⟩ := h p hp
        simp [prime, prime.pos, Nat.le_floor le]
    _ ≤ log 4 * Y := Chebyshev.theta_le_log4_mul_x hY
    _ ≤ _ := by
        gcongr
        rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul two_ne_zero two_ne_zero]
        linarith [log_two_lt_d9]

theorem sum_weight_le_sum_log_div (hX : 0 < X) (h : ∀ p ∈ s, X ≤ p) :
    ∑ p ∈ s, log p / p ≤ (∑ p ∈ s, log p) / X := by
  rw [sum_div]
  gcongr with p hp
  exact h p hp

theorem sum_weight_le_card (hX : 0 < X) (h : ∀ p ∈ s, X ≤ p) :
    ∑ p ∈ s, log p / p ≤ #s * (2 / √X) := by
  simpa using sum_le_sum fun p hp => weight_le hX (h p hp)

theorem card_le_sum_log (h : ∀ p ∈ s, p.Prime) : #s ≤ 2 * ∑ p ∈ s, log p := by
  rw [card_eq_sum_ones, mul_sum, Nat.cast_sum]
  refine sum_le_sum fun p hp => ?_
  have : log 2 ≤ log p := log_le_log two_pos (mod_cast (h p hp).two_le)
  push_cast
  linarith [log_two_gt_d9]

theorem sum_weight_le_div (hX : 0 < X) (hY : 0 ≤ Y) (h : s ⊆ between X Y) :
    ∑ p ∈ s, log p / p ≤ 7 / 5 * (Y / X) := by
  have mem (p) (hp : p ∈ s) := mem_between.1 (h hp)
  grw [sum_weight_le_sum_log_div hX fun p hp => (mem p hp).2.1,
    sum_log_le hY fun p hp => ⟨(mem p hp).1, (mem p hp).2.2⟩, mul_div_assoc]

theorem sum_weight_le_four (hX : 0 < X) (h : s ⊆ between X (exp 1 * X)) :
    ∑ p ∈ s, log p / p ≤ 4 := by
  grw [sum_weight_le_div hX (by positivity) h, mul_div_cancel_right₀ _ hX.ne']
  linarith [exp_one_lt_d9]

theorem sum_weight_le {u w : ℝ} (hw : 0 ≤ w) (h : ∀ p ∈ s, p.Prime ∧ u ≤ log p ∧ log p ≤ u + w) :
    ∑ p ∈ s, log p / p ≤ 4 * (w + 1) := by
  have maps (p) (hp : p ∈ s) : ⌊log p - u⌋₊ ∈ range (⌊w⌋₊ + 1) :=
    mem_range_succ_iff.2 (Nat.floor_mono (by linarith [(h p hp).2.2]))
  rw [← sum_fiberwise_of_maps_to maps]
  calc _ ≤ ∑ _ ∈ range (⌊w⌋₊ + 1), (4 : ℝ) := by
        refine sum_le_sum fun n _ => sum_weight_le_four (exp_pos (u + n)) fun p hp => ?_
        obtain ⟨hp, eq⟩ := mem_filter.1 hp
        obtain ⟨prime, le, -⟩ := h p hp
        obtain ⟨h₁, h₂⟩ := (Nat.floor_eq_iff (sub_nonneg.2 le)).1 eq
        rw [← exp_add, mem_between_exp]
        exact ⟨prime, by linarith, by linarith⟩
    _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        linarith [Nat.floor_le hw]

theorem sum_weight_le_log (hX : 0 < X) (le : X ≤ Y) (h : s ⊆ between X Y) :
    ∑ p ∈ s, log p / p ≤ 4 * (log (Y / X) + 1) := by
  have hY := hX.trans_le le
  refine sum_weight_le (u := log X) (log_nonneg ((one_le_div hX).2 le)) fun p hp => ?_
  rw [← mem_between_exp, log_div hY.ne' hX.ne', add_sub_cancel, exp_log hX, exp_log hY]
  exact h hp

namespace HasDensity

theorem of_large (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (nonneg : ∀ p, 0 ≤ a p)
    (le_one : ∀ p, a p ≤ 1) (C : ℝ) (h : ∀ᶠ u in atTop, ∀ v ≥ u,
      |∑ p ∈ between (exp u) (exp v), log p / p * a p - δ * (v - u)| ≤ C * exp (-θ * u)) :
    HasDensity a δ θ := by
  obtain ⟨U, h⟩ := eventually_atTop.1 h
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h U le_rfl U le_rfl)) (exp_pos _)
  have pos (p : ℕ) : 0 ≤ log p / p * a p := mul_nonneg (weight_nonneg p) (nonneg p)
  refine ⟨hδ, hθ, hθ', nonneg, le_one, C + (4 + δ) / θ * exp (θ * U), by positivity,
    fun X Y hX le => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, exp v = Y := ⟨_, exp_log (hX.trans_le le)⟩
  obtain ⟨u, rfl⟩ : ∃ u, exp u = X := ⟨_, exp_log hX⟩
  rw [← exp_sub, log_exp, ← exp_mul, mul_comm u, add_mul]
  rw [exp_le_exp] at le
  obtain large | small := le_total U u
  · exact (h u large v le).trans (le_add_of_nonneg_right (by positivity))
  have first : ∑ p ∈ between (exp u) (exp U), log p / p * a p ≤ 4 * (U - u + 1) := by
    refine (sum_le_sum fun p _ => mul_le_of_le_one_right (weight_nonneg p) (le_one p)).trans ?_
    exact sum_weight_le (u := u) (by linarith) fun p hp => by simpa using mem_between_exp.1 hp
  have second : (4 + δ) * (U - u + 1) ≤ (4 + δ) / θ * exp (θ * U) * exp (-θ * u) := by
    rw [mul_assoc, ← exp_add, div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    rw [le_div_iff₀ hθ]
    linarith [add_one_le_exp (θ * U + -θ * u)]
  have third : C * exp (-θ * U) ≤ C * exp (-θ * u) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hC
  have mono {u u' v v' : ℝ} (hu : u' ≤ u) (hv : v ≤ v') := sum_le_sum_of_subset_of_nonneg
    (between_mono (exp_le_exp.2 hu) (exp_le_exp.2 hv)) fun p _ _ => pos p
  rw [abs_le]
  obtain large | small' := le_total U v
  · have split := sum_le_add_of_subset_union (s := between (exp u) (exp v)) pos
      (t := between (exp u) (exp U)) (t' := between (exp U) (exp v))
      (by simp only [mem_between]; grind)
    have := abs_le.1 (h U le_rfl v large)
    constructor <;> nlinarith [mono small (le_refl v), this.1, this.2]
  · have : 0 ≤ C * exp (-θ * u) := by positivity
    constructor <;> nlinarith [mono (le_refl u) small',
      sum_nonneg fun p (_ : p ∈ between (exp u) (exp v)) => pos p]

variable (h : HasDensity a δ θ)
include h

theorem term_nonneg (p : ℕ) : 0 ≤ log p / p * a p := mul_nonneg (weight_nonneg p) (h.nonneg p)

theorem bound_exp : ∃ C > 0, ∀ u v : ℝ, u ≤ v →
    |∑ p ∈ between (exp u) (exp v), log p / p * a p - δ * (v - u)| ≤ C * exp (-θ * u) := by
  obtain ⟨C, hC, bound⟩ := h.bound
  refine ⟨C, hC, fun u v le => ?_⟩
  have := bound (exp u) (exp v) (exp_pos u) (exp_le_exp.2 le)
  rwa [← exp_sub, log_exp, ← exp_mul, mul_comm u] at this

theorem mono {θ' : ℝ} (pos : 0 < θ') (le : θ' ≤ θ) : HasDensity a δ θ' := by
  obtain ⟨C, hC, bound⟩ := h.bound_exp
  refine of_large h.density_pos pos (le.trans h.saving_le) h.nonneg h.le_one C ?_
  filter_upwards [eventually_ge_atTop 0] with u hu v huv
  grw [bound u v huv, le]

theorem congr (nonneg : ∀ p, 0 ≤ b p) (le_one : ∀ p, b p ≤ 1) (bad : Finset ℕ)
    (eq : ∀ p, p.Prime → p ∉ bad → b p = a p) : HasDensity b δ θ := by
  obtain ⟨C, hC, bound⟩ := h.bound_exp
  refine of_large h.density_pos h.saving_pos h.saving_le nonneg le_one C ?_
  filter_upwards [bad.eventually_all.2 fun p _ => eventually_gt_atTop (log (p : ℝ))] with u hu v huv
  convert bound u v huv using 4 with p hp
  rw [mem_between_exp] at hp
  rw [eq p hp.1 fun mem => (hu p mem).not_ge hp.2.1]

protected theorem outside (bad : Finset ℕ) : HasDensity (outside bad a) δ θ := by
  refine h.congr (fun p => ?_) (fun p => ?_) bad fun p _ hp => if_neg hp <;> unfold outside <;>
    split_ifs <;> simp [h.nonneg, h.le_one]

theorem sum_le : ∃ C > 0, ∀ (s : Finset ℕ) (X Y : ℝ), 0 < X → X ≤ Y → s ⊆ between X Y →
    ∑ p ∈ s, log p / p * a p ≤ δ * log (Y / X) + C * X ^ (-θ) := by
  obtain ⟨C, hC, bound⟩ := h.bound
  refine ⟨C, hC, fun s X Y hX le sub => ?_⟩
  linarith [sum_le_sum_of_subset_of_nonneg sub fun p _ _ => h.term_nonneg p,
    (abs_le.1 (bound X Y hX le)).2]

theorem le_sum : ∃ C > 0, ∀ (s : Finset ℕ) (X Y : ℝ), 0 < X → X ≤ Y →
    (∀ p : ℕ, p.Prime → X < p → p < Y → p ∈ s) →
    δ * log (Y / X) - C * X ^ (-θ) ≤ ∑ p ∈ s, log p / p * a p := by
  obtain ⟨C, hC, bound⟩ := h.bound
  refine ⟨3 * C, by positivity, fun s X Y hX le sub => ?_⟩
  have hY := hX.trans_le le
  have one := sum_le_add_of_subset_union (s := between X Y) h.term_nonneg (t := s)
    (t' := between X X ∪ between Y Y) (by simp only [mem_union, mem_between]; grind)
  have two := sum_le_add_of_subset_union (s := between X X ∪ between Y Y) h.term_nonneg
    fun p => mem_union.1
  have ends {Z : ℝ} (hZ : 0 < Z) : ∑ p ∈ between Z Z, log p / p * a p ≤ C * Z ^ (-θ) := by
    simpa [hZ.ne'] using (abs_le.1 (bound Z Z hZ le_rfl)).2
  have : Y ^ (-θ) ≤ X ^ (-θ) := rpow_le_rpow_of_nonpos hX le (by linarith [h.saving_pos])
  nlinarith [ends hX, ends hY, (abs_le.1 (bound X Y hX le)).1]

theorem tendsto_sum {ι : Type*} {l : Filter ι} {X Y : ι → ℝ} {c : ℝ} (hX : Tendsto X l atTop)
    (hY : Tendsto (fun i => Y i / X i) l (𝓝 c)) (hc : 1 ≤ c) :
    Tendsto (fun i => ∑ p ∈ between (X i) (Y i), log p / p * a p) l (𝓝 (δ * log c)) := by
  obtain ⟨C, hC, bound⟩ := h.bound
  have main : Tendsto (fun i => δ * log (max (Y i / X i) 1)) l (𝓝 (δ * log c)) := by
    have := hY.max (tendsto_const_nhds (x := 1))
    rw [max_eq_left hc] at this
    exact (this.log (by positivity)).const_mul δ
  refine main.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa using ((tendsto_rpow_neg_atTop h.saving_pos).comp hX).const_mul C))
  filter_upwards [hX.eventually_gt_atTop 0] with i pos
  obtain le | lt := le_or_gt (X i) (Y i)
  · rw [dist_comm, max_eq_left ((one_le_div pos).2 le)]
    exact bound _ _ pos le
  · rw [between_eq_empty lt, max_eq_right ((div_le_one pos).2 lt.le)]
    simp only [log_one, mul_zero, sum_empty, dist_self]
    positivity

theorem tendsto_sum_exp_mul {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun X => ∑ p ∈ between X (exp w * X), log p / p * a p) atTop (𝓝 (δ * w)) := by
  have := h.tendsto_sum (Y := (exp w * ·)) tendsto_id (c := exp w)
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun X hX => by simp [hX]))
    (one_le_exp hw)
  rwa [log_exp] at this

theorem eventually_exists_prime {c : ℝ} (hc : 1 < c) :
    ∀ᶠ X : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ X ≤ p ∧ p ≤ c * X ∧ 0 < a p := by
  filter_upwards [(h.tendsto_sum_exp_mul (log_pos hc).le).eventually_const_lt
    (mul_pos h.density_pos (log_pos hc))] with X hX
  obtain ⟨p, hp, ne⟩ := exists_ne_zero_of_sum_ne_zero hX.ne'
  rw [exp_log (by positivity), mem_between] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2, (h.nonneg p).lt_of_ne' (right_ne_zero_of_mul ne)⟩

theorem frequently : ∃ᶠ p : ℕ in atTop, p.Prime ∧ 0 < a p := by
  refine frequently_atTop.2 fun n => ?_
  obtain ⟨X, ⟨p, hp, le, -, pos⟩, hX⟩ :=
    ((h.eventually_exists_prime one_lt_two).and (eventually_ge_atTop (n : ℝ))).exists
  exact ⟨p, mod_cast hX.trans le, hp, pos⟩

theorem abs_sum_log_zero_sub_le : ∃ C > 0, ∀ Y : ℝ, 0 ≤ Y →
    |∑ p ∈ between 0 Y, log p * a p - δ * Y| ≤ C * Y ^ (1 - θ) := by
  obtain ⟨C, hC, bound⟩ := h.bound
  have hθ : 0 < 1 - θ := by linarith [h.saving_le]
  refine ⟨C / (1 - θ), by positivity, fun Y hY => ?_⟩
  let f (p : ℕ) : ℝ → ℝ := Set.indicator {x | x ≤ p} fun _ => log p / p * a p
  have int (p) : IntervalIntegrable (f p) MeasureTheory.volume 0 Y :=
    intervalIntegrable_iff.2 ((intervalIntegrable_iff.1 intervalIntegrable_const).indicator measurableSet_Iic)
  have one : ∫ x in 0..Y, ∑ p ∈ between 0 Y, f p x = ∑ p ∈ between 0 Y, log p * a p := by
    rw [intervalIntegral.integral_finsetSum fun p _ => int p]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨prime, mem⟩ := mem_between.1 hp
    have : (p : ℝ) ≠ 0 := mod_cast prime.ne_zero
    rw [intervalIntegral.integral_indicator mem, intervalIntegral.integral_const, smul_eq_mul]
    field
  have two : ∫ x in 0..Y, δ * (log Y - log x) = δ * Y := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log']
    simp
  have three : ∫ x in 0..Y, C * x ^ (-θ) = C / (1 - θ) * Y ^ (1 - θ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)), neg_add_eq_sub,
      zero_rpow hθ.ne']
    ring
  rw [← one, ← two, ← three, ← intervalIntegral.integral_sub
    (by simpa [Finset.sum_fn] using IntervalIntegrable.sum (between 0 Y) fun p _ => int p)
    ((intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').const_mul δ),
    ← norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hY (.of_forall fun x hx => ?_)
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C)
  rw [norm_eq_abs, ← log_div (hx.1.trans_le hx.2).ne' hx.1.ne']
  convert bound x Y hx.1 hx.2 using 3
  simp only [f, Set.indicator_apply, ← sum_filter]
  congr 1
  ext p
  simp
  tauto

theorem abs_sum_log_sub_le : ∃ C > 0, ∀ (s : Finset ℕ) (X Y : ℝ), 0 ≤ X → X ≤ Y →
    s ⊆ between X Y → (∀ p : ℕ, p.Prime → X < p → p < Y → p ∈ s) →
    |∑ p ∈ s, log p * a p - δ * (Y - X)| ≤ C * Y ^ (1 - θ) := by
  obtain ⟨C, hC, bound⟩ := h.abs_sum_log_zero_sub_le
  have hθ : 1 / 2 ≤ 1 - θ := by linarith [h.saving_le]
  have pos (p : ℕ) : 0 ≤ log p * a p := mul_nonneg (log_natCast_nonneg p) (h.nonneg p)
  refine ⟨2 * C + 2, by positivity, fun s X Y hX le sub sup => ?_⟩
  have hY := hX.trans le
  have ends {Z : ℝ} (hZ : 0 ≤ Z) : ∑ p ∈ between Z Z, log p * a p ≤ 2 * Z ^ (1 - θ) := by
    obtain eq | ⟨p, hp⟩ := (between Z Z).eq_empty_or_nonempty
    · rw [eq, sum_empty]
      positivity
    obtain ⟨prime, h₁, h₂⟩ := mem_between.1 hp
    obtain rfl := h₁.antisymm h₂
    rw [sum_eq_single_of_mem p hp (by simp; omega)]
    grw [h.le_one, mul_one, log_le_two_mul_sqrt hZ, sqrt_eq_rpow, hθ]
    exact mod_cast prime.one_le
  have mem (p) (hp : p ∈ s) := mem_between.1 (sub hp)
  have both := sum_union_inter (s₁ := s) (s₂ := between 0 X) (f := fun p => log p * a p)
  have one := sum_le_sum_of_subset_of_nonneg (s := s ∪ between 0 X) (t := between 0 Y)
    (union_subset (sub.trans (between_mono hX le_rfl)) (between_mono le_rfl le)) fun p _ _ => pos p
  have two := sum_le_sum_of_subset_of_nonneg (s := s ∩ between 0 X) (t := between X X)
    (by intro p; simp only [mem_inter, mem_between]; grind) fun p _ _ => pos p
  have three := sum_le_add_of_subset_union (s := between 0 Y) pos (t := s ∪ between 0 X)
    (t' := between Y Y) (by simp only [mem_union, mem_between]; grind)
  have four := sum_nonneg fun p (_ : p ∈ s ∩ between 0 X) => pos p
  have : X ^ (1 - θ) ≤ Y ^ (1 - θ) := by gcongr
  have bX := abs_le.1 (bound X hX)
  have bY := abs_le.1 (bound Y hY)
  rw [abs_le]
  constructor <;> nlinarith [ends hX, ends hY, bX.1, bX.2, bY.1, bY.2]

theorem tendsto_sum_log_div {c c' : ℝ} (hc : 0 ≤ c) (le : c ≤ c') {s : ℝ → Finset ℕ}
    (hs : ∀ᶠ X in atTop, s X ⊆ between (c * X) (c' * X) ∧
      ∀ p : ℕ, p.Prime → c * X < p → p < c' * X → p ∈ s X) :
    Tendsto (fun X => (∑ p ∈ s X, log p * a p) / X) atTop (𝓝 (δ * (c' - c))) := by
  obtain ⟨C, hC, bound⟩ := h.abs_sum_log_sub_le
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa using (tendsto_rpow_neg_atTop h.saving_pos).const_mul (C * c' ^ (1 - θ))))
  filter_upwards [hs, eventually_gt_atTop 0] with X hs pos
  have := bound (s X) (c * X) (c' * X) (by positivity) (by gcongr) hs.1 hs.2
  rw [Real.dist_eq, div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
  refine (le_of_eq ?_).trans (this.trans_eq ?_)
  · ring_nf
  · rw [mul_rpow (hc.trans le) pos.le, mul_assoc _ _ X, ← rpow_add_one pos.ne']
    ring_nf

theorem tendsto_sum_log_between_div {c c' : ℝ} (hc : 0 ≤ c) (le : c ≤ c') :
    Tendsto (fun X => (∑ p ∈ between (c * X) (c' * X), log p * a p) / X) atTop (𝓝 (δ * (c' - c))) :=
  h.tendsto_sum_log_div hc le (.of_forall fun _ =>
    ⟨subset_rfl, fun _ hp h₁ h₂ => mem_between.2 ⟨hp, h₁.le, h₂.le⟩⟩)

theorem eventually_le_card {c κ : ℝ} (hc : c < 1) (hκ : κ < 1) :
    ∀ᶠ X : ℝ in atTop, X ^ κ ≤ #{p ∈ between (c * X) X | 0 < a p} := by
  wlog nonneg : 0 ≤ c generalizing c
  · filter_upwards [this one_pos le_rfl, eventually_ge_atTop 0] with X le hX
    refine le.trans ?_
    gcongr
    exact (not_le.1 nonneg).le
  have pos : 0 < δ * (1 - c) := mul_pos h.density_pos (sub_pos.2 hc)
  filter_upwards [(h.tendsto_sum_log_between_div nonneg hc.le).eventually_const_le (half_lt_self pos),
    (isLittleO_log_rpow_atTop (sub_pos.2 hκ)).def (half_pos pos), eventually_gt_atTop 1]
    with X large small one
  have hX : 0 < X := one_pos.trans one
  rw [one_mul, le_div_iff₀ hX] at large
  rw [norm_of_nonneg (log_pos one).le, norm_of_nonneg (by positivity)] at small
  refine le_of_mul_le_mul_right ?_ (log_pos one)
  calc _ ≤ δ * (1 - c) / 2 * X := by grw [small, mul_left_comm, ← rpow_add hX]; simp
    _ ≤ _ := large
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨prime, -, le⟩ := mem_between.1 hp
      split_ifs with ha
      · grw [h.le_one, mul_one]
        exact log_le_log (mod_cast prime.pos) le
      · exact mul_nonpos_of_nonneg_of_nonpos (log_natCast_nonneg p) (not_lt.1 ha)

end HasDensity

end FontaineMazurTheory.Primes
