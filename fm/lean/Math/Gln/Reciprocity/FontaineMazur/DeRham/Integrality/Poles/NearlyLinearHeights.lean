import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.PrimePowerDenominators
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.HeightGrowth

noncomputable section

open Real Finset Filter Topology NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral.Poles

theorem exists_light_window {x s : ℝ} (pos : 0 < s) (le : s + 2 ≤ x) {f : ℕ → ℝ} (nonneg : ∀ p, 0 ≤ f p) :
    ∃ y, x ≤ y ∧ y ≤ x + s ∧ window 2 (exp y) ⊆ window x (exp x) ∧
      s * ∑ p ∈ window 2 (exp y), f p ≤ 2 * ∑ p ∈ window x (exp x), f p := by
  have lt {i} (hi : i ∈ range ⌈s / 2⌉₊) := Nat.lt_ceil.1 (mem_range.1 hi)
  have sub (i) (hi : i ∈ range ⌈s / 2⌉₊) : window 2 (exp (x + 2 * i)) ⊆ window x (exp x) := fun p hp => by
    rw [mem_window, ← exp_add] at hp ⊢
    exact ⟨hp.1, le_trans (by simp) hp.2.1, hp.2.2.trans_le (exp_le_exp.2 (by linarith [lt hi]))⟩
  obtain ⟨i, hi, least⟩ := exists_min_image (range ⌈s / 2⌉₊) (fun i => ∑ p ∈ window 2 (exp (x + 2 * i)), f p)
    ⟨0, by simpa⟩
  refine ⟨x + 2 * i, by simp, by linarith [lt hi], sub i hi, ?_⟩
  have := card_nsmul_le_sum _ _ _ least
  rw [← sum_biUnion, card_range, nsmul_eq_mul] at this
  · nlinarith [Nat.le_ceil (s / 2), sum_nonneg (s := window 2 (exp (x + 2 * i))) fun p _ => nonneg p,
      sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 sub) fun p _ _ => nonneg p]
  have key {i j p : ℕ} (h : p ∈ window 2 (exp (x + 2 * i))) (h' : p ∈ window 2 (exp (x + 2 * j))) : i < j + 1 := by
    rw [mem_window, ← exp_add] at h h'
    rify; linarith [exp_lt_exp.1 (h.2.1.trans_lt h'.2.2)]
  exact fun i _ j _ ne => disjoint_left.2 fun p h h' => by have := key h h'; have := key h' h; omega

variable {R : Rep} {E : Type} [Field E] [NumberField E] (ι : 𝓞 E →+* ℤ_[R.ℓ]) {a c δ : ℝ}

def MostPrimes (a c : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ (D : ℕ) (d : ℕ → ℕ), 0 < D ∧ log D ≤ x ^ a ∧
    (∀ p ∈ window x (exp x), 0 < d p ∧ ∃ b, R.trace p 1 * d p * D = ι b) ∧
    ∑ p ∈ window x (exp x), log p / p * log (d p) ≤ x * x ^ (a - c)

def EveryPower (a δ : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∃ D : 𝓞 E, D ≠ 0 ∧ HouseLE D (C * x ^ a) ∧ ∀ (K q j : ℕ) (t : ℝ), 1 ≤ K →
    (K : ℝ) ^ a ≤ x ^ δ → R.Good q → x - √x ≤ t → t ≤ x → j * log q = K * t →
    IsQuotient ι (R.trace q j * ι D ^ K) (x ^ a / x ^ δ) (K * (C * x ^ a) + x ^ a / x ^ δ)

theorem exists_everyPower (hc : 0 < c) : ∃ δ > 0, δ ≤ 1 ∧ ∀ a ≥ 1, Heights ι R.Good R.trace a →
    MostPrimes ι a c → EveryPower ι a δ := by
  obtain ⟨N, hN, chain⟩ := eventually_nearFraction ι
  obtain ⟨C₁, hC₁, units⟩ := exists_unit ι
  obtain ⟨C₀, hC₀, toUnit⟩ := exists_isUnitQuotient ι
  have k0 := degree_pos E
  obtain ⟨δ, hδ, eq⟩ : ∃ δ > 0, δ * N * 2 = min c 1 := ⟨min c 1 / N / 2, by positivity, by field_simp⟩
  obtain ⟨δc, δ1⟩ := le_min_iff.1 eq.le
  refine ⟨δ, hδ, by nlinarith [show (2 : ℝ) ≤ N from mod_cast hN], fun a ha ⟨C₂, hC₂, heights⟩ most => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + (1 + degree E) * (C₂ * 2 ^ a) := ⟨_, rfl⟩
  have leC : C₁ ≤ C := hC ▸ le_add_of_nonneg_right (by positivity)
  have far := tendsto_rpow_atTop hδ
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [most, far.eventually chain, eventually_ge_atTop 4, far.eventually_ge_atTop (6 * C),
    far.eventually_ge_atTop C₂, far.eventually_ge_atTop (6 * C₀ * C₂), eventually_ge_atTop (R.first : ℝ),
    ((isLittleO_log_rpow_atTop hδ).const_mul_left (2 * δ + a)).eventuallyLE]
    with x ⟨D, d, D0, hD, hd, sum⟩ chain four large large₂ large₀ first logs
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have hβ := self_le_rpow_of_one_le x1 ha
  replace logs : log ((x ^ δ) ^ 2 * x ^ a) ≤ x ^ δ := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow x0, log_rpow x0]
    rw [norm_of_nonneg (rpow_nonneg x0.le δ)] at logs
    push_cast; linarith [(le_norm_self _).trans logs]
  have root : (x ^ δ) ^ N ≤ √x := by rw [← rpow_mul_natCast x0.le, sqrt_eq_rpow]; gcongr; linarith
  have saving : ((x ^ δ) ^ N) ^ 2 ≤ x ^ c := by
    rw [← rpow_mul_natCast x0.le, ← rpow_mul_natCast x0.le]; gcongr; exact δc
  generalize x ^ δ = Λ at *
  have six : 6 ≤ Λ := by linarith
  have square : Λ ≤ Λ ^ 2 := by nlinarith
  have hP : Λ ^ 2 ≤ Λ ^ N := pow_le_pow_right₀ (by linarith) hN
  generalize Λ ^ N = P at *
  have sixP : 6 ≤ P := by linarith
  have wide : √x ≤ x / P := by grw [root, div_sqrt]
  have narrow : x / P ≤ x / 6 := by gcongr
  obtain ⟨y, lower, upper, sub, light⟩ := exists_light_window (x := x) (s := x / P) (by positivity) (by linarith)
    (f := fun p => log p / p * log (d p)) fun p => by positivity
  obtain ⟨v, unit, hv, clear⟩ := units D D0
  replace hv := hv.mono (h' := C₁ * x ^ a) (by gcongr)
  have hv' := hv.mono (h' := C * x ^ a) (by gcongr)
  refine ⟨v, fun e => by simp [e] at unit, hv', fun K q j t K1 hK good ht ht' eq => ?_⟩
  replace K1 : (1 : ℝ) ≤ K := mod_cast K1
  have KΛ := (self_le_rpow_of_one_le K1 ha).trans hK
  have C0 : 0 ≤ C := by linarith
  have total : K * (C * x ^ a) ≤ Λ ^ 2 * x ^ a := by rw [sq, mul_assoc]; gcongr; linarith
  have near := chain (L := Λ ^ 2 * x ^ a) (Y := Λ * (x ^ a / P)) (G := C * x ^ a) (x₁ := 2 * (x / P)) (y := y)
    (v := unit.unit) (d := fun p => C₁ * log (d p))
    (one_le_mul_of_one_le_of_one_le (by linarith) (by grw [← hβ]; linarith))
    (by field_simp; linarith) (by grw [logs]; linarith) (by positivity) total KΛ
    (fun p good le => by
      have : C₀ * (C₂ * (6 / P * x) ^ a) ≤ Λ * (x ^ a / P) := by
        grw [mul_rpow (by positivity) x0.le, rpow_le_self_of_le_one (x := 6 / P) (by positivity)
          ((div_le_one (by positivity)).2 sixP) ha, ← large₀]
        exact le_of_eq (by ring)
      have e : 6 / P * x = 6 * (x / P) := by ring
      exact (toUnit (by positivity) (heights p 1 _ good (by linarith) (by push_cast; linarith))).mono this this)
    (fun p hp => by
      obtain ⟨prime, ge, lt⟩ := mem_window.1 (sub hp)
      obtain ⟨pos, b, hb⟩ := hd p (sub hp)
      obtain ⟨z, unit', hz, clear'⟩ := units _ pos
      obtain ⟨b, hb⟩ := clear _ _ hb
      obtain ⟨b, hb⟩ := clear' _ _ ((mul_right_comm ..).trans hb)
      rw [← exp_add, ← log_lt_iff_lt_exp (mod_cast prime.pos)] at lt
      refine ⟨by positivity, z, b, unit', hb, hz, ((heights p 1 (2 * x) ⟨prime, ?_⟩ (by linarith)
        (by push_cast; linarith)).houseLE (by rwa [map_mul, ← mul_assoc]) (hv.mul hz)).mono ?_⟩
      · rify; linarith [add_one_le_exp x]
      · rw [mul_rpow two_pos.le x0.le, hC]; linarith)
    (by
      simp only [mul_left_comm _ C₁, ← mul_sum]
      grw [sum, rpow_sub x0, ← saving, ← le_div_iff₀' (by positivity)] at light
      grw [light]
      field_simp
      linarith) (by linarith) (by linarith) (by linarith) good eq
  rw [show Λ ^ 2 * x ^ a / Λ ^ 3 = x ^ a / Λ by field_simp, IsUnit.unit_spec] at near
  have le₁ : x ^ a / Λ ≤ x ^ a := div_le_self (by positivity) (by linarith)
  have le₂ : x ^ a ≤ Λ ^ 2 * x ^ a := le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨z, b, ne, e, hz, hb⟩ := ((heights q j (K * x) good (one_le_mul_of_one_le_of_one_le K1 x1)
    (by rw [eq]; gcongr)).enlarge (h' := Λ ^ 2 * x ^ a)
      (by rw [mul_rpow (by positivity) x0.le, sq, mul_assoc]; gcongr)).mul (isQuotient_map (houseLE_pow hv' K))
  exact near.exists_eq (by linarith) (by linarith) (by linarith) fun L hL =>
    ⟨z, b, ne, by simp [← e, exp_nonneg], hz.mono (by linarith), hb.mono (by linarith)⟩

variable {ι}

theorem EveryPower.heights (h : EveryPower ι a δ) (heights : Heights ι R.Good R.trace a) (ha : 1 ≤ a)
    (hδ : 0 < δ) (δ1 : δ ≤ 1) : Heights ι R.Good R.trace (1 + (1 - δ / (2 * a)) * (a - 1)) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', heights⟩ := heights
  obtain ⟨n₀, one, h⟩ := (atTop_basis' 1).eventually_iff.1
    (tendsto_sqrt_atTop.eventually (eventually_forall_ge_atTop.2 h))
  have half : δ / (2 * a) ≤ 1 / 2 := by gcongr; linarith
  have κ0 : 0 < δ / (2 * a) := by positivity
  have κa : δ / (2 * a) * a = 1 / 2 * δ := by field_simp
  generalize δ / (2 * a) = κ at *
  have a0 : 0 ≤ a - 1 := by linarith
  have : 0 ≤ 1 - κ := by linarith
  refine ⟨max (C' * n₀ ^ a) ((C + 1) * 2 ^ (a - 1)), by positivity, fun q j x good x1 le => ?_⟩
  obtain low | high := le_total (j * log q) n₀
  · exact (heights q j n₀ good one low).enlarge ((le_max_left ..).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow x1 (by positivity))))
  obtain ⟨n, hn⟩ : ∃ n, j * log q = n := ⟨_, rfl⟩
  rw [hn] at le high
  have n1 := one.trans high
  have n0 : 0 < n := by linarith
  obtain ⟨K, K1, upper, lower⟩ : ∃ K : ℕ, (1 : ℝ) ≤ K ∧ K ≤ n ^ κ ∧ n ^ κ < K + 1 :=
    ⟨⌊n ^ κ⌋₊, by simpa using one_le_rpow n1 κ0.le, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have root : √n ≤ n / K := by grw [upper, half, ← sqrt_eq_rpow, div_sqrt]
  obtain ⟨D, ne, hD, h⟩ := h high _ root
  replace h := h K q j (n / K) (mod_cast K1)
    (by grw [← root, upper, sqrt_eq_rpow, ← rpow_mul n0.le, ← rpow_mul n0.le, κa]) good
    (sub_le_self _ (sqrt_nonneg _)) le_rfl (by rw [hn]; field_simp)
  have small : (n / K) ^ a / (n / K) ^ δ ≤ K * (n / K) ^ a :=
    (div_le_self (by positivity) (one_le_rpow ((one_le_sqrt.2 n1).trans root) hδ.le)).trans
      (le_mul_of_one_le_left (by positivity) K1)
  rw [← map_pow] at h
  refine IsQuotient.enlarge (h := (C + 1) * (K * (n / K) ^ a))
    ((h.div (isQuotient_map (houseLE_pow hD K)) (map_ne ι (pow_ne_zero _ ne))).mono (by linarith) (by linarith)) ?_
  grw [← le_max_right, ← le, mul_assoc]
  gcongr _ * ?_
  calc _ = n * (n / K) ^ (a - 1) := by rw [rpow_sub_one (by positivity)]; field_simp
    _ ≤ n * (2 * n ^ (1 - κ)) ^ (a - 1) := by
      gcongr; rw [rpow_sub n0, rpow_one]; field_simp; linarith
    _ = _ := by rw [mul_rpow two_pos.le (by positivity), rpow_add n0, rpow_one, rpow_mul n0.le]; ring

theorem exists_everyPower_near_one (hc : 0 < c) (heights : Heights ι R.Good R.trace a)
    (most : ∀ a a', 1 ≤ a → a < a' → Heights ι R.Good R.trace a → MostPrimes ι a' c) :
    ∃ δ > 0, δ ≤ 1 ∧ Heights ι R.Good R.trace 2 ∧ EveryPower ι (1 + δ / 2) δ := by
  obtain ⟨δ, hδ, δ1, every⟩ := exists_everyPower ι hc
  obtain ⟨a₀, glb⟩ := Real.exists_isGLB (s := {a | 1 ≤ a ∧ Heights ι R.Good R.trace a})
    ⟨max 1 a, le_max_left .., heights.mono (le_max_right ..)⟩ ⟨1, fun _ h => h.1⟩
  have one : 1 ≤ a₀ := glb.2 fun _ h => h.1
  have key {a} (lt : a₀ < a) : Heights ι R.Good R.trace a ∧ EveryPower ι a δ :=
    let ⟨b, hb, _, lt⟩ := glb.exists_between lt
    ⟨hb.2.mono lt.le, every a (hb.1.trans lt.le) (hb.2.mono lt.le) (most b a hb.1 lt hb.2)⟩
  have continuous : ContinuousAt (fun a => 1 + (1 - δ / (2 * a)) * (a - 1)) a₀ := by
    fun_prop (disch := positivity)
  have : a₀ ≤ 1 + (1 - δ / (2 * a₀)) * (a₀ - 1) :=
    ge_of_tendsto (x := 𝓝[>] a₀) continuous.continuousWithinAt <| eventually_nhdsWithin_of_forall fun a (lt : a₀ < a) =>
      glb.1 ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith)))
        (by linarith)), (key lt).2.heights (key lt).1 (by linarith) hδ δ1⟩
  have : a₀ ≤ 1 := by nlinarith [show 0 < δ / (2 * a₀) by positivity]
  exact ⟨δ, hδ, δ1, (key (by linarith)).1, (key (by linarith)).2⟩

end FontaineMazurTheory.DeRham.Integral.Poles
