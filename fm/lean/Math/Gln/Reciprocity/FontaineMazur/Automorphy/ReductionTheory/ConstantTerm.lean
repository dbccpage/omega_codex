import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeReduction
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Oscillation
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Torus

noncomputable section

open NumberField Matrix Filter Real MeasureTheory
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm eA φK)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy

open Geometry

variable {K : Type} [Field K] [NumberField K] {n k m N : ℕ} {M δ : ℝ} {t : Fin n → ℝ} {g : G K n} {F : G K n → ℂ}
  {A : Type*} [AddCommGroup A]

theorem norm_sub_le_of_second_difference {f : A → ℂ} {y : A} (bdd : ∀ x, ‖f x‖ ≤ M)
    (h : ∀ x, ‖f (x + y) - f x - (f y - f 0)‖ ≤ δ) : ‖f y - f 0‖ ≤ δ := by
  by_contra! lt
  obtain ⟨j, hj⟩ := exists_lt_nsmul (sub_pos.2 lt) (M + M)
  have le := norm_sum_le_of_le (Finset.range j) fun i _ => h (i • y)
  rw [Finset.sum_sub_distrib] at le
  simp only [← succ_nsmul, Finset.sum_range_sub fun i => f (i • y), Finset.sum_const, Finset.card_range] at le
  have := norm_le_insert (f (j • y) - f (0 • y)) (j • (f y - f 0))
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at le hj this
  linarith [norm_sub_le_of_le (bdd (j • y)) (bdd (0 • y))]

theorem HasOscillation.norm_sub_le_of_periodic {U : A → G K n} {S : Set A} (hF : HasOscillation N (m + 1) M F)
    (add : ∀ x y, U (x + y) = U x * U y) (per : ∀ q ∈ S, ∀ x, F (g * U (q + x)) = F (g * U x))
    (cover : ∀ x, ∃ q ∈ S, U (x - q) ∈ near K n N ∧ N * displacement (U (x - q)) ≤ δ) (x : A) :
    ‖F (g * U x) - F g‖ ≤ δ ^ (m + 1) * M := by
  have zero : U 0 = 1 := by simpa using add 0 0
  induction m generalizing F M x
  all_goals
    obtain ⟨q, hq, mem, le⟩ := cover x
    have step := (hF.2 _ mem).mono (mul_le_mul_of_nonneg_right le hF.nonneg)
    rw [← add_sub_cancel q x, per q hq]
  · simpa using step.norm_le g
  next m ih =>
    have := norm_sub_le_of_second_difference (f := fun x => F (g * U x)) (y := x - q) (δ := δ ^ (m + 1) * (δ * M))
      (fun _ => hF.norm_le _) fun z => by
        simpa only [add, zero, mul_one, mul_assoc] using
          ih step (fun q hq y => by simp only [mul_assoc, ← add, add_assoc, per q hq]) z
    rwa [zero, mul_one, ← mul_assoc, ← pow_succ] at this

def HasGap (δ : ℝ) (k : ℕ) (t : Fin n → ℝ) : Prop := ∀ i j : Fin n, i.val < k → k ≤ j.val → t i + δ ≤ t j

theorem HasGap.mono {δ' : ℝ} (h : HasGap δ k t) (le : δ' ≤ δ) : HasGap δ' k t :=
  fun i j hi hj => by linarith [h i j hi hj]

theorem exists_hasGap (mono : Monotone t) (hδ : 0 ≤ δ) {i j : Fin n} {e : ℕ} (le : j.val ≤ i + e)
    (h : t i + e * δ < t j) : ∃ k, i.val < k ∧ k ≤ j.val ∧ HasGap δ k t := by
  induction e generalizing i with
  | zero => exact ((mono le).not_gt (by simpa using h)).elim
  | succ e ih =>
    have lt : i < j := mono.reflect_lt (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h)
    let i' : Fin n := ⟨i + 1, by omega⟩
    by_cases gap : t i + δ ≤ t i'
    · exact ⟨i + 1, by omega, lt, fun a b ha hb => by linarith [mono (show a ≤ i by omega), mono (show i' ≤ b from hb)]⟩
    · obtain ⟨k, hk, r⟩ := ih (i := i') (by simp only [i']; omega) (by push_cast at h; linarith)
      exact ⟨k, Nat.lt_of_succ_lt hk, r⟩

def HasShortOrbit (N k : ℕ) (g : G K n) : Prop :=
  ∀ x, ∃ q : Fin n → Fin n → K, g⁻¹ * radical k (x - fun i j => φK K (q i j)) * g ∈ near K n (N ^ 2)

variable (K) in
theorem exists_approximation : ∃ C ≥ (0 : ℝ), ∀ L > (0 : ℕ), ∀ x : Adele K, ∃ q,
    ‖(x - φK K q).1‖ ≤ C * L ∧ ∀ v, ‖at_ v (x - φK K q)‖ ≤ ‖(L : v.adicCompletion K)‖ := by
  obtain ⟨S, hS, h⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨D, int, pos⟩ := ((eventually_denominator hS).and (eventually_ge_nat 1)).exists
  obtain ⟨R, R0, hR⟩ := (hS.image continuous_fst).isBounded.exists_pos_norm_le
  refine ⟨D * R, by positivity, fun L hL x => ?_⟩
  obtain ⟨q, hq⟩ := h (φK K (L * D : K)⁻¹ * x)
  have one : L * D * φK K (L * D : K)⁻¹ = 1 := by
    rw [← map_natCast (φK K) L, ← map_natCast (φK K) D, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (by norm_cast; positivity), map_one]
  refine ⟨-(L * D * q), ?_⟩
  rw [show x - φK K (-(L * D * q)) = L • D • (φK K (L * D : K)⁻¹ * x + φK K q) by
    simp only [map_neg, map_mul, map_natCast, nsmul_eq_mul]; linear_combination -x * one]
  refine ⟨?_, fun v => ?_⟩
  · grw [Prod.smul_fst, Prod.smul_fst, norm_nsmul_le, norm_nsmul_le, hR _ ⟨_, hq, rfl⟩]; linarith
  · grw [map_nsmul, nsmul_eq_mul, norm_mul, int _ hq v, mul_one]

theorem lines_conj_radical (t : Fin n → ℝ) (x : Fin n → Fin n → Adele K) :
    (lines K t)⁻¹ * radical k x * lines K t = radical k fun i j => eA ((t i - t j) / dK K) * x i j := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [lines_conj, radical_entry, radical_entry]
  by_cases h : i = j <;> simp [h, LocalHarmonicAnalysis.FlathNumberField.e_zero]

theorem Geometry.radical_sub_one (x : Fin n → Fin n → Adele K) (i j : Fin n) :
    ((radical k x).val - 1) i j = if i.val < k ∧ k ≤ j.val then x i j else 0 := by
  rw [Matrix.sub_apply, radical_entry, one_apply, add_sub_cancel_left]

theorem Geometry.hasLevel_radical {x : Fin n → Fin n → Adele K}
    (h : ∀ v i j, ‖at_ v (x i j)‖ ≤ ‖(N : v.adicCompletion K)‖) : HasLevel N (radical k x) := by
  refine ⟨fun v i j => ?_, ?_⟩
  · rw [radical_sub_one]; split_ifs <;> simp [h]
  rw [inv_eq_of_mul_eq_one_right (b := radical k (-x)) (by simp [← radical_add])]
  refine .of_sub_one (N := N) fun v => (finNorm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rw [radical_sub_one]; split_ifs <;> simp [h]

variable (K n) in
theorem eventually_hasShortOrbit : ∀ᶠ N : ℕ in divisible, ∀ k t, HasGap (9 * dK K * log N) k t →
    ∀ κ ∈ ball K n N, HasShortOrbit N k (lines K t * κ) := by
  obtain ⟨C, C0, approx⟩ := exists_approximation K
  filter_upwards [eventually_ge (n * C), eventually_ge_nat 1] with N big pos k t gap κ hκ x
  have d := one_le_fieldDegree K
  choose q arch fin using fun i j => approx (N ^ 2 * N ^ 2) (by positivity) (x i j)
  refine ⟨q, ?_⟩
  rw [show ∀ u, (lines K t * κ)⁻¹ * u * (lines K t * κ) = κ⁻¹ * ((lines K t)⁻¹ * u * lines K t) * κ by intro; group,
    lines_conj_radical]
  refine conj_mem_near ⟨Geometry.hasLevel_radical fun v i j => ?_, ?_⟩ hκ
  · rw [map_mul, finiteComponent_expIdele, one_mul]; exact fin i j v
  refine (mul_le_mul_of_nonneg_left (archNorm_le_mul (c := ((N : ℝ) ^ 9)⁻¹ * (C * (N ^ 2 * N ^ 2 : ℕ))) (by positivity)
    fun i j => ?_) (by positivity)).trans (by push_cast; field_simp; linarith)
  rw [radical_sub_one]
  split_ifs with h
  · rw [LocalHarmonicAnalysis.FlathNumberField.e_norm]
    refine mul_le_mul ?_ (arch i j) (norm_nonneg _) (by positivity)
    rw [← le_log_iff_exp_le (by positivity), log_inv, log_pow, div_le_iff₀ (by positivity)]
    push_cast; linarith [gap i j h.1 h.2]
  · rw [Prod.fst_zero, norm_zero]; positivity

theorem HasShortOrbit.norm_sub_le (h : HasShortOrbit N k g) (hN : 0 < N) (hm : 0 < m) (hF : HasOscillation N m M F)
    (per : ∀ q x, F (rat K (radical k q) * (radical k x * g)) = F (radical k x * g)) (x : Fin n → Fin n → Adele K) :
    ‖F (radical k x * g) - F g‖ ≤ M / N ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  have := hF.norm_sub_le_of_periodic (g := g) (U := fun x => g⁻¹ * radical k x * g) (δ := (N : ℝ)⁻¹)
    (S := Set.range fun (q : Fin n → Fin n → K) i j => φK K (q i j)) (fun x y => by rw [radical_add]; group)
    (Set.forall_mem_range.2 fun q x => by
      simpa only [mul_assoc, mul_inv_cancel_left, radical_add, rat, map_radical] using per q x)
    (fun x => let ⟨q, hq⟩ := h x
      ⟨_, ⟨q, rfl⟩, near_anti (dvd_pow_self N two_ne_zero) (by positivity) hq, by
        have := hq.2
        rw [← one_div (N : ℝ), le_div_iff₀ (by positivity)]; push_cast at this; linarith⟩) x
  simpa only [mul_assoc, mul_inv_cancel_left, inv_pow, div_eq_inv_mul] using this

theorem HasShortOrbit.norm_sub_constantTerm_le (h : HasShortOrbit N k g) (hN : 0 < N) (hm : 0 < m) (hF : HasOscillation N m M F)
    (cont : Continuous F) (aut : IsAutomorphic F) : ‖F g - constantTerm k F g‖ ≤ M / N ^ m := by
  have int : Integrable (fun x => F (radical k x * g)) (matrixMeasure K n) := (isTorus_matrix K n).integrable (by fun_prop)
  have := norm_integral_le_of_norm_le_const (μ := matrixMeasure K n) (.of_forall (h.norm_sub_le hN hm hF fun _ _ => aut _ _))
  rw [integral_sub int (integrable_const _), norm_sub_rev] at this
  simpa [constantTerm] using this

variable (K n) in
theorem exists_unstable_or_stable : ∃ c > (0 : ℕ), ∀ᶠ N : ℕ in divisible, ∀ g : G K n,
    (∃ k γ, 0 < k ∧ k < n ∧ HasShortOrbit N k (rat K γ * g)) ∨
      SlopesLE (degree g / n + c * log N) g ∧ SlopesGE (degree g / n - c * log N) g ∧
        ∃ γ, ∃ κ ∈ ball K n (N ^ c), rat K γ * g = lines K (fun _ => degree g / n) * κ := by
  refine ⟨n * (9 * dK K) + 1 + 2, by omega, ?_⟩
  filter_upwards [eventually_hasShortOrbit K n, eventually_reduced K n, eventually_stable_mem_ball K n,
    Geometry.eventually_le_log (slack K n)] with N short red stable big g
  have L := log_natCast_nonneg N
  by_cases! h : ∃ i j, slopes g i + n * (9 * dK K * log N) < slopes g j
  · obtain ⟨i, j, h⟩ := h
    obtain ⟨k, hi, hj, gap⟩ := exists_hasGap (monotone_slopes g) (by positivity) (by omega) h
    obtain ⟨γ, κ, hκ, eq⟩ := red g
    exact .inl ⟨k, γ, by omega, by omega, eq ▸ short k _ gap κ hκ⟩
  have le := slopesLE_of_slopes_le (g := g) (μ := degree g / n + n * (9 * dK K * log N)) fun j => by
    have := Finset.univ.sum_le_sum fun i _ => sub_le_iff_le_add.2 (h i j)
    rwa [sum_slopes, Fin.sum_const, nsmul_eq_mul, ← le_div_iff₀' (mod_cast j.pos), sub_le_iff_le_add] at this
  have ge := slopesGE_of_le_slopes (g := g) (μ := degree g / n - n * (9 * dK K * log N)) fun i => by
    have := Finset.univ.sum_le_sum fun j _ => h i j
    rwa [sum_slopes, Fin.sum_const, nsmul_eq_mul, ← div_le_iff₀' (mod_cast i.pos), ← sub_le_iff_le_add] at this
  refine .inr ⟨le.mono ?_, ge.mono ?_, stable _ _ g (le.mono ?_) (ge.mono ?_)⟩ <;> push_cast <;> linarith

end FontaineMazurTheory.Automorphy
