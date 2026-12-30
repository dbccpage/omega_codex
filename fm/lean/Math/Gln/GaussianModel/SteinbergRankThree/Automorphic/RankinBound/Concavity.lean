import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.ReflectedMass

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Finset Real

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {θ δ η u v x : ℝ}

theorem one_le_upTo (p : 0 ≤ x) : 1 ≤ upTo A.coeff x :=
  le_of_eq_of_le (by simp [Series.coeff, Automorphic.euler_top]) (single_le_sum (a := ⊤) (fun _ _ => by positivity) ((mem_ideals_exp (by simp)).2 (by simpa)))

variable [Sieve.HasHeckeFamilyEstimates F] [IsTotallyReal F]

theorem improve (p : 0 ≤ θ) (g : Growth A.coeff θ) : Growth A.coeff (151 / 155 * θ) := by
  have h := compare g p (δ := 0.01) (u := 0.05) (by norm_num) (by norm_num) (by norm_num) one_pos
  obtain ⟨C, z, g⟩ := g
  refine growth_of_eventually (C := 3 * C + 1) (by positivity) ?_
  filter_upwards [(tendsto_id.atTop_div_const (r := 3 / 2 + 0.05) (by norm_num)).eventually (h.and (eventually_ge_atTop 0))] with x ⟨h, l⟩
  obtain ⟨L, rfl⟩ : (3 / 2 + 0.05 : ℝ) ∣ x := by norm_num
  rw [id, mul_div_cancel_left₀ _ (by norm_num)] at h l
  specialize h (C * exp (θ * ((3 / 2 + 0.01) * L))) (by positivity) fun y o => by
    grw [g, mul_assoc C, ← exp_add]; gcongr _ * exp ?_; nlinarith [mul_nonneg p o]
  have : exp ((θ - 0.01) * L) ≤ exp (θ * ((3 / 2 + 0.01) * L)) := exp_le_exp.2 (by nlinarith [mul_nonneg p l])
  rw [show 151 / 155 * θ * ((3 / 2 + 0.05) * L) = θ * ((3 / 2 + 0.01) * L) by ring]
  linarith [g ((3 / 2 + 0.01) * L), upTo_nonneg A.coeff ((3 / 2 - 0.05 - 0.01) * L)]

theorem growth (p : 0 < θ) : Growth A.coeff θ := by
  obtain ⟨T, z, g⟩ := exists_growth A
  have all (n : ℕ) : Growth A.coeff ((151 / 155) ^ n * T) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', mul_assoc]; exact improve A (by positivity) ih
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 151 / 155) (by norm_num) (by norm_num)).mul_const T).eventually_le_const (u := θ) (by simpa)).exists
  obtain ⟨C, _, h⟩ := all n
  exact growth_of_eventually (C := C) p.le ((eventually_ge_atTop 0).mono fun x _ => by grw [h, l])

theorem summable_term (p : 0 < θ) : Summable (term A.coeff θ) := (growth A (half_pos p)).summable p (half_lt_self p)

theorem concave (p : 0 < u) (lt : u < v) (le : v ≤ 1 / 30) (e : 0 < η) :
    ∀ᶠ x in atTop, upTo A.coeff ((1 + u) * x) + upTo A.coeff ((1 - v) * x) ≤ (2 + η) * upTo A.coeff x := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, v = u + 2 * δ := ⟨(v - u) / 2, by linarith, by ring⟩
  have h := compare (growth A (θ := 0.01) (by norm_num)) (by norm_num) (u := δ + u * (3 / 2 + δ)) d (by nlinarith) (by nlinarith) (half_pos e)
  have z : 0 < 3 / 2 + δ := by positivity
  filter_upwards [(tendsto_id.atTop_div_const z).eventually (h.and (eventually_ge_atTop 0))] with x ⟨h, l⟩
  obtain ⟨L, rfl⟩ := z.ne'.isUnit.dvd (a := x)
  rw [id, mul_div_cancel_left₀ _ z.ne'] at h l
  have one := one_le_upTo A (mul_nonneg z.le l)
  specialize h _ (zero_le_one.trans one) fun y o => by grw [← one_le_exp (by linarith), mul_one, sub_le_self _ o]
  have := upTo_mono (a := A.coeff) (x := (1 - (u + 2 * δ)) * ((3 / 2 + δ) * L)) (y := (3 / 2 - (δ + u * (3 / 2 + δ)) - δ) * L)
    (by nlinarith [mul_nonneg (sq_nonneg δ) l])
  rw [sub_self, zero_mul, exp_zero, show (3 / 2 + (δ + u * (3 / 2 + δ))) * L = (1 + u) * ((3 / 2 + δ) * L) by ring] at h
  nlinarith

theorem increment_le (K : ℕ) (p : 0 < u) (lt : u * (K + 30) < 1) (e : 0 < η) :
    ∀ᶠ x in atTop, K * (upTo A.coeff ((1 + u) * x) - upTo A.coeff x) ≤ (1 + η) * upTo A.coeff x := by
  induction K generalizing u η with
  | zero => exact .of_forall fun x => by rw [Nat.cast_zero, zero_mul]; positivity [upTo_nonneg A.coeff x]
  | succ K ih =>
    push_cast at lt ⊢
    obtain ⟨v, a, b⟩ := exists_between ((lt_div_iff₀ (by positivity)).2 lt)
    rw [lt_div_iff₀ (by positivity)] at b
    have k := K.cast_nonneg (α := ℝ)
    have le : v ≤ 1 / 30 := by nlinarith
    have z : 0 < 1 - v := by linarith
    obtain ⟨ε, o, tiny⟩ := exists_pos_mul_lt (half_pos e) (K + 1 : ℝ)
    filter_upwards [concave A p a le o, eventually_ge_atTop 0,
      (tendsto_id.const_mul_atTop z).eventually (ih (u := v / (1 - v)) (div_pos (p.trans a) z) (by field_simp; linarith) (half_pos e))] with x c l h
    rw [id, show (1 + v / (1 - v)) * ((1 - v) * x) = x by field_simp; ring] at h
    have m := upTo_mono (a := A.coeff) (mul_le_of_le_one_left l (by linarith : 1 - v ≤ 1))
    have := upTo_nonneg A.coeff x
    linear_combination (K + 1) * c + h + η / 2 * m + upTo A.coeff x * tiny.le

theorem ratio_le (d : 0 < δ) : ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ x in atTop, upTo A.coeff (x / (1 - u)) ≤ (1 + (1 + δ) * u) * upTo A.coeff x := by
  obtain ⟨K, big⟩ := exists_nat_gt ((64 + 32 * δ) / δ)
  have k : (0 : ℝ) < K := lt_trans (by positivity) big
  rw [div_lt_iff₀ d] at big
  refine ⟨(K + 32)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
  filter_upwards [increment_le A K (u := (K + 31)⁻¹) (by positivity) (by field_simp; linarith) (half_pos d)] with x h
  rw [show 1 - (K + 32 : ℝ)⁻¹ = (1 + (K + 31 : ℝ)⁻¹)⁻¹ by field_simp; ring, div_inv_eq_mul, mul_comm x]
  have l : 1 + δ / 2 ≤ K * ((1 + δ) * (K + 32 : ℝ)⁻¹) := by field_simp; linarith
  have := upTo_nonneg A.coeff x
  exact le_of_mul_le_mul_left (by linear_combination h + upTo A.coeff x * l) k

theorem upTo_le (d : 0 < δ) : ∀ᶠ x in atTop, upTo A.coeff x ≤ x ^ (1 + δ) := by
  obtain ⟨u, ⟨p, lt⟩, h⟩ := ratio_le A (half_pos d)
  obtain ⟨X, one, h⟩ := (atTop_basis' 1).eventually_iff.1 h
  have all (n : ℕ) : upTo A.coeff ((1 + u) ^ n * X) ≤ ((1 + u) ^ (1 + δ / 2)) ^ n * upTo A.coeff X := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := upTo_nonneg A.coeff ((1 + u) ^ n * X)
      grw [pow_succ' (_ ^ _), mul_assoc, ← ih, ← one_add_mul_self_le_rpow_one_add (by linarith) (by linarith),
        ← h (le_mul_of_one_le_left (zero_le_one.trans one) (one_le_pow₀ (le_add_of_nonneg_right p.le)))]
      refine upTo_mono ((le_div_iff₀ (by linarith)).2 ?_)
      rw [pow_succ]; linarith [show 0 ≤ u ^ 2 * (1 + u) ^ n * X by positivity]
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (half_pos d)).eventually_ge_atTop ((1 + u) ^ (1 + δ / 2) * upTo A.coeff X)] with x l big
  obtain ⟨n, a, b⟩ := exists_nat_pow_near l (lt_add_of_pos_right 1 p)
  refine ((upTo_mono (b.le.trans (le_mul_of_one_le_right (by positivity) one))).trans (all _)).trans ?_
  grw [pow_succ, mul_assoc, big, rpow_pow_comm (by positivity), a, ← rpow_add (by positivity), add_assoc, add_halves]

end SteinbergRankThree.Analysis.Rankin
