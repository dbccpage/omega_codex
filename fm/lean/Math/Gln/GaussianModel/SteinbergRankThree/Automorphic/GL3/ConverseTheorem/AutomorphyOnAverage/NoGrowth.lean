import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.IntervalGrid
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.ApproximateVanishing

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement Filter Set Real Topology Asymptotics

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K : ℕ} {ex : Finset ℕ} {E M : Power k → ℂ} {r T Y : ℝ}

variable (k) in
def thin : AddSubmonoid (Power k → ℂ) where
  carrier := {E | ∀ᶠ δ in 𝓝[>] 0, Summable fun n => ‖E n‖ ^ 2 * exp ((δ - 1) * deg n)}
  zero_mem' := by simp
  add_mem' {E E'} h h' := (h.out.and h'.out).mono fun δ h =>
    ((h.1.add h.2).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun n => by
      grw [Pi.add_apply, norm_add_le, add_sq_le]; apply le_of_eq; ring

theorem mem_thin_iff : E ∈ thin k ↔ ∀ᶠ δ in 𝓝[>] 0, Summable fun n => ‖E n‖ ^ 2 * exp ((δ - 1) * deg n) := .rfl

theorem shift_mem_thin (h : HasMeanSquares F) {τ} (hτ : τ ∈ F.small K Y) {s : ℂ} (hs : 0 < s.re) :
    shift (F.seq τ) s ∈ thin k := by
  obtain ⟨C, hC⟩ := h K
  obtain ⟨Y, hY, hτ⟩ := (hC.and (eventually_small hτ)).exists
  refine mem_of_superset (Ioo_mem_nhdsGT (lt_min one_pos hs)) fun δ ⟨δ0, lt⟩ => ?_
  rw [lt_min_iff] at lt
  refine ((summable_of_sum_le (fun _ => by positivity) (hY τ hτ δ ⟨δ0, lt.1.le⟩)).mul_left 2).of_nonneg_of_le
    (fun _ => by positivity) fun n => ?_
  have : log 2 ≤ log (ResidueFieldSize n.1) := log_le_log two_pos (mod_cast two_le_placeNorm₃ n.1)
  rw [norm_shift, mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add, ← mul_assoc 2, ← mul_assoc 2]
  gcongr ?_ * exp ?_
  · exact le_mul_of_one_le_left (by positivity) (by linarith [log_two_gt_d9])
  · push_cast; nlinarith [deg_pos n]

theorem isBigO_shift (P : F.ImaginaryQuadraticCuspFormHypotheses) {τ} (hτ : F.rank τ ≤ K) {s : ℂ} (hs : 0 ≤ s.re) :
    shift (F.seq τ) s =O[⊤] fun n => exp ((1 / 2 - 1 / (K ^ 2 + 1)) * deg n) :=
  isBigO_top.2 ⟨K, fun n => by
    have := deg_pos n
    grw [norm_shift, ← hs]; simpa using P.norm_seq_le_of_rank hτ n⟩

variable [NeZero K]

theorem Decays.summable_sum_bin_norm_sq_of_decays (h : Decays K ex r E) {δ : ℝ} (δ0 : 0 < δ) (le : δ ≤ r) :
    Summable fun i : ℕ => ∑ n ∈ bin k K ex (i / (4 * K)), ‖E n‖ ^ 2 * exp ((δ - 1) * deg n) := by
  have K0 := four_mul_pos K
  refine ((summable_exp_nat_mul_iff.2 (neg_neg_of_pos (div_pos δ0 K0))).mul_right (exp δ)).of_norm_bounded_eventually_nat ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const K0).eventually h] with i hi
  replace hi := hi (by simpa using left_div K i)
  rw [norm_of_nonneg (by positivity), show i * -(δ / (4 * K)) = -δ * (i / (4 * K)) by ring]
  have x0 : (0 : ℝ) ≤ i / (4 * K) := by positivity
  generalize (i / (4 * K) : ℝ) = x at *
  have := len_nonneg (bin k K ex x) (shift E (1 / 2))
  calc _ ≤ len (bin k K ex x) (shift E (1 / 2)) ^ 2 * exp (δ * (x + 1)) := by
        rw [len_sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_shift, mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
        gcongr _ * exp ?_; norm_num; nlinarith [(deg_mem_of_mem_bin hn).2, bin_width_le K]
    _ ≤ _ := by grw [hi, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; push_cast; nlinarith

theorem Decays.mem_thin (h : Decays K ex r E) (hr : 0 < r)
    (hE : E =O[⊤] fun n => exp ((1 / 2 - 1 / (K ^ 2 + 1)) * deg n)) : E ∈ thin k := by
  obtain ⟨C, hC⟩ := isBigO_top.1 hE
  have a0 : (0 : ℝ) < 1 / (K ^ 2 + 1) := by positivity
  have aj : 1 / (K ^ 2 + 1 : ℝ) * j₀ K = 2 := by simp [j₀]; field_simp
  generalize 1 / (K ^ 2 + 1 : ℝ) = a at *
  refine mem_of_superset (Ioo_mem_nhdsGT (lt_min hr (half_pos a0))) fun δ ⟨δ0, lt⟩ => ?_
  rw [lt_min_iff] at lt
  let f (n : Power k) := ‖E n‖ ^ 2 * exp ((δ - 1) * deg n)
  have f0 (n) : 0 ≤ f n := by positivity
  have high : Summable fun n => if n.2 ≤ j₀ K then 0 else f n := by
    refine ((summable_of_places (Weights.Field.summable_Nm_rpow_neg k one_lt_two) (fun _ => by positivity) (half_pos a0)).mul_left
      (C ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    split_ifs with j
    · positivity
    have : 2 * log (ResidueFieldSize n.1) ≤ a * deg n := by rw [deg_eq, ← aj, mul_assoc]; gcongr; omega
    simp only [f]
    grw [hC, norm_of_nonneg (exp_pos _).le]
    simp only [mul_pow, rpow_def_of_pos (placeNorm_pos₈ _), ← exp_nat_mul, mul_assoc, ← exp_add]
    gcongr _ * exp ?_; push_cast; nlinarith [deg_pos n]
  have low : Summable fun n => if below n.1 ∉ ex ∧ n.2 ≤ j₀ K then f n else 0 := by
    obtain ⟨c, hc⟩ := h.summable_sum_bin_norm_sq_of_decays δ0 lt.1.le
    refine summable_of_sum_le (c := c) (fun _ => by positivity) fun s => ?_
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem fun n => ⌊deg n * (4 * K)⌋₊]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => f0 n).trans
      (sum_le_hasSum _ (fun _ _ => by positivity) hc)
    simp only [Finset.mem_filter] at hn
    rw [← hn.2, natCast_floor_eq_intCast_floor (mul_pos (deg_pos n) (four_mul_pos K)).le]
    exact mem_bin.2 ⟨⟨left_le K _, lt_left K _⟩, hn.1.2⟩
  refine (high.add low).congr_cofinite (((finite_excluded k ex).prod
    ((finite_Iic (j₀ K)).preimage PNat.coe_injective.injOn)).eventually_cofinite_notMem.mono fun n hn => ?_)
  by_cases j : n.2 ≤ j₀ K
  · simp [j, f, show below n.1 ∉ ex from fun e => hn ⟨e, j⟩]
  · simp [j, f]

variable [IsImaginaryQuadratic k] (sq : HasMeanSquares F) (dual : HasDualSums F) (hM : ∀ n, ‖M n‖ ≤ T)
  {Z : Multiset (F.Form × ℂ)} (hZ : ∀ z ∈ Z, z.1 ∈ F.small K Y) (hr : 0 < r)
  (h : Decays K ex r (M - (Z.map fun z => shift (F.seq z.1) z.2).sum))
include sq dual hM hZ hr h

open Classical in
theorem Decays.isBigO {τ} (hτ : τ ∈ F.small K Y) {κ : ℝ} (hκ : κ ∈ Ioo 0 (1 / 2)) :
    (fun ξ : ℝ => (Z.map fun z => if z.1 = τ then Complex.exp (-z.2 * ξ) else 0).sum) =O[atTop] fun ξ => exp (κ * ξ) := by
  obtain ⟨B, B1, hB⟩ := dual K NeZero.one_le
  obtain ⟨A, A1, hA⟩ := sq.len_le K
  obtain ⟨C, hC⟩ := len_bounded K ex hM
  obtain ⟨R, hR⟩ := ((eventually_all_finite Z.finite_toSet).2 fun z _ => eventually_ge_atTop ‖z.2‖).exists
  have pos : 0 < κ / B := div_pos hκ.1 (by positivity)
  refine .of_bound (C + 1 + Z.card * (A * 2)) ?_
  filter_upwards [(tendsto_exp_mul pos).eventually ((hB ex).and (hA.and (eventually_ge_atTop Y))),
    (tendsto_left K).eventually h, eventually_ge_atTop 2, eventually_mul_le_exp pos 1, eventually_mul_le_exp pos (3 * R)]
    with ξ ⟨hB, hA, le⟩ h ξ2 Y1 YR
  have lg : B * log (exp (κ / B * ξ)) = κ * ξ := by rw [log_exp]; field_simp
  have lg0 : 0 ≤ log (exp (κ / B * ξ)) := by rw [log_exp]; positivity
  have pw : exp (κ / B * ξ) ^ B = exp (κ * ξ) := by rw [rpow_def_of_pos (exp_pos _), mul_comm, lg]
  generalize exp (κ / B * ξ) = Y' at *
  have lx : κ * ξ ≤ left K ξ := by nlinarith [le_left K ξ, hκ.2]
  obtain ⟨U, hU⟩ := hB.2.2 (left K ξ) ⟨lg ▸ lx, by linarith [left_le K ξ]⟩
  replace hτ := F.small_mono le_rfl le hτ
  let u : (Power k → ℂ) →+ ℂ := .mk' (fun E => MvPolynomial.eval (shift E (1 / 2)) (lin (bin k K ex (left K ξ)) (U τ ξ)))
    (by simp [shift, add_mul, mul_add, Finset.sum_add_distrib])
  have bd {E c} (h : len (bin k K ex (left K ξ)) (shift E (1 / 2)) ≤ c) : ‖u E‖ ≤ exp (κ * ξ) * c :=
    (norm_eval_lin_le _ _ _).trans (mul_le_mul (pw ▸ hU.norm τ hτ ξ (mem_left K ξ)) h (len_nonneg _ _) (exp_pos _).le)
  have h1 := bd (hC _)
  have h2 := bd ((h (left_left K ξ)).trans (exp_le_one_iff.2 (by nlinarith [le_left K ξ])))
  have h3 : ‖u (Z.map fun z => shift (F.seq z.1) z.2).sum -
      (Z.map fun z => if z.1 = τ then Complex.exp (-z.2 * ξ) else 0).sum‖ ≤ Z.card * (exp (κ * ξ) * A * (2 * 1)) := by
    rw [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_sub]
    grw [norm_multiset_sum_le, Multiset.map_map, Multiset.sum_le_card_nsmul _ (exp (κ * ξ) * A * (2 * 1))
      (Multiset.forall_mem_map_iff.2 fun z hz => ?_), Multiset.card_map, nsmul_eq_mul]
    have hz' := F.small_mono le_rfl le (hZ z hz)
    have R := hR z hz
    have := hU.eval_shift hτ (mem_left K ξ) hz' (s := z.2) (by nlinarith [norm_nonneg z.2])
    rw [add_comm, ← shift_shift, pw] at this
    refine this.trans ?_
    gcongr
    · exact hA ex _ (by nlinarith) _ hz'
    · exact exp_le_one_iff.2 (by nlinarith [(abs_le.1 (Complex.abs_re_le_norm z.2)).1])
  rw [map_sub] at h2
  rw [norm_of_nonneg (exp_pos _).le]
  linarith [(norm_le_insert _ _).trans (add_le_add ((norm_le_insert _ _).trans (add_le_add h1 h2)) h3)]

theorem Decays.re_nonneg {z} (hz : z ∈ Z) : 0 ≤ z.2.re := by
  classical
  rw [← neg_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] 0) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT one_half_pos) fun κ hκ => ?_)
  have := norm_le_of_powers (Z := Z.map fun y => if y.1 = z.1 then Complex.exp (-y.2) else 0) (exp_pos κ)
    (((h.isBigO sq dual hM hZ hr (hZ z hz) hκ).comp_tendsto tendsto_natCast_atTop_atTop).congr'
      ((eventually_ne_atTop 0).mono fun l hl => by simp [hl, ← Complex.exp_nat_mul, mul_comm])
      (.of_forall fun l => by simp [← exp_nat_mul, mul_comm])) (Multiset.mem_map_of_mem _ hz)
  simpa [Complex.norm_exp] using this

theorem Decays.conclude (P : F.ImaginaryQuadraticCuspFormHypotheses) : ∃ l : Multiset F.Form, ∃ δ' > (0 : ℝ),
    Summable fun n => ‖M n - (l.map (F.seq · n)).sum‖ ^ 2 * (size n : ℝ) ^ (δ' - 1) := by
  have re (z) := h.re_nonneg sq dual hM hZ hr (z := z)
  have th := h.mem_thin hr <| .sub (isBigO_top.2 ⟨T, fun n => by
      have : (1 : ℝ) ≤ K := mod_cast NeZero.one_le
      rw [norm_of_nonneg (exp_pos _).le]
      exact (hM n).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hM n)) (one_le_exp
        (mul_nonneg (sub_nonneg.2 (by gcongr; nlinarith)) (deg_pos n).le)))⟩)
    (Multiset.sum_induction (fun E : Power k → ℂ => E =O[⊤] _) _ (fun _ _ => .add) (isBigO_zero _ _)
      (Multiset.forall_mem_map_iff.2 fun z hz => isBigO_shift P (hZ z hz).2.1 (re z hz)))
  obtain ⟨l, hl⟩ := Multiset.sum_induction (fun E => ∃ l : Multiset F.Form, E - (l.map F.seq).sum ∈ thin k)
    (Z.map fun z => shift (F.seq z.1) z.2)
    (fun _ _ ⟨l, h⟩ ⟨l', h'⟩ => ⟨l + l', by simpa [add_sub_add_comm] using add_mem h h'⟩) ⟨0, by simp⟩
    (Multiset.forall_mem_map_iff.2 fun z hz => by
      obtain e | lt := (re z hz).eq_or_lt
      · obtain ⟨σ, -, hσ⟩ := P.exists_twist z.1 z.2.im
        exact ⟨{σ}, by simp [hσ, show z.2.im * Complex.I = z.2 by simp [Complex.ext_iff, ← e]]⟩
      · exact ⟨0, by simpa using shift_mem_thin sq (hZ z hz) lt⟩)
  obtain ⟨δ, sum, δ0⟩ := ((mem_thin_iff.1 (add_mem th hl)).and self_mem_nhdsWithin).exists
  exact ⟨l, δ, δ0, by simpa [size_rpow, Pi.multiset_sum_apply] using sum⟩

end AutomorphicGLn.Converse.Average
