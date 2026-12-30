import Gln.GaussianModel.RankTwo.Planes.Equivalences
import Gln.GaussianModel.Foundations.Theta.Bubble.BlockMatrixSize
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.SubfieldMatrices
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Real Lattices Finset Filter NumberField IsDedekindDomain mixedEmbedding InfinitePlace Module
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Ideles (pnorm)
open scoped nonZeroDivisors Classical
variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem exists_small_mem : ∃ C, ∀ (I : Ideal (𝓞 K)) (f : InfinitePlace K → ℝ), I ≠ 0 → log I.absNorm + C ≤ ∑ v, v.mult * f v →
    ∃ x ∈ I, x ≠ 0 ∧ ∀ v : InfinitePlace K, v x ≤ exp (f v) := by
  refine ⟨(minkowskiBound K 1).toReal, fun I f n l => ?_⟩
  have p : (0 : ℝ) < I.absNorm := mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 n)
  obtain ⟨_, ⟨x, m, rfl⟩, z, h⟩ := exists_ne_zero_mem_ideal_lt K (FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero n⟩)
    (f := fun v => (exp (f v)).toNNReal) <| calc
      _ = ENNReal.ofReal (I.absNorm * (minkowskiBound K 1).toReal) := by
        rw [ENNReal.ofReal_mul p.le, ENNReal.ofReal_toReal (minkowskiBound_lt_top ..).ne]
        rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_fractionalIdealLatticeBasis]
        simp [FractionalIdeal.coeIdeal_absNorm, mul_assoc]
      _ < ENNReal.ofReal (exp (∑ v, v.mult * f v)) := by
        grw [ENNReal.ofReal_lt_ofReal_iff (exp_pos _), ← l, exp_add, exp_log p, ← add_one_le_exp]; linarith
      _ ≤ _ := by
        grw [convexBodyLT_volume, ← one_le_convexBodyLTFactor, ENNReal.coe_one, one_mul, ENNReal.ofReal_le_coe]
        simp [exp_sum, exp_nat_mul, exp_nonneg]
  exact ⟨x, m, by simpa using z, fun v => by simpa [exp_nonneg] using (h v).le⟩

theorem exists_balanced {b : HeightOneSpectrum (𝓞 K) →₀ ℝ} (p : 0 ≤ b) {f : InfinitePlace K → ℝ} (l : (b.sum fun _ c => c) < ∑ v, v.mult * f v) :
    ∃ n > (0 : ℕ), ∃ x ≠ (0 : K), (∀ 𝔭, Spot.abs (some 𝔭) x ≤ exp (-b 𝔭) ^ n) ∧ ∀ v : InfinitePlace K, v x ≤ exp (f v) ^ n := by
  obtain ⟨C, H⟩ := exists_small_mem K
  obtain ⟨n, o, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l)).eventually_ge_atTop
    (C + ∑ 𝔭 ∈ b.support, log (pnorm 𝔭)))).exists
  have one (𝔭 : HeightOneSpectrum (𝓞 K)) : (1 : ℝ) < pnorm 𝔭 := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  let k 𝔭 := ⌈n * b 𝔭 / log (pnorm 𝔭)⌉₊
  have le 𝔭 : k 𝔭 * log (pnorm 𝔭) ≤ n * b 𝔭 + log (pnorm 𝔭) := by
    have := log_pos (one 𝔭)
    have : 0 ≤ b 𝔭 := p 𝔭
    grw [show (k 𝔭 : ℝ) < _ from Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field)
  obtain ⟨x, m, z, h⟩ := H (∏ 𝔭 ∈ b.support, 𝔭.asIdeal ^ k 𝔭) (fun v => n * f v) (prod_ne_zero_iff.2 fun 𝔭 _ => pow_ne_zero _ 𝔭.ne_bot) (by
    simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
    rw [log_prod fun 𝔭 _ => (pow_pos (one_pos.trans (one 𝔭)) _).ne']
    grw [sum_le_sum fun 𝔭 _ => (log_pow ..).trans_le (le 𝔭)]
    simp only [mul_left_comm _ (n : ℝ), sum_add_distrib, ← mul_sum, Finsupp.sum] at big ⊢
    linarith)
  refine ⟨n, o, x, by simpa, fun 𝔭 => (GaussianFoundations.Theta.Bubble.abs_le_of_valuation (k := -k 𝔭) ?_).trans ?_, by simpa [exp_nat_mul] using h⟩
  · refine (𝔭.valuation_of_algebraMap x).trans_le ((𝔭.intValuation_le_pow_iff_mem x _).2 ?_)
    by_cases i : b 𝔭 = 0; · simp [k, i]
    exact Ideal.le_of_dvd (dvd_prod_of_mem (fun 𝔭 => 𝔭.asIdeal ^ k 𝔭) (Finsupp.mem_support_iff.2 i)) m
  · have := (div_le_iff₀ (log_pos (one 𝔭))).1 (show _ ≤ (k 𝔭 : ℝ) from Nat.le_ceil _)
    simpa [← exp_nat_mul]

theorem isIntegral_of_abs {x : K} (h : ∀ 𝔭, Spot.abs (some 𝔭) x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun 𝔭 =>
    (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).1 (h 𝔭)
  exact y.2

theorem exists_clearing (f : Fld →+* K) (p : HeightOneSpectrum FldInt) (y : K) :
    ∃ d ∉ p.asIdeal, ∀ 𝔭, Motives.Fields.NumberFieldEmbedding.under f 𝔭 ≠ p → Spot.abs (some 𝔭) (f (d : FldInt) * y) ≤ 1 := by
  have int 𝔭 (x : FldInt) : Spot.abs (some 𝔭) (f x) ≤ 1 := abs_int_le 𝔭 (RingOfIntegers.mapRingHom f x)
  have (𝔭 : HeightOneSpectrum (𝓞 K)) : ∃ d ∈ p.asIdeal.primeCompl, Motives.Fields.NumberFieldEmbedding.under f 𝔭 ≠ p → Spot.abs (some 𝔭) (f (d : FldInt) * y) ≤ 1 := by
    by_cases e : Motives.Fields.NumberFieldEmbedding.under f 𝔭 = p; · exact ⟨1, one_mem _, (absurd e ·)⟩
    obtain ⟨d, m, n⟩ := SetLike.not_le_iff_exists.1 fun l => e (HeightOneSpectrum.ext ((Motives.Fields.NumberFieldEmbedding.under f 𝔭).isMaximal.eq_of_le p.2.ne_top l))
    have l : Spot.abs (some 𝔭) (f d) < 1 := (WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).2
      ((𝔭.valuation_lt_one_iff_mem (K := K) (RingOfIntegers.mapRingHom f d)).2 m)
    obtain ⟨k, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg ..) l).mul_const (Spot.abs (some 𝔭) y)).eventually_le_const (u := 1) (by simp)).exists
    exact ⟨d ^ k, pow_mem (show d ∈ p.asIdeal.primeCompl from n) k, fun _ => by simpa [Spot.abs] using l⟩
  choose d m l using this
  let T := (HeightOneSpectrum.Support.finite (𝓞 K) y).toFinset
  refine ⟨∏ 𝔭 ∈ T, d 𝔭, prod_mem (S := p.asIdeal.primeCompl) fun _ _ => m _, fun 𝔭 n => ?_⟩
  by_cases i : 𝔭 ∈ T
  · rw [← prod_erase_mul _ _ i, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, mul_assoc]
    exact (map_mul ..).trans_le ((mul_le_of_le_one_left (apply_nonneg ..) (int ..)).trans (l 𝔭 n))
  · exact (map_mul ..).trans_le ((mul_le_of_le_one_left (apply_nonneg ..) (int ..)).trans
      ((WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).2 (by simpa [T, HeightOneSpectrum.Support] using i)))

theorem Problem.bound_of_height (e : K →+* Qbar) (f : Fld →+* K) (comp : e.comp f = datum.emb) (B : G) {α : K} {s w : Leg} {A : ℝ}
    {b : HeightOneSpectrum (𝓞 K) →₀ ℝ} (o : 0 < A) (b0 : 0 ≤ b) (pole : ∀ 𝔭, Spot.abs (some 𝔭) α ≤ exp (b 𝔭))
    (H : ∀ (𝔭) (p : SplitPrime), Motives.Fields.NumberFieldEmbedding.under f 𝔭 = p.ideal → ∀ k : ℕ, (k : ℝ) ≤ s / w → Spot.abs (some 𝔭) (Ring.choose α k) ≤ exp (k * b 𝔭))
    (l : (b.sum fun _ c => c) + ∑ v : InfinitePlace K, v.mult * log⁺ (v α) < finrank ℚ K * log A) :
    Bound ⟨B, s, w, e α⟩ (s * log (2 + size B * A / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w))) := by
  obtain ⟨n, n0, x, z, fin, inf⟩ := exists_balanced b0 (f := fun v => log A - log⁺ (v α))
    (by simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, sum_mult_eq]; linarith)
  obtain ⟨β, r⟩ := IsAlgClosed.exists_pow_nat_eq (e x) n0
  have int (k : ℕ) (y : K) (h : ∀ 𝔭, Spot.abs (some 𝔭) y ≤ exp (k * b 𝔭)) : IsIntegral ℤ (β ^ k * e y) := by
    refine .of_pow n0 ?_
    rw [mul_pow, pow_right_comm, r, ← map_pow, ← map_pow, ← map_mul]
    refine .map_of_comp_eq (.id ℤ) e (Subsingleton.elim ..) (isIntegral_of_abs fun 𝔭 => ?_)
    simp only [Spot.abs, map_mul, map_pow] at fin h ⊢
    grw [fin, h, pow_right_comm, ← mul_pow, ← exp_nat_mul, ← exp_add]; simp
  refine ⟨β, _, ⟨ne_zero_pow n0.ne' (by simpa [r]), by simpa using int 1 1 fun 𝔭 => by simpa using b0 𝔭, by simpa using int 1 α (by simpa using pole),
    fun I k P u l => ?_⟩, fun σ v _ i => ?_, le_rfl⟩
  · obtain ⟨p, eq⟩ := SplitPrime.exists_ideal_eq (v := ⟨I, Ideal.isPrime_of_irreducible_absNorm P, fun z => P.ne_zero (by simp [z])⟩) P u
    obtain ⟨d, m, h⟩ := exists_clearing f p.ideal (Ring.choose α k)
    refine ⟨d, by rwa [eq] at m, ?_⟩
    convert int k (f d * Ring.choose α k) fun 𝔭 => ?_ using 1
    · simp [intEmb, ← comp, Ring.map_choose, mul_left_comm]
    by_cases c : Motives.Fields.NumberFieldEmbedding.under f 𝔭 = p.ideal
    · exact (map_mul ..).trans_le ((mul_le_of_le_one_left (apply_nonneg ..)
        (abs_int_le 𝔭 (RingOfIntegers.mapRingHom f d))).trans (H 𝔭 p c k l))
    · exact (h 𝔭 c).trans (one_le_exp (mul_nonneg k.cast_nonneg (b0 𝔭)))
  have a : ‖σ β‖ ≤ exp (log A - log⁺ ‖σ (e α)‖) := le_of_pow_le_pow_left₀ n0.ne' (exp_nonneg _) (by rw [← norm_pow, ← map_pow, r]; exact inf (.mk (σ.comp e)))
  rw [posLog_eq_log_max_one (norm_nonneg _), exp_sub, exp_log o, exp_log (by positivity), le_div_iff₀ (by positivity)] at a
  have : ‖B i 0‖ + ‖B i 1‖ ≤ size B := by rw [size_eq]; fin_cases i <;> simp <;> positivity
  grw [← this, ← a, norm_mul, mul_left_comm, norm_add_le, add_mul, norm_mul, Adele.norm_apply_le, Adele.norm_apply_le]
  gcongr
  exacts [le_max_right .., le_mul_of_one_le_right (norm_nonneg _) (le_max_left ..)]

end RankTwoForms.Planes
