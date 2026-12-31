import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Topology
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PoissonSummation

open NumberField Filter Topology MeasureTheory Set
open LocalHarmonicAnalysis.FlathNumberField (φK ArchimedeanCompletionProduct)

namespace FontaineMazurTheory.Automorphy.Volume

variable {K : Type} [Field K] [NumberField K] {n N : ℕ}

private theorem exists_inverse (hN : 0 < N) : ∃ c : Adele K, N * c = 1 :=
  ⟨φK K (N : K)⁻¹, by rw [← map_natCast (φK K), ← map_mul, mul_inv_cancel₀ (mod_cast hN.ne'), map_one]⟩

private theorem le_norm_iff {c : Adele K} (hc : N * c = 1) (v : Place K) (x : Adele K) :
    ‖at_ v x‖ ≤ ‖(N : v.adicCompletion K)‖ ↔ ‖at_ v (c * x)‖ ≤ 1 := by
  have e : (N : v.adicCompletion K) * at_ v c = 1 := by simpa using congrArg (at_ v) hc
  rw [map_mul, eq_inv_of_mul_eq_one_right e, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one e))]

private theorem norm_le_one_iff (v : Place K) (q : K) : ‖at_ v (φK K q)‖ ≤ 1 ↔ v.valuation K q ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, ← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  rfl

private theorem exists_residue (hN : 0 < N) (x : Adele K) (hx : ∀ v, ‖at_ v x‖ ≤ 1) :
    ∃ a : 𝓞 K, ∀ v, ‖at_ v (φK K a + x)‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  obtain ⟨c, hc⟩ := exists_inverse (K := K) hN
  obtain ⟨q, hq, -⟩ := RankinSelbergTheory.existsUnique_add_mem_DA (c * x)
  have le (v) : ‖at_ v (φK K (N * q) + x)‖ ≤ ‖(N : v.adicCompletion K)‖ := by
    rw [le_norm_iff hc, map_mul (φK K), map_natCast, mul_add, ← mul_assoc, mul_comm c, hc, one_mul]
    exact hq.2 v
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (N * q) fun v => by
    rw [← norm_le_one_iff, ← add_neg_cancel_right (φK K _) x, map_add]
    exact SymplecticTransfer.norm_add_le_of_le_local ((le v).trans (IsUltrametricDist.norm_natCast_le_one ..)) (by simpa using hx v)
  exact ⟨a, by rwa [← ha] at le⟩

variable (K) in
private theorem exists_classes : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∃ (ι : Type) (_ : Finite ι) (f : Adele K → ι), Nat.card ι = N ^ c ∧
    ∀ x y, (∀ v, ‖at_ v x‖ ≤ 1) → (∀ v, ‖at_ v y‖ ≤ 1) → ‖(x - y).1‖ ≤ N → f x = f y →
      (∀ v, ‖at_ v (x - y)‖ ≤ ‖(N : v.adicCompletion K)‖) ∧ N * ‖(x - y).1‖ ≤ 1 := by
  obtain ⟨d, ⟨e⟩⟩ : ∃ d, Nonempty (ArchimedeanCompletionProduct K ≃L[ℝ] Fin d → ℝ) := ⟨_, ⟨(Module.finBasis ℝ (ArchimedeanCompletionProduct K)).equivFunL⟩⟩
  refine ⟨Module.finrank ℤ (𝓞 K) + 5 * d, ?_⟩
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖e.toContinuousLinearMap‖,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖e.symm.toContinuousLinearMap‖] with N two up down
  have two' : (2 : ℝ) ≤ N := mod_cast two
  choose! a ha using exists_residue (K := K) (N := N) (by omega)
  have card : Nat.card ((𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}) × (Fin d → ZMod (N ^ 5))) = N ^ (Module.finrank ℤ (𝓞 K) + 5 * d) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add, pow_mul, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap]
    simp
  refine ⟨_, Nat.finite_of_card_ne_zero (card.trans_ne (by positivity)),
    fun x => (Ideal.Quotient.mk _ (a x), fun i => (⌊N ^ 2 * e x.1 i⌋ : ℤ)), card, fun x y hx hy le eq => ⟨fun v => ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Prod.fst eq).symm)
    have : x - y = φK K (a x) + x + -(φK K (a y) + y) + N * φK K r := by
      have := congrArg (fun t : 𝓞 K => φK K t) hr
      simp only [map_sub, map_mul, map_natCast] at this
      linear_combination this
    rw [this, map_add, map_add, map_neg, map_mul, map_natCast]
    exact SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_add_le_of_le_local (ha x hx v) ((norm_neg _).trans_le (ha y hy v)))
      ((norm_mul_le_of_le le_rfl ((norm_le_one_iff ..).2 (v.valuation_le_one r))).trans_eq (mul_one _))
  have coord (i) : |N ^ 2 * e x.1 i - N ^ 2 * e y.1 i| = N ^ 2 * ‖e (x - y).1 i‖ := by
    simp [← mul_sub]
  have small : ‖e (x - y).1‖ ≤ 1 / N ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [le_div_iff₀' (by positivity), ← coord]
    refine (Int.abs_sub_lt_one_of_floor_eq_floor (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun (congrArg Prod.snd eq) i).symm) ?_))).le
    have far := abs_le.1 ((coord i).trans_le (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans
      (e.toContinuousLinearMap.le_of_opNorm_le_of_le up le)) (by positivity)))
    have : (N : ℝ) ^ 4 + 1 ≤ N ^ 5 := by nlinarith [one_le_pow₀ (n := 4) (one_le_two.trans two')]
    rify
    rw [abs_lt]
    constructor <;> linarith [far.1, far.2, Int.floor_le (N ^ 2 * e x.1 i), Int.lt_floor_add_one (N ^ 2 * e x.1 i),
      Int.floor_le (N ^ 2 * e y.1 i), Int.lt_floor_add_one (N ^ 2 * e y.1 i)]
  have := e.symm.toContinuousLinearMap.le_of_opNorm_le_of_le down small
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at this
  grw [this]
  exact le_of_eq (by field_simp)

variable (K n) in
theorem exists_cover : ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ∃ s : Finset (G K n), s.card ≤ N ^ c ∧
    ∀ g ∈ ball K n N, ∃ y ∈ s, y⁻¹ * g ∈ near K n N := by
  classical
  obtain ⟨c, h⟩ := exists_classes K
  refine ⟨3 * c * n * n, ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) three_ne_zero).eventually h, eventually_ge_atTop 2, eventually_ge_atTop n]
  rintro N ⟨ι, _, f, card, h⟩ two big
  have := Fintype.ofFinite ι
  have two' : (2 : ℝ) ≤ N := mod_cast two
  let φ (g : G K n) (i j : Fin n) := f (N • g.val i j)
  have close {g y} (hg : g ∈ ball K n N) (hy : y ∈ ball K n N) (e : φ g = φ y) :
      (∀ v, finNorm v ((y⁻¹ * g).val - 1) ≤ ‖(N : v.adicCompletion K)‖) ∧ N * displacement (y⁻¹ * g) ≤ 1 := by
    have norm (i j) : ‖(N • g.val i j - N • y.val i j).1‖ = N * ‖((g.val - y.val) i j).1‖ := by
      rw [← smul_sub, Prod.smul_fst, RCLike.norm_nsmul ℝ, nsmul_eq_mul]; rfl
    have entry (i j) := h (N • g.val i j) (N • y.val i j) (hg.1.1 · i j) (hy.1.1 · i j) (by
      have : ‖((g.val - y.val) i j).1‖ ≤ N + N :=
        norm_sub_le_of_le ((le_archNorm ..).trans hg.1.2) ((le_archNorm ..).trans hy.1.2)
      grw [norm, this]; push_cast; linarith [mul_le_mul_of_nonneg_left two' (sq_nonneg (N : ℝ))]) (congrFun₂ e i j)
    have eq : (y⁻¹ * g).val - 1 = (y⁻¹).val * (g.val - y.val) := by rw [mul_sub, y.inv_mul]; rfl
    rw [displacement, eq]
    refine ⟨fun v => ?_, ?_⟩
    · have := finNorm_mul_le (hy.2.1.le v) ((finNorm_le_iff (x := N • g.val - N • y.val) (norm_nonneg _)).2
        fun i j => (entry i j).1 v)
      rw [← smul_sub, smul_mul_smul_comm, finNorm_nsmul, Nat.cast_pow, norm_pow, Nat.cast_mul, norm_mul] at this
      have pos : 0 < ‖(N : v.adicCompletion K)‖ := by
        rw [norm_pos_iff, ← map_natCast (algebraMap K _), map_ne_zero]; exact_mod_cast (by omega)
      exact le_of_mul_le_mul_left (by linarith) (mul_pos pos pos)
    · grw [archNorm_mul_le_of_le hy.2.2 (archNorm_le_mul (c := 1 / N ^ 4) (by positivity) fun i j => by
        have := (entry i j).2
        rw [norm, Nat.cast_pow] at this
        rw [le_div_iff₀ (by positivity)]; linarith), (Nat.cast_le (α := ℝ)).2 big]
      field_simp; linarith
  refine ⟨Finset.univ.image (Function.invFunOn φ (ball K n N)), Finset.card_image_le.trans ?_,
    fun g hg => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ g)), ?_⟩⟩
  · rw [Nat.card_eq_fintype_card] at card
    simp [card, pow_mul]
  obtain ⟨hy, e⟩ := Function.invFunOn_pos (f := φ) ⟨g, hg, rfl⟩
  refine ⟨.of_finNorm (close hg hy e.symm).1 ?_, (close hg hy e.symm).2⟩
  rw [mul_inv_rev, inv_inv]
  exact .of_sub_one (close hy hg e).1

theorem exists_bounds (μ : Measure (G K n)) [μ.IsHaarMeasure] :
    ∃ c : ℕ, ∀ᶠ N : ℕ in atTop, ((N : ℝ) ^ c)⁻¹ ≤ μ.real (near K n N) ∧ μ.real (ball K n N) ≤ N ^ c := by
  obtain ⟨c, h⟩ := exists_cover K n
  have fin {N} (h : 2 ≤ N) : μ (ball K n N) ≠ ⊤ := (isCompact_ball (by omega)).measure_ne_top
  have fin' {N} (h : 2 ≤ N) : μ (near K n N) ≠ ⊤ := measure_ne_top_of_subset (near_subset_ball h h) (fin h)
  have pos : 0 < μ.real (near K n 2) := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds (near_mem_nhds two_pos)).ne' (fin' le_rfl)
  refine ⟨c + 1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop (μ.real (ball K n 2)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (μ.real (near K n 2))⁻¹]
  rintro N ⟨s, card, cover⟩ two up down
  have le : μ.real (ball K n N) ≤ N ^ c * μ.real (near K n N) := by
    have := (measure_mono (μ := μ) (s := ball K n N) fun g hg => by simpa using cover g hg).trans
      (measure_biUnion_finset_le s fun y => (y⁻¹ * ·) ⁻¹' near K n N)
    simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at this
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (fin' two)) this).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_right (mod_cast card) measureReal_nonneg
  rw [pow_succ, mul_inv, inv_mul_le_iff₀ (by positivity)]
  exact ⟨(inv_le_of_inv_le₀ pos down).trans ((measureReal_mono (near_subset_ball le_rfl two) (fin two)).trans le),
    by grw [le, measureReal_mono (near_subset_ball two le_rfl) (fin le_rfl), up]⟩

end FontaineMazurTheory.Automorphy.Volume
