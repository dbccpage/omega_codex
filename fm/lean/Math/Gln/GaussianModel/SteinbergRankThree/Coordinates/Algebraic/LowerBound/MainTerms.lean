import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.JetDepth
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LowerBound.PeakFunctions

noncomputable section

namespace SteinbergRankThree.Coordinates.Lower
open Filter Topology GaussianFoundations Maass Half Lam Real Theta
open scoped NNReal

variable [Datum] {σ : Scale}

theorem tendsto_card {η v : ℝ} (e : 0 < η) (p : 0 < v) (m : ℕ) :
    Tendsto (fun i : σ => (Fintype.card (Jet Hs (expo η i) × Idx (fun _ => m) v i) / σ.N i ^ Fintype.card (Var AffineLeaf) : ℝ)) σ.𝒰
      (𝓝 (η ^ 2 / 2 * (v * ℓ ^ (3 * m)) ^ 3)) := by
  have c := (tendsto_nat_ceil_mul_div_atTop (a := v * ℓ ^ (3 * m)) (by positivity)).comp σ.tendsto_cast
  convert (Lam.tendsto_card_jet (P := Hs) (tendsto_exponent_div e.le) e).mul (c.pow 3) using 2
  · simp [unitDeg, mul_right_comm, ← mul_assoc]; ring
  · simp

variable (σ) in
theorem exists_functions (J : Type) (ρ : ℕ) : ∃ V ∈ 𝓝 (1 : G), ∃ η₀ > 0, ∀ s > 0, ∀ (g : G), ∀ z ∈ region Hs ρ, ∀ η ∈ Set.Ioc 0 (s * η₀),
    ∀ {v w : ℝ}, 0 < v → v < w → ∀ H M : ℝ, ∀ᶠ m in atTop, ∃ (𝕜 : Coef) (F : _) (Θ Θ' : AffineLeaf → ℝ), 𝕜.Has z ∧
      (∃ C, ∀ y, -C ≤ Θ y) ∧ (∃ C, ∀ y, -C ≤ Θ' y) ∧ (∀ t, ∃ R, ∀ y ∉ region AffineLeaf R, t ≤ Θ y) ∧
      (∀ {A : J → Addr → ℝ} {S : Finset D} (t : J → D → ℝ),
        (∀ a j, matL j ∈ matricesWithRowsInSubgroup m → 0 < A a (addr j) → j ∈ S ∧ A a (addr j) ≤ H ∧ A a (addr j) < t a j) →
        Controls F (loweredWeight s w Θ') (fun a (j : S) i f => boxPoly (expo η i) (expo (t a j) i) z fun y => f (slide (matL j.1) y)) (thinJetTests σ z η m v A) M) ∧
      (∀ R, ∀ᶠ i in σ.𝒰, ∀ u, F i u ∈ Sec 𝕜 (region AffineLeaf R) (loweredWeight s w Θ i)) ∧
      ∀ a : Aff, (a.lin = 1 → matL a.shift ∉ matricesWithRowsInSubgroup m) → g⁻¹ * Γ.toG a.lin * g ∈ V → ∀ y, Θ' y ≤ Θ (a • y) := by
  classical
  obtain ⟨V, nV, η₀, pη₀, r₀, pr₀, peak⟩ := exists_peak σ ρ
  refine ⟨V, nV, η₀, pη₀, fun s ps g z reg η thin v w pv lt H M => ?_⟩
  obtain ⟨C, peak⟩ := peak s ps g z reg η thin
  have small (c : ℝ≥0) : ∀ᶠ r in 𝓝[>] 0, r * c < 1 :=
    nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_lt_const one_pos)
  have := one_lt_ell
  obtain ⟨r, l, pr, le⟩ := ((small (height ((z, 0) : AffineLeaf))).and (Ioc_mem_nhdsGT (a := r₀ ⊓ ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹) (by positivity))).exists
  obtain ⟨c₁, low⟩ := (IsCount.expo (σ := σ) s).size_le_pow (canon_pos z)
  obtain ⟨c₂, high⟩ := (isMetric_weight (σ := σ) s w).le ρ (1, 0)
  set E := log ℓ * c₂ + M + (1 - log ℓ * c₁) - (2 * η + H) * log r with eE
  obtain ⟨r', l', pr' : 0 < r', 𝕜₀, U, h, P, far⟩ := ((small (height z)).and (eventually_mem_nhdsWithin.and (peak (E + 1)))).exists
  obtain ⟨𝕜, ge, has⟩ := ((eventually_ge_atTop 𝕜₀).and (Coef.eventually_has z)).exists
  filter_upwards [exists_cutoff σ pv lt (E - 2 * η * log r' + C + 1) ρ] with m ⟨χ, Ψ, X⟩
  have fn (i) : IsFn 𝕜 fun y : AffineLeaf => U i y.1 * χ i y := (((P.isFn i).mono ge).comp isFn_fst).mul ((X.isFn i).mono bot_le)
  have bot (y : AffineLeaf) : -(C + 1) ≤ h y.1 + Ψ y - 1 := by linarith [P.low y.1, X.nonneg y]
  refine ⟨𝕜, fun i u y => U i y.1 * χ i y * basic z m u y, fun y => h y.1 + Ψ y - 1,
    fun x => if ∃ a ∈ matricesWithRowsInSubgroup m, ∃ y ∈ disc z r', ∃ ζ, ‖ζ‖₊ ≤ 1 ∧ slide a (y, ζ) = x then E - 2 * η * log r' else -(C + 1), has, ⟨_, bot⟩,
    ⟨-((E - 2 * η * log r') ⊓ -(C + 1)), fun y => (neg_neg _).trans_le (inf_le_ite ..)⟩, fun t => ?_,
    fun t => controls (C := 1 - log ℓ * c₁) fn thin.1 pr l pr' l' ?_ ?_, fun R => ?_, fun a out mem x => ?_⟩
  · obtain ⟨R, a⟩ := P.decay (t + 1)
    obtain ⟨B, b⟩ := X.decay R (t + C + 1)
    obtain ⟨R', k, big⟩ := ((eventually_ge_atTop R).and ((tendsto_pow_atTop_atTop_of_one_lt (mod_cast this : (1 : ℝ) < ℓ)).eventually_ge_atTop B)).exists
    refine ⟨R', fun y n => ?_⟩
    by_cases i : y.1 ∈ region Hs R
    · linarith [P.low y.1, b y i (big.trans (le_of_not_ge fun l => n (mem_region_aff.2 ⟨region_mono k i, mod_cast l⟩)))]
    · linarith [a _ i, X.nonneg y]
  · filter_upwards [P.near, X.near, low] with i p x low a mem
    obtain ⟨ge, eq⟩ := x z reg a mem
    simp only [slide, add_zero, norm_mul, p z mem_disc_self]
    refine ⟨?_, fun y d => by rw [eq y (disc_mono (le_inf_iff.1 le).2 d), p y.1 fun v => (d (.inl v)).trans (le_inf_iff.1 le).1]⟩
    grw [← ge, ← NNReal.coe_pow, ← low, size_eq_exp, ← exp_add]; exact le_of_eq (by ring_nf)
  · filter_upwards [high, eventually_exponent_lt_mul (by linarith [thin.1]) (lt_two_mul_self thin.1)] with i high k a mem y d ζ n
    rw [loweredWeight, ite_eq_left ⟨a, mem, y, d, ζ, n, rfl⟩, weight_slide]
    grw [high (y, ζ) (mem_region_aff.2 ⟨disc_subset_region reg l' d, n.trans (one_le_pow₀ (mod_cast this.le))⟩)]
    rw [NNReal.coe_mul, size_div_log, size_eq_exp, ← rpow_natCast, rpow_def_of_pos (x := r') pr', ← exp_add, ← exp_add, exp_le_exp, eE]
    nlinarith [log_nonpos (x := r') r'.2 (radius_lt_one l').le]
  · filter_upwards [P.le, X.le R] with i p x u
    refine ⟨(fn i).mul (isFn_basic has m u), fun y k => ?_⟩
    rw [← NNReal.coe_le_coe, coe_reducedWeight, coe_nnnorm]; beta_reduce
    grw [basic, mul_mul_mul_comm, norm_mul, p, x y k, mul_assoc, ← exp_add]; exact le_of_eq (by ring_nf)
  · beta_reduce; split; swap; exact bot _
    obtain ⟨b, c, y, d, ζ, n, rfl⟩ := ‹∃ a ∈ matricesWithRowsInSubgroup m, _›
    by_cases e : a.lin = 1
    · rw [← a.ofLin_mul_ofShift, e, map_one, one_mul, ofShift_smul, slide_slide]
      have : _ ≤ Ψ (slide (matL a.shift + b) (y, ζ)) :=
        X.far (y, ζ) (disc_subset_region reg l' d) n _ fun k => out e ((add_mem_cancel_right c).1 k)
      linarith [P.low (slide (matL a.shift + b) (y, ζ)).1]
    · linarith [show _ ≤ h (a • slide b (y, ζ)).1 from far _ e mem y d, X.nonneg (a • slide b (y, ζ))]

end SteinbergRankThree.Coordinates.Lower
