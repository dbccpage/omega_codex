import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.InfinityTypes

noncomputable section
namespace Automorphic.Fourth.Resolve
open NumberField Finset Module GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke Classical
open Abelian (Test Related exists_test exists_expansion)
open FractionalIdeal (spanSingleton)
open Complex (I)
open scoped nonZeroDivisors ContDiff
variable {F : Type} [Field F] [NumberField F] {𝔟 : Ideal (𝓞 F)} {ξ z : Point F} {ν : 𝓞 F}

def Generates (g : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : Point F) : Prop := ∃ γ, IsLog γ z ∧ spanSingleton _ γ = g.1

theorem related : Related (unitLogs F : Set (Point F)) Generates where
  one := ⟨1, by simp [IsLog]⟩
  div := fun ⟨γ, l, g⟩ ⟨δ, l', g'⟩ => ⟨_, l.div l', by rw [Units.val_div_eq_div_val, ← g, ← g', FractionalIdeal.spanSingleton_div_spanSingleton]⟩
  mem := fun ⟨γ, l, g⟩ => (FractionalIdeal.spanSingleton_eq_spanSingleton.1 (FractionalIdeal.spanSingleton_one.trans g.symm)).imp
    fun u e => by simpa [← e, Units.smul_def, Algebra.smul_def] using l

def centre (𝔟 : Ideal (𝓞 F)) : Point F := fun _ => (Real.log 𝔟.absNorm / finrank ℚ F : ℝ)

theorem logs_pos : logs (pos ν) ν = -centre (.span {ν}) + logs 0 ν := by ext; simp [logs, centre, pos, neg_add_eq_sub]

theorem norm_lt_of_cone (h : cone F z ≠ 0) : ‖z‖ < 1 := not_le.1 fun l => h ((cone F).zero_of_le_dist (by rwa [dist_zero_right]))

theorem tsum_generates (n : 𝔟 ≠ ⊥) {Φ : Point F → ℂ} (h : ∀ z, Φ z ≠ 0 → ‖z‖ < 1) :
    HasSum (fun ν => if 𝔟 = .span {ν} then Φ (logs (pos ν) ν) else 0) (∑' z, if Generates (unitOf 𝔟) z then Φ (-centre 𝔟 + z) else 0) := by
  refine (Summable.hasSum_iff (summable_of_ne_finset_zero (s := Family.box F 1 (Real.log 𝔟.absNorm / finrank ℚ F)) fun ν => not_imp_comm.1 fun m => ?_)).2
    (tsum_eq_tsum_of_ne_zero_bij (logs 0 ·.1) ?_ (fun z m => ?_) fun ⟨ν, m⟩ => ?_).symm
  · obtain ⟨rfl, k⟩ := ite_ne_right_iff.1 m
    exact mem_box_logs (by simpa using n) (h _ k).le
  · rintro ⟨μ, a⟩ ⟨ν, b⟩ (e : logs 0 μ = logs 0 ν)
    exact Subtype.ext (RingOfIntegers.ext ((isLog_logs (by simpa [(ite_ne_right_iff.1 a).1] using n)).unique
      (e ▸ isLog_logs (by simpa [(ite_ne_right_iff.1 b).1] using n))))
  · obtain ⟨⟨γ, l, e⟩, m⟩ := ite_ne_right_iff.1 m
    replace e : spanSingleton (𝓞 F)⁰ γ = 𝔟 := by simpa [unitOf, n] using e
    obtain ⟨ν, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 (e.le (FractionalIdeal.mem_spanSingleton_self _ γ))
    obtain rfl := FractionalIdeal.coeIdeal_inj.1 ((FractionalIdeal.coeIdeal_span_singleton ν).trans e)
    obtain rfl : logs 0 ν = z := funext fun v => by
      have := (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm _ v).trans_lt (h _ m))
      simpa [logs] using l.log (v := v) (by simpa [centre] using this)
    exact ⟨⟨ν, by simpa [logs_pos]⟩, rfl⟩
  · obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 m
    have : Generates (unitOf (.span {ν})) (logs 0 ν) := ⟨_, isLog_logs (by simpa using n), by simp [unitOf, n]⟩
    simp [this, logs_pos]

theorem tsum_spread (n : 𝔟 ≠ ⊥) {X β} (s : ∀ 𝔫 ≠ ⊥, β 𝔫 ≠ 0 → 𝔫 ∈ ideals F X) (ξ) : ∑' ν, spread β 𝔟 ν * plane ξ (logs 0 ν) =
    ∑ 𝔫 ∈ ideals F X, β 𝔫 * plane ξ (centre (𝔟 * 𝔫)) *
      ∑' z, if Generates (unitOf (𝔟 * 𝔫)) z then (fun z => cone F z * plane ξ z) (-centre (𝔟 * 𝔫) + z) else 0 := by
  refine ((hasSum_sum fun 𝔫 m => (tsum_generates (Φ := fun z => cone F z * plane ξ z) (mul_ne_zero n (mem_ideals.1 m).1)
    fun z h => norm_lt_of_cone (by simpa using left_ne_zero_of_mul h)).mul_left _).congr_fun fun ν => ?_).tsum_eq
  by_cases! h : ∃ 𝔫 ≠ ⊥, 𝔟 * 𝔫 = .span {ν}
  · obtain ⟨𝔫, z, e⟩ := h
    rw [spread, ite_eq_right (by rintro rfl; simp [n, z] at e), ← e, dilate_mul n, sum_eq_single 𝔫 (by simp +contextual [n])
      fun m => by simp [not_imp_comm.1 (s 𝔫 z) m], ite_eq_left rfl, mul_mul_mul_comm, ← plane_add, e, logs_pos, add_neg_cancel_left]
  rw [sum_eq_zero fun 𝔫 m => by simp [h 𝔫 (mem_ideals.1 m).1], spread, ite_mul, zero_mul, ite_eq_left_iff]
  exact fun z => by rw [dilate_of_not_dvd fun ⟨𝔫, e⟩ => h 𝔫 (by rintro rfl; simp [z] at e) e.symm, zero_mul, zero_mul]

variable (F) in
theorem exists_test_plane (D : ℝ) (N) : ∃ B, ∀ ξ : Point F, ‖ξ‖ ≤ D → Test (Metric.closedBall 0 1) N B fun z => cone F z * plane ξ z := by
  have c : ContDiff ℝ ∞ fun x : Point F × Point F => cone F x.2 * plane x.1 x.2 := by
    have := (cone F).contDiff (n := ⊤)
    have : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    unfold plane; fun_prop
  obtain ⟨B, le⟩ := ((isCompact_closedBall (0 : Point F) D).prod (isCompact_closedBall (0 : Point F) 1)).exists_bound_of_continuousOn
    (continuous_pi fun i : Fin (N + 1) => c.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
  have s (ξ) : tsupport (fun z => cone F z * plane ξ z) ⊆ Metric.closedBall 0 1 :=
    closure_minimal (fun z h => mem_closedBall_zero_iff.2 (norm_lt_of_cone (by simpa using left_ne_zero_of_mul h)).le) Metric.isClosed_closedBall
  refine ⟨|B|, fun ξ l => ⟨c.comp (contDiff_prodMk_right ξ), s ξ, fun z i h => ?_⟩⟩
  by_cases m : z ∈ Metric.closedBall 0 1
  · have := (ContinuousLinearMap.inr ℝ (Point F) (Point F)).iteratedFDeriv_comp_right (c.comp (contDiff_id.add (contDiff_const (c := (ξ, 0))))) z (i := i) (mod_cast le_top)
    simp only [Function.comp_def, id] at this
    rw [iteratedFDeriv_comp_add_right (f := fun x : Point F × Point F => cone F x.2 * plane x.1 x.2)] at this
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] at this
    grw [this, ContinuousMultilinearMap.norm_compContinuousLinearMap_le, ← le_abs_self, ← le (ξ, z) ⟨by simpa, m⟩, ← norm_le_pi_norm _ (⟨i, by omega⟩ : Fin (N + 1)),
      prod_const, ContinuousLinearMap.norm_inr_le_one]; simp
  · simp [not_imp_comm.1 (fun n => s ξ (support_iteratedFDeriv_subset (𝕜 := ℝ) i n)) m]

theorem abs_pitch_le (ξ : Point F) : |pitch ξ| ≤ ‖ξ‖ := by
  grw [pitch, abs_div, Nat.abs_cast, div_le_iff₀' (mod_cast finrank_pos), abs_sum_le_sum_abs, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun v _ => by grw [Complex.abs_re_le_norm, norm_le_pi_norm, ← InfinitePlace.one_le_mult, one_mul]

theorem plane_centre (ξ) : plane ξ (centre 𝔟) = Complex.exp (Real.log 𝔟.absNorm * (pitch ξ * I)) := by
  simp only [plane, centre, Complex.re_mul_ofReal, ← sum_mul, pitch]; congr 1; push_cast; ring

theorem plane_neg : plane ξ (-z) = (plane ξ z)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← plane_add]; simp [plane])

variable (F) in
theorem unramified (D : ℝ) (A : ℕ) : ∃ C, ∀ ξ : Point F, ‖ξ‖ ≤ D → ∀ 𝔟 ≠ ⊥, ∀ {X β}, ∀ M ≥ 0, (∀ 𝔫 ≠ ⊥, β 𝔫 ≠ 0 → 𝔫 ∈ ideals F X) →
    (∀ φ : Hecke F, φ.𝔪 = ⊤ → drift φ = pitch ξ → ‖∑' 𝔫, β 𝔫 * φ.χ 𝔫‖ ≤ M * (1 + ‖typeOf φ.t φ.n‖) ^ A) →
      ‖∑' ν, spread β 𝔟 ν * plane ξ (logs 0 ν)‖ ≤ C * M := by
  obtain ⟨N, C, ex⟩ := exists_expansion (unitLogs F) (isCompact_closedBall 0 1) A
  obtain ⟨B, test⟩ := exists_test_plane F D N
  refine ⟨C * B * (48 + 2 * D) ^ A, fun ξ le 𝔟 n X β M p s h => ?_⟩
  rw [tsum_spread n s, mul_assoc (C * B)]
  refine ex (test ξ le) related _ _ _ _ fun k l e => ?_
  obtain ⟨ζ, small, eq⟩ := exists_plane l
  simp only [eq] at e ⊢
  obtain ⟨t, m, rfl⟩ := exists_type fun z h => (e 1 z ⟨1, h, by simp⟩).symm.trans (by simp)
  obtain ⟨φ, top, rfl, rfl, val⟩ := exists_character top_ne_bot k fun a z _ =>
    (e _ _ ⟨_, isLog_logs z, by simp [unitOf, z]⟩).trans ((isLog_logs z).arch t m).symm
  set τ := pitch ξ - pitch (typeOf φ.t φ.n)
  set ψ := φ * power τ ⊤ top_ne_bot
  have one : ψ.𝔪 = ⊤ := by simp [ψ, top]
  have near : ‖typeOf ψ.t ψ.n‖ ≤ ‖typeOf φ.t φ.n‖ + |τ| * 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => by
    grw [show typeOf ψ.t ψ.n v = typeOf φ.t φ.n v + τ * v.mult by simp [typeOf, ψ, Complex.ext_iff], norm_add_le, norm_le_pi_norm, norm_mul,
      show ‖(v.mult : ℂ)‖ ≤ 2 by unfold InfinitePlace.mult; split <;> simp]; simp
  have abs : |τ| ≤ D + ‖typeOf φ.t φ.n‖ := (abs_sub _ _).trans (add_le_add ((abs_pitch_le _).trans le) (abs_pitch_le _))
  have pos := (norm_nonneg _).trans le
  calc _ = ‖ψ.χ 𝔟 * ∑' 𝔫, β 𝔫 * ψ.χ 𝔫‖ := by
        rw [tsum_eq_sum (s := ideals F X) fun 𝔫 => not_imp_comm.1 fun z => s 𝔫 (by rintro rfl; simp at z) (left_ne_zero_of_mul z), mul_sum]
        refine congrArg _ (sum_congr rfl fun 𝔫 m => ?_)
        have z : 𝔟 * 𝔫 ≠ ⊥ := mul_ne_zero n (mem_ideals.1 m).1
        rw [mul_left_comm, ← map_mul, mul_χ, val _ z (coprime_top _), power_χ, ite_eq_left ⟨z, coprime_top _⟩, plane_neg, plane_centre, plane_centre,
          ← Complex.ofReal_natCast, ofReal_cpow_eq (Automorphic.absNorm_pos z), Complex.ofReal_sub, sub_mul, mul_sub, Complex.exp_sub]; ring
    _ ≤ _ := by
      grw [norm_mul, ψ.norm_le, h ψ one (by
        have : (finrank ℚ F : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
        simp [drift, ψ, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, add_div, this, τ, pitch, typeOf]),
        show 1 + ‖typeOf ψ.t ψ.n‖ ≤ (48 + 2 * D) * (1 + ‖l‖) by linarith [mul_nonneg pos (norm_nonneg l)], mul_pow]; linarith

end Automorphic.Fourth.Resolve
