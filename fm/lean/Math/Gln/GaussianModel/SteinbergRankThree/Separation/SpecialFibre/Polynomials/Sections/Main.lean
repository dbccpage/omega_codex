import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Sections.PatternSections
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Generation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Continuity

namespace SteinbergRankThree.Separation
open GaussianFoundations Maass Half Coordinates Filter Topology Real

variable [Datum] {σ : Scale} {K : Lin} [Tensor K]

namespace Sections

theorem eventually_still (p : Pattern K) {ε : ℝ} (e : 0 < ε) : ∀ᶠ v in 𝓝 0, Still p ε v := by
  obtain ⟨β, b⟩ := (p.eventually_isThin 1 (mul_pos two_pos e)).exists
  filter_upwards [(b.probe.continuous.tendsto 0).eventually_const_lt b.probe.pos] with v h a x
  simpa only [sub_zero, mul_div_cancel_left₀ ε two_ne_zero] using b.thick a x v 0 h b.probe.pos

theorem Still.move {p : Pattern K} {ε : ℝ} {x : Addr} {g : Addrˣ} (h : Still p ε (x * g)) (v s) : Still (((p.pull 1 v).scale s s).translate g) ε x :=
  fun a y => show p.thick a ((y * g + 0) * 1 + v) - ε ≤ max (p.thick a (((y + x) * g + 0) * 1 + v)) 0 by
    simpa only [add_zero, mul_one, add_mul, add_right_comm _ v] using h a (y * g + v)

theorem exists_integral (d : D) : ∃ n : ℕ, n ≠ 0 ∧ ∀ j k, ‖matL (n * d) j k‖ ≤ 1 := by
  have (j k : Fin 3) := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const (matL d j k)).norm.eventually_le_const
    (u := 1) (by simp)
  obtain ⟨n, h⟩ := (eventually_all.2 fun j => eventually_all.2 (this j)).exists
  refine ⟨ℓ ^ n, NeZero.ne _, fun j k => ?_⟩
  rw [← nsmul_eq_mul, map_nsmul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]; exact h j k

variable [Complete K] [IsRich K] [AdicAction σ K]

theorem exists_dilate (p : Pattern K) {n : ℕ} (h : n ≠ 0) :
    ∃ q : Pattern K, ∀ v s g z, ((p.pull 1 v).scale s s).coord g z = ((q.pull 1 (n * v)).scale s s).coord g z := by
  let c : Dˣ := .mk0 n (mod_cast h)
  have e : (unitAddr c).1 = n := map_natCast addr n
  refine ⟨p.translate (unitAddr c)⁻¹, fun v s g z => ?_⟩
  have k : unitMat c • z = z := by
    have (i : Fin 3) : z.form (unitMat c i) = n * z.vec i := by
      rw [← z.form_one, ← nsmul_eq_mul, ← map_nsmul]; exact congrArg _ (congrFun ((map_natCast matL n).trans (nsmul_one n).symm) i)
    ext i; simp only [Hs.vec_smul, Hs.factor, this]; simp [z.vec_two, h]
  have : unitAddr c * g = g * unitAddr c := Units.ext (by simp only [Units.val_mul, e, Nat.cast_comm])
  rw [eq_comm, ← Pattern.coord_units _ c, k, this, Pattern.coord_mul]
  congr 1
  rw [Nat.cast_comm, ← e]
  simp only [Pattern.translate, Pattern.pull_scale, Pattern.scale_scale, Pattern.pull_pull]
  simp [-val_unitAddr]

theorem isFunction_coord {𝕜 : Coef} {z : Hs} {y : Fin 3 → 𝕜.field} (e : ∀ j, (y j : Cl) = z.vec j) (T : JetDual (adic K 𝕜)) {p : Pattern K}
    (o : p.In (On (↑T.chart.sites)ᶜ)) {d : D} (hd : ∀ j k, ‖matL d j k‖ ≤ 1) (n : ℕ) [NeZero n] (g h : Addrˣ) (s v) :
    (T.jets (Pattern.indep_of_coe e) g).IsFunction (12 * p.degree * (modulus g)⁻¹ * (exp s / modulus h)) (exp s * p.height * (1 / n / 6))
      {x | Still p (1 / n / 6) (addr d * (x * h)) ∧ Still p (1 / n / 6) (-(addr d * (x * h)))} (2 / n)
      fun u => ((p.pull 1 (addr d * (u * h) + v)).scale s s).coord (g * h) z := by
  convert isFunction_value T (Pattern.indep_of_coe e) g hd (((o.pull 1 v).scale s s).translate (g * h)) n
    (V := {x | Still p (1 / n / 6) (addr d * (x * h)) ∧ Still p (1 / n / 6) (-(addr d * (x * h)))})
    (fun x m => by constructor <;> apply Still.move <;> [simpa [mul_assoc] using m.1; simpa [mul_assoc] using m.2]) using 1
  · simp only [Pattern.translate, Pattern.scale_degree, Pattern.pull_degree, exp_neg, exp_log (modulus_pos _)]
    rw [map_mul]; ring
  · simp [Pattern.translate]
  · ext1 u
    rw [Pattern.coord, Pattern.value_eq _ e (ζ := 0) (ζ' := 0) fun _ => rfl]
    congr 1
    simp only [Pattern.translate, Pattern.pull_scale, Pattern.pull_pull]
    simp [mul_assoc]

end Sections
open Sections

variable [Complete K] [IsRich K] [AdicAction σ K]

variable (K) in
theorem exists_fibres : ∃ (C : ℝ) (l : Gt → Hs → Filter (Jets K)), (∀ g z, IsFibre C (l g z)) ∧ ∀ (p : Coordinates.Pattern K) (d : Dˣ), ∀ η > 0,
    ∃ k > 0, ∃ V ∈ 𝓝 0, ∀ g z (h : Gt) s v, ∀ᶠ 𝒥 in l g z, 𝒥.IsFunction (k * (Real.exp s / modulus h)) (Real.exp s / k) {x | x * h.1.1 ∈ V} η
      fun u => ((p.pull 1 (addr d * (u * h.1.1) + v)).scale s s).coord (g * h : Gt) z := by
  obtain ⟨𝒦, B, c, dom⟩ := CoordinateFunctions.exists_domain
  obtain ⟨C, fib⟩ := exists_isFibre σ K c B
  obtain ⟨b, hb⟩ := c.bddAbove_image (continuous_modulus.inv₀ fun _ => (modulus_pos _).ne').continuousOn
  choose δ m hB using fun (g : Gt) z => dom g g.2 z
  choose 𝕜 y _ e _ using fun g z => Pattern.exists_columns (unitMat (δ g z) • z) 0
  replace fib (g z) := fib (adic K (𝕜 g z)) (Pattern.indep_of_coe (e g z)) (fun x => by
    simpa only [show ‖dot (y g z) x‖ = ‖dot (unitMat (δ g z) • z).vec x‖ from congrArg (norm : Cl → ℝ) (by simp [dot_apply, ← e])] using hB g z x) _ (m g z)
  refine ⟨C, _, fib, fun p d η hη => ?_⟩
  obtain ⟨N, hN, hd⟩ := exists_integral d.1
  obtain ⟨q, hq⟩ := exists_dilate p hN
  obtain ⟨n, n0, hn⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const hη)).exists
  have := NeZero.of_pos n0
  have H := q.height_pos
  obtain ⟨k, k0, k₁, k₂⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (12 * q.degree * b)).and <|
    tendsto_inv_atTop_zero.eventually_le_const (u := q.height * (1 / n / 6)) (by positivity)).exists
  have st (a : Addr) := (continuous_const_mul a).tendsto' 0 0 (mul_zero a) (eventually_still q (ε := 1 / n / 6) (by positivity))
  obtain ⟨S, cS, o⟩ := q.exists_on
  refine ⟨k, k0, _, inter_mem (st (addr (N * d))) (st (-addr (N * d))), fun g z h s v => eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 ((fib g z).fresh cS)] with T t
  have := isFunction_coord (e g z) T (o.mono fun _ o => On.compl o t.symm) hd n (unitAddr (δ g z) * g) h s (N * v)
  have x (u) : addr (N * d) * u + N * v = N * (addr d * u + v) := by simp [mul_add, mul_assoc]
  simp only [mul_assoc (unitAddr _), Pattern.coord_units, x, ← hq] at this
  have hh := modulus_pos h
  have Q := q.degree_pos
  refine this.mono ?_ ?_ (fun u m => by simpa using m) hn
  · grw [← k₁]; gcongr; exact hb ⟨_, m g z, rfl⟩
  · rw [mul_assoc, div_eq_mul_inv _ k]; gcongr

end SteinbergRankThree.Separation
