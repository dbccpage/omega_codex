import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.LargeValues
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.SubspaceSolutions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Value
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Set Half

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z : Fin 3 → F} {B w ε : ℝ} {A : Addr → ℝ} {M : Set (Mark F K)}

namespace Separate

theorem count_translate (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (a : D) :
    count 𝒜 z w ((fun μ => ⟨μ.shift, fun u => μ.thick (u + addr a), μ.sub⟩) '' M) = count 𝒜 z w M := by
  rw [← count_shift 𝒜 hz hw (.image hM.finite fun μ m => (hM.thick μ m).comp_add _) (site z (matL a)), image_image,
    count_rename 𝒜 (fun μ => μ) fun _ => a, image_id']

theorem readingAt_pull_eq_count_sub_div_mass (p : Pattern K) (hz : LinearIndependent ℚ_[ℓ] z) {β} (b : IsThickness β) (a ζ τ Y) :
    (p.pull 1 (addr a)).readingAtParameter 𝒜 z ζ τ β Y =
    (count 𝒜 z (p.degreeAt τ) (p.problem τ ζ) - count 𝒜 z (p.degreeAt τ) (insert ⟨0, fun u => β (u - addr a), Y⟩ (p.problem τ ζ))) / mass β := by
  rw [← count_translate 𝒜 hz (p.degreeAt_pos τ) (p.isProblem τ ζ) a,
    ← count_translate 𝒜 hz (p.degreeAt_pos τ) ((p.isProblem τ ζ).insert (by simpa only [sub_eq_add_neg] using b.comp_add _)) a]
  simp [reading, Pattern.problem, image_insert_eq, ← range_comp']; rfl

theorem exists_slow_step {f : ℕ → ℝ} {n : ℕ} (h : f n - f 0 < n * ε) : ∃ k < n, f (k + 1) - f k < ε := by
  simpa using Finset.exists_lt_of_sum_lt (s := .range n) (g := fun _ => ε) ((Finset.sum_range_sub f n).trans_lt (by simpa using h))

variable [IsRich K]

theorem exists_dichotomy (a : IsThickness A) (h : Samples B 3 A) : ∃ c > 0, ∀ p : Pattern K, p.degree = 1 → ∀ ε > 0, ∃ s : Finset D, ∃ δ > 0,
    ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (𝒜 : Adic σ F K) {z} (ζ), HasBoundedDistortion z B →
      (∀ a ∈ s, dist ((p.pull 1 (addr a)).valueOver 𝒜 z ζ) (p.valueOver 𝒜 z ζ) < δ) →
        ∃ Y, count 𝒜 z 1 (p.problem 0 ζ) ≤ rk Y * 3 ^ 3 ∧ c * (rk Y - 3 * ε) ≤ count 𝒜 z 3 (insert ⟨ζ, A, Y⟩ (p.problem 1 ζ)) := by
  classical
  obtain ⟨c, c0, fill⟩ := exists_fill (σ := σ) (K := K) B
  refine ⟨c, c0, fun p deg ε e => ?_⟩
  obtain ⟨n, big⟩ := exists_nat_gt (1 / ε)
  have n0 : (0 : ℝ) < n := big.trans' (by positivity)
  obtain ⟨γ, g, eq⟩ : ∃ γ > (0 : ℝ), n * (4 * γ) = 1 := ⟨1 / (4 * n), by positivity, by field_simp⟩
  have thin : ∀ᶠ β in thinThicknessFilter, ∀ u, (p.pull 1 u).IsThin B γ β := (p.eventually_isThin B g).mono fun β h u => by
    simpa using h.pull 1 u (by simpa using h.probe.small)
  obtain ⟨s, fill⟩ := fill _ thin
  obtain ⟨β, b⟩ := thin.exists
  obtain ⟨s', find⟩ := exists_translates_count_insert_eq (σ := σ) (K := K) B 3 (b 0).probe.1 (b 0).probe.pos
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (s'.card + 1)
  refine ⟨s ∪ s', γ * δ, by positivity, fun 𝒜 z ζ hz near => ?_⟩
  have i := hz.indep
  obtain ⟨k, l, slow⟩ := exists_slow_step (f := fun k => rk (p.stepAt 𝒜 z ζ (k * (4 * γ)))) (n := n)
    (lt_of_le_of_lt ((sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans (by simp))) ((div_lt_iff₀ e).1 big))
  have t0 : 0 ≤ k * (4 * γ) := by positivity
  have t1 : (k + 1 : ℕ) * (4 * γ) ≤ 1 := by rw [← eq]; gcongr; exact l
  simp only [Nat.cast_succ, add_one_mul] at slow t1
  generalize k * (4 * γ) = t at slow t0 t1
  obtain ⟨τ, eτ⟩ : ∃ τ, τ = t + 2 * γ := ⟨_, rfl⟩
  have hw := p.degreeAt_pos τ
  have w : p.degreeAt τ ≤ 2 := by rw [Pattern.degreeAt, deg, max_eq_left] <;> linarith
  have P τ := p.isProblem τ ζ
  have st {τ τ'} (l : τ ≤ τ') : Stronger (p.problem τ ζ) (p.problem τ' ζ) :=
    forall_mem_range.2 fun a => ⟨_, ⟨a, rfl⟩, rfl, fun u => le_sup_of_le_left (p.thickAt_anti l a u), le_rfl⟩
  let Y := s'.sup fun a => (p.pull 1 (addr a)).stepAt 𝒜 z ζ (τ + γ)
  have Q τ := (P τ).insert (μ := ⟨ζ, A, Y⟩) a
  have y : exc Y (p.stepAt 𝒜 z ζ (t + 4 * γ)) ≤ s'.card • δ := by
    refine (excess_mono₃ le_rfl (s'.sup_const_le)).trans <| (exc_finsetSup_le_sum ..).trans <| Finset.sum_le_card_nsmul _ _ _ fun a m => ?_
    have := (p.uniform.mul_excess_le₄ ((p.pull 1 (addr a)).hasIntegral 𝒜 i ζ) (p.hasIntegral 𝒜 i ζ) (Pattern.stepAt_mono _ 𝒜 i ζ)
      (p.stepAt_mono 𝒜 i ζ) (s := τ + γ) (by linarith) (by linarith) t1).trans ((excess_le_dist₂ ..).trans (near a (by simp [m])).le)
    rwa [show t + 4 * γ - (τ + γ) = γ by linarith, mul_le_mul_iff_right₀ g] at this
  have same := find 𝒜 (Y := Y) hz hw (by linarith) (P τ) (fun a m => by
    have := (b (addr a)).readingAt_le_excess_stepAt 𝒜 hz ζ (τ := τ) (by linarith) Y
    rw [excess_eq_zero₂.2 (Finset.le_sup (f := fun a => (p.pull 1 (addr a)).stepAt 𝒜 z ζ (τ + γ)) m), readingAt_pull_eq_count_sub_div_mass 𝒜 p i (b 0).probe.1,
      div_le_iff₀ (b 0).mass_pos, zero_mul, sub_nonpos] at this
    exact this.antisymm' (count_insert_le 𝒜 i hw (P τ) (by simpa only [sub_eq_add_neg] using (b 0).probe.1.comp_add _))) ζ A a
  refine ⟨Y, ?_, le_trans (fill 𝒜 hz hw (Q τ) fun a m β b => ?_) ?_⟩
  · grw [count_mono 𝒜 i one_pos (P 0) (deg ▸ p.degree_le_degreeAt τ), count_le_count 𝒜 i hw (P 0) (P τ) (st (by linarith)), ← same,
      (h.mono hz (by linarith)).count_le 𝒜 hz hw (Q τ) (mem_insert ..)]
    gcongr; simp; linarith
  · have x := (p.uniform.mul_excess_le₄ (p.hasIntegral 𝒜 i ζ) ((p.pull 1 (addr a)).hasIntegral 𝒜 i ζ) (p.stepAt_mono 𝒜 i ζ)
      (Pattern.stepAt_mono _ 𝒜 i ζ) (t := τ - γ) t0 (by linarith) (by linarith)).trans
      ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near a (by simp [m])).le))
    rw [show τ - γ - t = γ by linarith, mul_le_mul_iff_right₀ g] at x
    have r := (b (addr a)).excess_stepAt_le_readingAt 𝒜 hz ζ (τ := τ) (by linarith) ⊥
    rw [readingAt_pull_eq_count_sub_div_mass 𝒜 p i (b 0).probe.1, excess_bot₂] at r
    grw [same, count_anti 𝒜 i hw ((Q τ).insert (by simpa only [sub_eq_add_neg] using (b 0).probe.1.comp_add _))
      (insert_subset_insert (subset_insert ..)), ← le_div_iff₀ (b 0).mass_pos, ← r]
    rw [nsmul_eq_mul] at y
    linarith [rk_le_rk_add_excess Y (p.stepAt 𝒜 z ζ (t + 4 * γ)), rk_le_rk_add_excess (p.stepAt 𝒜 z ζ t) ((p.pull 1 (addr a)).stepAt 𝒜 z ζ (τ - γ))]
  refine (count_mono 𝒜 i (by positivity) (Q τ) (by linarith)).trans (count_le_count 𝒜 i three_pos (Q τ) (Q 1) ?_)
  exact forall_mem_insert.2 ⟨⟨_, mem_insert .., rfl, fun _ => le_sup_left, le_rfl⟩,
    fun ν m => (st (by linarith) ν m).imp fun _ => .imp_left (mem_insert_of_mem _)⟩

end Separate

open Separate in
theorem ManySolutions.exists_basic [IsRich K] [AdicAction σ K] {k : SubField K} (h : ManySolutions k.toClass) (pack : k.HasPackings) :
    ∃ p : Pattern K, p.In k.toClass ∧ p.Basic := by
  classical
  obtain ⟨B, dis⟩ := exists_hasBoundedDistortion_region 0
  obtain ⟨C, c, l⟩ := exists_window B 3 one_pos
  obtain ⟨A, ⟨a, -⟩, s⟩ := exists_under one_pos c isOpen_univ (subset_univ _)
  replace s := l A s
  obtain ⟨c, c0, dich⟩ := exists_dichotomy (σ := σ) (K := K) a s
  obtain ⟨c₁, c1, h⟩ := h A a 1 one_pos _ (half_pos c0)
  obtain ⟨n, C, X, t, x, l, far, many⟩ := h (c * c₁ / 300) (by positivity)
  obtain ⟨η, e, loss⟩ : ∃ η > 0, ∑ a, (mass (C a) - mass fun u => C a u - |η|) < c * c₁ / 300 := Eventually.exists_gt <|
    (continuous_finsetSum _ fun a _ => continuous_const.sub ((t a).family.sub continuous_abs abs_nonneg).continuous_mass).continuousAt.eventually_lt
      continuousAt_const (by simp; positivity)
  choose S cs on using fun a => exists_on (X a)
  obtain ⟨u, T, uni, m, ct, d, o⟩ := pack.exists_isUniform (countable_iUnion cs)
  let p : Pattern K := ⟨1, η, one_pos, e, n, fun a u => η⁻¹ * C a u, X, fun a => (t a).const_mul (by positivity), u, uni,
    _, T, countable_iUnion cs, ct, d, fun a => On.mono (on a) (subset_iUnion S a), o⟩
  have th {τ : ℝ} (h : 0 ≤ τ) (a) : p.thickAt τ a = fun u => C a u - η * τ := by ext; simp [Pattern.thickAt, p, mul_sub, e.ne', h]
  obtain ⟨v, δ, d, dich⟩ := dich p rfl (c₁ / 300) (by positivity)
  refine ⟨p, ⟨x, m⟩, 0, exists_vertex, v.image addr, δ, d, fun z r ζ => ?_⟩
  by_contra! near
  obtain ⟨𝕜, has, has'⟩ := ((Coef.eventually_has z).and (eventually_all.2 fun j => Coef.eventually_mem (ζ j))).exists
  have hz : HasBoundedDistortion (lower 𝕜 z.vec) B := fun x => by
    have : (dot (lower 𝕜 z.vec) x : 𝕜.field).1 = dot z.vec x := by simp [dot_apply, lower, fun j => (Hs.isFn_vec j).apply_mem has]
    have h := dis z r x; rwa [← this] at h
  obtain ⟨Y, lo, hi⟩ := dich (adic K 𝕜) (lower 𝕜 ζ) hz fun a m => by
    simpa only [Pattern.value_eq_lower _ has has'] using near _ (Finset.mem_image_of_mem _ m)
  have up := s.count_add_le (adic K 𝕜) hz three_pos ((p.isProblem 1 (lower 𝕜 ζ)).insert (μ := ⟨lower 𝕜 ζ, A, Y⟩) a) (mem_insert ..)
    (C := p.thickAt 1) (X := X) (fun a => .inr ⟨a, rfl⟩) (by
      simp only [th zero_le_one]
      exact fun a u h => (l a u (by linarith)).imp (fun _ => by linarith) fun k b _ => k b (by linarith)) .univ
  have lo : c₁ ≤ rk Y * 3 ^ 3 := (many z 𝕜 has).trans <| le_of_eq_of_le (by
    rw [← count_shift _ hz.indep one_pos (.range t) (lower 𝕜 ζ), ← range_comp']; simp [Pattern.problem, th le_rfl]; rfl) lo
  have : ∑ a, (mass (C a) - mass fun u => C a u - |η|) * exc Y (X a) ≤ c * c₁ / 300 := loss.le.trans' <| Finset.sum_le_sum fun a _ =>
    mul_le_of_le_one_right (sub_nonneg.2 (mass_mono (t a) fun _ => by simp)) ((excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp)))
  simp only [sub_mul, Finset.sum_sub_distrib, abs_of_pos e] at this
  simp only [th zero_le_one, mul_one] at up
  nlinarith [far Y, mul_pos c0 c1, mul_le_mul_of_nonneg_left lo c0.le]

end SteinbergRankThree.Coordinates
