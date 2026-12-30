import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.FrobeniusConjugates
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods

noncomputable section
namespace RankTwoForms.Arithmetic.Sampling
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Filter Topology MeasureTheory Set

variable [Values] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} [Nonempty Θ.Over] (C : Closure Θ) (Q : RankTwoForms.Square Θ)
  [Q.Crossings] [Q.Kernels] [Q.Functions] [Q.Taylor] [Q.Reciprocity] {b : RayPrime → ℝ} {t : ℕ → ℝ} {Λ γ m : ℝ} {ξ : LogLeg} {K : ℕ}
  {B : ℕ → Set (LogLeg × PrimePlace L)}

theorem exists_reference {𝒲 : Ultrafilter (PrimePlace L)} (le : ↑𝒲 ≤ most Θ.primes) (s : Finset C.Test) (main : ξ.2.2 = 0) {ε : ℝ} {V : Set C.G} (e : 0 < ε)
    (n : V ∈ 𝓝 1) : ∃ (Z : Flow) (N : Cover Θ Z) (π : C.G →ₜ* Z) (Fr : _) (κ : Z), AreClasses N Fr ∧ (∀ g, π g = 1 → g ∈ V) ∧
      ∃ τ : Cls → Z, (∀ c y, N.posn y = (0, 0, -c) → ∃ g, π g = τ c.lift * y) ∧
        ∃ r > 0, Most Θ.primes fun x => ∀ z, IsFrob N x z → ∃ g h, π g * τ x.1.cls = κ * still N z ∧
          ∀ σ, ‖σ - (x.1.leg.log + ξ)‖ < r → ∀ T ∈ s, |T.value Q x σ g h - limUnder 𝒲 fun y => T.value Q y (y.1.leg.log + ξ) 1 1| ≤ ε := by
  obtain ⟨Z, N, π, τ, lie, range, small, real, ignores, cls, val⟩ := Values.out C Q s (half_pos e) n
  obtain ⟨Fr, F⟩ := HasFrobenius.out N lie
  obtain ⟨u, hu⟩ := (N.exists_period.filter_mono (le.trans most_le_likely)).choice
  obtain ⟨κ, (zero : N.posn κ = 0), (lim : Tendsto _ _ _)⟩ := N.isCompact_ker.ultrafilter_le_nhds' (𝒲.map fun y => still N (u y) * (τ y.1.cls)⁻¹)
    (hu.mono fun y h => by simp [h.2, cls, RayPrime.frob])
  obtain ⟨r, p, val⟩ := val (N.leg ξ * κ⁻¹)
  choose! c val using val
  have eq {u} {p : RayPrime} (e : N.posn u = p.frob) : N.leg ξ * κ⁻¹ * u = N.leg (p.leg.log + ξ) * (κ⁻¹ * still N u) := by
    rw [still, e, p.lift_frob, ← leg_neg, ← mul_assoc _ u, ← N.leg_comm (-_), ← mul_assoc (N.leg _), ← N.leg_add, add_neg_cancel_comm, mul_assoc]
  have ref T (m : T ∈ s) : |(limUnder 𝒲 fun y => T.value Q y (y.1.leg.log + ξ) 1 1) - c T| ≤ ε / 2 := by
    obtain ⟨a, m, l⟩ := (isCompact_closedBall (c T) (ε / 2)).ultrafilter_le_nhds' (𝒲.map fun y => T.value Q y (y.1.leg.log + ξ) 1 1) (by
      change ∀ᶠ _ in 𝒲.toFilter, _
      filter_upwards [hu, le (val T m), Metric.tendsto_nhds.1 (lim.const_mul κ⁻¹) r p] with y hu h d
      rw [← dist_mul_right _ _ (τ y.1.cls), ← dist_mul_left (N.leg (y.1.leg.log + ξ)), dist_comm, mul_assoc κ⁻¹ (_ * _)] at d
      exact h _ hu.1 hu.2 _ 1 1 (by simpa [eq hu.2, main] using d))
    rwa [Tendsto.limUnder_eq l]
  obtain ⟨r', p, cont⟩ := Metric.continuous_iff.1 N.continuous_leg 0 r p
  refine ⟨Z, N, π, Fr, κ⁻¹, ⟨F, lie, real, ignores⟩, small, τ, fun c y e => range.ge (by simp [e, cls]), _, lt_min p one_pos, most_iff.2 ?_⟩
  filter_upwards [(eventually_all_finset s).2 val] with x val z ⟨u, per, pos, k, k0, conj⟩
  have at' : N.posn z = x.1.frob := by simp [← conj, pos]
  obtain ⟨g, hg⟩ : ∃ g, π g = κ⁻¹ * still N z * (τ x.1.cls)⁻¹ := range.ge (by simp [zero, at', cls, RayPrime.frob])
  obtain ⟨h, rfl⟩ := range.ge k0
  rw [eq_mul_inv_iff_mul_eq] at hg
  refine ⟨g, h, hg, fun σ near T i => ?_⟩
  rw [lt_min_iff] at near
  have : σ.2.2 = x.1.cls := by simpa [main, sub_eq_zero] using cls_eq_zero ((norm_snd_le _).trans_lt near.2)
  grw [abs_sub_le _ (c T), abs_sub_comm (c T), ref T i, val T i _ per pos σ g h, add_halves]
  rw [conj, eq at', this, mul_assoc, hg, dist_mul_right, ← sub_add_cancel σ (x.1.leg.log + ξ), N.leg_add]
  simpa [leg_zero] using (dist_mul_right _ _ (N.leg (x.1.leg.log + ξ))).trans_lt (cont _ ((dist_zero_right _).trans_lt near.1))

variable {θ : AddChar LogLeg Circle} (phase : Continuous θ) (sq : BoundedSquares b) (no : ¬CorrelatesWithTrace Θ fun p => b p * θ p.leg.log)
  (top : Tendsto t atTop atTop) (big : 0 < Λ)
include phase sq no top big

theorem recurs (pos : 0 < γ) (many : (Λ / γ) ^ 2 < K) (mem : ξ ∈ box)
    (fits : ∃ᶠ M in atTop, ∃ᶠ n in atTop, Fits Θ (gain b Λ) (1 / 9 + 11 * γ) (price Λ) (t n) M (B n) ξ) : C.RecursAtPlaces Q b t Λ (γ / 2) K B ξ := by
  intro 𝒲 le s d F cont one ε e
  obtain ⟨V, n, factor⟩ := exists_factor cont one (by positivity : 0 < γ / 2 / Λ)
  obtain ⟨Z, N, π, Fr, κ, cl, small, τ, onto, r, p, ref⟩ := exists_reference C Q le s (cls_of_mem_box mem) e n
  obtain ⟨f, one, near⟩ := factor π small
  obtain ⟨M, fits, short, h⟩ := (fits.and_eventually ((tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const (lt_min p e)).and (eventually_gt_atTop 0))).exists
  obtain ⟨δ, q, cheap⟩ := exists_pos_mul_lt (by positivity : 0 < γ * (M : ℝ)⁻¹ ^ (datum.d + 1)) (price Λ * Fintype.card RayClass)
  have c := ENNReal.ofReal_pos.2 q
  refine ⟨_, c, (fits.and_eventually (top.eventually (((ref 1).eventually_le_const c).and <| eventually_forall_ge_atTop.2 <| eventually_all.2 fun j : Fin M × _ =>
    cl.exists_places phase sq no ⟨by positivity, M.cast_inv_le_one⟩ pos (f := fun k => f (κ * k)) (by fun_prop) (fun _ => one _) (corner 0 j 0).2.1 big many))).mono ?_⟩
  rintro n ⟨⟨j, fits⟩, rare, k⟩
  have step (t : ℝ) (j : Fin M) : t ≤ t + j / M ∧ t + j / M ≤ t + 1 := (step_subset j).imp_right (le_trans (by simp))
  specialize k _ (step _ j.1).1 j fun c => (windowOn Θ (primesAt (M : ℝ)⁻¹ (corner (t n) j c))).real {x | (corner (t n) j c + ξ, x) ∈ B n} + 2 * δ
  simp only [show ∀ c : RayClass, (t n + j.1 / M, (corner 0 j 0).2.1, c.lift) = corner (t n) j c from fun _ => rfl] at k
  obtain ⟨c, y, cls, k⟩ := k (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith)
  obtain ⟨g₀, lift⟩ := onto c y cls
  refine ⟨corner (t n) j c + ξ, ⟨by constructor <;> dsimp [corner] <;> linarith [mem.1.1, mem.1.2, step (t n) j.1], mem_closedBall_zero_iff.2 <|
    le_of_eq_of_le (congrArg (fun a => ‖((corner 0 j 0).2.1 + ξ.2.1, a)‖) (add_eq_left.2 (cls_of_mem_box mem) : c.lift + _ = _)) <| norm_le_turnSize
      ((norm_add_le_of_le (r₁ := 2⁻¹) ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_le.2 ((step _ (j.2 i)).imp_right (·.trans (by norm_num))))
        (le_of_max_le_left (mem_box.1 mem).2)).trans (by norm_num)) c⟩, fun S few => ?_⟩
  have bound {S} (h : window Θ.primes 1 (t n) S ≤ .ofReal δ) : (windowOn Θ (primesAt (M : ℝ)⁻¹ (corner (t n) j c))).real S ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal q.le ((windowOn_le Θ (primesAt_corner j c) _).trans h)
  have same : (corner (t n) j c).2.2 = c.lift := rfl
  generalize corner (t n) j c = P at *
  replace k {A} (rare : window Θ.primes 1 (t n) A ≤ _) := k (A ∪ S ∪ {x | (P + ξ, x) ∈ B n}) (by
    grw [measureReal_union_le, measureReal_union_le]
    linarith [bound rare, bound few])
  obtain ⟨x, z, far, good⟩ := k rare
  simp only [mem_union, mem_ofPred, not_or, not_not] at good
  choose g a eq val using fun j => (good j).1.1.1 _ (good j).2.2.2
  replace eq j : π (g j * g₀) = κ * (still N (z j) * y) := by
    rw [map_mul, lift, ← mul_assoc, ← mul_assoc, ← eq, (mem_primesAt.1 (good j).2.1).2.2, same]
  have close j : ‖P + ξ - ((x j).1.leg.log + ξ)‖ < min r ε := by rw [add_sub_add_right_eq_sub]; exact (norm_le_of_mem (good j).2.1).trans_lt short
  simp only [lt_min_iff] at close
  refine ⟨x, g, a, g₀, .trans ?_ far, fun j => ⟨?_, (good j).1.1.2, (good j).1.2, (good j).2.2.1, val j _ (close j).1⟩⟩
  · have : ‖(K : ℝ)⁻¹ • ∑ j, b (x j).1 • (F (g j * g₀) - f (π (g j * g₀)))‖ ≤ γ / 2 := by
      have p : (0 : ℝ) < K := (sq_nonneg _).trans_lt many
      grw [norm_smul, norm_sum_le_of_le (n := fun _ => Λ * (γ / 2 / Λ)) _ fun j _ => by
        grw [norm_smul, ← dist_eq_norm', near, Real.norm_eq_abs, (good j).2.2.1]]
      simp [p.ne', mul_div_cancel₀ _ (by positivity : Λ ≠ 0)]
    simp only [smul_sub, Finset.sum_sub_distrib, eq] at this
    linarith [(norm_sub_norm_le _ _).trans this]
  · rw [sub_sub]; exact (close j).2.le

theorem volume_not_recurs_le (lt : 1 / 9 < m) (h : ∀ n, m ≤ ∑ p ∈ primesIn 1 (t n), gain b Λ p) : ∃ γ > 0, ∃ K > 0, ∀ ε > 0, ∃ δ > 0,
    ∀ B : ℕ → Set (LogLeg × PrimePlace L), (∀ᶠ n in atTop, legs Θ 1 (t n) (B n) ≤ δ) → volume {ξ ∈ box | ¬(ξ.1 ∈ Ioo 0 2 ∧ C.RecursAtPlaces Q b t Λ γ K B ξ)} ≤ ε := by
  obtain ⟨γ, pos, gap⟩ := exists_pos_mul_lt (sub_pos.2 lt) 11
  obtain ⟨K, many⟩ := exists_nat_gt ((Λ / γ) ^ 2)
  refine ⟨_, half_pos pos, K, Nat.cast_pos.1 ((sq_nonneg _).trans_lt many), fun ε e => ?_⟩
  obtain ⟨δ, p, k⟩ := exists_fits Θ (R := price Λ) (by unfold price; positivity) (lt_sub_iff_add_lt'.1 gap) (.of_forall h) e
  exact ⟨δ, p, fun B few => (k B few).trans' (measure_mono fun ξ ⟨i, n⟩ => ⟨i, mt (.imp_right (recurs C Q phase sq no top big pos many i)) n⟩)⟩

end RankTwoForms.Arithmetic.Sampling
