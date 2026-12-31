import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Average

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag Values Sheaf
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {X K K' : L.Sub Unit}
  {y z : L.SubspaceFlag} {a c t B H : ℝ} {v : L.Place}

namespace Values

def defect (B : ℝ) (z : L.SubspaceFlag) (X K : L.Sub Unit) (v : L.Place) (a : ℝ) : ℝ :=
  (response v a z (ind (X ⊔ K)) - z.meanOn (X ⊔ K)) + 2 * B * (rk (X ⊔ K) - shareTo (sheaf X ⊔ sheaf K) v (2 * B * a))

theorem defect_nonneg (q : 0 < B) (p : 0 ≤ a) (bX : Bdl X) (bK : Bdl K) : 0 ≤ defect B z X K v a :=
  add_nonneg (by simpa using pair_le_rampPairing v a z (ind (X ⊔ K))) (mul_nonneg (by positivity) (sub_nonneg.2 (div_le_of_le_mul₀ (by positivity) (by simp)
    (by simpa [bX, bK] using lenTo_le_rk (sheaf X ⊔ sheaf K) v (by positivity : 0 ≤ 2 * B * a)))))

theorem integrable_response_mul_ord (y z : L.SubspaceFlag) (Δ p) : Integrable (fun v => response v (Δ * D.ord p v) y z) (placesOver D p) :=
  .of_bound (measurable_id.response ((measurable_order _).const_mul Δ)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)

theorem integrable_defect (B z X K Δ p) : Integrable (fun v => defect B z X K v (Δ * D.ord p v)) (placesOver D p) :=
  ((integrable_response_mul_ord ..).sub (integrable_const _)).add
    (((integrable_const _).sub (integrable_shareTo _ measurable_id (((measurable_order _).const_mul Δ).const_mul _))).const_mul _)

theorem sum_defect_le (q : 0 < B) (n : z.In (Neutral ·)) (t : Trimmed H X) (hH : 0 ≤ H) (bK : Bdl K) {Δ : Nat.Primes → ℝ} (d : ∀ p, 0 < Δ p) (P : Finset Nat.Primes) :
    ∑ p ∈ P, Δ p * ∫ v, defect B z X K v (Δ p * D.ord p v) ∂placesOver D p ≤ ht K + H * (1 - rk K) := by
  classical
  have A : Avg D (.indicator P fun p _ => Δ p) 1 fun _ => z := ⟨fun p => by by_cases m : p ∈ P <;> simp [m, (d p).le], one_pos, .const z⟩
  have h1 := A.integral_ind_le (Bdl.sup t.1 bK)
  rw [A.const_neutral n, ← pair_ind, pair_smul_left _ _ A.degree_nonneg, pair_ind, ← loads_real_univ (D := D) A.1, ← smul_eq_mul, ← integral_const,
    ← sub_le_iff_le_add', ← integral_sub' (A.integrable _) (integrable_const _),
    integral_loads A.1 (Finsupp.support_indicator_subset ..) ((A.integrable _).sub (integrable_const _)), div_one] at h1
  obtain ⟨J, j, e⟩ := exists_depth D P (fun p => 2 * B * Δ p) fun p _ => by have := d p; positivity
  have h2 := ht_add_le_height j.2 (sheaf X ⊔ sheaf K)
  rw [add_sub_assoc, e, Hom.map_sup, sat_sheaf t.1, sat_sheaf bK, height_sheaf_sup t.1 bK] at h2
  grw [← h1, ← Finset.sum_add_distrib] at h2
  refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun p m => ?_) h2) (by linarith [t.ht_sub_ht_inf_le_mul_exc bK, mul_le_mul_of_nonneg_left (exc_le_one_sub_rk X (le_refl K)) hH])
  have i := integrable_response_mul_ord (D := D) z (ind (X ⊔ K)) (Δ p) p
  have k := integrable_shareTo (μ := placesOver D p) (sheaf X ⊔ sheaf K) measurable_id' (((measurable_order (D.div p)).const_mul (Δ p)).const_mul (2 * B))
  unfold defect
  rw [integral_add (by fun_prop) (by fun_prop), integral_const_mul]
  simp only [markOrder, Finsupp.indicator_of_mem m, Pi.sub_apply, one_mul, mul_assoc]; ring

omit [Sheaves L] [Places L] [Averages L] in
theorem sum_rk_le (y : L.SubspaceFlag) (p : 0 ≤ c) (t) (N : ℕ) : c * ∑ j ∈ .range N, rk (y (t + j * c)) ≤ surplus y (t - c) := by
  suffices c * ∑ j ∈ .range N, rk (y (t + j * c)) ≤ surplus y (t - c) - surplus y (t + N * c - c) by linarith [surplus_nonneg y (t + N * c - c)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show t + (N + 1 : ℕ) * c - c = t + N * c by push_cast; ring]
    linarith [le_surplus_sub y (sub_le_self (t + N * c) p)]

end Values

namespace Curve.IsMark
variable (h : C.IsMark B z) (p : 0 < a) (q : 0 < B)
include h p q

theorem abs_rampPairing_le_sub (l : K ≤ X) : |response v a z (ind K) - response v a z (ind X)| ≤ B * (rk X - rk K) := by
  grw [h.abs_response_sub_response_le p q, Spec.dist_le, GaussianFoundations.dist_of_le l]

theorem abs_response_ind_le (X) : |response v a z (ind X)| ≤ B * rk X := by
  have e : (ind ⊥ : L.SubspaceFlag) = 0 := Flag.ext fun t => by rw [← const_zero, const_apply]; simp [ind_apply]
  simpa [e, rk_bot] using h.abs_rampPairing_le_sub (v := v) p q (bot_le (a := X))

theorem abs_response_sub_sum_le (s : y t = ⊤) (c0 : 0 ≤ c) (N : ℕ) :
    |response v a z y - c * ∑ j ∈ .range N, response v a z (ind (y (t + j * c)))| ≤ B * (c + surplus y (t + N * c)) := by
  obtain ⟨i, e⟩ := integrates_rampPairing v a z y
  simp only [h.2, ite_self, sub_zero] at i e
  have k : |response v a z y - c * ∑ j ∈ .range N, response v a z (ind (y (t + j * c))) - ∫ x in Ioi (t + N * c), response v a z (ind (y x))| ≤
      B * (1 - rk (y (t + N * c))) * c := by
    induction N with
    | zero =>
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by
        rw [top_unique (s.ge.trans (y.antitone (by simpa using n : x ≤ t))), rampPairing_top, h.2]]
      simp [e, s]
    | succ N ih =>
      rw [Finset.sum_range_succ, show t + (N + 1 : ℕ) * c = t + N * c + c by push_cast; ring]
      generalize t + N * c = u at *
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + c) (C := B * (rk (y u) - rk (y (u + c))))
        (f := fun x => response v a z (ind (y x)) - response v a z (ind (y u))) fun x m => by
          rw [uIoc_of_le (by linarith)] at m
          exact (h.abs_rampPairing_le_sub p q (y.antitone m.1.le)).trans (by gcongr; exact m.2)
      rw [intervalIntegral.integral_sub i.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const,
        ← intervalIntegral.integral_Ioi_sub_Ioi' i.integrableOn i.integrableOn, add_sub_cancel_left, abs_of_nonneg c0, Real.norm_eq_abs, smul_eq_mul] at this
      rw [abs_le] at *; constructor <;> linarith
  have := norm_integral_le_of_norm_le ((y.integral_above (t + N * c)).1.const_mul B) (.of_forall fun x => h.abs_response_ind_le (v := v) p q (y x) : ∀ᵐ x ∂_, ‖response v a z (ind (y x))‖ ≤ _)
  rw [integral_const_mul, (y.integral_above _).2, ← surplus, Real.norm_eq_abs] at this
  have : 0 ≤ B * rk (y (t + N * c)) * c := by have := rk_nonneg (y (t + N * c)); positivity
  rw [abs_le] at *; constructor <;> linarith

theorem response_grid_bound (reg : RegularPlace v) (k : On C.sites K') (bK : Bdl K) (cr : ReductionLE v (2 * B * a) K K') (o : y.In (On C.sitesᶜ ·)) (s : y t = ⊤)
    (m : y.mean = 0) (c0 : 0 ≤ c) {N : ℕ} {X : ℕ → L.Sub Unit} (b : ∀ j ∈ Finset.range N, Bdl (X j)) :
    |(1 - rk K) * response v a z y - c * ∑ j ∈ .range N, z.meanOn (X j ⊔ K)| ≤ c * ∑ j ∈ .range N, defect B z (X j) K v a +
      2 * B * c * ∑ j ∈ .range N, exc (X j) (K' ⊔ y (t + j * c)) - B * c * ∑ j ∈ .range N, exc (X j) K +
        2 * B * (N * c) * ((1 - rk K) - (1 - rk K')) + B * (2 * c + surplus y (t + N * c) - t) * (1 - rk K) := by
  have le : rk K ≤ rk K' := by simpa only [Spec.rk_eq] using rk_mono (cr.le reg (by positivity))
  have r := sub_nonneg.2 (rk_le_one K)
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j (mj : j ∈ Finset.range N) =>
    show |(1 - rk K) * response v a z (ind (y (t + j * c))) - z.meanOn (X j ⊔ K)| ≤ defect B z (X j) K v a + 2 * B * exc (X j) (K' ⊔ y (t + j * c)) -
        B * exc (X j) K + 2 * B * (rk K' - rk K) + B * (1 - rk K) * rk (y (t + j * c)) by
      have h1 := h.response_estimate_one_place (X := X j) p q reg k (o (t + j * c)) cr
      have h2 := abs_le.1 (h.abs_response_ind_le (v := v) p q (y (t + j * c)))
      rw [(On.indep_compl k (o _)).rk_sup] at h1
      rw [defect, shareTo, ← reg.rk_imAt (by positivity), mul_div_cancel_left₀ _ (by positivity), imAt_sup, imAt_sheaf _ _ (b j mj), imAt_sheaf _ _ bK,
        exc.eq_1 _ K]
      rw [abs_le] at *
      constructor <;> linarith [mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 le), mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 le), mul_le_mul_of_nonneg_left le q.le]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := abs_le.1 (h.abs_response_sub_sum_le (v := v) p q s c0 N)
  have h3 := sum_rk_le y c0 t N
  rw [surplus_of_le ((lawSupportedIn_Ici_iff.2 s).mono (Ici_subset_Ici.2 (sub_le_self t c0))), m] at h3
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1.1 c0, mul_le_mul_of_nonneg_left h1.2 c0, mul_le_mul_of_nonneg_left h2.1 r,
    mul_le_mul_of_nonneg_left h2.2 r, mul_le_mul_of_nonneg_left h3 (mul_nonneg q.le r)]

end Curve.IsMark
end GaussianFoundations.Motives
