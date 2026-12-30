import Gln.GaussianModel.RankTwo.Square.Reciprocity.RandomPlace
import Gln.GaussianModel.RankTwo.Square.Reciprocity.CongruentSections
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lattices Lin.Sub Filter Topology Set Real MeasureTheory
open Planes (Coordinate power)

theorem eventually_small {f : ℝ → ℝ} {c : ℝ} (l : f 0 < c := by (try simp) <;> positivity) (h : Continuous f := by fun_prop) : ∀ᶠ η in 𝓝[>] 0, f η ≤ c :=
  ((h.tendsto 0).eventually_le_const l).filter_mono nhdsWithin_le_nhds

theorem exists_size_mul (m : Member) (r : Leg) : ∃ M > 0, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ g : G, η * log (size g) ≤ 1 → η * log (size (m.g * g * dil r)) ≤ M := by
  have q (g : G) : 0 < log (size g) := one_half_pos.trans_le (Planes.Problem.half_le_log_size g)
  refine ⟨log (size m.g) + 1 + log (size (dil r)), by linarith [q m.g, q (dil r)], fun η ⟨a, b⟩ g l => ?_⟩
  grw [Planes.AtPoint.log_size_mul, Planes.AtPoint.log_size_mul]; nlinarith [q m.g, q (dil r)]

theorem exists_size_point (m : Member) (σ : Cls) : ∃ M > 0, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ g, η * log (size g) ≤ 1 → η * log (size (m.point ⟨g, σ⟩)) ≤ M := 
  exists_size_mul m (m.pointLeg σ)

theorem exists_near_prob : ∃ K > 0, ∀ (g : Anchor) (s t u : Posn), K * ‖u‖ ≤ 1 →
    Planes.Near (size g.g ^ 2 * (4 * K * ‖u‖)) (Planes.AtPoint.prob g s t) (Planes.AtPoint.prob g s (u + t)) := by
  obtain ⟨C, p, le⟩ := dil_le_exp
  refine ⟨C + 5, by positivity, fun g s t x l => ?_⟩
  obtain ⟨u, e, k⟩ := Planes.AtPoint.exists_leg x
  have small : ‖x‖ < 4⁻¹ := by nlinarith [norm_nonneg x]
  specialize k small
  have a : move (dil u) ≤ 4 * (C + 5) * ‖x‖ := by
    have := abs_exp_sub_one_le (x := (C + 5) * ‖x‖)
    rw [abs_of_nonneg (by positivity)] at this
    grw [(le u).2, show C * ‖u‖ ≤ (C + 5) * ‖x‖ by gcongr; simp]; linarith [le_of_abs_le (this l)]
  simpa only [e] using Planes.AtPoint.near_leg g (h := size g.g ^ 2 * (4 * (C + 5) * ‖x‖)) (u := u)
    (by grw [k, ← two_le_size]; nlinarith [norm_nonneg x]) (by grw [move_conj_le, a]) (by linarith) s t

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) (m : Member) (σ : Cls) {c C ε : ℝ}

theorem eventually_dist_fn (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ g : G, η * log (size g) ≤ 1 → ∀ s t, dist s t ≤ exp (-η⁻¹ ^ 2) → dist (Y.fn ⟨g, σ⟩ m s) (Y.fn ⟨g, σ⟩ m t) ≤ ε := by
  obtain ⟨M, -, le⟩ := exists_size_mul m (m.leg 0 / m.leg 1)
  obtain ⟨K, K0, near⟩ := exists_near_prob
  have lim (M : ℝ) : Tendsto (fun H => exp (H * (2 * M + -H))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot))
  filter_upwards [Ioc_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually (((lim M).const_mul (4 * K * Y.C)).eventually_le_const (u := ε ^ 2) (by simp [e])),
    tendsto_inv_nhdsGT_zero.eventually (((lim 0).const_mul K).eventually_le_const (u := 1) (by simp))] with η p l l' g k s t d
  rw [dist_eq_norm] at d
  have n := Y.dist_near (near (m.anchor ⟨g, σ⟩) (posn (m.leg 0).log) (t - m.legRatioPosition) (s - t) (by grw [d]; simpa [sq] using l')).symm
  rw [sub_add_sub_cancel, ← Y.fn_eq, ← Y.fn_eq, m.anchor_g] at n
  have := Y.C_pos; have z := two_pos.trans_le (two_le_size (m.g * g * dil (m.leg 0 / m.leg 1)))
  refine le_of_sq_le_sq ?_ e.le
  grw [n, ← l, d, (log_le_iff_le_exp z).1 ((le_inv_mul_iff₀ p.1).2 (le η p g k)), show η⁻¹ * (2 * M + -η⁻¹) = η⁻¹ * M + η⁻¹ * M + -η⁻¹ ^ 2 by ring, exp_add, exp_add]
  linarith

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [H : Q.HasMembers Y]
include H

theorem eventually_distAt_fn : ∀ᶠ η in 𝓝[>] 0, ∀ g : G, η * log (size g) ≤ 1 → ∀ t, exp (-t) ≤ η ^ 20 → ∀ᶠ s in Posn.atBot,
    primeSum t (fun p => distAt (power W p (η ^ 8)) (Y.fn ⟨g, σ⟩ m s) (Θ.tr p.frob (Y.fn ⟨g, σ⟩ m (s - p.frob)))) ≤ 37 * classDeg * η ^ 3 := by
  obtain ⟨M, -, le⟩ := exists_size_point m σ
  have a := m.pos 0; have b := m.pos 1; have := Y.C_pos
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_small (f := fun η => Y.C * η ^ 2 / m.scale 0) (c := 1),
    eventually_small (f := fun η => 4 * Y.C * (m.scale 0 + m.scale 1) * M * η ^ 5) (c := 1)] with η p l₁ l₂ g k t far
  have pos := p.1
  filter_upwards [Posn.eventually_le_atBot 0, ((H.tendsto_count ⟨g, σ⟩ m).mono_left Posn.atBot_le_cocompact).eventually_le_const (pow_pos pos 6)] with s neg count
  let P : Planes.Problem := .ofPoint (m.anchor ⟨g, σ⟩).g (m.leg 0 * 1) (m.leg 1 * .exp s.lift) (m.anchor ⟨g, σ⟩).sheet
  have := classDeg_pos
  have mod q : Planes.Modulus W (power W q (η ^ 8)) := Planes.modulus_power (by positivity)
  have sum := Y.sum_defect (P := P) (primesIn 1 t) (power W · (η ^ 8)) (Anchor.size_ofPoint _) (fun q _ => mod q)
    fun _ _ _ _ => Planes.power_inf (by positivity) (by positivity)
  have z q : 0 ≤ ddeg (power W q (η ^ 8)) * Y.defect (power W q (η ^ 8)) P := mul_nonneg (by simp; positivity) (Y.defect_nonneg ..)
  have := one_half_pos.trans_le (Planes.Problem.half_le_log_size (m.point ⟨g, σ⟩))
  refine (primeSum_le (a := 4 * η ^ 3) (by positivity) (fun q => mul_nonneg (show 0 ≤ 2 * classDeg / η ^ 11 by positivity) (z q)) fun q _ => ?_).trans ?_
  swap
  · simp only [m.flat_anchor, Leg.coe_mul, m.coe_leg, Leg.coe_exp, Posn.lift_fst, mul_one] at sum
    grw [← Finset.mul_sum, sum, far, neg, (le_inv_mul_iff₀ pos).2 (le η p g k), exp_zero]; field_simp; linarith
  have := log_prime_pos q
  have cong := Planes.Congruent.first (W := W) (g := (m.anchor ⟨g, σ⟩).g) (e := (m.anchor ⟨g, σ⟩).sheet) (p := q) (s := m.leg 0 * 1) (w := m.leg 1 * .exp s.lift) (h := η ^ 8 / m.scale 0) (by positivity)
  rw [show η ^ 8 / m.scale 0 * (m.leg 0 * 1 : Leg) = η ^ 8 by rw [mul_one, m.coe_leg]; field_simp, mul_left_comm q.leg, mul_one q.leg, ← m.problem_ofPoint ⟨g, σ⟩ (s := q.leg)] at cong
  have ex : Y.ex P - Y.ex (m.problem (.ofPoint g q.leg (.exp s.lift) σ)) ≤ Y.count ⟨g, σ⟩ m s := by
    simp only [P, ← m.problem_ofPoint ⟨g, σ⟩]
    rw [Y.ex_ofPoint ⟨g, σ⟩ m q.leg, Planes.Rules.count.eq_1 _ ⟨g, σ⟩ m s]; linarith [Y.count_nonneg ⟨g, σ⟩ m (posn (Leg.exp s.lift).log - posn q.leg.log)]
  have h₁ := Y.dist_congruent (mod q) cong; have h₂ := Y.local_le (mod q) cong
  rw [H.tr_fn_eq (σ := q.frob) (s := q.leg) (w := .exp s.lift) _ _ _ _ rfl ((position_lift s).trans (add_sub_cancel ..).symm), Planes.Rules.fn, Planes.Rules.member,
    Planes.Rules.member, m.problem_ofPoint ⟨g, σ⟩ (s := 1), Planes.divisorDegree_power]
  generalize distAt (L := L) (ι := Unit) _ _ _ = x at h₁ ⊢
  field_simp; linear_combination h₁ + h₂ + ex + count + 2 * η ^ 6 * l₁ + sq_nonneg (x - η ^ 3 / 2) + 3 / 4 * pow_pos pos 6

theorem eventually_drift_fn (e : 0 < ε) : ∀ᶠ h in 𝓝[>] 0, ∀ᶠ η in 𝓝[>] 0, ∀ g : G, η * log (size g) ≤ 1 → ∀ t, exp (-t) ≤ η ^ 20 → ∃ bad : Set Posn, volume bad ≤ .ofReal ε ∧
    ∀ ξ ∈ boxAt 0 1, ξ ∉ bad → primeSum t (fun p => Q.drift (3 * h) (Y.fn ⟨g, σ⟩ m) (ξ + p.frob) + Q.drift (3 * h) (Y.fn ⟨g, σ⟩ m) (ξ - p.frob)) ≤ ε := by
  obtain ⟨M, M0, le⟩ := exists_size_point m σ
  obtain ⟨c, c0, drift⟩ := H.integral_drift
  have := m.pos 1; have := classDeg_pos
  filter_upwards [self_mem_nhdsWithin, eventually_small (f := (3 * ·)) (c := c * (ε ^ 2 / (18 * classDeg)) ^ 2 * m.scale 1)] with h (pos : 0 < h) thin
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_small (f := fun η => M * exp m.skew * η ^ 19) (c := (c * 1 * (ε ^ 2 / (18 * classDeg)) ^ 2) ^ 2)] with η p l g k t far
  have each (s : Posn) (big : t ≤ |s.1|) : ∃ f : Posn → ℝ, IntegrableOn f (boxAt 0 1) ∧ (∀ ξ, Q.drift (3 * h) (Y.fn ⟨g, σ⟩ m) (ξ + s) ≤ f ξ) ∧ ∫ ξ in boxAt 0 1, f ξ ≤ ε ^ 2 / (18 * classDeg) := by
    have := p.1
    obtain ⟨f, c, a, b⟩ := drift ⟨g, σ⟩ m (ε ^ 2 / (18 * classDeg)) (3 * h) 1 s (by positivity) (by positivity) thin one_pos le_rfl <| by
      grw [← l, (le_inv_mul_iff₀ p.1).2 (le η p g k), ← big, sub_eq_add_neg, exp_add, far]; field_simp; rfl
    refine ⟨fun ξ => f (ξ + s), Continuous.integrableOn_boxAt (by fun_prop), fun _ => a _, ?_⟩
    rw [integral_boxAt_add, zero_add]; linarith
  choose! f i a b using each
  have big {p} (m : p ∈ primesIn 1 t) : t ≤ |p.frob.1| ∧ t ≤ |(-p.frob).1| := by simpa using (mem_primesIn.1 m).1.trans (le_abs_self _)
  let F ξ := primeSum t fun p => f p.frob ξ + f (-p.frob) ξ
  have int p (m : p ∈ primesIn 1 t) := ((i _ (big m).1).fun_add (i _ (big m).2)).const_mul (log p / p)
  have bound ξ : primeSum t (fun p => Q.drift (3 * h) (Y.fn ⟨g, σ⟩ m) (ξ + p.frob) + Q.drift (3 * h) (Y.fn ⟨g, σ⟩ m) (ξ - p.frob)) ≤ F ξ :=
    Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (add_le_add (a _ (big m).1 ξ) (by rw [sub_eq_add_neg]; exact a _ (big m).2 ξ)) (weight_pos p).le
  have z := (H.isFn ⟨g, σ⟩ m).drift_nonneg (h := 3 * h) (by positivity)
  refine ⟨{ξ | ε ≤ F ξ} ∩ boxAt 0 1, ?_, fun ξ m n => (bound ξ).trans (le_of_not_ge fun h => n ⟨h, m⟩)⟩
  rw [← Measure.restrict_apply' measurableSet_boxAt, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (f := F) (.of_forall fun ξ =>
    (Finset.sum_nonneg fun p _ => mul_nonneg (weight_pos p).le (add_nonneg (z _) (z _))).trans (bound ξ)) (integrable_finsetSum _ int) ε).trans ?_) e)
  simp only [F, primeSum, integral_finsetSum _ int, integral_const_mul]
  refine (primeSum_le_const (a := 2 * (ε ^ 2 / (18 * classDeg))) (by positivity) fun p m => ?_).trans_eq (by field)
  rw [integral_add (i _ (big m).1) (i _ (big m).2)]; linarith [b _ (big m).1, b _ (big m).2]

theorem eventually_entry (same : ∀ p, Θ.primes.div p = W.primes.div p) (C) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ g : G, η * log (size g) ≤ 1 → ∀ t, exp (-t) ≤ η ^ 20 →
    ∀ (R : Random Q) (F : Q.Factor) (ϖ : Equiv.Perm Site), InWindow Q c C t R.w → R.δ = c * η ^ 8 → R.Λ = η ^ 5 → F.width ∈ Icc (η⁻¹ ^ 2) (2 * η⁻¹ ^ 2) →
      Disjoint (ϖ '' Y.sites) F.sites → R.Entry F (ϖ '' Y.sites) (1 / 2) ε fun s => perm ϖ (Y.fn ⟨g, σ⟩ m s) := by
  obtain ⟨M, M0, le⟩ := exists_size_point m σ
  have a := m.pos 0; have b := m.pos 1; have := Y.C_pos
  let K := 2 * Y.C * (m.scale 0 + m.scale 1) * M
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_distAt_fn Y m σ Q, eventually_small (f := fun η => 2 * (K * η ^ 2 + 37 * C * classDeg * η)) (c := ε),
    eventually_small (f := (K * ·)) (c := ε ^ 2 / 12)] with η p cong l₁ l₂ g k t far R F ϖ w depth low wide d
  have pos := p.1
  have height {s : Posn} {x} (a : 1 ≤ x) (b : exp s.1 ≤ x) : ht (perm ϖ (Y.fn ⟨g, σ⟩ m s)) ≤ K / η * x := by
    grw [ht_perm (X := Y.fn ⟨g, σ⟩ m s) _ (Y.bdl _), Y.ht_fn_le, Planes.Rules.cost, Planes.Rules.cost, (le_inv_mul_iff₀ pos).2 (le η p g k), b]
    simp only [K]; field_simp; nlinarith
  refine ⟨(H.isFn ⟨g, σ⟩ m).perm ϖ, fun _ => On.image (Y.on _) ϖ, d, fun _ => (Emb.rk_eq ..).trans (Y.rk_val _), fun _ => (subbundle_perm_iff ϖ).2 (Y.bdl _), ?_, ?_⟩
  · filter_upwards [Posn.eventually_le_atBot 0, cong g k t far] with s neg cong
    have h := w.reductionRankModulo_le (pow_pos pos 8) (fun _ => Y.fn ⟨g, σ⟩ m s) fun p => Θ.tr p.frob (Y.fn ⟨g, σ⟩ m (s - p.frob))
    simp only [same, ← Planes.power_eq] at h
    simp only [Random.cost, (Θ.tr _).map_perm ϖ ((H.isFn ⟨g, σ⟩ m).mem _), reductionRankModulo_perm, depth, low]
    have := F.width_pos
    grw [h.trans (mul_le_mul_of_nonneg_left cong w.nonneg), height le_rfl (exp_le_one_iff.2 neg), wide.2, ← l₁]; field_simp; rfl
  filter_upwards [Posn.eventually_ge_atTop 0] with s l
  grw [height (one_le_exp l) le_rfl, ← wide.1, ← l₂]; field_simp; rfl

end RankTwoForms.Square.Mirror
