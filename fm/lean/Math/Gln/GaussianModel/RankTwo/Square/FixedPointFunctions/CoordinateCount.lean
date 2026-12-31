import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.RankTwo.Square.Boxes
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.FixedPointSize

noncomputable section
namespace RankTwoForms.Planes.AtPoint
open GaussianFoundations Maass Lattices Filter Topology Real MeasureTheory
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) (g : Anchor) {h ε : ℝ}

theorem exists_leg (t : Posn) : ∃ u : Leg, posn u.log = t ∧ (‖t‖ < 4⁻¹ → ‖u‖ ≤ ‖t‖) := by
  refine ⟨.exp t.lift, position_lift t, fun l => max_le_max le_rfl (max_le_max ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (norm_le_pi_norm _ i)) ?_)⟩
  · have m : t.lift.2.1 i ∈ _ := (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (t.2.1 i)).2
    have e : (t.lift.2.1 i : UnitAddCircle) = t.2.1 i := congrArg (·.2.1 i) (position_lift t)
    exact e ▸ ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (show |t.lift.2.1 i| ≤ _ by grind)).ge
  · exact (norm_eq_zero.2 (show t.2.2.lift = 0 by rw [Posn.cls_eq_zero l]; ext; simp [RayClass.lift])).trans_le (norm_nonneg _)

def prob (s t : Posn) : Problem := .ofPoint g.g (.exp s.lift) (.exp s.lift * .exp t.lift) g.sheet

theorem prob_eq (s t) : prob g s t = .on (g.sheet + (Leg.exp t.lift).cls) (g.g * dil (.exp t.lift)) (.exp s.lift) (.exp s.lift * .exp t.lift) 0 := by
  rw [prob, Problem.ofPoint, mul_div_cancel_left]

theorem near_ofPoint {s w : Leg} {σ t} (a : posn s.log = σ) (b : posn w.log = σ + t) : Near 0 (.ofPoint g.g s w g.sheet) (prob g σ t) :=
  .near_ofPoint_of_position_eq (by simpa [-posn_apply]) (by simpa [-posn_apply])

theorem scale_prob (u : Leg) (s t) : Near 0 ((prob g s t).scale u u) (prob g (posn u.log + s) t) := by
  rw [prob, Problem.scale_ofPoint, div_self', dil_one, mul_one, show (1 : Leg).cls = 0 from rfl, add_zero]
  exact near_ofPoint g (by simp [-posn_apply]) (by simp [-posn_apply, add_assoc])

theorem size_prob (s t) : (prob g s t).Size (2 * (exp s.1 + exp s.1 * exp t.1) * log (size g.flat)) :=
  g.size_ofPoint.mono (by simp [exp_add])

theorem near_leg {u : Leg} (a : ‖u‖ ≤ h) (b : move (g.g * dil u * g.g⁻¹) ≤ h) (o : ‖u‖ < 1) (s t) : Near h (prob g s t) (prob g s (posn u.log + t)) := by
  have z : u.log.2.2 = 0 := funext fun i => Int.abs_lt_one_iff.1 (by
    have := ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans (norm_snd_le u.log))).trans_lt o; rw [Int.norm_eq_abs] at this; exact_mod_cast this)
  have n := near_ofPoint g (s := .exp s.lift) (w := .exp s.lift * (u * .exp t.lift)) (t := posn u.log + t) (position_lift s) (by simp [-posn_apply])
  refine add_zero h ▸ (Near.close (a := 1) (by simpa using (norm_nonneg' _).trans a) a b).trans ?_
  convert n using 1
  simp only [prob_eq, Problem.ofPoint, mul_div_cancel_left]
  ext : 1 <;> simp [dil_mul, mul_assoc, mul_left_comm, Leg.cls, z]

theorem near (k : 0 < h) : ∃ δ > 0, ∀ s t t', dist t t' < δ → Near h (prob g s t) (prob g s t') := by
  obtain ⟨δ, d, l⟩ := Metric.eventually_nhds_iff.1
    ((Continuous.tendsto' (f := fun u => move (g.g * dil u * g.g⁻¹)) (continuous_move.comp ((continuous_dil.const_mul _).mul_const _)) 1 0 (by simp)).eventually_le_const k)
  refine ⟨min δ (min h 4⁻¹), by positivity, fun s t t' n => ?_⟩
  obtain ⟨u, e, le⟩ := exists_leg (t' - t)
  rw [dist_comm, dist_eq_norm, lt_min_iff, lt_min_iff] at n
  specialize le n.2.2
  simpa only [e, sub_add_cancel] using near_leg g (le.trans n.2.1.le) (l (by simpa using le.trans_lt n.1)) (by linarith) s t

theorem congruent (k : 0 < h) (p : RayPrime) (s t) : Congruent W (power W p (h * (exp s.1 * exp t.1))) h (prob g s t) (prob g s (t + p.frob)) := by
  refine ((Congruent.second W g.g p k.le g.sheet).congr .refl (near_ofPoint g (position_lift s) ?_).symm).of_le (by simp [exp_add])
  simp only [Leg.log_mul, map_add, Leg.log_exp, position_lift, RayPrime.frob]; abel

def count (t : Posn) : ℝ := Y.ex (prob g 0 t) - ⨅ t, Y.ex (prob g 0 t)

theorem ex_prob (s t) : Y.ex (prob g s t) = Y.ex (prob g 0 t) := by
  obtain ⟨u, rfl, -⟩ := exists_leg s
  rw [← add_zero (posn _), ← Y.ex_eq (scale_prob ..)]; exact Y.ex_scale_on rfl _

theorem count_nonneg (t) : 0 ≤ count Y g t := sub_nonneg.2 (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ t)

theorem near_mirror (s w) : Near 0 (.ofPoint g.mirror.g w s g.mirror.sheet) (.ofPoint g.g s w g.sheet) := by
  refine Eq.subst (motive := (Near 0 · _)) ?_ (Near.mirrorOn _)
  ext : 1 <;> simp [Anchor.mirror, mul_assoc, dil_mul_fricke, ← dil_inv, Leg.cls, add_comm]

theorem count_mirror (t) : count Y g.mirror (-t) = count Y g t := by
  have e t : Y.ex (prob g.mirror 0 (-t)) = Y.ex (prob g 0 t) := by
    rw [← ex_prob _ _ t, prob, Y.ex_eq (near_mirror ..)]
    exact Y.ex_eq (near_ofPoint g (by simp [-posn_apply]) (by simp [-posn_apply]))
  rw [count, ← neg_surjective.iInf_comp]
  simp only [e, count]

theorem uniformContinuous_count : UniformContinuous (count Y g) := Metric.uniformContinuous_iff.2 fun ε e => by
  obtain ⟨h, k, l⟩ := exists_pos_mul_lt e Y.C
  obtain ⟨δ, d, n⟩ := near g k
  exact ⟨δ, d, fun t t' c => (dist_sub_right ..).trans_lt ((Y.ex_near (n 0 t t' c)).trans_lt l)⟩

@[fun_prop] theorem continuous_count : Continuous (count Y g) := (uniformContinuous_count Y g).continuous

theorem uniformContinuous_val {P : Posn → Problem} (n : ∀ h > 0, ∃ δ > 0, ∀ t t', dist t t' < δ → Near h (P t) (P t')) :
    UniformContinuous fun t => Y.val (P t) := Metric.uniformContinuous_iff.2 fun ε e => by
  obtain ⟨h, k, l⟩ := exists_pos_mul_lt (pow_pos e 2) Y.C
  obtain ⟨δ, d, n⟩ := n h k
  exact ⟨δ, d, fun t t' c => lt_of_pow_lt_pow_left₀ 2 e.le ((Y.dist_near (n t t' c)).trans_lt l)⟩

theorem count_add_le (k : 0 < h) (p : RayPrime) (t) :
    count Y g (t + p.frob) ≤ count Y g t + Y.defect (power W p (h * exp t.1)) (prob g 0 t) + Y.C * h := by
  have := (le_add_of_nonneg_right (Y.defect_nonneg ..)).trans (Y.local_le (modulus_power (by positivity)) (congruent g k p 0 t))
  simp only [Prod.fst_zero, exp_zero, one_mul, count] at this ⊢
  linarith

theorem eventually_defect' {θ} (k : 0 < θ) (e : 0 < ε) (t) : ∀ᶠ p in cofinite, ∀ s, Y.defect (power W p (exp s.1 * θ)) (prob g s t) ≤ ε :=
  (Y.eventually_defect (P := prob g 0 t) k e (.inl rfl)).mono fun p l s => by
    obtain ⟨u, rfl, -⟩ := exists_leg s
    exact (add_zero (posn u.log) ▸ Y.defect_eq (modulus_power (p := p) (mul_pos u.pos k)) (scale_prob g u 0 t)).ge.trans (l u)

theorem eventually_defect (k : 0 < h) (t) : ∀ᶠ p in cofinite, ∀ s, Y.defect (power W p (h * (exp s.1 * exp t.1))) (prob g s t) ≤ Y.C * h := by
  simpa only [mul_left_comm] using eventually_defect' Y g (mul_pos k (exp_pos t.1)) (mul_pos Y.C_pos k) t

theorem eventually_distAt (k : 0 < h) (t) : ∀ᶠ p : RayPrime in cofinite, ∀ s,
    distAt (power W p (h * (exp s.1 * exp t.1))) (Y.val (prob g s t)) (Y.val (prob g s (t + p.frob))) ≤ √(4 * Y.C * h + count Y g t) := by
  refine (eventually_defect Y g k t).mono fun p l s => le_sqrt_of_sq_le ?_
  have m : Modulus W (power W p (h * (exp s.1 * exp t.1))) := modulus_power (by positivity)
  have a := Y.local_le m (congruent g k p s t)
  have b := count_nonneg Y g (t + p.frob)
  simp only [ex_prob Y g s, count] at a b ⊢
  linarith [Y.dist_congruent m (congruent g k p s t), l s]

theorem eventually_count (e : 0 < ε) : ∀ᶠ t in Posn.atTop, count Y g t < ε := by
  have e' : 0 < ε / 4 := by positivity
  obtain ⟨h, k, l⟩ := exists_pos_mul_lt e' Y.C
  obtain ⟨δ, d, n⟩ := Metric.uniformContinuous_iff_le.1 (uniformContinuous_count Y g) _ e'
  obtain ⟨u, low⟩ : ∃ u, count Y g u < ε / 4 := (exists_lt_of_ciInf_lt (lt_add_of_pos_left _ e')).imp fun _ => sub_lt_iff_lt_add.2
  obtain ⟨x, H⟩ := (eventually_near_frob (eventually_defect Y g k u) d).exists
  filter_upwards [Posn.eventually_ge_atTop (x + u.1)] with t far
  obtain ⟨p, a, b⟩ := H (t - u) (le_sub_iff_add_le.2 far)
  specialize a 0
  rw [Prod.fst_zero, exp_zero, one_mul] at a
  linarith [count_add_le Y g k p u, (abs_le.1 (@n t (u + p.frob) (b.trans_eq' (by rw [dist_comm]; simp only [dist_eq_norm]; abel_nf)))).2]

theorem tendsto_count : Tendsto (count Y g) (cocompact Posn) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun t => l.trans_le (count_nonneg ..), fun ε e => ?_⟩
  rw [Posn.cocompact_eq, eventually_sup]
  exact ⟨(Posn.tendsto_neg_atBot.eventually (eventually_count Y _ e)).mono fun t => (count_mirror Y g t).ge.trans_lt, eventually_count Y g e⟩

theorem integral_count_le (k : 0 < h) {t : Posn} (big : classDeg * log (size g.flat) ≤ h ^ 2 * exp t.1) : ∫ σ in boxAt t 1, count Y g σ ≤ 18 * Y.C * h := by
  have c := Y.C_pos
  have deg : (0 : ℝ) < classDeg := mod_cast classDeg_pos
  obtain ⟨b, low⟩ := Posn.eventually_atBot.1
    ((((tendsto_count Y g).mono_left Posn.atBot_le_cocompact).eventually_le_const (mul_pos c k)).and (Posn.eventually_le_atBot 0))
  obtain ⟨a, ⟨S, m, heavy⟩, far⟩ := ((exists_primes zero_le_one).and (eventually_ge_atTop (t.1 + 1 - b))).exists
  let f σ := max (count Y g σ - 2 * Y.C * h) 0
  have cf : Continuous f := by fun_prop
  have f0 σ : 0 ≤ f σ := le_max_right ..
  have i {f : Posn → ℝ} {a b} (c : Continuous f := by fun_prop) : IntegrableOn f (boxAt a b) := c.integrableOn_boxAt
  have sum (u : Posn) (l : u.1 ≤ b) : ∑ p ∈ S, h * exp u.1 * log p * f (u + p.frob) ≤ classDeg * (Y.C * (4 * log (size g.flat))) := by
    have o := mul_pos k (exp_pos u.1)
    rw [← div_le_iff₀' deg, Finset.sum_div]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Y.sum_defect S _ ((size_prob g 0 u).mono ?_) (fun p _ => modulus_power (p := p) o)
      fun p _ q _ => power_inf o.le o.le)
    · rw [divisorDegree_power, mul_div_right_comm]; gcongr
      exact max_le (by linarith [count_add_le Y g k p u, (low u l).1]) (Y.defect_nonneg ..)
    · rw [Prod.fst_zero, exp_zero]; nlinarith [log_nonneg (one_le_two.trans (two_le_size g.flat)), exp_le_one_iff.2 (low u l).2]
  have wide := boxAt_eq (ξ := (t.1 - a - 3, 0)) (ℓ := 4) (by simp)
  have each p (s : p ∈ S) : log p / p * (h * exp t.1 * ∫ σ in boxAt t 1, f σ) ≤ ∫ u in boxAt (t.1 - a - 3, 0) 4, h * exp u.1 * log p * f (u + p.frob) := by
    obtain ⟨_, _⟩ := m p s
    refine le_trans ?_ (setIntegral_mono_set (s := boxAt (t - p.frob) 1) i (.of_forall fun u => by positivity) (.of_forall fun u l => ?_))
    · refine le_trans (le_of_eq ?_) (setIntegral_mono_on (f := fun u => h * exp (t.1 - log p) * log p * f (u + p.frob)) i i measurableSet_boxAt
        fun u l => by gcongr; exact l.1.1.le)
      simp only [integral_const_mul, integral_boxAt_add, sub_add_cancel, exp_sub, exp_log (prime_pos p)]; ring
    · obtain ⟨x, y, -⟩ := mem_boxAt.1 l
      simp only [Prod.fst_sub, p.frob_fst, sideOf_one] at x y
      exact wide.ge ⟨by linarith, by linarith⟩
  have key := (Finset.sum_le_sum each).trans <| (integral_finsetSum _ fun _ _ => i).ge.trans <|
    setIntegral_mono_on i i measurableSet_boxAt fun u l => sum u (by linarith [(wide.le l).2])
  have p : 0 ≤ ∫ σ in boxAt t 1, f σ := integral_nonneg f0
  grw [← Finset.sum_mul, ← heavy, integral_boxAt_const zero_le_four] at key
  have : ∫ σ in boxAt t 1, f σ ≤ 16 * Y.C * h := le_of_mul_le_mul_left (by linear_combination key + 16 * Y.C * big) (mul_pos k (exp_pos t.1))
  refine (setIntegral_mono (g := fun σ => f σ + 2 * Y.C * h) i i fun _ => sub_le_iff_le_add.1 (le_max_left ..)).trans ?_
  rw [integral_add i i, integral_boxAt_const zero_le_one]; linarith

theorem integral_count (k : 0 < h) {t : Posn} (big : classDeg * max (log (size g.flat)) (log (size g.mirror.flat)) ≤ h ^ 2 * exp (|t.1| - 1)) :
    ∫ σ in boxAt t 1, count Y g σ ≤ 18 * Y.C * h := by
  rw [mul_max_of_nonneg _ _ (by positivity), max_le_iff] at big
  obtain l | l := le_total 0 t.1
  · exact integral_count_le Y g k (big.1.trans (by rw [abs_of_nonneg l]; gcongr; linarith))
  · refine le_trans (le_of_eq ?_) (integral_count_le Y g.mirror k (t := -t - (1, 0)) (by simpa [abs_of_nonpos l] using big.2))
    rw [← (Measure.measurePreserving_neg (volume : Measure Posn)).setIntegral_preimage_emb measurableEmbedding_neg]
    congr 1
    · exact congrArg _ (Set.ext fun σ => neg_mem_boxAt.trans (by rw [sideOf_one]))
    · ext σ; simpa using (count_mirror Y g (-σ)).symm

end RankTwoForms.Planes.AtPoint
