import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.AdmissibleFunctions
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic
import Gln.GaussianModel.RankTwo.Points.Levels.LegCube

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lattices Planes Square Filter Topology MeasureTheory Set Real

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) (g : G) (m : Member) {s t : Posn} {r : Leg} {ε η : ℝ}

theorem log_size_mul (g h : G) : log (size (g * h)) ≤ log (size g) + log (size h) :=
  (log_le_log (size_pos _) (size_mul_le ..)).trans_eq (log_mul (size_pos _).ne' (size_pos _).ne')

theorem dist_val_le {B v : G} {s w a b : Leg} {e h} (x : ‖a‖ ≤ h) (y : ‖b‖ ≤ h) (z : move v ≤ h) :
    dist (Y.val (.on e (v * B) (a * s) (b * w) 0)) (Y.val (.on e B s w 0)) ≤ √(Y.C * h) :=
  le_sqrt_of_sq_le (Y.dist_near (Near.close (P := .on e B s w 0) x y z).symm)

theorem fn_apply (t : Leg) : Y.fn g m (posn t.log) = Y.val (.on t.cls (m.g * (g * dil t)) (m.leg 0) (m.leg 1 * t) 0) := by
  rw [Y.fn_position]; simp [Rules.member, Member.problem]

theorem equicontinuous_fn : Equicontinuous fun t (g : G) => Y.fn g m t := fun g =>
  Metric.equicontinuousAt_of_continuity_modulus (fun h => √(Y.C * move (m.g * h * (m.g * g)⁻¹)))
    (((continuous_move.comp' ((continuous_const_mul m.g).mul_const _)).const_mul Y.C).sqrt.tendsto' _ _ (by rw [mul_inv_cancel]; simp)) _ <|
    .of_forall fun h t => by
      obtain ⟨t, rfl, -⟩ := AtPoint.exists_leg t
      simp only [fn_apply]
      simpa [mul_assoc, dist_comm] using dist_val_le Y (B := m.g * (g * dil t)) (v := m.g * h * (m.g * g)⁻¹) (a := 1) (b := 1) (s := m.leg 0)
        (w := m.leg 1 * t) (by simp [move_nonneg]) (by simp [move_nonneg]) le_rfl

theorem exists_small_leg (l : ‖t‖ < 4⁻¹) : ∃ u : Leg, posn u.log = t ∧ ‖u‖ ≤ ‖t‖ ∧ u.cls = 0 := (AtPoint.exists_leg t).imp fun u h =>
  ⟨h.1, h.2 l, funext fun i => Int.abs_lt_one_iff.1 <| by
    have : ‖u.cls i‖ ≤ ‖u‖ := (norm_le_pi_norm ..).trans ((norm_snd_le u.log.2).trans (norm_snd_le u.log))
    rw [Int.norm_eq_abs] at this; rify; linarith [h.2 l]⟩

theorem dist_fn_leg (l : ‖s - t‖ ≤ ε) (o : ε < 4⁻¹) : dist (Y.fn g m s) (Y.fn g m t) ≤ √(Y.C * (size (m.g * g) ^ 2 * (dilConst * ε))) := by
  obtain ⟨⟨u, e, k, z⟩, t, rfl, -⟩ := And.intro (exists_small_leg (l.trans_lt o)) (AtPoint.exists_leg t)
  replace l := k.trans l; replace o : ε ≤ 1 := by linarith
  have n := (norm_nonneg' _).trans l; have := dilConst_pos
  rw [← eq_sub_iff_add_eq.1 e, ← map_add, ← Leg.log_mul, fn_apply, fn_apply]
  simpa [mul_assoc, dil_mul, mul_left_comm u, z] using dist_val_le Y (B := m.g * (g * dil t)) (v := m.g * g * dil u * (m.g * g)⁻¹) (a := 1) (b := u)
    (h := size (m.g * g) ^ 2 * (dilConst * ε)) (s := m.leg 0) (w := m.leg 1 * t) (by rw [norm_one']; positivity) (by grw [← two_le_size, ← one_le_dilConst]; linarith)
    (by grw [move_conj_le, move_le_dilConst (l.trans o), l])

theorem dist_fn_scale (l : ‖r‖ ≤ ε) (t) : dist (Y.fn g (m * .ofLegs r 1) t) (Y.fn g m t) ≤ √(Y.C * ε) := by
  have n := (norm_nonneg' _).trans l
  obtain ⟨t, rfl, -⟩ := AtPoint.exists_leg t
  simp only [fn_apply]
  simpa [mul_comm r] using dist_val_le Y (B := m.g * (g * dil t)) (v := 1) (b := 1) (s := m.leg 0) (w := m.leg 1 * t) l (by simpa) (by simpa)

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Pointwise] [Q.Taylor] [M : Q.HasMembers Y]

theorem exists_dilations (e : 0 < ε) (n : 0 < η) : ∃ ℓ ∈ Ioc (0 : ℝ) 1, ∀ᶠ h in atTop, ∀ (g : G) (t : Posn), log (size g) ≤ 2 * h → h ^ 2 ≤ exp t.1 →
    volume {σ ∈ legCube ℓ | ¬Ready Q (h ^ 2) (ε + 4 * ε) t (Y.fn ↑(g * dil (mainLeg σ)) m)} ≤ .ofReal (η * ℓ ^ (datum.d + 1)) := by
  obtain ⟨⟨C, c, drift⟩, D, d, count⟩ := And.intro M.drift_le M.integral_count
  have small {f : ℝ → ℝ} {ε} (e : 0 < ε) (c : Continuous f := by fun_prop) (z : f 0 = 0 := by simp) := (c.tendsto' 0 0 z).eventually_le_const e
  obtain ⟨ℓ, p, one, a, b⟩ := ((eventually_le_nhds one_pos).and ((small (f := fun x => √(Y.C * x)) e (.sqrt (by fun_prop))).and
    (small (f := fun x => C * √(x + x)) e (.const_mul (.sqrt (by fun_prop)) _)))).exists_gt
  have inv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  obtain ⟨v, o, hv⟩ : ∃ v, 0 < v / 2 ∧ η * ℓ ^ (datum.d + 1) / Fintype.card RayClass = v := ⟨_, by positivity, rfl⟩
  refine ⟨ℓ, ⟨p, one⟩, ?_⟩
  filter_upwards [eventually_ge_atTop 7, eventually_ge_atTop (log (size m.g)), eventually_ge_atTop (log (size m.g) + log (size (dil (m.pointLeg 0)))),
    eventually_all.2 fun i => eventually_ge_atTop (6 * Y.C * m.scale i), inv.eventually (small (f := (· ^ 2)) e), inv.eventually (small (f := (· ^ 2)) o),
    inv.eventually (small (f := (· ^ 2 / m.scale 1)) p), tendsto_exp_neg_atTop_nhds_zero.eventually (small (f := fun x => √(Y.C * (dilConst * x))) e),
    inv.eventually (small (f := fun x => D * √(3 * exp m.skew * x)) (mul_pos p o))] with h big h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ g t low far
  rw [inv_pow] at h₄ h₅ h₆
  have pos : 0 < h := by linarith
  have := Y.one_le
  have point : log (size (m.point g)) ≤ 3 * h := by grw [Member.point, log_size_mul, log_size_mul]; linarith
  have cost i : Y.cost g m i ≤ h ^ 2 := by have := m.pos i; grw [Rules.cost, point]; nlinarith only [h₃ i, pos]
  have cont : Continuous fun σ => Y.count g m (σ + t) := (M.uniformContinuous g m).2.continuous.comp (by fun_prop)
  have markov : volume.restrict (boxAt 0 1) {σ | ℓ ≤ Y.count g m (σ + t)} ≤ .ofReal (v / 2) := by
    rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ p)
    grw [mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => Y.count_nonneg ..) cont.integrableOn_boxAt, integral_boxAt_add (Y.count g m),
      zero_add, count, ← h₈, point, ← le_abs_self, exp_sub, ← far]
    exact le_of_eq (by congr 2; field_simp)
  rw [Measure.restrict_congr_set (boxAt_ae_eq le_rfl), Measure.restrict_apply' (measurable_fst measurableSet_Icc)] at markov
  have most := Pointwise.most (M.isFn g m) ((M.memberBoundedAtBothEndsCost g m).mono (cost 0) (cost 1)) (by simp; nlinarith only [big])
  replace most := (measure_union_le _ _).trans (add_le_add (most.trans (ENNReal.ofReal_le_ofReal h₅)) markov)
  rw [← ENNReal.ofReal_add o.le o.le, add_halves, ← hv] at most
  refine (measure_mono ?_).trans (volume_preimage_position_le most)
  rintro σ ⟨s, bad⟩
  have s' := legCube_mono one s
  refine ⟨by_contra fun k => bad ?_, s'⟩
  have k₁ := not_not.1 fun x => k (.inl ⟨⟨s'.1.1, s'.2.1⟩, x⟩)
  have k₂ : Y.count g m (posn (mainLeg σ).log + t) ≤ ℓ := le_of_not_ge fun x => k (.inr ⟨x, s'.1.1, s'.2.1.trans_eq (zero_add _).symm⟩)
  have eq : scale Θ (-posn (mainLeg σ).log) 0 (Y.fn g m) = Y.fn ↑(g * dil (mainLeg σ)) (m * .ofLegs (mainLeg (-σ)) 1) := by
    simpa [-posn_apply, mainLeg_neg] using HasMembers.scale_fn Y g m Q (mainLeg (-σ)) 1
  refine Ready.near (A := scale Θ (-posn (mainLeg σ).log) 0 (Y.fn g m)) ⟨Pointwise.mono k₁ h₄, fun x y _ l => ?_, ?_⟩ (by positivity) (M.isFn ..).toTop fun x => ?_
  · simp only [scale]
    grw [(Θ.tr _).dist_eq ((M.isFn g m).mem _) ((M.isFn g m).mem _), dist_fn_leg Y g m (ε := exp (-h ^ 2)) (by simpa [-posn_apply]) 
      (by rw [exp_neg]; gcongr; nlinarith only [big, add_one_le_exp (h ^ 2)]), ← h₇]
    gcongr √(_ * ?_)
    have := dilConst_pos
    rw [← exp_log (size_pos (m.g * g)), mul_left_comm, sq, ← exp_add, ← exp_add]; gcongr _ * exp ?_; nlinarith only [log_size_mul m.g g, big, h₁, low]
  · grw [eq, drift _ _ _ _ (by positivity), ← b]
    gcongr _ * √(?_ + ?_); simpa
    refine le_of_eq_of_le ?_ k₂
    simp only [Y.count_eq, Member.anchor]; congr 1
    · simp [mul_assoc, ← dil_mul, mainLeg_neg, ← mul_div_assoc]
    · simp [Member.legRatioPosition, mainLeg_neg, -posn_apply]; abel
  exact eq ▸ (dist_fn_scale Y _ m (norm_exp_neg_le s) x).trans a

theorem exists_open {H : ℝ} (o : 0 < H) (e : 0 < ε) :
    ∃ O : Set G, IsOpen O ∧ (∀ g ∈ O, Ready Q H (ε + 4 * ε + 4 * ε) t (Y.fn g m)) ∧ ∀ g : G, Ready Q H (ε + 4 * ε) t (Y.fn g m) → g ∈ O := by
  refine ⟨interior {g : G | Ready Q H (ε + 4 * ε + 4 * ε) t (Y.fn g m)}, isOpen_interior, fun _ h => (interior_subset h :), fun g r => mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [Metric.equicontinuousAt_iff_right.1 (equicontinuous_fn Y m g) ε e] with h d using r.near o (M.isFn h m).toTop fun t => (d t).le

theorem volume_le_of_paths {B : Set G} {u : MainLog → G} {ℓ : ℝ} (S : Set G) (c : Continuous u) (m : MeasurableSet B) (p : 0 < ℓ)
    (h : ∀ g, ∀ σ ∈ legCube ℓ, g * u σ ∈ B → volume ({σ | g * u σ ∈ B} ∩ legCube ℓ) ≤ .ofReal (η * ℓ ^ (datum.d + 1))) :
    volume {g ∈ B | ∀ σ ∈ legCube ℓ, g * (u σ)⁻¹ ∈ S} ≤ .ofReal η * volume S := by
  have v := volume_legCube p.le
  replace p := pow_pos p (datum.d + 1)
  generalize ℓ ^ (datum.d + 1) = a at *
  have meas : MeasurableSet ((fun x : MainLog × G => x.2 * u x.1) ⁻¹' B) := m.preimage (Continuous.measurable (by fun_prop))
  have each g : volume.restrict (legCube ℓ) {σ | g * u σ ∈ B} ≤ .ofReal (η * a) := by
    rw [Measure.restrict_apply' measurableSet_legCube]
    obtain z | ⟨σ, x, y⟩ := ({σ | g * u σ ∈ B} ∩ legCube ℓ).eq_empty_or_nonempty; exacts [by simp [z], h g σ y x]
  obtain ⟨σ, mem, mean⟩ := exists_le_setLAverage (μ := volume) (s := legCube ℓ) (by simpa [v]) (by simp [v]) (measurable_measure_prodMk_left (ν := volume.restrict S) meas).aemeasurable
  rw [setLAverage_eq, ← Measure.prod_apply meas, Measure.prod_apply_symm meas] at mean
  replace mean := mean.trans (ENNReal.div_le_div_right (lintegral_mono each) _)
  rw [setLIntegral_const, ENNReal.ofReal_mul' p.le, v, mul_right_comm, ENNReal.mul_div_cancel_right (by simpa) (by simp)] at mean
  rw [← measure_preimage_mul_right volume (u σ)]
  exact (measure_mono fun g h => by exact ⟨h.1, by simpa using h.2 σ mem⟩).trans ((Measure.le_restrict_apply ..).trans mean)

variable {I P ι : Type} [Finite ι] {l : Filter I} {H t : I → ℝ}

def Blurred (l : Filter I) (H : I → ℝ) (μ : I → Measure G) (γ : G) : Prop := ∀ ε > 0, ∃ C > 0, ∀ᶠ i in l, ∃ (c : ENNReal) (S : Set G), μ i ≤ c • volume ∧
  c * volume S ≤ .ofReal C ∧ μ i {g | log (size g) ≤ H i ∧ ∀ σ : Leg, ‖σ‖ ≤ 1 → g * (γ * dil σ * γ⁻¹) ∈ S}ᶜ ≤ .ofReal ε

theorem Blurred.admissible {μ γ} (k : Blurred l H μ γ) (b : Beyond l (H · ^ 2) t) : Admissible Q l (H · ^ 2) t μ fun g : G => Y.fn ↑(g * γ) m := by
  refine ⟨fun _ => (M.isFn ..).toTop, fun g U u => ((continuous_mul_const γ).tendsto g).eventually (equicontinuous_fn Y m _ U u), fun ε e => ?_⟩
  obtain ⟨C, pos, k⟩ := k _ (half_pos e)
  obtain ⟨ℓ, ⟨p, one⟩, h⟩ := exists_dilations Y m Q (ε := ε / 9) (η := ε / 2 / C) (by positivity) (by positivity)
  have big := (tendsto_sqrt_atTop.comp b.tendsto).congr fun i => sqrt_sq_eq_abs (H i)
  filter_upwards [k, big.eventually h, big.eventually_ge_atTop (log (size γ) + log dilConst), b.pow_le 1, b.tendsto.eventually_gt_atTop 0] with i ⟨c, S, le, mass, most⟩ h large far o s late
  rw [sq_abs] at h
  obtain ⟨O, op, sub, sup⟩ := exists_open Y m Q (ε := ε / 9) (t := s) o (by positivity)
  have inv σ : dil (mainLeg (-σ)) = (dil (mainLeg σ))⁻¹ := by rw [mainLeg_neg, dil_inv]
  have small {σ} (m : σ ∈ legCube ℓ) := (norm_exp_neg_le m).trans one
  have meas : MeasurableSet {g : G | log (size g) ≤ H i} := measurableSet_le continuous_size.measurable.log measurable_const
  replace meas := meas.inter (op.preimage (continuous_mul_const γ)).measurableSet.compl
  have key := volume_le_of_paths (B := {g | log (size g) ≤ H i} ∩ (· * γ) ⁻¹' Oᶜ) (u := fun σ => γ * dil (mainLeg σ) * γ⁻¹) (η := ε / 2 / C) S
    (((continuous_dil.comp' continuous_mainLeg).const_mul γ).mul_const γ⁻¹) meas p fun g σ x z => by
      refine (measure_mono ?_).trans (h (g * γ) s ?_ (by grw [← pow_one (H i ^ 2), far, late]))
      · exact fun σ x => ⟨x.2, fun r => x.1.2 (by simpa [mul_assoc] using sup _ r)⟩
      rw [show g * γ = g * (γ * dil (mainLeg σ) * γ⁻¹) * γ * dil (mainLeg (-σ)) by simp [mul_assoc, inv]]
      grw [log_size_mul, log_size_mul, z.1.out, log_le_log (size_pos _) (size_le_dilConst (small x))]; linarith only [le_abs_self (H i), large]
  rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add most ((le _).trans ((mul_le_mul_right key c).trans ?_))))
  · exact fun g n => not_or_of_imp fun x => ⟨⟨x.1, fun h => n ((sub _ h).mono (by linarith only))⟩, fun σ m => by simpa [inv, mul_assoc] using x.2 _ (small m)⟩
  grw [mul_left_comm, mass, ← ENNReal.ofReal_mul' pos.le, div_mul_cancel₀ _ pos.ne']

omit M in
variable {Q} in
theorem Admissible.fixed [Q.Rationals] [TopologicalSpace P] [MeasurableSpace P] {μ : I → Measure P} {A : Posn → L.Sub ι} (b : Beyond l H t) (a : Q.IsFn₂ A) :
    Admissible Q l H t μ fun _ => A := by
  refine ⟨fun _ => a.toTop, fun _ => Metric.equicontinuousAt_iff_right.2 (by simp_all), fun ε e => ?_⟩
  obtain ⟨u, B, sized, near⟩ := (((Rationals.out (Q := Q) le_top (tendsto_id (x := atTop))).fixed le_top le_rfl a.toTop).near (ε / 5) (by positivity)).exists
  obtain ⟨δ, d, slow⟩ := a.uniform e
  obtain ⟨t₀, slow⟩ := Posn.eventually_atTop.1 (Posn.atTop_le_cocompact slow)
  filter_upwards [b.tendsto.eventually (Pointwise.fixed a e), b.tendsto.eventually_ge_atTop (exp t₀),
    (tendsto_exp_neg_atTop_nhds_zero.comp b.tendsto).eventually_le_const d, b.tendsto.eventually_ge_atTop (exp (ε / 5 * u)), b.tendsto_leg.eventually_ge_atTop u,
    b.tendsto_leg.eventually_ge_atTop (ε / 5 * u)] with i span far small big x y s late
  have p := (exp_pos _).trans_le big
  suffices Ready Q (H i) ε s A by simp [this]
  refine ⟨span, fun s t a b => slow t (exp_le_exp.1 (far.trans a)) s (b.trans small), ?_⟩
  grw [drift_near sized.isFn a.toTop (inv_pos.2 p) fun σ k => (dist_comm ..).trans_le (near σ (x.trans (late.trans k))),
    Moderate.drift_mono sized.isFn (inv_pos.2 p) (inv_anti₀ (exp_pos _) big)]
  linarith [show Q.drift (exp (ε / 5 * u))⁻¹ B s ≤ _ from sized.drift_le (exp_le_exp.2 (y.trans late))]

end RankTwoForms.Points.Mirror
