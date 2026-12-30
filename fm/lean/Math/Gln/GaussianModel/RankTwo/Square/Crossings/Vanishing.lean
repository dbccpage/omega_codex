import Gln.GaussianModel.RankTwo.Square.Crossings.DepthUnit

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {v : L.Place} {a h u w τ : ℝ} {t : Posn} {χ ψ φ : Posn → ℝ}

namespace Factor
variable (F : Q.Factor)

theorem clean_K_T (p : Profile φ) (m : mass φ ≤ w) (l : w ≤ F.width) (v) : Clean (F.K φ) (F.T w) v := by
  have c : IsClosed {X | Clean X (F.T w) v} := isClosed_le (by fun_prop) (by fun_prop)
  have key {φ} (p : Profile φ) (m : mass φ < w) : Clean (F.K φ) (F.T w) v := by
    obtain ⟨g, x, f⟩ := exists_approx Q.curve.square p.raw
    exact c.mem_of_tendsto (x.K F.raw) ((x.mass.eventually (gt_mem_nhds (mass_comp_out.trans_lt m))).mono fun n m => clean_T F.raw (f n) m l v)
  obtain z | z := le_or_gt w 0
  · exact .symm (.of_le (by simp [F.T_of_nonpos z]))
  refine c.mem_of_tendsto ((Approx.smul p.raw (fun n => by positivity) (tendsto_natCast_div_add_atTop 1)).K F.raw) (.of_forall fun n =>
    key (p.smul (c := n / (n + 1)) (by positivity)) ?_)
  change mass ((n / (n + 1) : ℝ) • φ) < w
  grw [mass_smul, m]
  exact mul_lt_of_lt_one_left z ((div_lt_one (by positivity)).2 (by simp))

theorem excTo_K_T (c : Profile χ) (q : Profile ψ) (p : Profile φ) (m : mass χ + mass ψ + mass φ ≤ w) (l : w ≤ F.width) (n : 0 ≤ a) (v) :
    F.width * excessUpToDepth (F.K (χ + ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) v a = a * mass φ - crossTo Q.curve (φ ∘ posFlow.out) (ψ ∘ posFlow.out) v a := by
  replace m : mass χ + mass (φ ⊔ ψ) ≤ w := by linarith [mass_sup_add_inf p q, (p.inf q).mass_nonneg]
  have e : F.K (χ + (φ ⊔ ψ)) = F.K (χ + ψ) ⊓ F.K (χ + φ) := by rw [add_sup, F.K_sup (c.add p) (c.add q), inf_comm]
  have s := c.add (p.sup q); have k := (mass_add c (p.sup q)).trans_le m
  have r : Rules.mass (φ ∘ posFlow.out ⊔ ψ ∘ posFlow.out) = _ := mass_comp_out (φ := φ ⊔ ψ)
  rw [Clean.excTo_cut_eq (e ▸ F.clean_K_T s k l v) (by rw [← e, sup_comm, F.T_sup_K s k]),
    crossTo_eq F.raw p.raw q.raw (show _ ≤ F.width by linarith [c.mass_nonneg]) n, mass_comp_out, sub_sub_cancel]
  simp only [excessUpToDepth, ← integral_const_mul]
  exact congrArg _ (funext fun b => (excAt_add F.raw c.raw p.raw q.raw (by rw [r, mass_comp_out]; exact m.trans l) v b).trans
    (excAt_kernel F.raw p.raw q.raw (show _ ≤ F.width by linarith [c.mass_nonneg]) v b).symm)

end Factor

theorem Profile.exists_part (p : Profile φ) (m : a ∈ Icc 0 (mass φ)) : ∃ S, MeasurableSet S ∧ mass (S.indicator φ) = a := by
  obtain ⟨R, pos, b⟩ := p.exists_bound
  obtain ⟨s, l, e⟩ := intermediate_value_Icc (neg_le_self pos.le) ((Integrable.integral_prod_left p.2).continuous_primitive (-R)).continuousOn (show a ∈ _ by
    rwa [intervalIntegral.integral_same, intervalIntegral.integral_eq_integral_of_support_subset fun σ n =>
      let ⟨_, n⟩ := exists_ne_zero_of_integral_ne_zero n; Ioo_subset_Ioc_self (abs_lt.1 ((Posn.abs_fst_le _).trans_lt (b _ n))), ← integral_prod _ p.2])
  have k : MeasurableSet (Ioc (-R) s ×ˢ univ : Set Posn) := measurableSet_Ioc.prod .univ
  exact ⟨_, k, (integral_indicator k).trans ((setIntegral_prod _ p.2.integrableOn).trans (by rwa [Measure.restrict_univ, ← intervalIntegral.integral_of_le l.1]))⟩

variable {κ : Measure posFlow} (lim : Q.curve.IsLimit v κ) (z : t ≠ 0) (n : 0 ≤ h)
include lim z n

private theorem vanishes_wide (q : Profile ψ) (p : Profile φ) (l : ∀ᵐ σ, φ σ ≠ 0 → φ σ + h / exp σ.1 ≤ ψ σ) :
    Q.curve.Vanishes (shift t ψ ∘ posFlow.out) (φ ∘ posFlow.out) v (κ.real {posFlow.of t} * h) := by
  obtain ⟨R, -, b⟩ := p.exists_bound
  have key (k : ℕ) : ∃ f g, Profile f ∧ Profile g ∧ ∫ σ, |f σ - φ σ| ≤ 1 * (1 / (k + 1)) ∧ ∫ σ, |g σ - ψ σ| ≤ (1 + h / exp (-R)) * (1 / (k + 1)) ∧
      Q.curve.Vanishes (shift t g ∘ posFlow.out) (f ∘ posFlow.out) v (κ.real {posFlow.of t} * h) := by
    have e : (0 : ℝ) < 1 / (k + 1) := by positivity
    generalize (1 : ℝ) / (k + 1) = ε at e
    have : (volume : Measure Posn).WeaklyRegular := .of_pseudoMetrizableSpace_secondCountable_of_locallyFinite _
    have s : NullMeasurableSet φ.support := p.integrable.1.nullMeasurableSet_support
    obtain ⟨V, sub, o, -, lt⟩ := (measurableSet_toMeasurable volume φ.support).exists_isOpen_sdiff_lt (μ := volume)
      (by simpa using (measure_mono (subset_tsupport φ)).trans_lt p.compact.measure_lt_top |>.ne) (ENNReal.ofReal_pos.2 e).ne'
    let U := V ∩ Metric.ball 0 R
    replace o : IsOpen U := o.inter Metric.isOpen_ball
    replace lt : volume (U \ φ.support) < .ofReal ε := (measure_mono_ae (.diff (.of_forall fun _ h => h.1) s.toMeasurable_ae_eq.le)).trans_lt lt
    replace s := o.nullMeasurableSet.diff s
    obtain ⟨f, r, c, sub, near⟩ := p.exists_continuous o (fun σ m => ⟨sub (subset_toMeasurable _ _ m), mem_ball_zero_iff.2 (b σ m)⟩) e
    let g := f + h • fun σ : Posn => (exp σ.1)⁻¹ * U.indicator 1 σ
    have i : OpenProfile g := (r.isOpen c).add (.smul (.mul (openProfile_iff.2 ⟨indicator_nonneg (by simp), o.lowerSemicontinuous_indicator zero_le_one,
      ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩, .intro (isCompact_closedBall 0 R) fun σ m => indicator_of_notMem (fun k => m (Metric.ball_subset_closedBall k.2)) _⟩)
      (by fun_prop (disch := simp)) fun _ => by positivity) n)
    have m := i.profile.sup q
    have i₁ : Integrable fun σ => |φ σ - f σ| := (p.integrable.sub r.integrable).abs
    have i₂ := (integrableOn_const (C := h / exp (-R)) lt.ne_top).integrable_indicator₀ s
    refine ⟨f, g ⊔ ψ, r, m, by simpa [abs_sub_comm] using near.le, (integral_mono_ae (m.integrable.sub q.integrable).abs (i₁.add i₂) ?_).trans ?_, ?_⟩
    · filter_upwards [l] with σ l
      have := q.nonneg σ; have : 0 ≤ h / exp σ.1 := by positivity
      have (m : σ ∈ U) : h / exp σ.1 ≤ h / exp (-R) := by gcongr; exact (abs_lt.1 (σ.abs_fst_le.trans_lt (mem_ball_zero_iff.1 m.2))).1.le
      by_cases σ ∈ U <;> by_cases φ σ = 0 <;> simp [g, ← div_eq_mul_inv, *] <;> grind
    · rw [integral_add' i₁ i₂, integral_indicator₀ s, setIntegral_const, smul_eq_mul, Measure.real]
      grw [near, ENNReal.toReal_le_of_le_ofReal e.le lt.le]; linarith
    refine (Q.curve_binomial.vanishes lim (r.isOpen c) (i.shift t) (isCompact_singleton (x := posFlow.of t)) z.symm n fun x k y (m : y = _) => ?_).mono
      r.raw (i.profile.shift t).raw r.raw (m.shift t).raw le_rfl fun _ => le_sup_left
    simp [shift, g, m, sub k.ne', Flow.exp, div_eq_mul_inv]
  choose f g r s a b k using key
  exact .of_approx (.of_le (fun k => (r k).raw) p.raw fun k => dist_comp_out_eq_integral.trans_le (a k)) (.of_le (fun k => ((s k).shift t).raw) (q.shift t).raw
    fun k => dist_comp_out_eq_integral.trans_le ((integral_sub_right_eq_self (fun σ => |g k σ - ψ σ|) t).trans_le (b k))) k

theorem Factor.vanishes (F : Q.Factor) (c : Profile χ) (q : Profile ψ) (p : Profile φ) (le : w ≤ F.width) (l : ∀ᵐ σ, φ σ ≠ 0 → φ σ + h / exp σ.1 ≤ ψ σ) :
    excessUpToDepth (F.K (χ + shift t ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) v (κ.real {posFlow.of t} * h) = 0 := by
  have d : 0 ≤ κ.real {posFlow.of t} * h := by positivity
  have wide {χ ψ φ} (c : Profile χ) (q : Profile ψ) (p : Profile φ) (l : ∀ᵐ σ, φ σ ≠ 0 → φ σ + h / exp σ.1 ≤ ψ σ) (m : mass χ + mass ψ + mass φ ≤ w) :
      excessUpToDepth (F.K (χ + shift t ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) v (κ.real {posFlow.of t} * h) = 0 := by
    simpa [(vanishes_iff_crossTo p.raw (q.shift t).raw d).1 (vanishes_wide lim z n q p l)] using F.excTo_K_T c (q.shift t) p (by simpa) le d v
  obtain m | m := le_or_gt w (mass χ + mass ψ)
  · exact excTo_of_le (by simp [F.K_inf_T_eq_bot (c.add (q.shift t)) (by simpa [mass_add c (q.shift t)]) le])
  obtain ⟨δ, pos, e⟩ : ∃ δ > 0, mass χ + mass ψ + δ ≤ w := ⟨_, sub_pos.2 m, by simp⟩
  obtain ⟨k, b⟩ := Archimedean.arch (mass φ) pos
  clear m
  induction k generalizing χ ψ φ with
  | zero => exact wide c q p l (by rw [zero_nsmul] at b; linarith)
  | succ k ih =>
    obtain m | m := le_total (mass φ) δ
    · exact wide c q p l (by linarith)
    obtain ⟨S, s, part⟩ := p.exists_part ⟨pos.le, m⟩
    have cut (S : Set Posn) : ∀ᵐ σ, S.indicator φ σ ≠ 0 → S.indicator φ σ + h / exp σ.1 ≤ S.indicator ψ σ := l.mono fun σ l => by
      by_cases m : σ ∈ S; simpa [m] using l; simp [m]
    have split {φ} (p : Profile φ) := indicator_self_add_compl S φ ▸ mass_add (p.indicator s) (p.indicator s.compl)
    have less : mass (S.indicator φ) ≤ mass (S.indicator ψ) := integral_mono_ae (p.indicator s).2 (q.indicator s).2 <| (cut S).mono fun σ l => by
      have := (q.indicator s).1 σ; have : 0 ≤ h / exp σ.1 := by positivity
      by_cases z : S.indicator φ σ = 0; linarith; linarith [l z]
    have e₁ := wide (c.add ((q.indicator s.compl).shift t)) (q.indicator s) (p.indicator s) (cut S)
      (by rw [mass_add c ((q.indicator s.compl).shift t), mass_shift]; linarith [split q])
    have e₂ := ih (c.add (p.indicator s)) (q.indicator s.compl) (p.indicator s.compl) (cut _)
      (by rw [mass_add c (p.indicator s)]; linarith [split q]) (by linarith [split p, succ_nsmul δ k])
    rw [add_assoc, ← shift_add, indicator_compl_add_self, add_right_comm] at e₁
    rw [add_assoc _ _ (Sᶜ.indicator φ), indicator_self_add_compl] at e₂
    exact ((excTo_triangle ..).trans (add_nonpos e₁.le e₂.le)).antisymm (excessUpToDepth_nonneg ..)

omit lim z n in
theorem OnOrbit.vanishes_K {r} (o : Q.OnOrbit r v u) (F : Q.Factor) (n : ℤ) (c : Profile χ) (q : Profile ψ) (p : Profile φ) (le : w ≤ F.width)
    (l : Thicker (n • r.frob) τ ψ φ) : excessUpToDepth (F.K (χ + ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) v (τ * u) = 0 := by
  obtain s | s := le_total τ 0
  · exact excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg s o.unit_pos.le)
  obtain rfl | z := eq_or_ne n 0
  · refine excTo_of_le (inf_le_inf_right _ (F.K_anti_ae (c.add p) (c.add q) (Eventually.mono l fun σ l => add_le_add le_rfl ?_)))
    simp only [zero_smul, add_zero] at l
    exact (eq_or_ne (φ σ) 0).elim (·.trans_le (q.1 σ)) fun z => le_of_add_le_of_nonneg_left (l z) (by positivity)
  have e := o.atom_int (neg_ne_zero.2 z)
  have k : n * log r = (n • r.frob).1 := by simp
  replace z : n • r.frob ≠ 0 := fun e => mul_ne_zero (Int.cast_ne_zero.2 z) (log_prime_pos r).ne' (k.trans (congrArg _ e))
  rw [Int.cast_neg, neg_mul, neg_smul, k] at e
  generalize n • r.frob = d at *
  convert F.vanishes (h := τ / exp (min 0 (-d.1))) o.toIsLimit (neg_ne_zero.2 z) (by positivity) c (q.shift d) p le ?_ using 2
  · simp
  · rw [e]; field_simp
  filter_upwards [(measurePreserving_sub_right volume d).quasiMeasurePreserving.ae l] with σ l
  rwa [sub_add_cancel, Prod.fst_sub, show min (σ.1 - d.1) σ.1 = min 0 (-d.1) + σ.1 by grind, Real.exp_neg, Real.exp_add, ← div_eq_mul_inv, ← div_div] at l

end RankTwoForms.Square
