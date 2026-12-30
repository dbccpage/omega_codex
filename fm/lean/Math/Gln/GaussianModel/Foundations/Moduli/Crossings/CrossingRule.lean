import Gln.GaussianModel.Foundations.Motives.Crossings.Defs
import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Defs
import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Integers.Minimality.DivisorDifference

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Lin.Sub Sheaf Places Graphs Filter Topology Set MeasureTheory Real Rules
open _root_.GaussianFoundations.Flow (line)
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {v : L.Place} {Λ t : ℝ} {β β' : ℝ → ℝ} {S : Set line}

variable (c) in
def long (Λ : ℝ) : Set L.Place := {v | c.κ v (line.pos ⁻¹' Ioo 4 (Λ + 5)) = 0}

variable (c) in
def atom (Λ t : ℝ) : L.Place → ℝ := (long c Λ).indicator fun v => (c.κ v).real {line.real t}

theorem tsupport_onLine : tsupport (onLine β) = line.pos ⁻¹' tsupport β := tsupport_comp_eq_preimage β lineEquiv

section
variable (h : c.IsLocal v (c.κ v))
include h

theorem ae_stab : ∀ᵐ z ∂c.κ v, z ∈ c.stab v := by
  filter_upwards [Measure.support_mem_ae] with z m
  obtain rfl | n := eq_or_ne z 1
  exacts [one_mem _, (h.support n).1 m]

theorem ne_zero_of_period {U : Set ℝ} (m : line.real t ∈ c.stab v) (p : 0 < t) (n : U ∈ 𝓝 t) : c.κ v (line.pos ⁻¹' U) ≠ 0 :=
  ((Measure.mem_support_iff_forall _).1 ((h.support fun e => p.ne' (congrArg line.pos e)).2 m) _ (line.continuous_pos.continuousAt n)).ne'

theorem free_of_long (l : v ∈ long c Λ) : c.Free Λ (c.place v) := fun ξ i m => by
  obtain ⟨n, ⟨a, b⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc i.1 0 4
  rw [zero_add, zsmul_eq_mul] at a b
  have e : line.real (n * ξ) = line.real ξ ^ n := by ext; simp
  exact ne_zero_of_period h (e ▸ zpow_mem m n) (by linarith) (Ioo_mem_nhds a (by linarith [i.2])) l

theorem vanishes (p : 0 < t) (b : c.Tame β) (b' : c.Tame β') (lt : ∀ ξ ∈ tsupport β, β ξ + exp (t - ξ) < β' (ξ - t)) :
    c.Vanishes (onLine β') (onLine β) v ((c.κ v).real {line.real t}) := by
  have := b.continuous
  have near : ∀ᶠ y in 𝓝 (line.real t)⁻¹, ∀ ξ ∈ tsupport β, β ξ + exp (t - ξ) < β' (ξ + line.pos y) :=
    b.compact.eventually_forall_of_forall_eventually fun ξ m => ContinuousAt.eventually_lt (by fun_prop)
      (b'.continuous.comp (continuous_snd.add line.continuous_pos.fst')).continuousAt (lt ξ m)
  obtain ⟨δ, δ₀, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (near.and (eventually_ne_nhds (b := 1) (inv_ne_one.2 fun e => p.ne' (congrArg line.pos e))))
  obtain ⟨P, tame, one, top, small⟩ := c.square.energy.exists_peak (line.real t)⁻¹ δ₀
  have w := (tame.within (closure_minimal (fun z n => (small z n).le) Metric.isClosed_closedBall)).smul (exp_nonneg t)
  have w' : Zeros.Within {1}ᶜ (exp t • P) := w.mono fun _ m => (near (w.sub m)).2
  refine fun a m => h.vanishes (b.energy.within (subset_univ _)) w' b'.fin.isOpen (fun x i y j => ?_) a ⟨m.1, m.2.trans_le ?_⟩
  · have : onLine β x + (exp t • P) y / line.exp x < onLine β' (x * y) := by
      refine lt_of_le_of_lt ?_ ((near (w.sub j)).1 _ (tsupport_onLine.subset i))
      rw [exp_sub]; exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_of_le_one_right (exp_nonneg t) (top y)) (exp_nonneg _))
    have n := b.energy.nonneg x; have n' := div_nonneg (w.nonneg y) (line.exp_pos x).le
    generalize onLine β x = a, (exp t • P) y / line.exp x = a', onLine β' (x * y) = m at this n n'
    have q : 0 < (m - a - a') / 3 := by linarith
    exact ⟨_, q, Eq.trans (by congr 1; ring) (c.smooth (add_nonneg n q.le) (add_nonneg n' q.le))⟩
  · refine le_trans ?_ (setIntegral_le_integral (s := {(line.real t)⁻¹}) (h.radon.integrable w') (.of_forall w.nonneg))
    have e := congrArg (fun μ : Measure line => (μ {line.real t}).toReal) h.inv
    simp only [Measure.map_apply measurable_inv (.singleton _), withDensity_apply _ (.singleton _), lintegral_singleton, inv_preimage, inv_singleton] at e
    simp [Measure.real, e, one, exp_nonneg, mul_right_comm]

theorem crossTail_eq_zero (l : v ∈ long c Λ) (b : c.Tame β) (b' : c.Tame β') (d : ∀ ξ ∈ tsupport β, ∀ ξ' ∈ tsupport β', ξ' - ξ ∈ Ioo 0 Λ) :
    c.crossTail (onLine β) (onLine β') v 0 = 0 := by
  have w := b.energy.within (subset_univ _)
  have w' := b'.energy.within (U := (tsupport (onLine β))ᶜ) fun z j i => (d _ (tsupport_onLine.subset i) _ (tsupport_onLine.subset j)).1.ne' (sub_self _)
  have z : ∫ a in Ioi 0, c.crossTail (onLine β) (onLine β') v a = 0 := (h.len w w').trans <| integral_eq_zero_of_ae <| (ae_stab h).mono fun z m =>
    integral_eq_zero_of_ae <| .of_forall fun σ => by_contra fun n => free_of_long h l (line.pos z) (Ioo_subset_Ioc_self (by
      simpa using d _ (subset_tsupport β (right_ne_zero_of_mul (left_ne_zero_of_mul n))) _ (subset_tsupport β' (right_ne_zero_of_mul n)))) m
  obtain ⟨a, e⟩ := h.bounded w w'
  have anti : Antitone (c.crossTail (onLine β) (onLine β') v) := antitone_tailOf _ _ _
  have n a : 0 ≤ c.crossTail (onLine β) (onLine β') v a := tailOf_nonneg ..
  have k : ContinuousWithinAt (c.crossTail (onLine β) (onLine β') v) (Ioi 0) 0 := (continuousWithinAt_tailOf _ _ _ _).mono Ioi_subset_Ici_self
  generalize c.crossTail (onLine β) (onLine β') v = f at *
  have i : IntegrableOn f (Ioi 0) := ((anti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := a))).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun x m => (n x).antisymm' (e ▸ anti (le_of_not_ge fun l => m.2 ⟨le_of_lt m.1, l⟩))
  replace z := (ae_restrict_iff' measurableSet_Ioi).1 ((integral_eq_zero_iff_of_nonneg n i).1 z)
  refine (n 0).antisymm' (le_of_tendsto k (eventually_nhdsWithin_of_forall fun x p => ?_))
  obtain ⟨y, z, m⟩ := (Measure.dense_of_ae z).exists_between p
  exact (anti m.2.le).trans_eq (z m.1)

end

variable (c) [LocalCrossings c.toCurve]

theorem measurable_κ_apply (m : MeasurableSet S) : Measurable (c.κ · S) := (Measure.measurable_coe m).comp c.measurable_κ

theorem total_apply (m : MeasurableSet S) : c.κTotal S = ∫⁻ v, c.κ v S := Measure.bind_apply m c.measurable_κ.aemeasurable

theorem total_ne_top {a b : ℝ} (p : 0 < a) (sub : S ⊆ line.pos ⁻¹' Icc a b) : c.κTotal S ≠ ⊤ :=
  ((measure_mono sub).trans_lt (c.crosses_total.finite (line.isCompact_preimage_pos isCompact_Icc) fun m => p.not_ge m.1)).ne

theorem measurableSet_long (Λ) : MeasurableSet (long c Λ) := measurable_κ_apply c (line.measurable_pos measurableSet_Ioo) (.singleton 0)

theorem regular_real (m : MeasurableSet S) (f : c.κTotal S ≠ ⊤) : c.Regular fun v => (c.κ v).real S := by
  simpa only [integral_indicator_one m] using
    c.regular_κ (P := S.indicator 1) (indicator_nonneg (by simp)) ((integrableOn_const f).integrable_indicator m)

theorem isAtom (Λ) (p : 0 < t) : c.IsAtom Λ t (atom c Λ t) := by
  have r : c.Regular (atom c Λ t) := by
    have m := line.measurable_pos (measurableSet_Ioo (a := 4) (b := Λ + 5))
    have f := total_ne_top c four_pos (preimage_mono (Ioo_subset_Icc_self (b := Λ + 5)))
    have r := regular_real c (.singleton (line.real t)) (total_ne_top c (b := t) p (by simp))
    refine c.C.regularLaws.congr (Integers.Minimal.regular_compl r (Integers.Minimal.regular_support r (regular_real c m f))) ?_
    filter_upwards [ae_lt_top (measurable_κ_apply c m) (total_apply c m ▸ f)] with v f
    exact indicator_eq_indicator (by simp [long, Measure.real, ENNReal.toReal_pos_iff, f]) rfl
  have key {β β'} (b : c.Tame β) (b' : c.Tame β') {k : ℕ} (l : (∫ ξ, β ξ) + ∫ ξ, β' ξ < k) (v a) :
      excessAtDepth (c.kernel k β') (c.kernel k β) v a = mass (onLine β) - c.crossTail (onLine β) (onLine β') v a := by
    refine Eq.trans (by simp [c.kernel_onLine]) (c.excAt_K (k := k) c.tame_zero.profile b.profile b'.profile ?_ v a)
    grw [← l, ← mass_onLine, ← mass_onLine, ← mass_add b.profile b'.profile, mass_mono (b.sup b').profile (b.add b').profile
      (φ := onLine β ⊔ onLine β') fun _ => max_le_add_of_nonneg (b.nonneg _) (b'.nonneg _)]
    simp [mass]
  refine ⟨r, fun {β β'} b b' lt => ?_, fun {β β' k} b b' d l => ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ((∫ ξ, β ξ) + ∫ ξ, β' ξ)] with k l
    rw [lenMod_sheaf r.nonneg (b.bdl k), ← sub_nonpos, sup_comm, ← excMod_eq r.integrable r.nonneg (b'.bdl k) (b.bdl k)]
    refine (integral_eq_zero_of_ae (c.isLocal.mono fun v h => integral_Ioc_eq_integral_Ioo.trans (setIntegral_eq_zero_of_forall_eq_zero fun a m => ?_))).le
    rw [key b b' l, vanishes h p b b' lt a ⟨m.1.le, m.2.trans_le (indicator_le_self' (by simp) v)⟩, sub_self]
  · filter_upwards [c.isLocal, ae_excAt_zero (c.kernel k β') (c.kernel k β)] with v h e n
    rw [key b b' l, crossTail_eq_zero h (mem_of_indicator_ne_zero n) b b' d, exc, sup_comm, mass_onLine] at e
    have : k - ∫ ξ, β ξ ≤ rk (val v (c.kernel k β)) := by simp [c.kernel_onLine, c.rk_K b.profile, integral_onLine]
    exact eq_of_le_of_rk_le le_top (by simp; linarith)

end GaussianFoundations.Moduli.Crossings
