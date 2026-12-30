import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalKernels

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology Set Function
open MeasureTheory hiding integral
open scoped FourierTransform SchwartzMap ContDiff

variable [Datum]

theorem continuous_of_smooth {p : Spot} {f} (h : (loc p).Smooth f) : Continuous f := by
  obtain v | w := p
  exacts [IsLocallyConstant.continuous h, ContDiff.continuous (𝕜 := ℝ) (E := Fin 9 → ℝ) (n := ∞) h]

namespace Local.IsTest

variable {p : Spot} {Φ : Alg (loc p).K → ℂ}

theorem compact_units {p : Local} {Φ} (h : p.IsTest Φ) : HasCompactSupport fun g : p.G => Φ g :=
  .intro ((isOpenEmbedding_val.isInducing.isCompact_preimage_iff h.isUnit).2 h.compact) fun _ => image_eq_zero_of_notMem_tsupport

theorem integrable_direct {p : Local} {Φ} (h : p.IsTest Φ) (χ s) : Integrable (direct χ s Φ) :=
  ((h.continuous.comp Units.continuous_val).mul (continuous_weight ..)).integrable_of_hasCompactSupport h.compact_units.mul_right

theorem continuous_transform {p : Local} {Φ} (h : p.IsTest Φ) : Continuous (transform p.e Φ) :=
  have c : Continuous fun a => (p.e a : ℂ) := continuous_subtype_val.comp p.continuous_e
  continuous_of_dominated (fun _ => (h.continuous.mul (c.comp (by fun_prop))).aestronglyMeasurable) (by simp)
    (h.continuous.integrable_of_hasCompactSupport h.compact).norm (.of_forall fun _ => (c.comp (by fun_prop)).const_mul _)

theorem locallyConstant {v Φ} (h : (prime v).IsTest Φ) : IsLocallyConstant Φ := by
  simpa [comp_def] using IsLocallyConstant.comp_continuous h.smooth Alg.coords.continuous

theorem exists_period {v Φ} (h : (prime v).IsTest Φ) : ∃ r > 0, ∀ x u, ‖Alg.coords u‖ < r → Φ (x + u) = Φ x := by
  obtain ⟨r, p, k⟩ := lebesgue_number_lemma_of_metric (h.compact.image Alg.coords.continuous) (fun z => IsLocallyConstant.isOpen_fiber h.smooth z)
    fun _ _ => mem_iUnion.2 ⟨_, rfl⟩
  have a {x y} (n : Φ x ≠ 0) (l : ‖Alg.coords (y - x)‖ < r) : Φ y = Φ x := by
    obtain ⟨z, e⟩ := k _ ⟨x, subset_tsupport _ n, rfl⟩
    simpa using (e (a := Alg.coords y) (by simpa [dist_eq_norm] using l)).trans (e (Metric.mem_ball_self p)).symm
  refine ⟨r, p, fun x u l => ?_⟩
  have := @a x (x + u)
  have := @a (x + u) x
  grind [add_sub_cancel_left, sub_add_cancel_left, norm_neg]

theorem compact_transform {v Φ} (h : (prime v).IsTest Φ) : HasCompactSupport (transform (prime v).e Φ) := by
  obtain ⟨r, p, k⟩ := h.exists_period
  obtain ⟨a, z, l⟩ := NormedField.exists_norm_lt (v.adicCompletion E) p
  obtain ⟨C, c⟩ := exists_annihilator v
  refine .intro (Alg.coords.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 (C / ‖a‖))) fun ξ => not_imp_comm.1 fun n =>
    mem_closedBall_zero_iff.2 ((le_div_iff₀' z).2 (c a ξ fun u m => Circle.ext ((mul_eq_left₀ n).1 ?_)))
  rw [transform, ← integral_mul_const, eq_comm, ← integral_add_right_eq_self _ u]
  simp only [k _ u (m.trans_lt l), add_mul, map_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

theorem decay (h : (loc p).IsTest Φ) (n : ℕ) : Integrable fun ξ => ‖reducedNorm₂ ξ‖ ^ n • transform (loc p).e Φ ξ := by
  obtain v | w := p
  · exact ((continuous_reducedNorm₂.norm.pow n).smul h.continuous_transform).integrable_of_hasCompactSupport (compact_transform h).smul_left
  have := @decay_real _ (real w).algebra Φ h.smooth h.compact n
  rwa [← show (real w).e = 𝐞 from DFunLike.ext _ _ (e_real w)] at this

theorem integrable_dual (h : (loc p).IsTest Φ) (χ) {s : ℂ} (e : s.re = -5) : Integrable (dual (loc p).e χ s Φ) :=
  integrable_dual_of χ s (by convert h.decay 4 using 3; norm_num [e])

theorem mul_quasi (h : (loc p).IsTest Φ) (χ s) : (loc p).IsTest fun x => Φ x * quasi χ s (reducedNorm₂ x) := by
  suffices (loc p).Smooth (fun y => Φ (Alg.coords.symm y) * quasi χ s (reducedNorm₂ (Alg.coords.symm y))) from
    ⟨this, by simpa [comp_def] using (continuous_of_smooth this).comp Alg.coords.continuous, h.compact.mul_right,
      fun x m => h.isUnit x (tsupport_mul_subset_left m)⟩
  have two (y : Fin 9 → (loc p).K) : IsUnit (reducedNorm₂ (Alg.coords.symm y)) ∨ ∀ᶠ y in 𝓝 y, Φ (Alg.coords.symm y) = 0 := (em (Alg.coords.symm y ∈ tsupport Φ)).imp
    (fun m => isUnit_reducedNorm.2 (h.isUnit _ m)) fun m => Alg.coords.symm.continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 m)
  have c := continuous_reducedNorm₂.comp (Alg.coords (R := (loc p).K)).symm.continuous
  obtain v | w := p
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => (two y).elim (fun u => ?_) fun z => ?_
    · filter_upwards [IsLocallyConstant.eventually_eq h.smooth y, c.continuousAt.eventually (eventually_quasi χ s u)] with _ using congrArg₂ _
    · exact z.mono fun _ l => by rw [l, z.self_of_nhds, zero_mul, zero_mul]
  have k {f : (Fin 9 → ℝ) → ℂ} {n : (Fin 9 → ℝ) → ℝ} (χ) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ n) (two : ∀ y, IsUnit (n y) ∨ ∀ᶠ y in 𝓝 y, f y = 0) :
      ContDiff ℝ ∞ fun y => f y * quasi χ s (n y) := contDiff_iff_contDiffAt.2 fun y => (two y).elim
    (fun u => a.contDiffAt.mul ((contDiffAt_quasi χ s u).comp y b.contDiffAt))
    fun z => (contDiffAt_const (c := 0)).congr_of_eventuallyEq (z.mono fun _ l => mul_eq_zero_of_left l _)
  exact k χ h.smooth (@contDiff_reducedNorm _ (real w).algebra) two

theorem exists_mul_weight (h : (loc p).IsTest Φ) (χ s) : ∃ Ψ, (loc p).IsTest Ψ ∧ ∀ g : (loc p).G, Ψ g = Φ g * weight χ s g :=
  ⟨_, h.mul_quasi χ s, fun g => congrArg _ (quasi_val χ s (det g))⟩

theorem exists_direct (h : (loc p).IsTest Φ) (χ s) : ∃ Ψ, (loc p).IsTest Ψ ∧ direct χ s Ψ = fun g : (loc p).G => Φ g :=
  (h.exists_mul_weight χ⁻¹ (-(s + 1))).imp fun _ k => ⟨k.1, funext fun g => by rw [direct, k.2, mul_assoc, weight_inv_mul, mul_one]⟩

theorem const_mul (h : (loc p).IsTest Φ) (c : ℂ) : (loc p).IsTest fun x => c * Φ x := by
  refine ⟨?_, h.continuous.const_mul c, h.compact.mul_left, fun x m => h.isUnit x (tsupport_mul_subset_right (f := fun _ => c) m)⟩
  obtain v | w := p
  exacts [IsLocallyConstant.comp h.smooth (c * ·), ContDiff.const_smul (𝕜 := ℝ) (E := Fin 9 → ℝ) (n := ∞) (F := ℂ) c h.smooth]

end Local.IsTest

theorem exists_step {X : Type} [MetricSpace X] [IsUltrametricDist X] [ProperSpace X] {V : Set X} {y} (m : V ∈ 𝓝 y) :
    ∃ b : X → ℝ, IsLocallyConstant (b · : X → ℂ) ∧ HasCompactSupport b ∧ 0 ≤ b ∧ b y ≠ 0 ∧ tsupport b ⊆ V := by
  obtain ⟨r, z, l⟩ := Metric.nhds_basis_closedBall.mem_iff.1 m
  let b := LocallyConstant.charFn ℝ (IsUltrametricDist.isClopen_closedBall y z.ne')
  have s : tsupport b ⊆ Metric.closedBall y r := closure_minimal support_indicator_subset Metric.isClosed_closedBall
  exact ⟨b, b.2.comp Complex.ofReal, (isCompact_closedBall y r).of_isClosed_subset isClosed_closure s,
    indicator_nonneg (by simp), by simp [b, LocallyConstant.charFn_eq_zero, z.le], s.trans l⟩

theorem exists_smooth {p : Spot} {V : Set (Fin 9 → (loc p).K)} {y} (m : V ∈ 𝓝 y) :
    ∃ b : (Fin 9 → (loc p).K) → ℝ, (loc p).Smooth (b ·) ∧ HasCompactSupport b ∧ 0 ≤ b ∧ b y ≠ 0 ∧ tsupport b ⊆ V := by
  obtain v | w := p
  · exact exists_step (X := Fin 9 → v.adicCompletion E) m
  · obtain ⟨b, s, c, d, r, o⟩ := exists_contDiff_tsupport_subset (E := Fin 9 → ℝ) (n := ⊤) m
    exact ⟨b, Complex.ofRealCLM.contDiff.comp d, c, fun x => (r ⟨x, rfl⟩).1, ne_zero_of_eq_one o, s⟩

theorem exists_bump (p : Spot) {U : Set (loc p).G} (u : U ∈ 𝓝 1) :
    ∃ b : Alg (loc p).K → ℝ, (loc p).IsTest (b ·) ∧ 0 ≤ b ∧ ∫ g : (loc p).G, b g = 1 ∧ tsupport b ⊆ Units.val '' U := by
  obtain ⟨h, e⟩ : ∃ h : Alg (loc p).K ≃ₜ (Fin 9 → (loc p).K), ∀ y, h (Alg.coords.symm y) = y := ⟨Alg.coords.toHomeomorph, Alg.coords.apply_symm_apply⟩
  obtain ⟨b, s, k, z, o, t⟩ := exists_smooth (h.isOpenMap.image_mem_nhds (isOpenEmbedding_val.isOpenMap.image_mem_nhds u))
  have c : Continuous b := Complex.continuous_re.comp (continuous_of_smooth s)
  replace t : tsupport (b ∘ h) ⊆ Units.val '' U := (tsupport_comp_subset_preimage b h.continuous).trans ((preimage_mono t).trans (by simp))
  have T : (loc p).IsTest fun x => b (h x) := ⟨by simpa only [e] using s, by fun_prop, (k.comp_homeomorph h).comp_left Complex.ofReal_zero, fun x m =>
    image_subset_range _ _ (t (tsupport_comp_subset Complex.ofReal_zero _ m))⟩
  have : 0 < ∫ g : (loc p).G, b (h g) := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop)
    (T.compact_units.mono fun _ => Complex.ofReal_ne_zero.2) (fun _ => z _) o
  exact ⟨fun x => (∫ g : (loc p).G, b (h g))⁻¹ * b (h x), by simpa only [Complex.ofReal_mul] using T.const_mul _,
    fun x => mul_nonneg (by positivity) (z _), by rw [integral_const_mul, inv_mul_cancel₀ this.ne'], (tsupport_mul_subset_right (f := fun _ => _)).trans t⟩

def Local.Solves (p : Local) (γ : Char p.K → ℂ) : Prop := ∃ F H : BoundedContinuousFunction p.G ℂ, F 1 ≠ 0 ∧
  ∀ χ Φ, p.IsTest Φ → ∫ g, dual p.e χ (-5) Φ g * H g = γ χ * ∫ g, direct χ (-5) Φ g * F g

end SteinbergRankThree.Analysis.Standard
