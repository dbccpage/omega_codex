import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.GaussIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → ℂ}

abbrev Step (f : X → ℂ) : Prop := IsStep f

theorem Step.comp (s : Step f) {e : Y → X} (p : IsProperMap e) : Step fun y => f (e y) :=
  ⟨s.1.comp_continuous p.continuous, (p.isCompact_preimage s.2).of_isClosed_subset isClosed_closure (tsupport_comp_subset_preimage f p.continuous)⟩

theorem Step.mul (s : Step f) (l : IsLocallyConstant g) : Step fun x => f x * g x := ⟨s.1.mul l, s.2.mul_right⟩

variable (X) in
def steps : Submodule ℂ (X → ℂ) where
  carrier := {f | Step f}
  add_mem' s t := ⟨s.1.add t.1, s.2.add t.2⟩
  zero_mem' := ⟨.const 0, .zero⟩
  smul_mem' z _ s := ⟨s.1.comp (z * ·), s.2.mul_left (f := fun _ => z)⟩

theorem Step.integrable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (s : Step f) : Integrable f μ :=
  s.1.continuous.integrable_of_hasCompactSupport s.2

theorem proper_of_leftInverse [T2Space Y] {e : X → Y} (r : Y → X) (c : Continuous e) (d : Continuous r) (i : ∀ x, r (e x) = x) : IsProperMap e :=
  (Function.LeftInverse.isClosedEmbedding i d c).isProperMap

theorem Step.slice [T2Space X] [T2Space Y] {F : X × Y → ℂ} (s : Step F) (x : X) : Step fun y => F (x, y) :=
  s.comp (proper_of_leftInverse Prod.snd (by fun_prop) continuous_snd fun _ => rfl)

theorem Step.swap {F : X × Y → ℂ} (s : Step F) : Step fun z : Y × X => F (z.2, z.1) := s.comp (Homeomorph.prodComm Y X).isProperMap

theorem constant_integral [MeasurableSpace Y] (μ : Measure Y) {F : X × Y → ℂ} (l : IsLocallyConstant F) {C : Set Y} (c : IsCompact C)
    (z : ∀ x, ∀ y ∉ C, F (x, y) = 0) : IsLocallyConstant fun x => ∫ y, F (x, y) ∂μ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [c.eventually_forall_of_forall_eventually (x₀ := x) (P := fun x' y => F (x', y) = F (x, y)) fun y _ =>
    ((l.eventually_eq _).and ((l.comp_continuous (f := fun z : X × Y => (x, z.2)) (by fun_prop)).eventually_eq _)).mono fun _ h => h.1.trans h.2.symm] with x' e
  exact congrArg _ (funext fun y => (em (y ∈ C)).elim (e y) fun m => by rw [z _ y m, z _ y m])

theorem Step.integral [T2Space X] [MeasurableSpace Y] {F : X × Y → ℂ} (s : Step F) (μ : Measure Y) : Step fun x => ∫ y, F (x, y) ∂μ :=
  ⟨constant_integral μ s.1 (s.2.image continuous_snd) fun _ _ m => image_eq_zero_of_notMem_tsupport fun k => m ⟨_, k, rfl⟩,
    .intro (s.2.image continuous_fst) fun x m => integral_eq_zero_of_ae (.of_forall fun y =>
      image_eq_zero_of_notMem_tsupport (f := F) fun k => m ⟨_, k, rfl⟩)⟩

theorem Step.integral_swap [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SFinite μ] [SFinite ν]
    (s : Step f) {C : Set Y} (c : IsCompact C) {G : Y → X → ℂ} (k : Continuous fun z : Y × X => G z.1 z.2) :
    ∫ y in C, ∫ x, f x * G y x ∂μ ∂ν = ∫ x, ∫ y in C, f x * G y x ∂ν ∂μ := by
  refine integral_integral_swap ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (((s.1.continuous.comp continuous_snd).mul k).continuousOn.integrableOn_compact (c.prod s.2)).of_forall_sdiff_eq_zero (c.measurableSet.prod .univ)
    fun z m => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (f := f) fun k => m.2 ⟨m.1.1, k⟩) _

theorem Step.periodic [AddCommGroup X] [IsTopologicalAddGroup X] (s : Step f) : ∀ᶠ y in 𝓝 0, ∀ x, f (x + y) = f x := by
  have : ∀ᶠ y in 𝓝 0, ∀ x ∈ tsupport f, f (x + y) = f x := s.2.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(s.1.comp_continuous (continuous_snd.add continuous_fst)).eventually_eq ((0 : X), x),
      (s.1.comp_continuous continuous_snd).eventually_eq ((0 : X), x)] with z p q
    simp_all
  filter_upwards [this, (continuous_neg.tendsto' 0 0 neg_zero).eventually this] with y p q x
  by_cases a : f x = 0
  · by_cases b : f (x + y) = 0
    · rw [a, b]
    · simpa using (q _ (subset_closure b)).symm
  · exact p x (subset_closure a)

end

theorem eq_one_of_period {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G} [μ.IsAddLeftInvariant] {f g : G → ℂ} {z : ℂ}
    (ne : ∫ x, f x * g x ∂μ ≠ 0) (y) (p : ∀ x, f (x + y) = f x) (q : ∀ x, g (x + y) = g x * z) : z = 1 :=
  (mul_eq_left₀ ne).1 (by simpa only [p, q, ← mul_assoc, integral_mul_const] using integral_add_right_eq_self (μ := μ) (fun x => f x * g x) y)

theorem integral_equiv {G H : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasureSpace G] [BorelSpace G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasureSpace H] [BorelSpace H]
    [(volume : Measure G).IsAddHaarMeasure] [(volume : Measure H).IsAddHaarMeasure] (e : G ≃ₜ+ H) {s : Set H} (one : volume s = 1) (f : H → ℂ) :
    ∫ x, f (e x) = volume.real (e ⁻¹' s) * ∫ y, f y := by
  have m : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have := e.isAddHaarMeasure_map volume
  rw [← m.integral_map, Measure.real, ← m.map_apply, Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
  simp [one, integral_smul_nnreal_measure, NNReal.smul_def]

variable {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {f : Loc v → ℂ} {t y a p : Loc v}

theorem exists_large (v : Place E) (R : ℝ) : ∃ r : Loc v, r ≠ 0 ∧ R < ‖r‖ := by
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt R (one_lt_pnorm' v)
  have : ‖(algebraMap E (Loc v) (uniformiser v))⁻¹ ^ k‖ = (pnorm v : ℝ) ^ k := by rw [norm_pow, norm_inv, norm_uniformiser, inv_inv]
  exact ⟨_, norm_pos_iff.1 (this ▸ pow_pos (pnorm_pos v) k), this ▸ l⟩

def hat (ψ : AddChar (Loc v) ℂ) (f : Loc v → ℂ) (p : Loc v) : ℂ := ∫ a, f a * ψ (-(p * a))

variable (s : SelfDual ψ)
include s

theorem constant_char {X : Type} [TopologicalSpace X] {g : X → Loc v} (c : Continuous g := by fun_prop) : IsLocallyConstant fun x => ψ (g x) :=
  s.constant.comp_continuous c

theorem integral_ball (ne : y ≠ 0) (t : Loc v) : ∫ x in closedBall 0 ‖y‖, ψ (x * t) = if ‖y * t‖ ≤ 1 then (‖y‖ : ℂ) else 0 := by
  have := integral_scale ne ((closedBall 0 ‖y‖).indicator fun x => ψ (x * t))
  have e (x) : (closedBall 0 ‖y‖).indicator (fun x => ψ (x * t)) (y * x) = (closedBall 0 1).indicator (fun x => ψ (x * (y * t))) x := by
    classical simp [Set.indicator_apply, mul_le_iff_le_one_right (norm_pos_iff.2 ne), mul_assoc, mul_left_comm]
  simp only [e, integral_indicator measurableSet_closedBall, integral_disc s, Complex.ofReal_inv] at this
  rw [← (eq_inv_mul_iff_mul_eq₀ (by simpa)).1 this]; simp

theorem Step.inversion (h : Step f) (a) : f a = ∫ p, hat ψ f p * ψ (p * a) := by
  obtain ⟨ε, pos, e⟩ := Metric.eventually_nhds_iff.1 h.periodic
  obtain ⟨r, ne, l⟩ := exists_large v ε⁻¹
  have small (p : Loc v) (k : hat ψ f p ≠ 0) : p ∈ closedBall 0 ‖r‖ := by
    rw [mem_closedBall_zero_iff, ← div_le_one (norm_pos_iff.2 ne), ← norm_div]
    exact (s _).1 fun u b => eq_one_of_period k (-(u * r⁻¹))
      (e (by rw [dist_zero_right, norm_neg]; exact (norm_mul_le_of b (norm_inv r).le).trans_lt (inv_lt_of_inv_lt₀ pos l)))
      fun x => by rw [← ψ.map_add_eq_mul]; ring_nf
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p m => mul_eq_zero_of_left (not_imp_comm.1 (small p) m) _]
  have c := s.constant.continuous
  simp only [hat, ← integral_mul_const, mul_assoc, ← ψ.map_add_eq_mul, neg_add_eq_sub, ← mul_sub]
  have (x : Loc v) : ∫ p in closedBall 0 ‖r‖, f (a + x) * ψ (p * (a - (a + x))) = (closedBall 0 ‖r⁻¹‖).indicator (fun _ => f a * ‖r‖) x := by
    simp only [integral_const_mul, integral_ball s ne, sub_add_cancel_left, norm_mul, norm_neg, ← le_inv_mul_iff₀ (norm_pos_iff.2 ne), mul_one]
    split_ifs with k
    · rw [e (by simpa using k.trans_lt (inv_lt_of_inv_lt₀ pos l))]; simp [k]
    · simp [k]
  rw [h.integral_swap (isCompact_closedBall ..) (by fun_prop), ← integral_add_left_eq_self _ a]
  simp only [this, integral_indicator_const _ measurableSet_closedBall, volume_disc (inv_ne_zero ne)]
  simp [mul_left_comm, ne]

theorem Step.period (h : Step f) (z : ∀ p, ‖t‖ < ‖p‖ → hat ψ f p = 0) (l : ‖t * y‖ ≤ 1) (a) : f (a + y) = f a := by
  rw [h.inversion s, h.inversion s]
  refine congrArg _ (funext fun p => ?_)
  obtain k | k := lt_or_ge ‖t‖ ‖p‖
  · simp [z p k]
  rw [mul_add, ψ.map_add_eq_mul, s.eq_one (x := p * y) (le_trans (by simp only [norm_mul]; gcongr) l), mul_one]

theorem hat_period (z : ∀ a, f a ≠ 0 → ‖y * a‖ ≤ 1) : hat ψ f (p + y) = hat ψ f p := congrArg (integral _) <| funext fun a => by
  by_cases k : f a = 0
  · simp [k]
  rw [add_mul, neg_add, ψ.map_add_eq_mul, s.eq_one (x := -(y * a)) (by rw [norm_neg]; exact z a k), mul_one]

theorem Step.eq_zero (h : Step f) (ne : t ≠ 0) (z : ∀ p, ‖t‖ < ‖p‖ → hat ψ f p = 0) (l : ∀ a, f a ≠ 0 → ‖t * a‖ < 1) : f = 0 :=
  funext fun a => by_contra fun k => by
    have := l (a + t⁻¹) (by rwa [h.period s z (by simp [ne])])
    simpa [mul_add, ne] using (norm_sub_le_max _ _).trans_lt (max_lt this (l a k))

theorem Step.eq_zero_of_hat (h : Step f) (z : ∀ p ≠ 0, hat ψ f p = 0) : f = 0 := by
  obtain ⟨R, b⟩ := h.2.isBounded.exists_norm_le
  obtain ⟨r, ne, l⟩ := exists_large v R
  refine h.eq_zero s (inv_ne_zero ne) (fun p k => z p (norm_pos_iff.1 ((norm_nonneg _).trans_lt k))) fun a k => ?_
  rw [norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 ne)]
  exact (b a (subset_closure k)).trans_lt l

theorem Step.sharp (h : Step f) (ne : t ≠ 0) (z : ∀ p, ‖t‖ < ‖p‖ → hat ψ f p = 0) (l : ∀ a, f a ≠ 0 → ‖t * a‖ ≤ 1) (m : ‖t * a‖ ≤ 1) :
    f a = ‖t‖ * hat ψ f t := by
  have (x : Loc v) : f x * ψ (-(t * x)) = (closedBall 0 ‖t⁻¹‖).indicator (fun _ => f a) x := by
    have i : x ∈ closedBall 0 ‖t⁻¹‖ ↔ ‖t * x‖ ≤ 1 := by simp [← le_inv_mul_iff₀ (norm_pos_iff.2 ne)]
    by_cases k : ‖t * x‖ ≤ 1
    · rw [Set.indicator_of_mem (i.2 k), s.eq_one (by rwa [norm_neg])]
      simpa using (h.period s z k 0).trans (h.period s z m 0).symm
    rw [Set.indicator_of_notMem (i.not.2 k), not_imp_comm.1 (l x) k, zero_mul]
  simp only [hat, this, integral_indicator_const _ measurableSet_closedBall, volume_disc (inv_ne_zero ne)]
  simp [ne]

end RamanujanBound.Change.Lemma
