import Gln.GaussianModel.Ramanujan.LengthCategory.Defs
import Mathlib

namespace RamanujanBound.Colours

open Filter Topology MeasureTheory

noncomputable section

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (𝒞 : Colours Ω) {𝒞' : Colours Ω'} {α β δ : Type*}

structure IsStep (f : Ω → α) : Prop where
  finite : (Set.range f).Finite
  mem (s : Set α) : f ⁻¹' s ∈ 𝒞.sets

namespace IsStep

variable {𝒞} {f : Ω → α} {g : Ω → β}

theorem of_fibres (finite : (Set.range f).Finite) (h : ∀ a, f ⁻¹' {a} ∈ 𝒞.sets) : 𝒞.IsStep f :=
  ⟨finite, fun s => by
    convert 𝒞.sets.biSup_mem (finite.inter_of_left s) fun a _ => h a
    ext ω; simp⟩

theorem const (a : α) : 𝒞.IsStep fun _ => a :=
  ⟨Set.finite_range_const, fun s => by
    by_cases h : a ∈ s
    · rw [Set.preimage_const_of_mem h]; exact 𝒞.sets.top_mem
    · rw [Set.preimage_const_of_notMem h]; exact 𝒞.sets.bot_mem⟩

theorem comp (h : 𝒞.IsStep f) (u : α → β) : 𝒞.IsStep fun ω => u (f ω) :=
  ⟨Set.range_comp u f ▸ h.finite.image u, fun s => h.mem (u ⁻¹' s)⟩

theorem pair (h : 𝒞.IsStep f) (h' : 𝒞.IsStep g) : 𝒞.IsStep fun ω => (f ω, g ω) :=
  of_fibres ((h.finite.prod h'.finite).subset (Set.range_pair_subset ..)) fun a => by
    convert 𝒞.sets.inf_mem (h.mem {a.1}) (h'.mem {a.2})
    ext; simp [Prod.ext_iff]

theorem comp₂ (h : 𝒞.IsStep f) (h' : 𝒞.IsStep g) (u : α → β → δ) : 𝒞.IsStep fun ω => u (f ω) (g ω) := (h.pair h').comp u.uncurry

theorem indicator [Zero α] (B : 𝒞) (a : α) : 𝒞.IsStep ((B : Set Ω).indicator fun _ => a) := by
  classical
  refine (of_fibres (f := (· ∈ (B : Set Ω))) (Set.toFinite _) fun p => ?_).comp (if · then a else 0)
  by_cases h : p
  · convert B.2; ext; simp [h]
  · convert Bᶜ.2; ext; simp [h]

theorem measurable [MeasurableSpace α] (h : 𝒞.IsStep f) : Measurable f := fun s _ => 𝒞.measurable _ (h.mem s)

theorem bounded [Norm α] (h : 𝒞.IsStep f) : ∃ c, ∀ ω, ‖f ω‖ ≤ c := (h.comp norm).finite.bddAbove.imp fun _ b ω => b ⟨ω, rfl⟩

end IsStep

def Regulated (f : Ω → ℂ) : Prop := ∀ ε > 0, ∃ g, 𝒞.IsStep g ∧ ∀ ω, ‖f ω - g ω‖ ≤ ε

variable {𝒞} in
theorem IsStep.regulated {f : Ω → ℂ} (h : 𝒞.IsStep f) : 𝒞.Regulated f := fun _ l => ⟨f, h, by simp [l.le]⟩

namespace Regulated

variable {𝒞} {f g : Ω → ℂ}

theorem bounded (h : 𝒞.Regulated f) : ∃ c, ∀ ω, ‖f ω‖ ≤ c :=
  let ⟨g, s, l⟩ := h 1 one_pos
  let ⟨c, b⟩ := s.bounded
  ⟨c + 1, fun ω => (norm_le_insert' _ (g ω)).trans (add_le_add (b ω) (l ω))⟩

theorem comp₂ (h : 𝒞.Regulated f) (h' : 𝒞.Regulated g) (u : ℂ × ℂ → ℂ) (hu : Continuous u := by fun_prop) :
    𝒞.Regulated fun ω => u (f ω, g ω) := fun ε pos => by
  obtain ⟨a, ha⟩ := h.bounded
  obtain ⟨b, hb⟩ := h'.bounded
  obtain ⟨δ, l, H⟩ := Metric.uniformContinuousOn_iff_le.1
    (((isCompact_closedBall 0 (a + 1)).prod (isCompact_closedBall 0 (b + 1))).uniformContinuousOn_of_continuous hu.continuousOn) ε pos
  obtain ⟨f', s, hf⟩ := h (min δ 1) (by positivity)
  obtain ⟨g', s', hg⟩ := h' (min δ 1) (by positivity)
  simp only [le_min_iff] at hf hg
  refine ⟨_, (s.pair s').comp u, fun ω => dist_eq_norm (u _) _ ▸ H _ ?_ _ ?_ (by simp [dist_eq_norm, hf ω, hg ω])⟩ <;>
    simp only [Set.mem_prod, mem_closedBall_zero_iff] <;> constructor <;>
    linarith [ha ω, hb ω, norm_le_insert (f ω) (f' ω), norm_le_insert (g ω) (g' ω), hf ω, hg ω]

theorem measurable (h : 𝒞.Regulated f) : Measurable f := by
  choose g s l using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  exact measurable_of_tendsto_metrizable (fun n => (s n).measurable) (tendsto_pi_nhds.2 fun ω => tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (by simp) (fun n => (norm_sub_rev ..).trans_le (l n ω)) tendsto_one_div_add_atTop_nhds_zero_nat))

theorem integrable (h : 𝒞.Regulated f) : Integrable f 𝒞.μ :=
  let ⟨c, b⟩ := h.bounded
  .of_bound h.measurable.aestronglyMeasurable c (.of_forall b)

theorem of_bounded (m : ∀ s, MeasurableSet s → f ⁻¹' s ∈ 𝒞.sets) {c : ℝ} (b : ∀ ω, ‖f ω‖ ≤ c) : 𝒞.Regulated f := fun ε pos => by
  have round (u : ℂ → ℝ) (hu : Measurable u) (l : ∀ z, |u z| ≤ ‖z‖) : ∃ g, 𝒞.IsStep g ∧ ∀ ω, |u (f ω) - g ω| ≤ ε / 2 := by
    have : 𝒞.IsStep fun ω => ⌊u (f ω) / (ε / 2)⌋ := by
      refine ⟨(Set.finite_Icc ⌊-c / (ε / 2)⌋ ⌊c / (ε / 2)⌋).subset (Set.range_subset_iff.2 fun ω => ?_),
        fun s => m _ ((hu.div_const _).floor (.of_discrete (s := s)))⟩
      obtain ⟨_, _⟩ := abs_le.1 ((l _).trans (b ω))
      constructor <;> gcongr
    exact ⟨_, this.comp (· * (ε / 2)), fun ω => (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (half_pos pos))).trans_le
      (Int.sub_floor_div_mul_lt _ (half_pos pos)).le⟩
  obtain ⟨x, s, hx⟩ := round _ Complex.measurable_re Complex.abs_re_le_norm
  obtain ⟨y, s', hy⟩ := round _ Complex.measurable_im Complex.abs_im_le_norm
  exact ⟨_, s.comp₂ s' Complex.mk, fun ω => (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (hx ω) (hy ω)).trans (by simp))⟩

theorem comap (h : 𝒞.Regulated f) {u : Ω' → Ω} (hu : ∀ B ∈ 𝒞.sets, u ⁻¹' B ∈ 𝒞'.sets) : 𝒞'.Regulated fun ω => f (u ω) := fun ε pos =>
  let ⟨g, s, l⟩ := h ε pos
  ⟨g ∘ u, ⟨s.finite.subset (Set.range_comp_subset_range ..), fun t => hu _ (s.mem t)⟩, fun _ => l _⟩

end Regulated

def seqs : Subalgebra ℂ (ℕ → Ω → ℂ) where
  carrier := {f | (∀ n, 𝒞.Regulated (f n)) ∧ ∃ c, ∀ n ω, ‖f n ω‖ ≤ c}
  mul_mem' := fun ⟨h, a, ha⟩ ⟨h', b, hb⟩ => ⟨fun n => (h n).comp₂ (h' n) fun z => z.1 * z.2, a * b, fun n ω => norm_mul_le_of_le (ha n ω) (hb n ω)⟩
  add_mem' := fun ⟨h, a, ha⟩ ⟨h', b, hb⟩ => ⟨fun n => (h n).comp₂ (h' n) fun z => z.1 + z.2, a + b, fun n ω => norm_add_le_of_le (ha n ω) (hb n ω)⟩
  algebraMap_mem' z := ⟨fun _ => (IsStep.const z).regulated, ‖z‖, by simp⟩

def null : Ideal 𝒞.seqs where
  carrier := {f | ∀ ε > 0, ∀ᶠ n in atTop, ∀ ω, ‖f.1 n ω‖ ≤ ε}
  zero_mem' _ l := by simp [l.le]
  add_mem' h h' ε l := ((h _ (half_pos l)).and (h' _ (half_pos l))).mono fun n b ω => add_halves ε ▸ norm_add_le_of_le (b.1 ω) (b.2 ω)
  smul_mem' := fun ⟨_, _, c, b⟩ _ h ε l => (h (ε / (|c| + 1)) (by positivity)).mono fun n b' ω =>
    (norm_mul_le_of_le ((b n ω).trans (show c ≤ |c| + 1 by grind)) (b' ω)).trans (by field_simp; rfl)

def Coeff : Type := 𝒞.seqs ⧸ 𝒞.null

instance : CommRing 𝒞.Coeff := inferInstanceAs (CommRing (_ ⧸ _))
instance : Algebra ℂ 𝒞.Coeff := inferInstanceAs (Algebra ℂ (_ ⧸ _))

def toCoeff : 𝒞.seqs →ₐ[ℂ] 𝒞.Coeff := Ideal.Quotient.mkₐ ℂ _

theorem toCoeff_surjective : Function.Surjective 𝒞.toCoeff := Ideal.Quotient.mk_surjective

variable {𝒞}

theorem toCoeff_eq_iff {f g : 𝒞.seqs} : 𝒞.toCoeff f = 𝒞.toCoeff g ↔ ∀ ε > 0, ∀ᶠ n in atTop, ∀ ω, ‖f.1 n ω - g.1 n ω‖ ≤ ε :=
  Ideal.Quotient.eq

theorem exists_steps (x : 𝒞.Coeff) : ∃ f : 𝒞.seqs, (∀ n, 𝒞.IsStep (f.1 n)) ∧ 𝒞.toCoeff f = x := by
  obtain ⟨⟨f, h, c, b⟩, rfl⟩ := 𝒞.toCoeff_surjective x
  choose g s l using fun n : ℕ => h n (1 / (n + 1)) (by positivity)
  refine ⟨⟨g, fun n => (s n).regulated, c + 1, fun n ω => (norm_le_insert (f n ω) _).trans (add_le_add (b n ω) ((l n ω).trans ?_))⟩, s,
    (toCoeff_eq_iff.2 fun ε pos => ?_).symm⟩
  · exact div_le_one_of_le₀ (by simp) (by positivity)
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono fun n a ω => (l n ω).trans a

@[simps] def Regulated.seq {f : Ω → ℂ} (h : 𝒞.Regulated f) : 𝒞.seqs := ⟨fun _ => f, fun _ => h, h.bounded.imp fun _ b _ => b⟩

section

variable (u : Ω' → Ω) (hu : ∀ B ∈ 𝒞.sets, u ⁻¹' B ∈ 𝒞'.sets)

def comapSeq : 𝒞.seqs →ₐ[ℂ] 𝒞'.seqs :=
  ⟨⟨⟨⟨fun f => ⟨fun n ω => f.1 n (u ω), fun n => (f.2.1 n).comap hu, f.2.2.imp fun _ b n ω => b n (u ω)⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
    fun _ => rfl⟩

@[simp] theorem comapSeq_apply (f n ω) : (comapSeq u hu f).1 n ω = f.1 n (u ω) := rfl

def comapCoeff : 𝒞.Coeff →ₐ[ℂ] 𝒞'.Coeff := Ideal.quotientMapₐ _ (comapSeq u hu) fun _ h ε l => (h ε l).mono fun _ b _ => b _

@[simp] theorem comapCoeff_toCoeff (f) : comapCoeff u hu (𝒞.toCoeff f) = 𝒞'.toCoeff (comapSeq u hu f) := rfl

end

variable {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]

theorem preimage_smul_mem (γ : Γ) (B) (h : B ∈ 𝒞.sets) : (γ • ·) ⁻¹' B ∈ 𝒞.sets := Set.preimage_smul γ B ▸ Invariant.smul_mem _ _ h

variable (𝒞 Γ) in
def rep : Representation ℂ Γ 𝒞.Coeff where
  toFun γ := (comapCoeff _ (preimage_smul_mem γ⁻¹)).toLinearMap
  map_one' := LinearMap.ext (𝒞.toCoeff_surjective.forall.2 fun f => congrArg 𝒞.toCoeff (by ext; simp))
  map_mul' γ δ := LinearMap.ext (𝒞.toCoeff_surjective.forall.2 fun f => congrArg 𝒞.toCoeff (by ext; simp [mul_smul]))

theorem rep_apply (γ : Γ) (f) : 𝒞.rep Γ γ f = comapCoeff _ (preimage_smul_mem γ⁻¹) f := rfl
@[simp] theorem rep_toCoeff (γ : Γ) (f) : 𝒞.rep Γ γ (𝒞.toCoeff f) = 𝒞.toCoeff (comapSeq _ (preimage_smul_mem γ⁻¹) f) := rfl
@[simp] theorem rep_mul (γ : Γ) (f g) : 𝒞.rep Γ γ (f * g) = 𝒞.rep Γ γ f * 𝒞.rep Γ γ g := by simp [rep_apply]
@[simp] theorem rep_one (γ : Γ) : 𝒞.rep Γ γ 1 = 1 := by simp [rep_apply]

@[simps] def starSeq (f : 𝒞.seqs) : 𝒞.seqs :=
  ⟨star f.1, fun n => (f.2.1 n).comp₂ (f.2.1 n) fun z => star z.1, by simpa using f.2.2⟩

instance : Star 𝒞.Coeff := ⟨Ideal.quotientMap 𝒞.null (I := 𝒞.null)
  ⟨⟨⟨starSeq, by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩ fun _ h ε l => by simpa using h ε l⟩

@[simp] theorem star_toCoeff (f) : star (𝒞.toCoeff f) = 𝒞.toCoeff (starSeq f) := rfl

instance : StarRing 𝒞.Coeff where
  star_involutive := 𝒞.toCoeff_surjective.forall.2 fun _ => congrArg 𝒞.toCoeff (by ext; simp)
  star_mul := 𝒞.toCoeff_surjective.forall₂.2 fun _ _ => congrArg 𝒞.toCoeff (by ext; simp [mul_comm])
  star_add := 𝒞.toCoeff_surjective.forall₂.2 fun _ _ => congrArg 𝒞.toCoeff (by ext; simp)

instance : StarModule ℂ 𝒞.Coeff := ⟨fun _ => 𝒞.toCoeff_surjective.forall.2 fun _ => congrArg 𝒞.toCoeff (by ext; simp)⟩

theorem norm_integral_le {f : Ω → ℂ} {c : ℝ} (b : ∀ ω, ‖f ω‖ ≤ c) : ‖∫ ω, f ω ∂𝒞.μ‖ ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := 𝒞.μ) (.of_forall b)

variable (𝒞)

theorem exists_mean : ∃ m : 𝒞.Coeff →ₗ[ℂ] ℂ, ∀ f : 𝒞.seqs, Tendsto (fun n => ∫ ω, f.1 n ω ∂𝒞.μ) (hyperfilter ℕ) (𝓝 (m (𝒞.toCoeff f))) := by
  have (f : 𝒞.seqs) : ∃ z, Tendsto (fun n => ∫ ω, f.1 n ω ∂𝒞.μ) (hyperfilter ℕ) (𝓝 z) :=
    let ⟨c, b⟩ := f.2.2
    ((isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' ((hyperfilter ℕ).map _)
      (Ultrafilter.mem_map.2 (univ_mem' fun n => mem_closedBall_zero_iff.2 (𝒞.norm_integral_le (b n))))).imp fun _ => And.right
  choose m t using this
  let l : 𝒞.seqs →ₗ[ℂ] ℂ := ⟨⟨m, fun f g => tendsto_nhds_unique (t _)
    (((t f).add (t g)).congr fun n => (integral_add (f.2.1 n).integrable (g.2.1 n).integrable).symm)⟩,
    fun z f => tendsto_nhds_unique (t _) (((t f).const_mul z).congr fun n => (integral_const_mul ..).symm)⟩
  refine ⟨(𝒞.null.restrictScalars ℂ).liftQ l fun f h => tendsto_nhds_unique (t f) (.mono_left ?_ Nat.hyperfilter_le_atTop), t⟩
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => (h ε pos).mono fun n b => mem_closedBall_zero_iff.2 (norm_integral_le b)

def mean : 𝒞.Coeff →ₗ[ℂ] ℂ := 𝒞.exists_mean.choose

variable {𝒞}

theorem tendsto_mean (f : 𝒞.seqs) : Tendsto (fun n => ∫ ω, f.1 n ω ∂𝒞.μ) (hyperfilter ℕ) (𝓝 (𝒞.mean (𝒞.toCoeff f))) := 𝒞.exists_mean.choose_spec f

theorem mean_eq {f : 𝒞.seqs} {z : ℂ} (h : ∀ n, ∫ ω, f.1 n ω ∂𝒞.μ = z) : 𝒞.mean (𝒞.toCoeff f) = z :=
  tendsto_nhds_unique (tendsto_mean f) (by simp [h])

theorem IsStep.integral_eq {f : Ω → ℂ} (h : 𝒞.IsStep f) {s : Finset ℂ} (m : ∀ ω, f ω ∈ s) : ∫ ω, f ω ∂𝒞.μ = ∑ z ∈ s, 𝒞.μ.real (f ⁻¹' {z}) • z := by
  let g : SimpleFunc Ω ℂ := ⟨f, fun _ => 𝒞.measurable _ (h.mem _), h.finite⟩
  exact (g.integral_eq_integral h.regulated.integrable).symm.trans (g.integral_eq_sum_of_subset
    ((Finset.filter_subset ..).trans (SimpleFunc.forall_mem_range.2 m)))

theorem Regulated.integral_comap {f : Ω → ℂ} (h : 𝒞.Regulated f) {u : Ω' → Ω} (hu : ∀ B ∈ 𝒞.sets, u ⁻¹' B ∈ 𝒞'.sets)
    (m : ∀ B ∈ 𝒞.sets, 𝒞'.μ (u ⁻¹' B) = 𝒞.μ B) : ∫ ω, f (u ω) ∂𝒞'.μ = ∫ ω, f ω ∂𝒞.μ := by
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨g, s, l⟩ := h _ (half_pos pos)
  have s' : 𝒞'.IsStep fun ω => g (u ω) := ⟨s.finite.subset (Set.range_comp_subset_range ..), fun t => hu _ (s.mem t)⟩
  have e : ∫ ω, g (u ω) ∂𝒞'.μ = ∫ ω, g ω ∂𝒞.μ := by
    rw [s.integral_eq (s := s.finite.toFinset) (by simp), s'.integral_eq (s := s.finite.toFinset) (by simp)]
    exact Finset.sum_congr rfl fun z _ => congr($(m _ (s.mem {z})).toReal • z)
  have a := 𝒞.norm_integral_le l
  have b := 𝒞'.norm_integral_le fun ω => l (u ω)
  rw [integral_sub h.integrable s.regulated.integrable, ← dist_eq_norm] at a
  rw [integral_sub (h.comap hu).integrable s'.regulated.integrable, e, ← dist_eq_norm] at b
  linarith [dist_triangle_right (∫ ω, f (u ω) ∂𝒞'.μ) (∫ ω, f ω ∂𝒞.μ) (∫ ω, g ω ∂𝒞.μ)]

theorem mean_comapCoeff {u : Ω' → Ω} (hu : ∀ B ∈ 𝒞.sets, u ⁻¹' B ∈ 𝒞'.sets) (m : ∀ B ∈ 𝒞.sets, 𝒞'.μ (u ⁻¹' B) = 𝒞.μ B) (f) :
    𝒞'.mean (comapCoeff u hu f) = 𝒞.mean f := by
  obtain ⟨f, rfl⟩ := 𝒞.toCoeff_surjective f
  exact tendsto_nhds_unique (tendsto_mean (comapSeq u hu f)) ((tendsto_mean f).congr fun n => ((f.2.1 n).integral_comap hu m).symm)

@[simp] theorem mean_rep (γ : Γ) (f) : 𝒞.mean (𝒞.rep Γ γ f) = 𝒞.mean f :=
  mean_comapCoeff _ (fun B h => Set.preimage_smul γ⁻¹ B ▸ Invariant.measure_smul _ _ h) f

end

end RamanujanBound.Colours
