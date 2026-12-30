import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean

noncomputable section
namespace SteinbergForms.Definite.Tests
open MeasureTheory Filter Topology Function
open IsLattice (Periodic)
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false

variable {Λ G X : Type} [Group Λ] [Group G] [TopologicalSpace G] [MeasureSpace G] [Group X] [TopologicalSpace X] [MeasureSpace X]

def slide (f φ : G → ℝ) (x : G) : ℝ := ∫ g, f g * φ (x * g)

def conv (f ψ : G → ℝ) : G → ℝ := slide (ψ ·⁻¹) f

def push (π : X →* G) (ψ : G → ℝ) (φ : X → ℝ) (u : G) : ℝ := ∫ x, ψ (u⁻¹ * π x) * φ x

structure Bounded (φ : G → ℝ) : Prop where
  continuous : Continuous φ
  le : ∃ C, ∀ x, ‖φ x‖ ≤ C

def FiniteOn (d : Λ →* G) (f : G → ℝ) : Prop :=
  ∃ V : Submodule ℝ (G → ℝ), FiniteDimensional ℝ V ∧ ∀ φ, Bounded φ → Periodic d φ → slide f φ ∈ V

structure IsBump (S : Set G) (ψ : G → ℝ) : Prop extends Bounded ψ where
  integrable : Integrable ψ
  nonneg (x) : 0 ≤ ψ x
  ne_zero : ψ 1 ≠ 0
  support : support ψ ⊆ S

def Approaches (f : ℕ → G → ℝ) (S : Set G) : Prop :=
  (∀ i, Integrable (f i)) ∧ ∃ ψ, IsBump S ψ ∧ Tendsto (fun i => ∫ g, |f i g - ψ g|) atTop (𝓝 0)

theorem Bounded.of_periodic {d : Λ →* G} [IsLattice d] {φ} (c : Continuous φ) (p : Periodic d φ) : Bounded φ :=
  let ⟨_, k, move⟩ := IsLattice.cocompact (d := d)
  ⟨c, (k.exists_bound_of_continuousOn c.continuousOn).imp fun _ l x => (move x).elim fun γ h => p γ x ▸ l _ h⟩

theorem support_slide {O : Subgroup G} {f ψ : G → ℝ} (a : support f ⊆ O) (b : support ψ ⊆ O) : support (slide f ψ) ⊆ O := fun _ z =>
  (exists_ne_zero_of_integral_ne_zero z).elim fun _ z => (O.mul_mem_cancel_right (a (left_ne_zero_of_mul z))).1 (b (right_ne_zero_of_mul z))

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [(volume : Measure G).IsHaarMeasure] {f f' φ ψ ψ' : G → ℝ}

theorem Bounded.shift (h : Bounded φ) (x) : Bounded fun g => φ (x * g) := ⟨h.1.comp (by fun_prop), h.2.imp fun _ l _ => l _⟩

theorem Bounded.integrable_mul (h : Bounded φ) (i : Integrable f) : Integrable fun g => f g * φ g :=
  h.2.elim fun _ l => i.mul_bdd h.1.aestronglyMeasurable (.of_forall l)

protected theorem Bounded.slide (h : Bounded φ) (i : Integrable f) : Bounded (slide f φ) := by
  obtain ⟨c, C, l⟩ := id h
  have k (x) : ∀ᵐ g, ‖f g * φ (x * g)‖ ≤ ‖f g‖ * C := .of_forall fun _ => norm_mul_le_of_le le_rfl (l _)
  exact ⟨continuous_of_dominated (fun x => ((h.shift x).integrable_mul i).1) k (i.norm.mul_const _) (.of_forall fun _ => by fun_prop),
    _, fun x => norm_integral_le_of_norm_le (i.norm.mul_const _) (k x)⟩

theorem slide_twist {α : G ≃ₜ* G} (p : MeasurePreserving α) (a : ∀ᵐ g, f (α g) = f g) (b : ∀ g, φ (α g) = φ g) (x) : slide f φ (α x) = slide f φ x :=
  (p.integral_comp α.toHomeomorph.measurableEmbedding _).symm.trans (integral_congr_ae (a.mono fun g e => by simp only [e, ← map_mul, b]))

variable [IsTopologicalGroup X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] {π : X →* G} {c : ℝ≥0}

theorem push_apply (φ x) : push π ψ φ (π x) = slide (ψ ∘ π) φ x := (integral_mul_left_eq_self _ x).symm.trans (by simp [slide])

theorem push_conv (p : MeasurePreserving π volume (c • volume)) (a : Integrable f) (b : Integrable ψ) {φ} (h : Bounded φ) :
    push π (conv f ψ) φ = slide f (push π ψ φ) := funext fun u => by
  have := p.measurable
  obtain ⟨C, l⟩ := h.2
  have i : Integrable (fun q : G × X => f q.1 * ψ ((u * q.1)⁻¹ * π q.2)) (volume.prod volume) := ((MeasurePreserving.id volume).skew_product
    (g := fun g x => (u * g)⁻¹ * π x) (by fun_prop) (.of_forall fun g => ((measurePreserving_mul_left _ (u * g)⁻¹).comp p).map_eq)).integrable_comp_of_integrable
      (a.mul_prod b.smul_measure_nnreal)
  have e (y) : conv f ψ y = ∫ g, f g * ψ (g⁻¹ * y) := .trans (by simp [conv, slide, mul_comm]) (integral_mul_left_eq_self _ y)
  have := integral_integral_swap (f := fun g x => f g * ψ ((u * g)⁻¹ * π x) * φ x) (i.mul_bdd (h.1.comp continuous_snd).aestronglyMeasurable (.of_forall fun _ => l _))
  simpa only [push, slide, e, ← integral_mul_const, ← integral_const_mul, mul_inv_rev, mul_assoc] using this.symm

theorem slide_conv (a : Integrable f) (b : Integrable ψ) (h : Bounded φ) : slide (conv f ψ) φ = slide f (slide ψ φ) := by
  have e (ψ) : push (.id G) ψ φ = slide ψ φ := funext (push_apply (π := .id G) φ)
  simpa only [e] using push_conv (π := .id G) (c := 1) (by simpa using MeasurePreserving.id volume) a b h

theorem FiniteOn.cover {d : Λ →* X} (h : FiniteOn (π.comp d) f) (o : IsOpenQuotientMap π) (p : MeasurePreserving π volume (c • volume))
    (a : Integrable f) (b : Integrable ψ) : FiniteOn d (conv f ψ ∘ π) := by
  obtain ⟨V, _, mem⟩ := h
  refine ⟨V.map (.funLeft ℝ ℝ π), inferInstance, fun φ h per => ⟨_, mem (push π ψ φ) ?_ fun γ => o.surjective.forall.2 fun x => ?_,
    push_conv p a b h ▸ funext (push_apply φ)⟩⟩
  · obtain ⟨k, C, l⟩ := h.slide (p.integrable_comp_of_integrable b.smul_measure_nnreal)
    exact ⟨o.continuous_comp_iff.1 (by simpa only [comp_def, push_apply] using k), C, by simpa only [o.surjective.forall, push_apply]⟩
  · simp only [MonoidHom.comp_apply, ← map_mul, push_apply, slide, mul_assoc, per γ]

protected theorem FiniteOn.conv {d : Λ →* G} (h : FiniteOn d f) (a : Integrable f) (b : Integrable ψ) : FiniteOn d (conv f ψ) :=
  FiniteOn.cover (π := .id G) (c := 1) h .id (by simpa using MeasurePreserving.id volume) a b

variable [(volume : Measure G).IsMulRightInvariant]

theorem slide_self_inv (x) : slide f f x⁻¹ = slide f f x := (integral_mul_left_eq_self _ x).symm.trans (by simp [slide, mul_comm])

theorem integrable_shear (a : Integrable f) (b : Integrable ψ) : Integrable (fun p : G × G => f p.1 * ψ (p.2 * p.1)) (volume.prod volume) :=
  (measurePreserving_prod_mul_right volume volume).integrable_comp_of_integrable (a.mul_prod b)

theorem integrable_slide (a : Integrable f) (b : Integrable ψ) : Integrable (slide f ψ) := (integrable_shear a b).integral_prod_right

theorem integral_slide (a : Integrable f) (b : Integrable ψ) : ∫ u, slide f ψ u = (∫ g, f g) * ∫ g, ψ g :=
  (integral_integral_swap (f := fun g u => f g * ψ (u * g)) (integrable_shear a b)).symm.trans
    (by simp only [integral_const_mul, integral_mul_right_eq_self ψ, integral_mul_const])

theorem exists_majorant [T2Space G] (a : Integrable f) (h : Bounded ψ) (k : HasCompactSupport ψ) :
    ∃ b : G → ℝ, Integrable b ∧ ∀ᶠ v in 𝓝 1, ∀ u, |slide f ψ u| ≤ b (v * u) := by
  obtain ⟨⟨V, c, mem⟩, C, l⟩ := And.intro (exists_compact_mem_nhds (1 : G)) h.2
  replace c := c.mul k.isCompact
  refine ⟨_, integrable_slide a.norm ((integrableOn_const (C := C) c.measure_ne_top).integrable_indicator c.measurableSet), mem_of_superset mem fun v m u =>
    norm_integral_le_of_norm_le (f := fun g => f g * ψ (u * g)) (a.norm.mul_bdd ((measurable_const.indicator c.measurableSet).comp (measurable_const_mul _)).aestronglyMeasurable
      (.of_forall fun _ => norm_indicator_le_norm_self _ _)) (.of_forall fun g => norm_mul_le_of_le le_rfl ?_)⟩
  by_cases z : ψ (u * g) = 0
  · simpa [z] using Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans (l 1)) _
  · rw [mul_assoc, Set.indicator_of_mem (Set.mul_mem_mul m (subset_tsupport _ z))]; exact l _

theorem integral_slide_sub (a : Integrable f) (a' : Integrable f') (b : Integrable ψ) (b' : Integrable ψ') : ∫ u, |slide f ψ u - slide f' ψ' u| ≤
    ((∫ g, |f g - f' g|) + ∫ g, |f' g|) * ((∫ g, |ψ g - ψ' g|) + ∫ g, |ψ' g|) - (∫ g, |f' g|) * ∫ g, |ψ' g| := by
  have s := (a.sub' a').abs.fun_add a'.abs
  have t := (b.sub' b').abs.fun_add b'.abs
  rw [← integral_add (a.sub' a').abs a'.abs, ← integral_add (b.sub' b').abs b'.abs, ← integral_slide s t, ← integral_slide a'.abs b'.abs,
    ← integral_sub (integrable_slide s t) (integrable_slide a'.abs b'.abs)]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((integrable_slide s t).sub' (integrable_slide a'.abs b'.abs)) ?_
  filter_upwards [(integrable_shear a b).prod_left_ae, (integrable_shear a' b').prod_left_ae, (integrable_shear s t).prod_left_ae,
    (integrable_shear a'.abs b'.abs).prod_left_ae] with u i j k l
  simp only [slide, ← integral_sub i j, ← integral_sub k l]
  refine abs_integral_le_integral_abs.trans (integral_mono (i.sub' j).abs (k.sub' l) fun g => ?_)
  have := abs_add_three ((f g - f' g) * (ψ (u * g) - ψ' (u * g))) (f' g * (ψ (u * g) - ψ' (u * g))) ((f g - f' g) * ψ' (u * g))
  exact (congrArg abs (by ring)).trans_le (this.trans_eq (by simp only [abs_mul]; ring))

variable {S T W : Set G} {s t : ℕ → G → ℝ}

theorem IsBump.integral_pos (a : IsBump S f) (b : Bounded φ) (l : ∀ g ∈ S, 0 ≤ φ g) (z : φ 1 ≠ 0) : 0 < ∫ g, f g * φ g :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1) (a.continuous.mul b.1) (b.integrable_mul a.integrable)
    (fun g => (eq_or_ne (f g) 0).elim (by simp +contextual) fun z => mul_nonneg (a.nonneg g) (l g (a.support z))) (mul_ne_zero a.ne_zero z)

protected theorem Approaches.slide (a : Approaches s S) (b : Approaches t T) (h : ∀ g ∈ S, ∀ x, x * g ∈ T → x ∈ W) :
    Approaches (fun i => slide (s i) (t i)) W := by
  obtain ⟨⟨i, f, a, u⟩, j, ψ, b, v⟩ := And.intro a b
  refine ⟨fun k => integrable_slide (i k) (j k), slide f ψ, ⟨b.toBounded.slide a.integrable, integrable_slide a.integrable b.integrable,
    fun _ => integral_nonneg fun _ => mul_nonneg (a.nonneg _) (b.nonneg _), by simpa [slide] using (a.integral_pos b.1 (fun _ _ => b.nonneg _) b.ne_zero).ne',
    fun x z => (exists_ne_zero_of_integral_ne_zero z).elim fun g z => h g (a.support (left_ne_zero_of_mul z)) x (b.support (right_ne_zero_of_mul z))⟩,
    squeeze_zero (fun _ => by positivity) (fun k => integral_slide_sub (i k) a.integrable (j k) b.integrable) ?_⟩
  simpa using ((u.add_const (∫ g, |f g|)).mul (v.add_const (∫ g, |ψ g|))).sub_const ((∫ g, |f g|) * ∫ g, |ψ g|)

theorem Approaches.exists_pos (a : Approaches s S) (b : Bounded φ) (pos : ∀ g ∈ S, 0 < φ g) : ∃ i, 0 < ∫ g, s i g * φ g := by
  obtain ⟨⟨i, f, a, u⟩, C, l⟩ := And.intro a b.2
  refine (Tendsto.eventually_const_lt (f := fun i => ∫ g, s i g * φ g) (l := atTop) (a.integral_pos b (fun g m => (pos g m).le) (pos 1 (a.support a.ne_zero)).ne') ?_).exists
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => ?_) (zero_mul C ▸ u.mul_const C))
  rw [← integral_sub (b.integrable_mul (i k)) (b.integrable_mul a.integrable), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (((i k).sub' a.integrable).abs.mul_const C) (.of_forall fun g => by rw [← sub_mul]; exact norm_mul_le_of_le le_rfl (l g))

end SteinbergForms.Definite.Tests
