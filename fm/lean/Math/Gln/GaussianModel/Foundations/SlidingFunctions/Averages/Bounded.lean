import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.FlagDistance

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {y y' z : α → L.SubspaceFlag} {f g : α → ℝ}

@[fun_prop] def SqMeasurable (y : α → L.SubspaceFlag) : Prop := StronglyMeasurable fun x => Sq.mk (y x)

@[fun_prop] structure BddFlags (y : α → L.SubspaceFlag) : Prop where
  measurable : SqMeasurable y
  bounded : ∃ B, ∀ x, ‖y x‖ ≤ B

@[fun_prop] structure BddReal (f : α → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ B, ∀ x, |f x| ≤ B

attribute [fun_prop] BddFlags.measurable BddReal.measurable

theorem Averages.dist_le_d2 (y z : L.SubspaceFlag) : dist y z ≤ d2 y z := by simpa using Flag.dist_le_d2 y z

theorem Averages.continuous_of_le {F : L.SubspaceFlag → ℝ} (C : ℝ) (h : ∀ y z, F y - F z ≤ C * d2 y z) : Continuous fun y : Sq (L.Sub Unit) => F y.1 :=
  (LipschitzWith.of_le_add_mul' C fun y z => sub_le_iff_le_add'.1 (h y.1 z.1)).continuous

namespace SqMeasurable

@[fun_prop] theorem const (y : L.SubspaceFlag) : SqMeasurable fun _ : α => y := stronglyMeasurable_const
@[fun_prop] theorem comp {g : β → α} (h : SqMeasurable y) (k : Measurable g) : SqMeasurable fun x => y (g x) := (StronglyMeasurable.comp_measurable h k :)

theorem of_countable [Countable α] [MeasurableSingletonClass α] (y : α → L.SubspaceFlag) : SqMeasurable y := StronglyMeasurable.of_discrete

theorem map {F : L.SubspaceFlag → L.SubspaceFlag} (h : SqMeasurable y) (l : ∀ y z, d2 (F y) (F z) ≤ d2 y z) : SqMeasurable fun x => F (y x) :=
  (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (F y.1)) fun _ _ => l ..).continuous.comp_stronglyMeasurable h

@[fun_prop] theorem aut (h : SqMeasurable y) (τ : Aut L) : SqMeasurable fun x => τ • y x := h.map (by simp)

@[fun_prop] theorem add (h : SqMeasurable y) (k : SqMeasurable z) : SqMeasurable fun x => y x + z x :=
  (Sq.continuous_add.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k) :)

@[fun_prop] theorem smul (h : SqMeasurable y) (k : Measurable f) : SqMeasurable fun x => f x • y x :=
  (Sq.continuous_smul.comp_stronglyMeasurable (k.stronglyMeasurable.prodMk h) :)

@[fun_prop] theorem shift (h : SqMeasurable y) (k : Measurable f) : SqMeasurable fun x => (y x).shift (f x) :=
  (Sq.continuous_shift.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k.stronglyMeasurable) :)

theorem ite {P : α → Prop} [DecidablePred P] (u : MeasurableSet {x | P x}) (h : SqMeasurable y) (k : SqMeasurable z) :
    SqMeasurable fun x => if P x then y x else z x := by
  simp only [SqMeasurable, apply_ite Sq.mk]; exact StronglyMeasurable.ite u h k

theorem indicator {U : Set α} (h : SqMeasurable y) (u : MeasurableSet U) : SqMeasurable (U.indicator y) := by classical exact ite u h (const 0)

theorem choice [Countable β] [MeasurableSingletonClass β] {y : β → α → L.SubspaceFlag} {i : α → β} (h : ∀ b, SqMeasurable (y b)) (k : Measurable i) :
    SqMeasurable fun x => y (i x) x := by
  borelize (Sq (L.Sub Unit))
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨(measurable_from_prod_countable_right (f := fun x : β × α => Sq.mk (y x.1 x.2))
    fun b => StronglyMeasurable.measurable (h b)).comp (k.prodMk measurable_id), ?_⟩
  exact (TopologicalSpace.IsSeparable.iUnion fun b => StronglyMeasurable.isSeparable_range (h b)).mono
    (range_subset_iff.2 fun x => mem_iUnion.2 ⟨i x, x, rfl⟩)

theorem measurable_apply (h : SqMeasurable y) (F : L.SubspaceFlag → α → ℝ) (m : ∀ y, Measurable (F y)) (c : ∀ x, Continuous fun y : Sq _ => F y.1 x) :
    Measurable fun x => F (y x) x :=
  measurable_of_tendsto_metrizable (fun n => (StronglyMeasurable.approx h n).measurable_bind (fun y => F y.1) fun _ => m _)
    (tendsto_pi_nhds.2 fun x => ((c x).tendsto _).comp (StronglyMeasurable.tendsto_approx h x))

@[fun_prop] theorem norm (h : SqMeasurable y) : Measurable fun x => ‖y x‖ := (Sq.continuous_norm.comp_stronglyMeasurable h).measurable

@[fun_prop] theorem mean (h : SqMeasurable y) : Measurable fun x => (y x).mean :=
  ((continuous_mean.comp Sq.continuous_val).comp_stronglyMeasurable h).measurable

@[fun_prop] theorem height (h : SqMeasurable y) : Measurable fun x => (y x).height := by
  borelize (Sq (L.Sub Unit))
  exact (lowerSemicontinuous_height.comp Sq.continuous_val).measurable.comp (StronglyMeasurable.measurable h)

variable (h : SqMeasurable y) (k : SqMeasurable z)
include h k

@[fun_prop] protected theorem d2 : Measurable fun x => d2 (y x) (z x) :=
  ((Sq.continuous_d2.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k)).measurable :)

@[fun_prop] protected theorem pair : Measurable fun x => pair (y x) (z x) :=
  ((Sq.continuous_pair.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k)).measurable :)

@[fun_prop] protected theorem dist : Measurable fun x => dist (y x) (z x) :=
  ((Sq.continuous_val.comp_stronglyMeasurable h).dist (Sq.continuous_val.comp_stronglyMeasurable k)).measurable

@[fun_prop] protected theorem excess (m : Measurable f) : Measurable fun x => excess (y x) (z x) (f x) := by
  simp only [excess_eq]; fun_prop

variable [Sheaves L] [Places L] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a)
include hv ha
open Averages

@[fun_prop] protected theorem response : Measurable fun x => response (v x) (a x) (y x) (z x) :=
  h.measurable_apply (fun y x => response (v x) (a x) y (z x)) (fun y => k.measurable_apply (fun z x => response (v x) (a x) y z)
    (fun _ => hv.response ha) fun _ => continuous_of_le ‖y‖ fun _ _ => le_of_abs_le (abs_rampPairing_sub_right ..))
    fun x => continuous_of_le (F := (response _ _ · _)) ‖z x‖ fun _ _ => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans
      ((mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)).trans_eq (mul_comm ..))

omit hv ha [Sheaves L] [Places L] in
theorem measurable_apply₂ (F : α → L.SubspaceFlag → L.SubspaceFlag → ℝ) (m : ∀ y z, Measurable (F · y z)) (C : α → ℝ)
    (l : ∀ x y z y' z', F x y z - F x y' z' ≤ C x * (d2 y y' + d2 z z')) : Measurable fun x => F x (y x) (z x) :=
  h.measurable_apply (fun y x => F x y (z x)) (fun y => k.measurable_apply (fun z x => F x y z) (m y)
    fun x => continuous_of_le (C x) fun z z' => by simpa using l x y z y z')
    fun x => continuous_of_le (F := (F x · _)) (C x) fun y y' => by simpa using l x y (z x) y' (z x)

@[fun_prop] protected theorem rampDist : Measurable fun x => rampDist (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => rampDist (v x) (a x)) (fun _ _ => hv.rampDist ha) (fun _ => 1) fun x y z y' z' => by
    grw [rampDist_triangle _ _ y y' z, rampDist_triangle _ _ y' z' z, rampDist_le_l2Dist _ _ y, rampDist_le_l2Dist _ _ z', d2_comm z']; linarith

@[fun_prop] protected theorem rampDist₁ : Measurable fun x => rampDist₁ (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => rampDist₁ (v x) (a x)) (fun _ _ => hv.rampDist₁ ha) (fun _ => 1) fun x y z y' z' => by
    grw [rampDist₁_triangle _ _ y y' z, rampDist₁_triangle _ _ y' z' z, rampDist₁_le_dist _ _ y, rampDist₁_le_dist _ _ z', Averages.dist_le_d2,
      Averages.dist_le_d2, d2_comm z']; linarith

@[fun_prop] protected theorem flagDist : Measurable fun x => flagDist (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => flagDist (v x) (a x)) (fun _ _ => measurable_flagDist _ _ hv ha) (fun _ => 1) fun x y z y' z' => by
    have i (y z : L.SubspaceFlag) : Integrates _ (flagDist (v x) (a x) y z) := ⟨integrable_locDist_step (v x) (a x) y z, rfl⟩
    linarith [(i y z).le ((i y' z').add ((integrates_dist y y').add (integrates_dist z z'))) fun _ => Integers.locDist_le_add ..,
      Averages.dist_le_d2 y y', Averages.dist_le_d2 z z']

@[fun_prop] protected theorem midRampPairing (j : SqMeasurable y') : Measurable fun x => midRampPairing (v x) (a x) (y x) (z x) (y' x) :=
  h.measurable_apply₂ k (fun x y z => midRampPairing (v x) (a x) y z (y' x)) (fun y z => j.measurable_apply (fun w x => midRampPairing (v x) (a x) y z w)
    (fun _ => hv.midRampPairing ha) fun _ => continuous_of_le _ fun _ _ => le_of_abs_le (abs_midRampPairing_sub_right ..)) (‖y' ·‖ / 2) fun x y z w w' =>
      (le_of_abs_le (abs_midRampPairing_sub_left ..)).trans (by have := (y' x).norm_nonneg; grw [rampDist_le_l2Dist, rampDist_le_l2Dist]; linarith)

end SqMeasurable

namespace BddReal

theorem integrable {μ : Measure α} [IsFiniteMeasure μ] (h : BddReal f) : Integrable f μ :=
  h.bounded.elim fun B b => .of_bound h.measurable.aestronglyMeasurable B (.of_forall b)

theorem of_le (h : BddReal g) (m : Measurable f) (l : ∀ x, |f x| ≤ g x) : BddReal f :=
  ⟨m, h.bounded.imp fun _ b x => (l x).trans (le_of_abs_le (b x))⟩

@[fun_prop] theorem const (c : ℝ) : BddReal fun _ : α => c := ⟨measurable_const, _, fun _ => le_rfl⟩
@[fun_prop] theorem comp {g : β → α} (h : BddReal f) (k : Measurable g) : BddReal fun x => f (g x) := ⟨h.1.comp k, h.2.imp fun _ b _ => b _⟩

theorem map₂ (h : BddReal f) (k : BddReal g) (F : ℝ × ℝ → ℝ) (c : Continuous F := by fun_prop) : BddReal fun x => F (f x, g x) := by
  obtain ⟨m, A, a⟩ := h
  obtain ⟨n, B, b⟩ := k
  exact ⟨by fun_prop, (((isCompact_Icc (a := -A)).prod (isCompact_Icc (a := -B))).exists_bound_of_continuousOn c.continuousOn).imp
    fun _ l x => l (f x, g x) ⟨abs_le.1 (a x), abs_le.1 (b x)⟩⟩

theorem map (h : BddReal f) (F : ℝ → ℝ) (c : Continuous F := by fun_prop) : BddReal fun x => F (f x) := h.map₂ h (F ·.1)

@[fun_prop] theorem add (h : BddReal f) (k : BddReal g) : BddReal fun x => f x + g x := h.map₂ k fun x => x.1 + x.2
@[fun_prop] theorem sub (h : BddReal f) (k : BddReal g) : BddReal fun x => f x - g x := h.map₂ k fun x => x.1 - x.2
@[fun_prop] theorem mul (h : BddReal f) (k : BddReal g) : BddReal fun x => f x * g x := h.map₂ k fun x => x.1 * x.2
@[fun_prop] protected theorem max (h : BddReal f) (k : BddReal g) : BddReal fun x => max (f x) (g x) := h.map₂ k fun x => max x.1 x.2
@[fun_prop] protected theorem min (h : BddReal f) (k : BddReal g) : BddReal fun x => min (f x) (g x) := h.map₂ k fun x => min x.1 x.2
@[fun_prop] theorem neg (h : BddReal f) : BddReal fun x => -f x := h.map (-·)
@[fun_prop] protected theorem abs (h : BddReal f) : BddReal fun x => |f x| := h.map (|·|)
@[fun_prop] theorem sqrt (h : BddReal f) : BddReal fun x => √(f x) := h.map (√·)
@[fun_prop] theorem exp (h : BddReal f) : BddReal fun x => Real.exp (f x) := h.map Real.exp
@[fun_prop] theorem pow (h : BddReal f) (n : ℕ) : BddReal fun x => f x ^ n := h.map (· ^ n)
@[fun_prop] theorem div_const (h : BddReal f) (c : ℝ) : BddReal fun x => f x / c := h.map (· / c)

theorem indicator {U : Set α} (h : BddReal f) (u : MeasurableSet U) : BddReal (U.indicator f) :=
  h.abs.of_le (h.1.indicator u) (norm_indicator_le_norm_self f)

@[fun_prop] protected theorem integral {f : α → β → ℝ} {μ : Measure β} [IsFiniteMeasure μ] (h : BddReal fun x : α × β => f x.1 x.2) :
    BddReal fun x => ∫ y, f x y ∂μ :=
  ⟨h.1.stronglyMeasurable.integral_prod_right'.measurable,
    h.2.elim fun B b => ⟨_, fun x => norm_integral_le_of_norm_le_const (C := B) (f := f x) (.of_forall fun y => b (x, y))⟩⟩

end BddReal

namespace BddFlags

@[fun_prop] theorem norm (h : BddFlags y) : BddReal fun x => ‖y x‖ := ⟨h.1.norm, by simpa only [abs_of_nonneg (Flag.norm_nonneg _)] using h.2⟩

theorem of_le (m : SqMeasurable y) (l : ∀ x, ‖y x‖ ≤ g x) (h : BddReal g := by fun_prop) : BddFlags y :=
  ⟨m, h.bounded.imp fun _ b x => (l x).trans (le_of_abs_le (b x))⟩

@[fun_prop] theorem const (y : L.SubspaceFlag) : BddFlags fun _ : α => y := ⟨.const y, _, fun _ => le_rfl⟩
@[fun_prop] theorem comp {g : β → α} (h : BddFlags y) (k : Measurable g) : BddFlags fun x => y (g x) := ⟨h.1.comp k, h.2.imp fun _ b _ => b _⟩
@[fun_prop] theorem aut (h : BddFlags y) (τ : Aut L) : BddFlags fun x => τ • y x := ⟨h.1.aut τ, by simpa using h.2⟩
@[fun_prop] theorem add (h : BddFlags y) (k : BddFlags z) : BddFlags fun x => y x + z x := of_le (h.1.add k.1) fun _ => Flag.norm_add_le ..

@[fun_prop] theorem smul (h : BddFlags y) (k : BddReal f) : BddFlags fun x => f x • y x :=
  of_le (h.1.smul k.1) fun x => (smul_max (y x) (f x) ▸ Flag.norm_smul (y x) (le_max_right (f x) 0)).le

theorem of_finite [Finite α] [MeasurableSingletonClass α] (y : α → L.SubspaceFlag) : BddFlags y := ⟨.of_countable y, Finite.exists_le _⟩

theorem ite {P : α → Prop} [DecidablePred P] (u : MeasurableSet {x | P x}) (h : BddFlags y) (k : BddFlags z) :
    BddFlags fun x => if P x then y x else z x := of_le (g := fun x => max ‖y x‖ ‖z x‖) (.ite u h.1 k.1) fun x => by split_ifs <;> simp

theorem indicator {U : Set α} (h : BddFlags y) (u : MeasurableSet U) : BddFlags (U.indicator y) := by classical exact ite u h (const 0)

@[fun_prop] theorem mean (h : BddFlags y) : BddReal fun x => (y x).mean :=
  h.norm.of_le h.1.mean fun x => by simpa using (abs_mean_sub_le (y x) 0).trans (Averages.dist_le_d2 ..)

variable (h : BddFlags y) (k : BddFlags z)
include h k

@[fun_prop] protected theorem d2 : BddReal fun x => d2 (y x) (z x) :=
  (h.norm.add k.norm).of_le (h.1.d2 k.1) fun _ => (abs_of_nonneg (by simp)).trans_le (d2_le_norm_add ..)

@[fun_prop] protected theorem dist : BddReal fun x => dist (y x) (z x) := (h.d2 k).of_le (h.1.dist k.1) (by simp [Averages.dist_le_d2])
@[fun_prop] protected theorem pair : BddReal fun x => pair (y x) (z x) := (h.norm.mul k.norm).of_le (h.1.pair k.1) fun _ => abs_pair_le ..

variable [Sheaves L] [Places L] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a)
include hv ha

@[fun_prop] protected theorem response : BddReal fun x => response (v x) (a x) (y x) (z x) :=
  (h.norm.mul k.norm).of_le (h.1.response k.1 hv ha) fun _ => abs_rampPairing_le ..

@[fun_prop] protected theorem rampDist : BddReal fun x => rampDist (v x) (a x) (y x) (z x) :=
  (h.d2 k).of_le (h.1.rampDist k.1 hv ha) fun _ => (abs_of_nonneg (by simp)).trans_le (rampDist_le_l2Dist ..)

@[fun_prop] protected theorem rampDist₁ : BddReal fun x => rampDist₁ (v x) (a x) (y x) (z x) :=
  (h.dist k).of_le (h.1.rampDist₁ k.1 hv ha) fun _ => (abs_of_nonneg (by simp)).trans_le (rampDist₁_le_dist ..)

@[fun_prop] protected theorem flagDist : BddReal fun x => flagDist (v x) (a x) (y x) (z x) :=
  (h.dist k).of_le (h.1.flagDist k.1 hv ha) fun _ => (abs_of_nonneg (flagDist_nonneg ..)).trans_le (flagDist_le_dist ..)

@[fun_prop] protected theorem midRampPairing (j : BddFlags y') : BddReal fun x => midRampPairing (v x) (a x) (y x) (z x) (y' x) :=
  (((h.norm.add k.norm).div_const 2).mul j.norm).of_le (h.1.midRampPairing k.1 hv ha j.1) fun _ => abs_midRampPairing_le ..

end GaussianFoundations.SlidingFunctions.BddFlags
