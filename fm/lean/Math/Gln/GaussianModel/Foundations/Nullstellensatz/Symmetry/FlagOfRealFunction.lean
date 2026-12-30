import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory Set GaussianFoundations.Flag

variable {L L' : Lin} [Ranked L] [Ranked L'] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {f g : T → ℝ}

structure Observable (f : T → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C, ∀ t, |f t| ≤ C

namespace Observable

theorem of_continuous [TopologicalSpace T] [CompactSpace T] [OpensMeasurableSpace T] (c : Continuous f := by fun_prop) : Observable f :=
  ⟨c.measurable, (isCompact_univ.exists_bound_of_continuousOn c.continuousOn).imp fun _ h t => h t trivial⟩

protected theorem const (c : ℝ) : Observable fun _ : T => c := ⟨measurable_const, _, fun _ => le_rfl⟩

theorem comp (h : Observable f) {k : U → T} (m : Measurable k) : Observable fun t => f (k t) :=
  ⟨h.1.comp m, h.2.imp fun _ h _ => h _⟩

protected theorem add : Observable f → Observable g → Observable fun t => f t + g t :=
  fun ⟨m, _, h⟩ ⟨n, _, k⟩ => ⟨m.add n, _, fun t => (abs_add_le ..).trans (add_le_add (h t) (k t))⟩

protected theorem mul : Observable f → Observable g → Observable fun t => f t * g t :=
  fun ⟨m, _, h⟩ ⟨n, _, k⟩ => ⟨m.mul n, _, fun t => norm_mul_le_of_le (a₁ := f t) (h t) (k t)⟩

theorem score (h : Observable f) {φ} (s : Score φ) : Observable fun t => φ (f t) :=
  let ⟨m, _, h⟩ := h
  ⟨s.mono.measurable.comp m, _, fun t => abs_le_max_abs_abs (s.mono (abs_le.1 (h t)).1) (s.mono (abs_le.1 (h t)).2)⟩

theorem memLp (h : Observable f) (μ : Measure T) [IsFiniteMeasure μ] (p) : MemLp f p μ :=
  let ⟨m, C, h⟩ := h; .of_bound m.aestronglyMeasurable C (.of_forall h)

theorem integrable (h : Observable f) (μ : Measure T) [IsFiniteMeasure μ] : Integrable f μ := (h.memLp μ 1).integrable le_rfl

theorem measurableSet (h : Observable f) (s : ℝ) : MeasurableSet {t | s ≤ f t} := measurableSet_le measurable_const h.1

end Observable

open Classical in
def flagOf (u : Label L T) (f : T → ℝ) : RankOneConstantFlag L :=
  if h : Observable f then ofVar (fun s => u {t | s ≤ f t}) (fun _ _ l => u.mono (h.measurableSet _) fun _ => l.trans) (h.memLp u.law 2) (by simp)
    fun _ => (u.rk_eq (h.measurableSet _)).symm else 0

variable (u : Label L T) (h : Observable f) (k : Observable g)
section
include h

theorem flagOf_apply (s : ℝ) : flagOf u f s = u {t | s ≤ f t} := by rw [flagOf, dite_eq_left h]; rfl

theorem law_flagOf : (flagOf u f).law = u.law.map f := by rw [flagOf, dite_eq_left h]; exact law_ofVar ..

theorem integral_flagOf (F : ℝ → ℝ) (m : Measurable F := by fun_prop) : ∫ x, F x ∂(flagOf u f).law = ∫ t, F (f t) ∂u.law := by
  rw [law_flagOf u h, integral_map h.1.aemeasurable m.aestronglyMeasurable]

theorem mean_flagOf : (flagOf u f).mean = ∫ t, f t ∂u.law := integral_flagOf u h _

theorem lawSupportedIn_flagOf {S : Set ℝ} (m : MeasurableSet S) (e : ∀ t, f t ∈ S) : (flagOf u f).LawSupportedIn S := by
  rw [LawSupportedIn, law_flagOf u h]; exact (ae_map_iff h.1.aemeasurable m).2 (.of_forall e)

theorem flagOf_map {p : U → T} {m} (w : Label L U) : flagOf (w.map p m) f = flagOf w fun t => f (p t) :=
  Flag.ext fun s => by rw [flagOf_apply _ h, flagOf_apply _ (h.comp m), Label.map_apply _ (h.measurableSet s)]; rfl

theorem comp_flagOf {φ} (s : Score φ) : (flagOf u f).comp φ s = flagOf u fun t => φ (f t) := Flag.ext fun t => by
  rw [flagOf_apply _ (h.score s), comp_eq_on]
  obtain e | e | ⟨a, e⟩ := s.cases t <;> simp only [e, on_Ici, flagOf_apply _ h] <;> simp

theorem smul_flagOf {c : ℝ} (p : 0 ≤ c) : c • flagOf u f = flagOf u fun t => c * f t := by rw [smul_eq _ p, comp_flagOf u h]

theorem shift_flagOf (c : ℝ) : (flagOf u f).shift c = flagOf u fun t => f t + c := comp_flagOf u h _

include k

theorem joint_flagOf : joint (flagOf u f) (flagOf u g) = u.law.map fun t => (f t, g t) := joint_eq_map _ _ (h.1.prodMk k.1) fun s t => by
  rw [flagOf_apply _ h, flagOf_apply _ k, ← u.inter (h.measurableSet s) (k.measurableSet t), u.rk_eq ((h.measurableSet s).inter (k.measurableSet t))]
  rfl

theorem integral_joint_flagOf (F : ℝ × ℝ → ℝ) (m : Measurable F := by fun_prop) :
    ∫ p, F p ∂joint (flagOf u f) (flagOf u g) = ∫ t, F (f t, g t) ∂u.law := by
  rw [joint_flagOf u h k, integral_map (h.1.prodMk k.1).aemeasurable m.aestronglyMeasurable]

theorem pair_flagOf : pair (flagOf u f) (flagOf u g) = ∫ t, f t * g t ∂u.law := integral_joint_flagOf u h k _

theorem dist_flagOf : dist (flagOf u f) (flagOf u g) = ∫ t, |f t - g t| ∂u.law := integral_joint_flagOf u h k fun p => |p.1 - p.2|

theorem d2_flagOf : d2 (flagOf u f) (flagOf u g) = √(∫ t, (f t - g t) ^ 2 ∂u.law) := by rw [d2, integral_joint_flagOf u h k _]

theorem flagOf_le_iff : flagOf u f ≤ flagOf u g ↔ ∀ᵐ t ∂u.law, f t ≤ g t := by
  rw [le_iff_ae, joint_flagOf u h k, ae_map_iff (h.1.prodMk k.1).aemeasurable (measurableSet_le measurable_fst measurable_snd)]

theorem flagOf_mono (l : ∀ t, f t ≤ g t) : flagOf u f ≤ flagOf u g := (flagOf_le_iff u h k).2 (.of_forall l)

theorem flagOf_eq_iff : flagOf u f = flagOf u g ↔ f =ᵐ[u.law] g := by
  simp only [le_antisymm_iff, flagOf_le_iff u h k, flagOf_le_iff u k h, Filter.EventuallyEq, Filter.eventually_and]

theorem flagOf_add [Complete L] : flagOf u f + flagOf u g = flagOf u fun t => f t + g t := by
  refine add_eq (fun a b => ?_) ?_
  · rw [flagOf_apply _ h, flagOf_apply _ k, flagOf_apply _ (h.add k), ← u.inter (h.measurableSet a) (k.measurableSet b)]
    exact u.mono ((h.add k).measurableSet _) fun _ m => add_le_add (α := ℝ) m.1 m.2
  · rw [mean_flagOf _ h, mean_flagOf _ k, mean_flagOf _ (h.add k), integral_add (h.integrable _) (k.integrable _)]

theorem le_pair_flagOf_add [Complete L] (ρ : RankOneConstantFlag L) : pair ρ (flagOf u f) + pair ρ (flagOf u g) ≤ pair ρ (flagOf u fun t => f t + g t) :=
  flagOf_add u h k ▸ le_pair_add_right ..

end

@[simp] theorem flagOf_const (c : ℝ) : flagOf u (fun _ => c) = const c := Flag.ext fun s => by
  rw [flagOf_apply _ (.const c), const_apply]; split <;> simp [*]

theorem img_flagOf (φ : Emb L L') (f : T → ℝ) : img φ (flagOf u f) = flagOf (u.image φ) f := by
  by_cases h : Observable f
  exacts [Flag.ext (by simp [flagOf_apply _ h]), by simp [flagOf, h]]

theorem flagOf_mem {u : Label L T} {P : Class L} (o : u.In P) (f : T → ℝ) (s : ℝ) : P (flagOf u f s) := by
  by_cases h : Observable f
  exacts [flagOf_apply u h s ▸ o _, by simpa [flagOf, h] using (isLat_class (ι := Unit) P).zero s]

end GaussianFoundations.Nullstellensatz
