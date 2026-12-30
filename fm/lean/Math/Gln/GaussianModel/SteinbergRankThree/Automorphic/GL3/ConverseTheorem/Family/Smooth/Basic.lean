import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Flow

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.cont (h : IsSmooth φ) : Continuous φ := h.continuous []

namespace Calculus

theorem der_zero (h : IsSmooth φ) (L X g) : HasDerivAt (fun t => derivs L φ (g * flow X t)) (derivs (X :: L) φ g) 0 :=
  (h.differentiable L X g).hasDerivAt

theorem level₂ (h : IsSmooth φ) (h' : IsSmooth φ') (f : ℂ → ℂ → ℂ) : ∃ e, HasLevel e fun g => f (φ g) (φ' g) := by
  obtain ⟨e, he⟩ := h.level
  obtain ⟨e', he'⟩ := h'.level
  refine ⟨e + e', fun a ha g => congrArg₂ f (he a ?_ g) (he' a ?_ g)⟩ <;>
    exact Cong_mono (e := ⇑(e + e')) le_rfl (by simp) ha

theorem isSmooth_of_class (P : (G k n → ℂ) → Prop) (h : ∀ φ, P φ → Continuous φ ∧
    ∀ X, ∃ φ', P φ' ∧ ∀ g, HasDerivAt (fun t => φ (g * flow X t)) (φ' g) 0) (hφ : P φ) (level : ∃ e, HasLevel e φ) :
    IsSmooth φ := by
  have all (L) : P (derivs L φ) := by
    induction L with
    | nil => exact hφ
    | cons X L ih =>
      obtain ⟨φ', p, der⟩ := (h _ ih).2 X
      rwa [show derivs (X :: L) φ = φ' from funext fun g => (der g).deriv]
  exact ⟨level, fun L => (h _ (all L)).1, fun L X g => (((h _ (all L)).2 X).choose_spec.2 g).differentiableAt⟩

end Calculus
open Calculus

theorem isSmooth_of_hasDerivAt (Φ : List (Lie n) → G k n → ℂ) (level : ∃ e, HasLevel e (Φ [])) (cont : ∀ L, Continuous (Φ L))
    (der : ∀ L X g, HasDerivAt (fun t => Φ L (g * flow X t)) (Φ (X :: L) g) 0) :
    IsSmooth (Φ []) ∧ ∀ L, derivs L (Φ []) = Φ L := by
  have e (L) : derivs L (Φ []) = Φ L := by
    induction L with
    | nil => rfl
    | cons X L ih => ext g; rw [derivs, ih]; exact (der L X g).deriv
  exact ⟨⟨level, fun L => e L ▸ cont L, fun L X g => e L ▸ (der L X g).differentiableAt⟩, e⟩

theorem isSmooth_of_fixed {e} (level : HasLevel e φ) (h : ∀ g a, φ (g * atInfinity a) = φ g) : IsSmooth φ := by
  refine isSmooth_of_class (fun φ => Continuous φ ∧ ∀ g a, φ (g * atInfinity a) = φ g) (fun φ p =>
    ⟨p.1, fun X => ⟨0, ⟨continuous_const, fun _ _ => rfl⟩, fun g => ?_⟩⟩) ⟨?_, h⟩ ⟨e, level⟩
  · simpa [flow, p.2] using hasDerivAt_const (0 : ℝ) (φ g)
  obtain ⟨q, hq, fix⟩ := exists_hasLevel_iff.1 ⟨e, level⟩
  refine continuous_iff_continuousAt.2 fun g => continuousAt_const (y := φ g).congr ?_
  filter_upwards [((isOpen_principalCongruenceAdelic hq).preimage (continuous_const_mul g⁻¹)).mem_nhds (x := g) (by simp)] with x hx
  rw [← h g (infPart (g⁻¹ * x)), ← part_none, ← fix _ hx, mul_assoc, part_mul_part_compl, mul_inv_cancel_left]

theorem isSmooth_const (c : ℂ) : IsSmooth fun _ : G k n => c := isSmooth_of_fixed (e := 0) (fun _ _ _ => rfl) fun _ _ => rfl
theorem isSmooth_zero : IsSmooth (0 : G k n → ℂ) := isSmooth_const 0

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.hasDerivAt (h : IsSmooth φ) (X g) (t : ℝ) :
    HasDerivAt (fun t => φ (g * flow X t)) (derivs [X] φ (g * flow X t)) t := by
  have := der_zero h [] X (g * flow X t)
  rw [← sub_self t] at this
  simpa only [mul_assoc, ← flow_add, add_sub_cancel, derivs_nil] using this.comp_sub_const t t

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.derivs (h : IsSmooth φ) (L) : IsSmooth (derivs L φ) :=
  ⟨h.level.imp fun _ e => e.derivs L, fun L' => derivs_append L' L φ ▸ h.continuous _,
    fun L' => derivs_append L' L φ ▸ h.differentiable _⟩

theorem Calculus.add (h : IsSmooth φ) (h' : IsSmooth φ') :
    IsSmooth (φ + φ') ∧ ∀ L, derivs L (φ + φ') = derivs L φ + derivs L φ' :=
  isSmooth_of_hasDerivAt (fun L => derivs L φ + derivs L φ') (level₂ h h' (· + ·))
    (fun L => (h.continuous L).add (h'.continuous L)) fun L X g => (der_zero h L X g).add (der_zero h' L X g)

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.add (h : IsSmooth φ) (h' : IsSmooth φ') : IsSmooth (φ + φ') := (Calculus.add h h').1
theorem derivs_add (h : IsSmooth φ) (h' : IsSmooth φ') (L) : derivs L (φ + φ') = derivs L φ + derivs L φ' := (Calculus.add h h').2 L

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.mul (h : IsSmooth φ) (h' : IsSmooth φ') : IsSmooth (φ * φ') := by
  let S := AddSubsemigroup.closure (Set.image2 (· * ·) {φ : G k n → ℂ | IsSmooth φ} {φ | IsSmooth φ})
  have mem {φ φ' : G k n → ℂ} (h : IsSmooth φ) (h' : IsSmooth φ') : φ * φ' ∈ S :=
    AddSubsemigroup.subset_closure ⟨φ, h, φ', h', rfl⟩
  refine isSmooth_of_class (· ∈ S) (fun f hf => ?_) (mem h h') (level₂ h h' (· * ·))
  induction hf using AddSubsemigroup.closure_induction with
  | mem f hf =>
    obtain ⟨f, hf : IsSmooth f, f', hf' : IsSmooth f', rfl⟩ := hf
    refine ⟨hf.cont.mul hf'.cont, fun X => ⟨_, add_mem (mem (hf.derivs [X]) hf') (mem hf (hf'.derivs [X])), fun g => ?_⟩⟩
    simpa using (der_zero hf [] X g).fun_mul (der_zero hf' [] X g)
  | add f f' _ _ ih ih' =>
    refine ⟨ih.1.add ih'.1, fun X => ?_⟩
    obtain ⟨a, ha, da⟩ := ih.2 X
    obtain ⟨b, hb, db⟩ := ih'.2 X
    exact ⟨a + b, add_mem ha hb, fun g => (da g).add (db g)⟩

theorem derivs_mul (h : IsSmooth φ) (h' : IsSmooth φ') (X) : derivs [X] (φ * φ') = derivs [X] φ * φ' + φ * derivs [X] φ' := by
  ext g
  refine ((der_zero h [] X g).fun_mul (der_zero h' [] X g)).deriv.trans ?_
  simp

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.smul (h : IsSmooth φ) (c : ℂ) : IsSmooth (c • φ) := (isSmooth_const c).mul h

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.sub (h : IsSmooth φ) (h' : IsSmooth φ') : IsSmooth (φ - φ') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem derivs_sub (h : IsSmooth φ) (h' : IsSmooth φ') (L) : derivs L (φ - φ') = derivs L φ - derivs L φ' := by
  rw [eq_sub_iff_add_eq, ← derivs_add (h.sub h') h', sub_add_cancel]

theorem isSmooth_sum {s : Finset ι} {f : ι → G k n → ℂ} (h : ∀ i ∈ s, IsSmooth (f i)) : IsSmooth (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) isSmooth_zero h

theorem derivs_sum {s : Finset ι} {f : ι → G k n → ℂ} (h : ∀ i ∈ s, IsSmooth (f i)) (L) :
    derivs L (∑ i ∈ s, f i) = ∑ i ∈ s, derivs L (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, derivs_add h.1 (isSmooth_sum h.2), ih h.2]

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.star (h : IsSmooth φ) : IsSmooth fun g => conj (φ g) :=
  (isSmooth_of_hasDerivAt (fun L g => conj (Adelic.derivs L φ g)) (level₂ h h fun z _ => conj z)
    (fun L => (h.continuous L).star) fun L X g => (der_zero h L X g).star).1

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.comp (hφ : IsSmooth φ) {p : G k r → G k n} {θ : Lie r → Lie n} (hp : Continuous p)
    (h : ∀ g X t, p (g * flow X t) = p g * flow (θ X) t) (level : ∃ e, HasLevel e fun g => φ (p g)) :
    IsSmooth fun g => φ (p g) :=
  (isSmooth_of_hasDerivAt (fun L g => Adelic.derivs (L.map θ) φ (p g)) level (fun _ => (hφ.continuous _).comp hp)
    fun L X g => by simpa only [h, List.map_cons] using der_zero hφ (L.map θ) (θ X) (p g)).1

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.left (h : IsSmooth φ) (a) : IsSmooth fun g => φ (a * g) :=
  h.comp (θ := id) (continuous_const_mul a) (fun _ _ _ => (mul_assoc _ _ _).symm)
    (h.level.imp fun _ e b hb g => by simpa only [mul_assoc] using e b hb (a * g))

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.right (h : IsSmooth φ) (a) : IsSmooth (right a φ) := by
  refine h.comp (θ := conjLie a) (continuous_mul_const a) (fun g X t => by rw [mul_assoc, flow_mul, mul_assoc]) ?_
  obtain ⟨q, hq, fix⟩ := exists_hasLevel_iff.1 h.level
  obtain ⟨q', hq', le⟩ := exists_conj_principalCongruenceAdelic a hq
  exact exists_hasLevel_iff.2 ⟨q', hq', fun b hb g => by simpa [mul_assoc] using fix _ (le b hb) (g * a)⟩

theorem _root_.AutomorphicGLn.Statement.Adelic.IsSmooth.diffOp (h : IsSmooth φ) (Z) : IsSmooth (diffOp Z φ) :=
  isSmooth_sum fun L _ => (h.derivs L).smul _

theorem isSmooth_tsum {f : ι → G k n → ℂ} {e} (h : ∀ i, IsSmooth (f i)) (level : ∀ i, HasLevel e (f i))
    (fin : LocallyFinite fun i => Function.support (f i)) :
    IsSmooth (fun g => ∑' i, f i g) ∧ ∀ L, derivs L (fun g => ∑' i, f i g) = fun g => ∑' i, derivs L (f i) g := by
  have loc (g) : ∃ s : Finset ι, ∀ L, (fun g => ∑' i, derivs L (f i) g) =ᶠ[𝓝 g] fun g => ∑ i ∈ s, derivs L (f i) g := by
    obtain ⟨U, hU, hs⟩ := fin.closure g
    refine ⟨hs.toFinset, fun L => mem_of_superset hU fun x hx => tsum_eq_sum' fun i hi => hs.mem_toFinset.2 ?_⟩
    exact ⟨x, support_derivs_subset isClosed_closure subset_closure L hi, hx⟩
  refine isSmooth_of_hasDerivAt (fun L g => ∑' i, derivs L (f i) g) ⟨e, fun a ha g => tsum_congr fun i => level i a ha g⟩
    (fun L => continuous_iff_continuousAt.2 fun g => ?_) fun L X g => ?_ <;> obtain ⟨s, hs⟩ := loc g
  · exact (continuous_finsetSum s fun i _ => (h i).continuous L).continuousAt.congr (hs L).symm
  · exact ((HasDerivAt.fun_sum fun i _ => der_zero (h i) L X g).congr_deriv (hs _).eq_of_nhds.symm).congr_of_eventuallyEq
      ((hs L).comp_tendsto (((continuous_flow X).const_mul g).tendsto' 0 g (by simp)))

theorem isSmooth_integral [MeasurableSpace ι] {μ : Measure ι} {f : ι → G k n → ℂ} {e} (h : ∀ x, IsSmooth (f x))
    (level : ∀ x, HasLevel e (f x)) (meas : ∀ L g, AEStronglyMeasurable (fun x => derivs L (f x) g) μ)
    (dom : ∀ L g₀, ∃ b, Integrable b μ ∧ ∃ U ∈ 𝓝 g₀, ∀ᵐ x ∂μ, ∀ g ∈ U, ‖derivs L (f x) g‖ ≤ b x) :
    IsSmooth (fun g => ∫ x, f x g ∂μ) ∧ ∀ L, derivs L (fun g => ∫ x, f x g ∂μ) = fun g => ∫ x, derivs L (f x) g ∂μ := by
  refine isSmooth_of_hasDerivAt (fun L g => ∫ x, derivs L (f x) g ∂μ)
    ⟨e, fun a ha g => congrArg _ (funext fun x => level x a ha g)⟩ (fun L => continuous_iff_continuousAt.2 fun g => ?_)
    fun L X g => ?_ <;> obtain ⟨b, hb, U, hU, le⟩ := dom L g
  · exact continuousAt_of_dominated (.of_forall (meas L)) (mem_of_superset hU fun g hg => le.mono fun x hx => hx g hg) hb
      (.of_forall fun x => ((h x).continuous L).continuousAt)
  obtain ⟨b', hb', U', hU', le'⟩ := dom (X :: L) g
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => derivs L (f x) (g * flow X t))
    (F' := fun t x => derivs (X :: L) (f x) (g * flow X t)) (((continuous_flow X).const_mul g).tendsto' 0 g (by simp) hU')
    (.of_forall fun t => meas _ _) (hb.mono' (meas _ _) (le.mono fun x hx => hx _ (by simpa using mem_of_mem_nhds hU)))
    (meas _ _) (le'.mono fun x hx t ht => hx _ ht) hb' (.of_forall fun x t _ => ((h x).derivs L).hasDerivAt X g t)
  simpa using this.2

theorem isSmooth_integral_left [MeasurableSpace ι] {μ : Measure ι} (h : IsSmooth φ) {a : ι → G k n} (ha : Measurable a)
    {w : ι → ℂ} (hw : Integrable w μ) (bdd : (∀ L, ∃ A, ∀ g, ‖derivs L φ g‖ ≤ A) ∨ ∃ C, IsCompact C ∧ ∀ᵐ x ∂μ, a x ∈ C) :
    IsSmooth (fun g => ∫ x, φ (a x * g) * w x ∂μ) ∧
      ∀ L, derivs L (fun g => ∫ x, φ (a x * g) * w x ∂μ) = fun g => ∫ x, derivs L φ (a x * g) * w x ∂μ := by
  obtain ⟨e, he⟩ := h.level
  have der (L x) : derivs L (fun g => φ (a x * g) * w x) = fun g => derivs L φ (a x * g) * w x := by
    simp only [mul_comm _ (w x)]
    exact (derivs_smul L (w x) fun g => φ (a x * g)).trans (congrArg _ (derivs_left L _ φ))
  simp only [← fun L x => congrFun (der L x)]
  refine isSmooth_integral (f := fun x g => φ (a x * g) * w x) (e := e) (fun x => (h.left _).mul (isSmooth_const _))
    (fun x b hb g => by simp only [← mul_assoc, he b hb]) (fun L g => ?_) fun L g₀ => ?_ <;> simp only [der]
  · exact (((h.continuous L).comp (continuous_mul_const g)).measurable.comp ha).aestronglyMeasurable.mul hw.1
  obtain ⟨A, U, hU, le⟩ : ∃ A, ∃ U ∈ 𝓝 g₀, ∀ᵐ x ∂μ, ∀ g ∈ U, ‖derivs L φ (a x * g)‖ ≤ A := by
    obtain bdd | ⟨C, hC, mem⟩ := bdd
    · exact (bdd L).imp fun A hA => ⟨_, univ_mem, .of_forall fun _ _ _ => hA _⟩
    obtain ⟨U, cU, hU⟩ := exists_compact_mem_nhds g₀
    exact ((hC.mul cU).exists_bound_of_continuousOn (h.continuous L).continuousOn).imp fun A hA =>
      ⟨U, hU, mem.mono fun x hx g hg => hA _ (Set.mul_mem_mul hx hg)⟩
  exact ⟨_, hw.norm.const_mul A, U, hU, le.mono fun x hx g hg => norm_mul_le_of_le (hx g hg) le_rfl⟩

end AutomorphicGLn.Family
