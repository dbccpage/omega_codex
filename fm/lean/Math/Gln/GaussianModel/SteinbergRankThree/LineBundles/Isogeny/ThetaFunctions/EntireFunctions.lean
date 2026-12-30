import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.TwistLemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
noncomputable section
namespace SteinbergRankThree.Isogeny
open MeasureTheory
open scoped UpperHalfPlane Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {τ : ℍ} {α : Type*}

theorem countable_zeros {f : ℂ → ℂ} (h : Differentiable ℂ f) (n : f ≠ 0) : {y | f y = 0}.Countable := by
  obtain ⟨a, n⟩ := Function.ne_iff.1 n
  have k := (mem_codiscrete'.1 (AnalyticOnNhd.preimage_zero_mem_codiscrete (fun y _ => h.analyticAt y) n)).2
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (by convert k; ext; simp)

theorem exists_notMem_of_countable {s : Set ℂ} (h : s.Countable) : ∃ y, y ∉ s := (h.dense_compl ℂ).nonempty

theorem countable_affine {s : Set ℂ} (h : s.Countable) {r : ℂ} (n : r ≠ 0) (b : ℂ) : {t | r * t + b ∈ s}.Countable :=
  h.preimage ((add_left_injective b).comp (mul_right_injective₀ n))

theorem countable_zeros_line (h : Differentiable ℂ f) {a : E} (n : f a ≠ 0) (v : E) : {t : ℂ | f (a + t • v) = 0}.Countable :=
  countable_zeros (by fun_prop) (Function.ne_iff.2 ⟨0, by simpa⟩)

theorem entire_dvd {f s : ℂ → ℂ} (hf : Differentiable ℂ f) (hs : Differentiable ℂ s) (h : ∀ a, s a = 0 → deriv s a ≠ 0 ∧ f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, f y = s y * g y := by
  have sl {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a) : DifferentiableAt ℂ (dslope f a) a :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn) a
  refine ⟨fun y => if s y = 0 then deriv f y / deriv s y else f y / s y, fun a => ?_, fun y => ?_⟩
  · by_cases z : s a = 0
    · have n : dslope s a a ≠ 0 := by simpa using (h a z).1
      refine ((sl hf a).div (sl hs a) n).congr_of_eventuallyEq ?_
      filter_upwards [(sl hs a).continuousAt.eventually_ne n] with y m
      by_cases e : y = a
      · simp [e, z]
      simp only [Pi.div_apply, dslope_of_ne _ e, slope_def_field, z, (h a z).2, sub_zero, div_ne_zero_iff] at m ⊢
      rw [ite_eq_right m.1, div_div_div_cancel_right₀ m.2]
    · exact ((hf a).div (hs a) z).congr_of_eventuallyEq (((hs a).continuousAt.eventually_ne z).mono fun y m => ite_eq_right m)
  · dsimp only; split_ifs with z
    · simp [z, (h y z).2]
    · field_simp

theorem dense_ne_zero (h : Differentiable ℂ f) (n : f ≠ 0) : Dense {x | f x ≠ 0} := fun x => by
  obtain ⟨a, n⟩ := Function.ne_iff.1 n
  simpa using map_mem_closure (f := fun t : ℂ => a + t • (x - a)) (t := {x | f x ≠ 0}) (by fun_prop)
    ((countable_zeros_line h n (x - a)).dense_compl ℂ 1) fun _ => id

theorem entire_mul_ne_zero (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (m : f ≠ 0) (n : g ≠ 0) : f * g ≠ 0 := fun e =>
  n (hg.continuous.ext_on (dense_ne_zero hf m) continuous_const fun x k => (mul_eq_zero.1 (congrFun e x)).resolve_left k)

theorem entire_cancel {g' : E → ℂ} (hf : Differentiable ℂ f) (n : f ≠ 0) (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ x, f x ≠ 0 → g x = g' x) : g = g' := hg.ext_on (dense_ne_zero hf n) hg' h

theorem entire_ae_ne_zero [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : Differentiable ℂ f) (n : f ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  obtain ⟨a, n⟩ := Function.ne_iff.1 n
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.trans ℝ ℂ E
  have c := h.continuous
  have k : ∀ᵐ v ∂μ, ∀ᵐ t : ℝ, f (a + t • v) ≠ 0 := .of_forall fun v =>
    ((countable_zeros_line h n v).preimage Complex.ofReal_injective).ae_notMem _
  rw [Measure.ae_ae_comm (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet] at k
  obtain ⟨t, k, z⟩ := (k.and (Measure.ae_ne _ 0)).exists
  filter_upwards [(measurePreserving_add_left μ (-a)).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_smul μ (inv_ne_zero z)).ae k)] with x m
  rwa [smul_inv_smul₀ z, add_neg_cancel_left] at m

variable (E) in
def entire : Subalgebra ℂ (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add
  algebraMap_mem' := differentiable_const

instance : IsDomain (entire E) :=
  have : NoZeroDivisors (entire E) := ⟨fun {f g} e => by
    by_contra! n
    exact entire_mul_ne_zero f.2 g.2 (by simpa using n.1) (by simpa using n.2) (congrArg Subtype.val e)⟩
  NoZeroDivisors.to_isDomain _

theorem exists_apart (τ : ℍ) (α : Type*) [Countable α] {s : Set ℂ} (h : s.Countable) : ∃ y : α → ℂ, Apart τ y ∧ ∀ i, y i ∉ s := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  obtain ⟨w, hw⟩ := exists_notMem_of_countable (Set.countable_range fun p : ℤ × ℤ × ℤ => period τ p.2 / p.1)
  obtain ⟨t, ht⟩ := exists_notMem_of_countable (Set.countable_iUnion fun i => countable_affine h one_ne_zero (e i * w))
  refine ⟨fun i => t + e i * w, fun i j n ⟨p, k⟩ => hw ⟨(e i - e j, p), ?_⟩, by simpa using ht⟩
  have : (e i - e j : ℂ) ≠ 0 := sub_ne_zero.2 (mod_cast he.ne n)
  simp only [k]; push_cast; field_simp; ring

theorem exists_apart_sum (τ : ℍ) (α : Type*) [Fintype α] [Nonempty α] (c : ℂ) {s : Set ℂ} (h : s.Countable) :
    ∃ y : α → ℂ, Apart τ y ∧ ∑ i, y i + c ∉ periods τ ∧ ∀ i, y i ∉ s := by
  obtain ⟨y, ap, -⟩ := exists_apart τ α h
  obtain ⟨t, ht⟩ := exists_notMem_of_countable ((countable_affine (countable_periods τ) (r := Fintype.card α) (by simp) (∑ i, y i + c)).union
    (Set.countable_iUnion fun i => countable_affine h one_ne_zero (y i)))
  exact ⟨_, ap.add_const t, by simpa [Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc] using ht⟩
