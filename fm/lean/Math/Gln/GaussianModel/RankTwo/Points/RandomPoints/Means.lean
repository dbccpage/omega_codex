import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure

noncomputable section
namespace RankTwoForms.Weight
open Filter Topology MeasureTheory

section
variable {P Q X : Type*} (w : Weight P) (v : Weight Q)

class IsFinite : Prop where
  out : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (z : ι → P), (∀ k, 0 ≤ c k) ∧ ∀ f, w f = ∑ k, c k * f (z k)

instance (z : P) : (dirac z).IsFinite := ⟨Unit, inferInstance, 1, fun _ => z, by simp⟩

instance {P : Type} [Fintype P] : (uniform P).IsFinite := ⟨P, ‹_›, fun _ => (Fintype.card P : ℝ)⁻¹, id, fun _ => by positivity, fun _ => ofFinset_apply ..⟩

instance [h : w.IsFinite] (e : P → Q) : (w.map e).IsFinite := let ⟨ι, k, c, z, p, h⟩ := h; ⟨ι, k, c, e ∘ z, p, fun _ => h _⟩

instance [h : w.IsFinite] [k : v.IsFinite] : (w.prod v).IsFinite := by
  obtain ⟨⟨ι, _, c, z, p, h⟩, κ, _, d, y, q, k⟩ := And.intro h.1 k.1
  exact ⟨ι × κ, inferInstance, fun a => c a.1 * d a.2, .map z y, fun _ => mul_nonneg (p _) (q _), by simp [h, k, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, -map_sum, -const_mul]⟩

instance [w.IsFinite] (n) : (w.pow n).IsFinite := by induction n <;> unfold pow <;> infer_instance

namespace IsFinite
variable [h : w.IsFinite] {f g : P → ℝ}

theorem mono (l : ∀ z, f z ≤ g z) : w f ≤ w g := by
  obtain ⟨ι, _, c, z, p, h⟩ := h
  rw [h, h]; gcongr; exacts [p _, l _]

theorem mono_ae (l : ∀ᶠ z in w.ae, f z ≤ g z) : w f ≤ w g := by
  obtain ⟨ι, _, c, z, p, h⟩ := h
  rw [ae_iff, prob, h, Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (p k) (Set.indicator_nonneg (by simp) _)] at l
  rw [h, h]
  refine Finset.sum_le_sum fun k m => ?_
  rcases mul_eq_zero.1 (l k m) with e | e
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (by simpa using e) (p k)

theorem nonneg (l : ∀ z, 0 ≤ f z) : 0 ≤ w f := by simpa using mono w l

theorem comm (f : Q → P → ℝ) : (v fun y => w (f y)) = w fun z => v (f · z) := by
  obtain ⟨ι, _, c, z, -, h⟩ := h
  simp [h]

variable [MeasurableSpace X] {μ : Measure X} {f : X → P → ℝ}

theorem measurable (m : ∀ z, Measurable (f · z)) : Measurable fun x => w (f x) := by
  obtain ⟨ι, _, c, z, -, h⟩ := h
  simp only [h]; exact Finset.measurable_sum _ fun k _ => (m _).const_mul _

theorem integrable (m : ∀ z, Integrable (f · z) μ) : Integrable (fun x => w (f x)) μ := by
  obtain ⟨ι, _, c, z, -, h⟩ := h
  simp only [h]; exact integrable_finsetSum _ fun k _ => (m _).const_mul _

theorem integral (m : ∀ z, Integrable (f · z) μ) : ∫ x, w (f x) ∂μ = w fun z => ∫ x, f x z ∂μ := by
  obtain ⟨ι, _, c, z, -, h⟩ := h
  simp only [h, integral_finsetSum _ fun k _ => (m (z k)).const_mul (c k), integral_const_mul]

end IsFinite

theorem isFinite_map {Q : Type} {e : P → Q} (h : (Set.range e).Finite) : (w.map e).IsFinite := by
  classical
  have := h.fintype
  refine ⟨Set.range e, this, fun y => w.prob {z | e z = y}, (↑), by simp, fun f => ?_⟩
  simp only [← ite_const, ← map_sum]
  exact w.congr fun z => by rw [Fintype.sum_eq_single ⟨e z, z, rfl⟩ fun y n => ite_eq_right fun k => n (Subtype.ext k.symm)]; simp

theorem map_pow (e : P → Q) (n) : (w.map e).pow n = (w.pow n).map fun z k => e (z k) := by
  induction n with
  | zero => exact ext fun f => congrArg f (Subsingleton.elim ..)
  | succ n h => ext f; simp only [pow_succ_apply, h, map_apply]; congr! 5 with z y; exact (Fin.comp_cons ..).symm

end

variable {I : Type*} {P Q R : I → Type*} (𝒰 : Ultrafilter I) (μ : ∀ i, Weight (P i)) (w : Weight (∀ i, P i))

structure IsLimit : Prop where
  isMean_term (i) : (μ i).IsMean
  tendsto {f : ∀ i, P i → ℝ} {F} (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F := by fun_prop) :
    Tendsto (fun i => μ i (f i)) 𝒰 (𝓝 (w F))

theorem isLimit_ultralimit [∀ i, (μ i).IsMean] : IsLimit 𝒰 μ (.ulim 𝒰 μ) := ⟨‹_›, fun t b => tendsto_ultralimit₃ μ t b⟩

namespace IsLimit
variable {𝒰 μ w} {ν : ∀ i, Weight (Q i)} {v : Weight (∀ i, Q i)} (h : IsLimit 𝒰 μ w)
include h

theorem isMean : w.IsMean :=
  have := h.isMean_term
  ⟨tendsto_nhds_unique (h.tendsto (f := fun _ _ => 1) fun _ => tendsto_const_nhds) (by simp)⟩

theorem tendsto_prob (p : ∀ i, P i → Prop) : Tendsto (fun i => (μ i).prob {z | p i z}) 𝒰 (𝓝 (w.prob {x | ∀ᶠ i in 𝒰, p i (x i)})) := by
  refine h.tendsto (fun x => EventuallyEq.tendsto ?_) ((Bdd.const 1).indicator _)
  by_cases h : ∀ᶠ i in 𝒰, p i (x i)
  · exact h.mono fun i k => by simp [h, k]
  · exact (Ultrafilter.eventually_not.2 h).mono fun i k => by simp [Set.indicator, h, k]

theorem ae_iff {p : ∀ i, P i → Prop} : (∀ᶠ x in w.ae, ∀ᶠ i in 𝒰, p i (x i)) ↔ Tendsto (fun i => (μ i).prob {z | ¬p i z}) 𝒰 (𝓝 0) := by
  have t := h.tendsto_prob fun i z => ¬p i z
  simp only [Weight.ae_iff, ← Ultrafilter.eventually_not]
  exact ⟨fun h => h ▸ t, tendsto_nhds_unique t⟩

theorem map (e : ∀ i, P i → Q i) : IsLimit 𝒰 (fun i => (μ i).map (e i)) (w.map fun x i => e i (x i)) :=
  have := h.isMean_term
  ⟨inferInstance, fun {f _} t b => h.tendsto (f := fun i z => f i (e i z)) (fun _ => t _) (b.comp _)⟩

theorem map₂ (k : IsLimit 𝒰 ν v) (e : ∀ i, P i → Q i → R i) :
    IsLimit 𝒰 (fun i => ((μ i).prod (ν i)).map fun z => e i z.1 z.2) ((w.prod v).map fun z i => e i (z.1 i) (z.2 i)) :=
  have := h.isMean_term; have := k.isMean_term
  ⟨inferInstance, fun {f F} t b => h.tendsto (f := fun i z => ν i fun y => f i (e i z y)) (F := fun x => v fun y => F fun i => e i (x i) (y i))
    (fun x => k.tendsto (f := fun i y => f i (e i (x i) y)) (fun _ => t _) (b.comp _)) (bdd_apply _ (b.comp _))⟩

theorem pow (n) : IsLimit 𝒰 (fun i => (μ i).pow n) ((w.pow n).map fun z i k => z k i) := by
  have := h.isMean_term
  induction n with
  | zero => exact ⟨inferInstance, fun {f _} t _ => (t _).congr fun i => congrArg (f i) (Subsingleton.elim ..)⟩
  | succ n k =>
    convert h.map₂ k (R := fun i => Fin (n + 1) → P i) fun _ z y => Fin.cons z y using 1
    · rfl
    ext f; simp only [map_apply, pow_succ_apply, prod_apply]; congr! 6 with z y i; exact Fin.comp_cons (fun x : ∀ i, P i => x i) ..

end IsLimit
end RankTwoForms.Weight
