import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NefWideWeights
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators
import Gln.GaussianModel.SteinbergRankThree.Labels.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {H H' P Q Γ Γ' : Type} [Leaf P] [Leaf Q] [Group Γ] [MulAction Γ P] [Group Γ'] [MulAction Γ' Q] {α : Type*} {s t : ℝ}

namespace Cocycle

variable (j j' : Cocycle σ P Γ) (γ δ : Γ) (i : σ) (z : P)

instance instOne : One (Cocycle σ P Γ) := ⟨⟨fun _ _ _ => 1, fun _ _ => isFn_one, fun _ => .const 1, by simp, by simp⟩⟩

instance instMul : Mul (Cocycle σ P Γ) := ⟨fun j j' => ⟨fun γ i z => j γ i z * j' γ i z, fun γ i => (j.isFn γ i).mul (j'.isFn γ i),
  fun γ => (j.isMult γ).mul (j'.isMult γ), by simp [Cocycle.one], fun _ _ _ _ => by rw [j.mul, j'.mul, mul_mul_mul_comm]⟩⟩

@[simp] theorem one_apply : (1 : Cocycle σ P Γ) γ i z = 1 := rfl

@[simp] theorem mul_apply : (j * j') γ i z = j γ i z * j' γ i z := rfl

instance : CommMonoid (Cocycle σ P Γ) where
  mul_assoc _ _ _ := by ext; simp [mul_assoc]
  mul_comm _ _ := by ext; simp [mul_comm]
  one_mul _ := by ext; simp
  mul_one _ := by ext; simp

@[simp] theorem pow_apply (n : ℕ) : (j ^ n) γ i z = j γ i z ^ n := by induction n <;> simp [pow_succ, *]

@[simp] theorem prod_apply (s : Finset α) (j : α → Cocycle σ P Γ) : (∏ a ∈ s, j a) γ i z = ∏ a ∈ s, j a γ i z := by
  induction s using Finset.cons_induction <;> simp [*]

theorem apply_inv : j γ⁻¹ i (γ⁻¹ • z) = (j γ i z)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← j.mul, mul_inv_cancel, j.one])

@[simp] theorem ne_zero : j γ i z ≠ 0 := fun h => by simpa [h, j.one] using j.mul γ γ⁻¹ i z

@[simps] def comap (u : Γ' →* Γ) (φ : Q → P) (k : IsFn ⊥ φ) (e : ∀ γ z, φ (γ • z) = u γ • φ z) : Cocycle σ Q Γ' where
  toFun γ i z := j (u γ) i (φ z)
  isFn _ i := (j.isFn _ i).comp k
  isMult _ := (j.isMult _).comp k
  one := by simp [j.one]
  mul := by simp [j.mul, e]

def act (f : P → Cl) : P → Cl := fun z => j γ i z * f (γ⁻¹ • z)

@[simp] theorem act_one (f) : j.act 1 i f = f := by ext; simp [act, j.one]

theorem act_mul (f) : j.act (γ * δ) i f = j.act γ i (j.act δ i f) := by ext; simp [act, j.mul, mul_smul, mul_assoc]

theorem mul_act (f f') : (j * j').act γ i (f * f') = j.act γ i f * j'.act γ i f' := funext fun _ => mul_mul_mul_comm ..

def Same : Prop := ∀ γ, ∀ᶠ i : σ in σ.𝒰, j γ i = j' γ i

section

variable [LeafAction P Γ]

theorem isFn_inv : IsFn ⊥ fun z => (j γ i z)⁻¹ := by simpa only [apply_inv] using (j.isFn γ⁻¹ i).comp (LeafAction.isFn γ⁻¹)

theorem isMult_inv : IsMult fun i z => (j γ i z)⁻¹ := by simpa only [apply_inv] using (j.isMult γ⁻¹).comp (LeafAction.isFn γ⁻¹)

theorem isOper_act : IsOper (j.act γ) := (LeafAction.isFn γ⁻¹).isOper.mul_left (j.isMult γ)

theorem isMetric [TopologicalSpace H] [MeasurableSpace H] : IsMetric fun i (_ : H) z => ‖j γ i z‖₊ :=
  ⟨(j.isMult γ).isWeight, fun R _ => let ⟨t, h⟩ := (j.isMult_inv γ).le R
    ⟨-t, h.mono fun i h z m => size_neg t i ▸ inv_le_of_inv_le₀ (by simp) (by simpa using h z m)⟩⟩

instance : CommGroup (Cocycle σ P Γ) where
  inv j := ⟨fun γ i z => (j γ i z)⁻¹, (j.isFn_inv · ·), (j.isMult_inv ·), by simp [j.one], fun _ _ _ _ => by rw [j.mul, mul_inv]⟩
  inv_mul_cancel j := by ext; exact inv_mul_cancel₀ (j.ne_zero _ _ _)

@[simp] theorem inv_apply : j⁻¹ γ i z = (j γ i z)⁻¹ := rfl

end

variable {j j'} {k k' : Cocycle σ P Γ}

@[refl] theorem Same.refl (j : Cocycle σ P Γ) : j.Same j := by simp [Same]

theorem Same.symm (h : j.Same k) : k.Same j := fun γ => EventuallyEq.symm (h γ)

theorem Same.trans (a : j.Same j') (b : j'.Same k) : j.Same k := fun γ => EventuallyEq.trans (a γ) (b γ)

theorem Same.mul (a : j.Same k) (b : j'.Same k') : (j * j').Same (k * k') := fun γ => EventuallyEq.mul (a γ) (b γ)

namespace Keeps

variable [MulAction Γ H] [MulAction Γ' H'] {ρ τ : σ → H → P → ℝ≥0}

theorem same (h : j.Keeps ρ) (e : j.Same k) : k.Keeps ρ := fun γ => ((e γ).and (h γ)).mono fun _ h => h.1 ▸ h.2

protected theorem congr (h : j.Keeps ρ) (e : ∀ᶠ i : σ in σ.𝒰, ρ i = τ i) : j.Keeps τ := fun γ => (e.and (h γ)).mono fun _ h => h.1 ▸ h.2

theorem of_invariant (h : ∀ (γ : Γ) i g z, ρ i (γ • g) (γ • z) = ρ i g z) : (1 : Cocycle σ P Γ).Keeps ρ := by simp [Keeps, h]

protected theorem const (c : σ → ℝ≥0) : (1 : Cocycle σ P Γ).Keeps fun i (_ : H) _ => c i := by simp [Keeps]

protected theorem map (h : (1 : Cocycle σ P Γ).Keeps ρ) (F : σ → ℝ≥0 → ℝ≥0) : (1 : Cocycle σ P Γ).Keeps fun i g z => F i (ρ i g z) :=
  fun γ => (h γ).mono fun i h g z => by simp [← h g z]

theorem power (h : (1 : Cocycle σ P Γ).Keeps ρ) (n : σ → ℕ) : (1 : Cocycle σ P Γ).Keeps fun i g z => ρ i g z ^ n i := h.map fun i x => x ^ n i

protected theorem mul (a : j.Keeps ρ) (b : k.Keeps τ) : (j * k).Keeps fun i g z => ρ i g z * τ i g z := fun γ => by
  filter_upwards [a γ, b γ] with i a b g z; rw [mul_apply, nnnorm_mul, mul_mul_mul_comm, a, b]

theorem mul_right (a : j.Keeps ρ) (b : (1 : Cocycle σ P Γ).Keeps τ) : j.Keeps fun i g z => ρ i g z * τ i g z := by simpa using a.mul b

theorem mul_left (a : j.Keeps ρ) (b : (1 : Cocycle σ P Γ).Keeps τ) : j.Keeps fun i g z => τ i g z * ρ i g z := by simpa using b.mul a

protected theorem div (a : (j * k).Keeps ρ) (b : k.Keeps τ) : j.Keeps fun i g z => ρ i g z / τ i g z := fun γ => by
  filter_upwards [a γ, b γ] with i a b g z
  rw [← a g z, ← b g z, mul_apply, nnnorm_mul, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (by simp)]

protected theorem sup (a : j.Keeps ρ) (b : j.Keeps τ) : j.Keeps fun i g z => ρ i g z ⊔ τ i g z := fun γ => by
  filter_upwards [a γ, b γ] with i a b g z; rw [mul_max, a, b]

protected theorem inf (a : j.Keeps ρ) (b : j.Keeps τ) : j.Keeps fun i g z => ρ i g z ⊓ τ i g z := fun γ => by
  filter_upwards [a γ, b γ] with i a b g z; rw [mul_min, a, b]

protected theorem pow (a : j.Keeps ρ) (n : ℕ) : (j ^ n).Keeps fun i g z => ρ i g z ^ n :=
  fun γ => (a γ).mono fun i h g z => by simp [← mul_pow, h]

protected theorem prod {s : Finset α} {j : α → Cocycle σ P Γ} {ρ : α → σ → H → P → ℝ≥0} (h : ∀ a ∈ s, (j a).Keeps (ρ a)) :
    (∏ a ∈ s, j a).Keeps fun i g z => ∏ a ∈ s, ρ a i g z := fun γ =>
  (s.eventually_all.2 fun a m => h a m γ).mono fun i h g z => by
    simpa [← Finset.prod_mul_distrib] using Finset.prod_congr rfl fun a m => h a m g z

protected theorem comap (h : j.Keeps ρ) {u : Γ' →* Γ} {φ : Q → P} (k e) {v : H' → H} (d : ∀ γ g, v (γ • g) = u γ • v g) :
    (j.comap u φ k e).Keeps fun i g z => ρ i (v g) (φ z) := fun γ => (h (u γ)).mono fun i h g z => by simp [d, e, h]

theorem apply_smul (h : j.Keeps ρ) (γ : Γ) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, ρ i (γ • g) (γ • z) = ‖j γ i (γ • z)‖₊ * ρ i g z :=
  (h γ).mono fun i h g z => by simp [← h (γ • g)]

end Keeps

end Cocycle

namespace Polarisation

variable (p : Polarisation P Γ)

@[simps] def cocycle (t : ℝ) : Cocycle σ P Γ where
  toFun γ i z := p.factor γ z ^ expo t i
  isFn γ _ := (p.isFn γ).pow _
  isMult γ := (p.isFn γ).isMult_pow (.expo t)
  one := by simp [p.one]
  mul := by simp [p.mul, mul_pow]

def weight (t : ℝ) (i : σ) (_ : H) (z : P) : ℝ≥0 := p.ω z ^ expo t i

@[simp] theorem pos (z) : 0 < p.ω z := p.ample.1 z

@[simp] theorem ne_zero (z) : p.ω z ≠ 0 := (p.pos z).ne'

@[simp] theorem factor_ne_zero (γ z) : p.factor γ z ≠ 0 := fun h => by simpa [h, p.one] using p.mul γ γ⁻¹ z

@[simp] theorem weight_pos (t) (i : σ) (g : H) (z) : 0 < p.weight t i g z := pow_pos (p.pos z) _

@[simp] theorem cocycle_zero : p.cocycle (σ := σ) 0 = 1 := by ext; simp

@[simp] theorem weight_zero : p.weight (σ := σ) (H := H) 0 = 1 := by ext; simp [weight]

theorem cocycle_add (a : 0 ≤ s) (b : 0 ≤ t) : (p.cocycle (σ := σ) (s + t)).Same (p.cocycle s * p.cocycle t) :=
  fun _ => (scaledExponent_add a b).mono fun _ e => by ext; simp [e, pow_add]

theorem cocycle_nat_mul (n : ℕ) (t) : (p.cocycle (σ := σ) (n * t)).Same (p.cocycle t ^ n) :=
  fun _ => (eventually_exponent_nat_mul n t).mono fun _ e => by ext; simp [e, pow_mul']

theorem weight_add (a : 0 ≤ s) (b : 0 ≤ t) : ∀ᶠ i : σ in σ.𝒰, ∀ (g : H) z, p.weight (s + t) i g z = p.weight s i g z * p.weight t i g z :=
  (scaledExponent_add a b).mono fun _ e => by simp [weight, e, pow_add]

theorem keeps_weight [MulAction Γ H] (t) : (p.cocycle (σ := σ) t).Keeps (p.weight (H := H) t) := by
  simp [Cocycle.Keeps, weight, ← mul_pow, p.keeps]

variable [TopologicalSpace H] [MeasurableSpace H]

theorem isMetric (t) : IsMetric (p.weight (σ := σ) (H := H) t) := p.ample.isMetric.power (.expo t)

theorem isNef (t) : IsNef (p.weight (σ := σ) (H := H) t) := p.ample.isNef.power (.expo t)

theorem isWide (h : 0 < t) : IsWide p.ω (p.weight (σ := σ) (H := H) t) := p.ample.isWide h

end Polarisation

section

variable [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H] [Transversal Γ H] {ρ : σ → H → P → ℝ≥0}

protected theorem IsStep.smul {f : H → α} (h : IsStep f) (γ : Γ) : IsStep fun g => f (γ • g) :=
  have := ‹Transversal Γ H›.borel; have c := ‹Transversal Γ H›.continuous.1 γ; h.comp c c.measurable

variable [LeafAction P Γ]

protected theorem IsMult.smul {f : σ → P → Cl} (h : IsMult f) (γ : Γ) : IsMult fun i z => f i (γ • z) := h.comp (LeafAction.isFn γ)

protected theorem IsOper.smul {A : σ → (P → Cl) → P → Cl} (h : IsOper A) (γ : Γ) : IsOper fun i f z => A i f (γ • z) :=
  h.subst (LeafAction.isFn γ)

theorem isOper_smul (γ : Γ) : IsOper fun (_ : σ) f (z : P) => f (γ • z) := (LeafAction.isFn γ).isOper

protected theorem IsWeight.smul (h : IsWeight ρ) (γ : Γ) : IsWeight fun i g z => ρ i (γ • g) (γ • z) :=
  have := ‹Transversal Γ H›.borel; have c := ‹Transversal Γ H›.continuous.1 γ; h.comp c c.measurable (LeafAction.isFn γ)

protected theorem IsMetric.smul (h : IsMetric ρ) (γ : Γ) : IsMetric fun i g z => ρ i (γ • g) (γ • z) :=
  have := ‹Transversal Γ H›.borel; have c := ‹Transversal Γ H›.continuous.1 γ; h.comp c c.measurable (LeafAction.isFn γ)

protected theorem IsNef.smul (h : IsNef ρ) (γ : Γ) : IsNef fun i g z => ρ i (γ • g) (γ • z) :=
  have := ‹Transversal Γ H›.borel; have c := ‹Transversal Γ H›.continuous.1 γ; h.comp c c.measurable (LeafAction.isFn γ)

end

open Cocycle in
macro_rules | `(tactic| ordinary) => `(tactic| first
  | ordinary_by Polarisation.ample, Polarisation.isMetric, Polarisation.isNef, Cocycle.isMult, isMult_inv, isOper_act, isOper_smul, Cocycle.isMetric
  | (with_reducible exact Polarisation.isWide _ (by positivity))
  | (with_reducible show Keeps _ _); ordinary_by Polarisation.keeps_weight, Keeps.const, Keeps.power, Keeps.mul, Keeps.mul_right, Keeps.mul_left, Keeps.sup,
      Keeps.inf, Keeps.pow, Keeps.prod)

end SteinbergRankThree.Lam
