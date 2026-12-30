import Gln.GaussianModel.Foundations.LinearAlgebra.Rank
import Mathlib.Tactic.FunProp

noncomputable section
namespace RankTwoForms
open GaussianFoundations

variable {P Q α : Type*} {f g : P → ℝ}

@[fun_prop] def Bdd (f : P → ℝ) : Prop := ∃ C, ∀ z, |f z| ≤ C

namespace Bdd

theorem of_mem {a b : ℝ} (h : ∀ z, f z ∈ Set.Icc a b) : Bdd f := ⟨_, fun z => abs_le_max_abs_abs (h z).1 (h z).2⟩

@[fun_prop] theorem const (c : ℝ) : Bdd fun _ : P => c := ⟨_, fun _ => le_rfl⟩

@[fun_prop] theorem comp (h : Bdd f) (e : Q → P) : Bdd fun z => f (e z) := h.imp fun _ h _ => h _

theorem of_finite [Finite P] (f : P → ℝ) : Bdd f := Finite.exists_le _

theorem map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) (h : Bdd f) (k : Bdd g) : Bdd fun z => φ (f z, g z) := by
  obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
  exact (((isCompact_Icc (a := -a) (b := a)).prod (isCompact_Icc (a := -b) (b := b))).exists_bound_of_continuousOn c.continuousOn).imp
    fun _ m z => m _ ⟨abs_le.1 (h z), abs_le.1 (k z)⟩

theorem map {φ : ℝ → ℝ} (c : Continuous φ) (h : Bdd f) : Bdd fun z => φ (f z) := map₂ c.fst' h h

@[fun_prop] theorem add (h : Bdd f) (k : Bdd g) : Bdd fun z => f z + g z := map₂ continuous_add h k
@[fun_prop] theorem sub (h : Bdd f) (k : Bdd g) : Bdd fun z => f z - g z := map₂ continuous_sub h k
@[fun_prop] theorem mul (h : Bdd f) (k : Bdd g) : Bdd fun z => f z * g z := map₂ continuous_mul h k
@[fun_prop] theorem max (h : Bdd f) (k : Bdd g) : Bdd fun z => max (f z) (g z) := map₂ continuous_max h k
@[fun_prop] theorem min (h : Bdd f) (k : Bdd g) : Bdd fun z => min (f z) (g z) := map₂ continuous_min h k
@[fun_prop] theorem neg (h : Bdd f) : Bdd fun z => -f z := h.map continuous_neg
@[fun_prop] theorem abs (h : Bdd f) : Bdd fun z => |f z| := h.map continuous_abs
@[fun_prop] theorem sqrt (h : Bdd f) : Bdd fun z => √(f z) := h.map Real.continuous_sqrt
@[fun_prop] theorem pow (h : Bdd f) (n : ℕ) : Bdd fun z => f z ^ n := h.map (continuous_pow n)
@[fun_prop] theorem div_const (h : Bdd f) (c : ℝ) : Bdd fun z => f z / c := h.map (continuous_id.div_const c)

@[fun_prop] theorem ite (p : P → Prop) [DecidablePred p] (h : Bdd f) (k : Bdd g) : Bdd fun z => if p z then f z else g z := by
  obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
  exact ⟨Max.max a b, fun z => by dsimp; split <;> simp [h z, k z]⟩

@[fun_prop] theorem indicator (s : Set P) (h : Bdd f) : Bdd fun z => s.indicator f z := by classical simpa only [Set.indicator_apply] using h.ite (· ∈ s) (const 0)

@[fun_prop] theorem sum (s : Finset α) {f : α → P → ℝ} (h : ∀ a, Bdd (f a)) : Bdd fun z => ∑ a ∈ s, f a z := by
  choose C h using h
  exact ⟨∑ a ∈ s, C a, fun z => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => h a z)⟩

variable {L : Lin} [Ranked L] {ι : Type} [Finite ι] (X Y : P → L.Sub ι)

@[fun_prop] theorem rk : Bdd fun z => rk (X z) := of_mem fun _ => ⟨rk_nonneg _, rk_mono le_top⟩
@[fun_prop] theorem exc : Bdd fun z => exc (X z) (Y z) := (rk _).sub (rk _)
@[fun_prop] theorem dist : Bdd fun z => dist (X z) (Y z) := (exc X Y).add (exc Y X)

end Bdd

structure Weight (P : Type*) where
  toLinearMap : (P → ℝ) →ₗ[ℝ] ℝ
  nonneg' (f : P → ℝ) : Bdd f → (∀ z, 0 ≤ f z) → 0 ≤ toLinearMap f

namespace Weight

instance : FunLike (Weight P) (P → ℝ) ℝ := ⟨fun w => w.toLinearMap, by rintro ⟨⟩ ⟨⟩ h; congr; exact DFunLike.coe_injective h⟩

variable (w : Weight P) (f g) (c : ℝ)

def mass : ℝ := w fun _ => 1

def prob (s : Set P) : ℝ := w (s.indicator fun _ => 1)

class IsMean : Prop where
  mass_eq : w.mass = 1

attribute [simp] IsMean.mass_eq

@[simp] theorem map_add : (w fun z => f z + g z) = w f + w g := w.toLinearMap.map_add f g
@[simp] theorem map_sub : (w fun z => f z - g z) = w f - w g := w.toLinearMap.map_sub f g
@[simp] theorem map_neg : (w fun z => -f z) = -w f := w.toLinearMap.map_neg f
@[simp] theorem const_mul : (w fun z => c * f z) = c * w f := w.toLinearMap.map_smul c f
@[simp] theorem mul_const : (w fun z => f z * c) = w f * c := by simp only [mul_comm _ c, const_mul]
@[simp] theorem div_const : (w fun z => f z / c) = w f / c := w.mul_const f c⁻¹
@[simp] theorem const : (w fun _ => c) = w.mass * c := by simpa only [one_mul, mass] using w.mul_const (fun _ => 1) c

@[simp] theorem map_sum (s : Finset α) (f : α → P → ℝ) : (w fun z => ∑ a ∈ s, f a z) = ∑ a ∈ s, w (f a) := by
  rw [← Finset.sum_fn]; exact _root_.map_sum w.toLinearMap f s

variable {f g c}

theorem nonneg (h : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : 0 ≤ w f := w.nonneg' f b h

theorem mono (h : ∀ z, f z ≤ g z) (b : Bdd f := by fun_prop) (b' : Bdd g := by fun_prop) : w f ≤ w g := by
  simpa using w.nonneg (fun z => sub_nonneg.2 (h z)) (b'.sub b)

theorem mass_nonneg : 0 ≤ w.mass := w.nonneg fun _ => zero_le_one

theorem abs_le (b : Bdd f := by fun_prop) : |w f| ≤ w fun z => |f z| :=
  _root_.abs_le.2 ⟨by simpa using w.mono fun z => neg_abs_le (f z), w.mono fun z => le_abs_self (f z)⟩

def map (e : P → Q) : Weight Q := ⟨w.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ e, fun _ b h => w.nonneg (fun _ => h _) (b.comp e)⟩

@[simp] theorem map_apply (e : P → Q) (f) : w.map e f = w fun z => f (e z) := rfl

def times (g : P → ℝ) (p : ∀ z, 0 ≤ g z) (b : Bdd g := by fun_prop) : Weight P :=
  ⟨w.toLinearMap ∘ₗ LinearMap.mulLeft ℝ g, fun _ b' h => w.nonneg (fun z => mul_nonneg (p z) (h z)) (b.mul b')⟩

@[simp] theorem times_apply (p b f) : w.times g p b f = w fun z => g z * f z := rfl

def restrict (s : Set P) : Weight P := w.times (s.indicator fun _ => 1) (Set.indicator_nonneg (by simp)) ((Bdd.const 1).indicator s)

theorem restrict_apply (s : Set P) (f) : w.restrict s f = w (s.indicator f) :=
  congrArg w (funext fun z => by by_cases h : z ∈ s <;> simp [h])

@[simp] theorem mass_restrict (s : Set P) : (w.restrict s).mass = w.prob s := w.restrict_apply s _

end Weight
end RankTwoForms
