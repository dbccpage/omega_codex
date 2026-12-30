import Gln.GaussianModel.QuaternionForms.Position.Nahm.Spheres
import Gln.GaussianModel.QuaternionForms.Position.Nahm.NahmPoleMatrices
import Gln.GaussianModel.QuaternionForms.Disc.Group.Defs

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff

variable {D C : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [TopologicalSpace C] [MeasurableSpace C] [Layered C]

def Off (P : Profile D) (d : ℝ) : Prop := ∀ σ ∈ tsupport P, pos σ ≠ d

def Supp (K : Set ℝ) (φ : C → ℝ) : Prop := ∀ a, level a ∉ K → φ a = 0

variable (D C) in
class Cylinder extends MulAction D C where
  [continuous : ContinuousSMul D C]
  level_smul (σ : D) (a : C) : level (σ • a) = pos σ + level a
  ker : Profile D → C → C → ℝ
  continuousAt_ker {P a b} : Off P (level a - level b) → ContinuousAt (uncurry (ker P)) (a, b)
  ker_adj {P a b} : Off P (level a - level b) → ker P.adj b a = ker P a b
  ker_smul {P a b} {σ : D} : Off P (level a - level (σ • b)) → ker P a (σ • b) = Real.exp (-pos σ / 2) * ker (P.shift σ) a b
  origin (P : Profile D) {ε : ℝ} : 0 < ε → ∃ d, ∀ a b, d ≤ level a - level b →
    |Real.exp ((level a - level b) / 2) * ker P a b - ∫ σ, P σ * expo σ ∂haar D| ≤ ε

export Cylinder (ker level_smul)
attribute [simp] level_smul
attribute [scoped instance] Cylinder.continuous

def U [Cylinder D C] (P : Profile D) (φ : C → ℝ) (b : C) : ℝ := ∫ a, ker P a b * φ a ∂vol C

variable (C) in
class Calculus where
  El : Type
  [ring : CommRing El]
  [algebra : Algebra ℝ El]
  ev : El →ₐ[ℝ] C → ℝ
  injective : Injective ev
  continuous (f) : Continuous (ev f)
  glue (f : C → ℝ) : (∀ τ, ∃ g, ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → ev g a = f a) → ∃ g, ev g = f
  R : End ℝ El
  J : Fin 3 → End ℝ El
  R_mul (f g) : R (f * g) = R f * g + f * R g
  J_mul (s f g) : J s (f * g) = J s f * g + f * J s g
  rad {α : ℝ → ℝ} : ContDiff ℝ ∞ α → ∃ f, (∀ a, ev f a = α (level a)) ∧ (∀ a, ev (R f) a = deriv α (level a)) ∧ ∀ s, J s f = 0
  integral_R {f} : HasCompactSupport (ev f) → ∫ a, ev (R f) a ∂vol C = 0
  integral_J {f} (s) : HasCompactSupport (ev f) → ∫ a, ev (J s f) a ∂vol C = 0
  nahmEquation (s) : R * J s - J s * R = J s + (J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1))

export Calculus (El R J R_mul J_mul)
attribute [instance_reducible, instance] Calculus.ring Calculus.algebra

section
variable [Calculus C] (f g : El C) (a : C)

instance : FunLike (El C) C ℝ := ⟨Calculus.ev, Calculus.injective⟩

@[ext] theorem El.ext {f g : El C} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h
@[fun_prop] theorem El.continuous : Continuous f := Calculus.continuous f

def El.eval : El C →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ _ a).comp Calculus.ev

@[simp] theorem El.eval_apply : El.eval a f = f a := rfl
@[simp] theorem El.zero_apply : (0 : El C) a = 0 := map_zero (El.eval a)
@[simp] theorem El.one_apply : (1 : El C) a = 1 := map_one (El.eval a)
@[simp] theorem El.add_apply : (f + g) a = f a + g a := map_add (El.eval a) f g
@[simp] theorem El.sub_apply : (f - g) a = f a - g a := map_sub (El.eval a) f g
@[simp] theorem El.neg_apply : (-f) a = -f a := map_neg (El.eval a) f
@[simp] theorem El.mul_apply : (f * g) a = f a * g a := map_mul (El.eval a) f g
@[simp] theorem El.smul_apply (c : ℝ) : (c • f) a = c * f a := map_smul (El.eval a) c f
@[simp] theorem El.sum_apply {ι : Type*} (s : Finset ι) (f : ι → El C) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := map_sum (El.eval a) f s

end

variable (D C) in
class Solves [Cylinder D C] [Calculus C] : Prop where
  exists_comp (σ : D) (f : El C) : ∃ g : El C, ∀ a, g a = f (σ • a) ∧ R g a = R f (σ • a) ∧ ∀ s, J s g a = J s f (σ • a)
  exists_potential₂ {P : Profile D} {α K} {φ : El C} : ContDiff ℝ ∞ α → IsCompact K → Supp K φ → (∀ x ∈ K, ∀ y ∈ tsupport α, Off P (x - y)) →
    ∃ g : El C, ∀ b, g b = α (level b) * U P φ b ∧ R g b = deriv α (level b) * U P φ b + α (level b) * U P (R φ) b ∧
      ∀ s, J s g b = α (level b) * U P (J s φ) b
  regular (S : Set (C → ℝ)) : (∀ f ∈ S, Continuous f ∧ ∃ φ ∈ S, ∃ (P : Profile D) (α : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ α ∧ IsCompact K ∧ Supp K φ ∧
    (∀ x ∈ K, ∀ y ∈ tsupport α, Off P (x - y)) ∧ ∀ b, f b = α (level b) * U P φ b) → ∀ f ∈ S, ∃ g : El C, ⇑g = f
  green {P : Profile D} {f : El C} {K b} : HasCompactSupport f → IsCompact K → Supp K (R (R f) - casimir J f : El C) → (∀ x ∈ K, Off P (x - level b)) →
    U P (R (R f) - casimir J f : El C) b = -∫ σ, P σ * Real.exp (pos σ / 2) * f (σ • b) ∂haar D

end QuaternionForms.Position
