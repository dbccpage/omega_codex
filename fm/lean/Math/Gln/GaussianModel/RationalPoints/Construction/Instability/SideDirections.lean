import Gln.GaussianModel.RationalPoints.Construction.Instability.Defs
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.InvariantForms
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.IntegerForms

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open Zeros
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {U Λ D D' E E' : Type*} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U] [AddCommGroup Λ]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

variable (U) in
def firstSideDirections : Directions U (Form U) where
  ev := Form.eval
  ext {g} h := Form.ext (g := g) (h := 0) h
  mixed x v := .mk₂ ℝ (fun g h => ⟪Form.kappa g x v, Form.kappa h x v⟫) (by simp [inner_add_left]) (by simp [real_inner_smul_left])
    (by simp [inner_add_right]) (by simp [real_inner_smul_right])
  mixed_nonneg _ _ _ := by simp

def polar (t v : Λ) : Module.Dual ℝ (intForms Λ) where
  toFun g := (g.1 (t + v) - g.1 t - g.1 v) / 2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

theorem polar_apply (t v : Λ) (g : intForms Λ) : polar t v g = (g.1 (t + v) - g.1 t - g.1 v) / 2 := rfl

variable (Λ) in
def vectors : Directions Λ (intForms Λ) where
  ev t := .proj t ∘ₗ (intForms Λ).subtype
  ext h := Subtype.ext (funext h)
  mixed t v := (LinearMap.mul ℝ ℝ).compl₁₂ (polar t v) (polar t v)
  mixed_nonneg _ _ _ := mul_self_nonneg _

def Directions.sum (X : Directions D E) (X' : Directions D' E') : Directions (D ⊕ D') (E × E') where
  ev := Sum.elim (X.ev · ∘ₗ .fst ..) (X'.ev · ∘ₗ .snd ..)
  ext h := Prod.ext (X.ext fun x => h (.inl x)) (X'.ext fun x => h (.inr x))
  mixed
    | .inl x, .inl v => (X.mixed x v).compl₁₂ (.fst ..) (.fst ..)
    | .inr x, .inr v => (X'.mixed x v).compl₁₂ (.snd ..) (.snd ..)
    | _, _ => 0
  mixed_nonneg
    | .inl x, .inl v, g => X.mixed_nonneg x v g.1
    | .inr x, .inr v, g => X'.mixed_nonneg x v g.2
    | .inl _, .inr _, _ | .inr _, .inl _, _ => le_rfl

variable (U Λ) in
abbrev sides : Directions (U ⊕ Λ) (Form U × intForms Λ) := (firstSideDirections U).sum (vectors Λ)

@[simp] theorem probeDirections_eval (x : U) (g) : (firstSideDirections U).ev x g = g x := rfl
@[simp] theorem probeDirections_mixed (x v : U) (g h) : (firstSideDirections U).mixed x v g h = ⟪g.kappa x v, h.kappa x v⟫ := rfl
@[simp] theorem probeDirections_ch (x v : U) (g) : (firstSideDirections U).ch x v g = g.ch x v := by simp [Directions.ch, Form.chernForm_apply]
@[simp] theorem vectors_ev (t : Λ) (g) : (vectors Λ).ev t g = g.1 t := rfl
@[simp] theorem vectors_mixed (t v : Λ) (g h) : (vectors Λ).mixed t v g h = polar t v g * polar t v h := rfl

@[simp] theorem probeDirections_forms : (firstSideDirections U).forms = forms U :=
  Submodule.ext fun f => ⟨fun ⟨g, e⟩ => e ▸ g.mem, fun m => ⟨⟨f, m⟩, rfl⟩⟩

@[simp] theorem vectors_forms : (vectors Λ).forms = intForms Λ := Submodule.range_subtype _

namespace Directions
variable (X : Directions D E) (X' : Directions D' E') (x v : D) (t s : D') (g h : E × E')

@[simp] theorem sum_ev_inl : (X.sum X').ev (.inl x) g = X.ev x g.1 := rfl
@[simp] theorem sum_ev_inr : (X.sum X').ev (.inr t) g = X'.ev t g.2 := rfl
@[simp] theorem sum_mixed_inl : (X.sum X').mixed (.inl x) (.inl v) g h = X.mixed x v g.1 h.1 := rfl
@[simp] theorem sum_mixed_inr : (X.sum X').mixed (.inr t) (.inr s) g h = X'.mixed t s g.2 h.2 := rfl
@[simp] theorem sum_mixed_inl_inr : (X.sum X').mixed (.inl x) (.inr t) = 0 := rfl
@[simp] theorem sum_mixed_inr_inl : (X.sum X').mixed (.inr t) (.inl x) = 0 := rfl
@[simp] theorem sum_chernForm_inl : (X.sum X').ch (.inl x) (.inl v) g = X.ch x v g.1 := rfl
@[simp] theorem sum_chernForm_inr : (X.sum X').ch (.inr t) (.inr s) g = X'.ch t s g.2 := rfl
@[simp] theorem sum_chernForm_inl_inr : (X.sum X').ch (.inl x) (.inr t) g = X.ev x g.1 * X'.ev t g.2 := sub_zero _
@[simp] theorem sum_chernForm_inr_inl : (X.sum X').ch (.inr t) (.inl x) g = X'.ev t g.2 * X.ev x g.1 := sub_zero _

@[simp] theorem sum_forms : (X.sum X').forms = sumForms X.forms X'.forms := Submodule.ext fun _ =>
  ⟨fun ⟨g, e⟩ => e ▸ ⟨⟨g.1, rfl⟩, g.2, rfl⟩, fun ⟨⟨g, a⟩, h, b⟩ => ⟨(g, h), funext (Sum.rec (congrFun a) (congrFun b))⟩⟩

end Directions

instance {J : Type*} [Finite J] : FiniteDimensional ℝ (intForms (J → ℤ)) := by
  classical
  have := Fintype.ofFinite J
  refine .of_injective (IntForm.matrix ∘ₗ (intForms (J → ℤ)).subtype) fun g h e => Subtype.ext (funext fun t => ?_)
  rw [← IntForm.quad_matrix g.2, ← IntForm.quad_matrix h.2]
  exact congrArg (quad · _) e

end GaussianFoundations.Points.Construction.SlopeInstability
