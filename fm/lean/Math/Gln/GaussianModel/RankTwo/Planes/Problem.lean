import Gln.GaussianModel.Foundations.Statement.GaloisSystems
import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

noncomputable section
namespace RankTwoForms.Planes
open Real Lattices
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

def column (g : G) (j : Fin 2) : ℝ := ‖(g 0 j).1‖ + ‖(g 1 j).1‖

@[simp] theorem legCls_one : Leg.cls 1 = 0 := rfl
@[simp] theorem legCls_mul (s w : Leg) : (s * w).cls = s.cls + w.cls := rfl
@[simp] theorem legCls_div (s w : Leg) : (s / w).cls = s.cls - w.cls := rfl
@[simp] theorem legCls_inv (s : Leg) : s⁻¹.cls = -s.cls := rfl
@[simp] theorem legCls_pow (s : Leg) (n : ℕ) : (s ^ n).cls = n • s.cls := rfl
@[simp] theorem legCls_real (r) : (Leg.real r).cls = 0 := rfl

class DefaultSheet where
  out : Cls

instance DefaultSheet.zero : DefaultSheet := ⟨0⟩

structure Problem where
  B : G
  s : Leg
  w : Leg
  α : Qbar
  [arg : DefaultSheet]

def IsBoundedSheet (e : Cls) : Prop := ∀ i, |e i| ≤ datum.ord i

@[simp] theorem isBoundedSheet_zero : IsBoundedSheet 0 := fun _ => by simp

namespace Problem

def sheet (P : Problem) : Cls := P.arg.out

abbrev on (e : Cls) (B : G) (s w : Leg) (α : Qbar) : Problem := @mk B s w α ⟨e⟩

@[simp] theorem sheet_on (e B s w α) : (on e B s w α).sheet = e := rfl
@[simp] theorem sheet_mk (B s w α) : sheet ⟨B, s, w, α⟩ = 0 := rfl
theorem on_zero (B s w α) : on 0 B s w α = ⟨B, s, w, α⟩ := rfl
@[simp] theorem _root_.RankTwoForms.Planes.DefaultSheet.mk_zero : DefaultSheet.mk 0 = .zero := rfl
theorem on_self (P : Problem) : on P.sheet P.B P.s P.w P.α = P := rfl

@[ext] theorem ext {P Q : Problem} (B : P.B = Q.B) (s : P.s = Q.s) (w : P.w = Q.w) (α : P.α = Q.α) (sheet : P.sheet = Q.sheet) : P = Q := by
  rw [← P.on_self, B, s, w, α, sheet, on_self]

def ofPoint (g : G) (s w : Leg) (e : Cls := 0) : Problem := on (e + (w / s).cls) (g * dil (w / s)) s w 0

variable (P : Problem)

def point : G := P.B * dil (P.s / P.w)

@[simps B s w α] def scale (a b : Leg) : Problem := on P.sheet P.B (a * P.s) (b * P.w) P.α

@[simps B s w α] def translate (v : G) : Problem := on P.sheet (v * P.B) P.s P.w P.α

@[simp] theorem ofPoint_B (g s w) {e} : (ofPoint g s w e).B = g * dil (w / s) := rfl
@[simp] theorem ofPoint_s (g s w) {e} : (ofPoint g s w e).s = s := rfl
@[simp] theorem ofPoint_w (g s w) {e} : (ofPoint g s w e).w = w := rfl
@[simp] theorem ofPoint_α (g s w) {e} : (ofPoint g s w e).α = 0 := rfl
@[simp] theorem ofPoint_sheet (g s w e) : (ofPoint g s w e).sheet = e + (w / s).cls := rfl
@[simp] theorem scale_sheet (a b) : (P.scale a b).sheet = P.sheet := rfl
@[simp] theorem translate_sheet (v) : (P.translate v).sheet = P.sheet := rfl

structure Denominator (β : Qbar) : Prop where
  ne_zero : β ≠ 0
  integral : IsIntegral ℤ β
  mul : IsIntegral ℤ (β * P.α)
  choose (𝔭 : Ideal FldInt) (k : ℕ) : 𝔭.absNorm.Prime → (𝔭.absNorm : FldInt) ∉ 𝔭 ^ 2 → (k : ℝ) ≤ P.s / P.w →
    ∃ d ∉ 𝔭, IsIntegral ℤ (intEmb d * (β ^ k * Ring.choose P.α k))

def Bound (l : ℝ) : Prop := ∃ (β : Qbar) (ℓ : ℝ), P.Denominator β ∧
  (∀ (σ : Qbar →+* ℂ) (v : NumberField.InfinitePlace Fld), σ.comp datum.emb = v.embedding →
    ∀ i, ‖σ β * ((P.B i 0).1 v * σ P.α + (P.B i 1).1 v)‖ ≤ ℓ) ∧
  P.s * log (2 + ℓ / fldRoot (P.s / P.w)) + P.w * log (2 + column P.B 0 * fldRoot (P.s / P.w)) ≤ l

end Problem

inductive Near : ℝ → Problem → Problem → Prop
  | close {P : Problem} {v : G} {a b : Leg} {h : ℝ} : ‖a‖ ≤ h → ‖b‖ ≤ h → move v ≤ h → Near h P ((P.scale a b).translate v)
  | basis {B : G} {s w : Leg} {α α' : Qbar} (γ : IntMat) : (w : ℝ) ≤ s →
    (intEmb (γ 1 0) * α + intEmb (γ 1 1)) * α' = intEmb (γ 0 0) * α + intEmb (γ 0 1) → Near 0 ⟨B * ofInt γ, s, w, α⟩ ⟨B, s, w, α'⟩
  | carry {B : G} {s w : Leg} {α α' : Qbar} {e e' : Cls} (γ : SL(2, AuxInt)) : (w : ℝ) ≤ s → (sheetMatrix e')⁻¹ * ofAux γ * sheetMatrix e ∈ Γ →
    (datum.emb (γ 1 0) * α + datum.emb (γ 1 1)) * α' = datum.emb (γ 0 0) * α + datum.emb (γ 0 1) → Near 0 (.on e (B * ofAux γ) s w α) (.on e' B s w α')
  | mirrorOn {B : G} {s w : Leg} (e) : Near 0 (.on (-e) (B * fricke) w s 0) (.on e B s w 0)
  | unit {g : G} {s w : Leg} {e} (k l) : Near 0 (.ofPoint g (.unit k * s) (.unit l * w) e) (.ofPoint g s w e)
  | legs {B : G} {s w s' w' : Leg} {α e} (k) : (s' : ℝ) = s → s' * w' = .unit k ^ 2 * (s * w) → Near 0 (.on e B s' w' α) (.on e B s w α)
  | symm {h P Q} : Near h P Q → Near h Q P
  | trans {h h' P Q R} : Near h P Q → Near h' Q R → Near (h + h') P R
  | mono {h h' P Q} : Near h P Q → h ≤ h' → Near h' P Q

theorem Near.mirror {B : G} {s w : Leg} : Near 0 ⟨B * fricke, w, s, 0⟩ ⟨B, s, w, 0⟩ := mirrorOn 0

def sizeConst : ℝ := 2 * max 1 Leg.maxSkew

theorem two_le_sizeConst : 2 ≤ sizeConst := le_mul_of_one_le_right zero_le_two le_sup_left
theorem sizeConst_pos : 0 < sizeConst := two_pos.trans_le two_le_sizeConst

def Problem.Size (P : Problem) (l : ℝ) : Prop := ∃ Q, Near 0 P Q ∧ Q.Bound (sizeConst * l) ∧ IsBoundedSheet Q.sheet

end RankTwoForms.Planes
