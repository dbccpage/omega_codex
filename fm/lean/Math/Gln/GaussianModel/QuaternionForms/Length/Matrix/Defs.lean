import Gln.GaussianModel.QuaternionForms.Length.Packing.Basic
import Gln.GaussianModel.QuaternionForms.ValuedField.Defs

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology
open scoped ENNReal

variable {A E k R ι κ μ σ : Type} [Ring A] [VField E] [NRing k] [NRing R]

def val (a : Matrix ι κ (𝒪 E)) : Matrix ι κ E := a.map (𝒪.incl E)

section
variable (a b : Matrix ι κ (𝒪 E))

@[simp] theorem val_apply (i j) : val a i j = a i j := rfl
@[simp] theorem val_zero : val (0 : Matrix ι κ (𝒪 E)) = 0 := rfl
@[simp] theorem val_one [DecidableEq ι] : val (1 : Matrix ι ι (𝒪 E)) = 1 := Matrix.map_one _ rfl rfl
@[simp] theorem val_add : val (a + b) = val a + val b := rfl
@[simp] theorem val_sub : val (a - b) = val a - val b := rfl
@[simp] theorem val_neg : val (-a) = -val a := rfl
@[simp] theorem val_copy (g : 𝔖) : val (g • a) = g • val a := rfl
@[simp] theorem val_smul (c : 𝒪 E) : val (c • a) = (c : E) • val a := rfl
@[simp] theorem val_mul [Fintype κ] (b : Matrix κ μ (𝒪 E)) : val (a * b) = val a * val b := Matrix.map_mul (f := (𝒪.incl E).toRingHom)
@[simp] theorem val_inj {a b : Matrix ι κ (𝒪 E)} : val a = val b ↔ a = b := (Matrix.map_injective fun _ _ => 𝒪.ext).eq_iff
theorem v_val : 0 ≤ Mx.v (val a) := by simp

instance canLift : CanLift (Matrix ι κ E) (Matrix ι κ (𝒪 E)) val (0 ≤ Mx.v ·) := ⟨fun a h => ⟨.of fun i j => .mk (a i j) (le_v.1 h i j), rfl⟩⟩

end

protected def TendstoM {α : Type*} (f : α → Matrix ι κ E) (l : Filter α) (a : Matrix ι κ E) : Prop := ∀ i j, TendstoM (f · i j) l (a i j)

protected def TendstoMean {α : Type*} (f : α → Matrix ι κ E) (l : Filter α) (a : Matrix ι κ E) : Prop := ∀ i j, TendstoMean (f · i j) l (a i j)

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

protected structure Within [DecidableEq ι] (s s' : ℝ) (a : Matrix ι ι E) : Prop where
  unit : IsUnit a
  le : s ≤ Mx.v a
  inv : (-s' : ℝ) ≤ Mx.v (Ring.inverse a)

protected structure Splits (s : ℝ) (a : Matrix ι κ E) (b : Matrix κ ι E) : Prop where
  quasi : b * a * b = b
  left : 0 ≤ Mx.v (a * b)
  right : 0 ≤ Mx.v (b * a)
  inv : (-s : ℝ) ≤ Mx.v b
  null : Mx.rks s (a - a * b * a) = 0

structure Like (a : Matrix ι κ E) (c : E) : Prop where
  protected rks (s : ℝ) : Mx.rks s a = Fintype.card ι * QuaternionForms.rks s c

protected def ell (a : Matrix ι κ E) : EReal := (Mx.len a : EReal) - Mx.pole a

protected structure HasMean (a : Matrix ι κ E) : Prop where
  len : Mx.len a ≠ ∞
  pole : Mx.pole a ≠ ∞

protected def mean (a : Matrix ι κ E) : ℝ := (Mx.len a).toReal - (Mx.pole a).toReal

structure SameImg (c : k →ᵣ R) (a : Matrix ι κ R) (b : Matrix ι μ R) : Prop where
  valued {E : Type} [VField E] (x : R →ᵣ E) : (∀ θ, 0 ≤ v (x (c θ))) → lat (a.map x) = lat (b.map x)
  field {F : Type} [OpField F] (x : R →ᵣ F) : Mx.img (a.map x) = Mx.img (b.map x)

class Fits (σ ι : Type) [Fintype σ] [Fintype ι] : Prop where
  le : Fintype.card ι ≤ Fintype.card σ

variable (A σ ι) in
def slot : Matrix σ ι A := .of fun k i => if (Fintype.equivFin σ k : ℕ) = Fintype.equivFin ι i then 1 else 0

variable (σ) in
def pad (a : Matrix ι κ A) : Matrix σ σ A := slot A ι σ * a * (slot A κ σ)ᵀ

end QuaternionForms.Mx
