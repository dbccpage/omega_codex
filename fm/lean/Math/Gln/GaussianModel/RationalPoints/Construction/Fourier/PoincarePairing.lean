import Gln.GaussianModel.RationalPoints.Construction.Fourier.PicardGroup

noncomputable section
namespace GaussianFoundations.Points.Construction.Pic
open LineBundle Herm
variable {k : Type} [Field k] [Ground k] {σ X Y : Type} [Fintype σ] [Variety k X] [Variety k Y]

variable (X) in
def Mor : Submodule GaussianInt (X → M k) where
  carrier := {φ | Morphism φ}
  zero_mem' := Morphism.const 0
  add_mem' := Morphism.add
  smul_mem' a _ h := Morphism.smul h a

def Mor.const : M k →ₗ[GaussianInt] Mor X := ⟨⟨fun c => ⟨fun _ => c, Morphism.const c⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def Mor.of (φ : X → M k) (m : Morphism φ := by fun_prop) : Mor X := ⟨φ, m⟩

@[simp] theorem Mor.const_apply (c : M k) (p : X) : (Mor.const c : Mor X).1 p = c := rfl
@[simp] theorem Mor.of_apply (φ : X → M k) (m) : (Mor.of φ m).1 = φ := rfl
@[fun_prop] theorem Mor.morphism (φ : Mor X) : Morphism φ.1 := φ.2

def quad (φ : Mor X) : Pic X := (ofMap φ.1).cls

variable (φ ψ χ : Mor X)

theorem quad_cube : quad (φ + ψ) + quad (φ + χ) + quad (ψ + χ) = quad φ + quad ψ + quad χ + quad (φ + ψ + χ) := ofMap_cube φ.2 ψ.2 χ.2

def form (φ : σ → Mor X) : Herm σ →+ Pic X := (pull (fun p j => (φ j).1 p) (.pi fun j => (φ j).2)).comp (L k)

theorem form_square (φ : σ → Mor X) (a) : form φ (square a) = quad (∑ j, a j • φ j) := by
  simp only [form, AddMonoidHom.comp_apply, pull_square, quad]; congr 2; ext; simp [M.row]

theorem pull_L_eq {f : X → σ → M k} (m : Morphism f) (φ : σ → Mor X) (e : ∀ p j, f p j = (φ j).1 p) (N) : pull f m (L k N) = form φ N :=
  pull_congr _ _ fun p => funext (e p)

theorem cls_ofMap {f : X → M k} (e : ∀ p, f p = φ.1 p) : (ofMap f).cls = quad φ := by rw [funext e]; rfl

theorem quad_smul (a : GaussianInt) : quad (a • φ) = a.norm • quad φ := by
  have := congrArg (form fun _ : Unit => φ) (sq_smul a 1)
  simpa only [map_zsmul, form_square, Fintype.sum_unique, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, one_smul]

@[simp] theorem quad_const (c : M k) : quad (Mor.const c : Mor X) = 0 :=
  let ⟨a, e⟩ := exists_pencil_eq_one c; cls_eq_zero.2 ⟨_, pencil_comp_mem (fun _ => c) a, by simp [e]⟩

def pair : Mor X →+ Mor X →+ Pic X :=
  .mk' (fun φ => .mk' (fun ψ => quad (φ + ψ) - quad φ - quad ψ) fun ψ χ => by have := quad_cube φ ψ χ; rw [← add_assoc]; grind)
    fun φ ψ => AddMonoidHom.ext fun χ => by simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply]; linear_combination (norm := abel) -quad_cube φ ψ χ

theorem pair_eq : pair φ ψ = quad (φ + ψ) - quad φ - quad ψ := rfl
theorem quad_add : quad (φ + ψ) = quad φ + quad ψ + pair φ ψ := by simp only [pair_eq]; abel
theorem pair_comm : pair φ ψ = pair ψ φ := by simp only [pair_eq]; rw [add_comm]; abel
@[simp] theorem quad_neg : quad (-φ) = quad φ := by rw [← neg_one_smul GaussianInt φ, quad_smul]; simp
theorem quad_sub : quad (φ - ψ) = quad φ + quad ψ - pair φ ψ := by simp [sub_eq_add_neg, quad_add]

theorem pair_smul (a : GaussianInt) : pair (a • φ) ψ = pair φ (star a • ψ) := by
  let i : GaussianInt := ⟨0, 1⟩
  have q (φ : Mor X) : quad (i • φ) = quad φ := (quad_smul φ i).trans (one_smul ..)
  have h : pair (i • φ) (i • -(i • ψ)) = pair φ (-(i • ψ)) := by simp only [pair_eq]; simp only [← smul_add, q]
  rw [smul_neg, smul_smul, show i * i = -1 from rfl, neg_one_smul, neg_neg, map_neg] at h
  have e (a : GaussianInt) (φ : Mor X) : a • φ = a.re • φ + a.im • i • φ := by ext p; simp [i, M.i_smul, M.smul_def a]
  rw [e a, e (star a)]; simp [h]

theorem form_add (φ ψ : σ → Mor X) (N) : form (φ + ψ) N = form φ N + form ψ N + ∑ j, pair (φ j) (∑ l, N j l • ψ l) := by
  let f : Herm σ →+ Pic X := .mk' (fun N => ∑ j, pair (φ j) (∑ l, N j l • ψ l)) (by simp [add_smul, Finset.sum_add_distrib])
  refine DFunLike.congr_fun (hom_ext (g := form φ + form ψ + f) fun a => ?_) N
  simp only [AddMonoidHom.add_apply, form_square, Pi.add_apply, smul_add, Finset.sum_add_distrib, quad_add]
  rw [map_sum pair]; simp [f, pair_smul, mul_smul, Finset.smul_sum, -map_sum]

theorem form_zsmul (φ : σ → Mor X) (n : ℤ) (N) : form (n • φ) N = form φ (n ^ 2 • N) := by
  rw [map_zsmul]
  refine DFunLike.congr_fun (hom_ext (g := n ^ 2 • form φ) fun a => ?_) N
  simp only [AddMonoidHom.smul_apply, form_square, Pi.smul_apply, smul_comm _ n, ← Finset.smul_sum]
  rw [← Int.cast_smul_eq_zsmul GaussianInt, quad_smul]; simp [sq]

@[simp] theorem form_const (c : σ → M k) (N) : form (fun j => (Mor.const (c j) : Mor X)) N = 0 := pull_const c

@[simp] theorem pair_const (b c : M k) : pair (Mor.const b : Mor X) (Mor.const c) = 0 := by
  have := quad_add (Mor.const b : Mor X) (Mor.const c); rw [← map_add] at this; simpa only [quad_const, zero_add] using this.symm

def Mor.comp {f : Y → X} (m : Morphism f) (φ : Mor X) : Mor Y := ⟨fun p => φ.1 (f p), Morphism.comp φ.2 m⟩

@[simp] theorem Mor.comp_apply {f : Y → X} (m : Morphism f) (p) : (Mor.comp m φ).1 p = φ.1 (f p) := rfl
@[simp] theorem Mor.comp_const {f : Y → X} (m : Morphism f) (c) : Mor.comp m (Mor.const c) = Mor.const c := rfl

theorem pull_quad {f : Y → X} (m : Morphism f) : pull f m (quad φ) = quad (Mor.comp m φ) := congrArg cls (pull_ofMap m φ.2)

theorem pull_pair {f : Y → X} (m : Morphism f) : pull f m (pair φ ψ) = pair (Mor.comp m φ) (Mor.comp m ψ) := by
  simp only [pair_eq]; simp only [map_sub, pull_quad]; rfl

end GaussianFoundations.Points.Construction.Pic
