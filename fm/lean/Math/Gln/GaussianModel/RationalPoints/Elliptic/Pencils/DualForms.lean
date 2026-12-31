import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.DiagonalBundleMaps
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Matrix
variable {k : Type} [Field k] {X ι α V : Type} [Variety k X] [AddCommGroup V] [Module k V] {a d e : Idx X →₀ ℕ} {f g : X → k}

@[nolint unusedArguments] def Dual (X V : Type) [Variety k X] [AddCommGroup V] [Module k V] := (X → k) →ₗ[k] V

namespace Dual

instance instAddCommGroup : AddCommGroup (Dual X V) := LinearMap.addCommGroup
instance : FunLike (Dual X V) (X → k) V := LinearMap.instFunLike
instance : LinearMapClass (Dual X V) k (X → k) V := LinearMap.semilinearMapClass

def of : ((X → k) →ₗ[k] V) ≃+ Dual X V := .refl _

@[simp] theorem of_apply (φ : (X → k) →ₗ[k] V) : of φ f = φ f := rfl
@[simp] theorem of_symm_apply (φ : Dual X V) : of.symm φ f = φ f := rfl
@[ext] theorem ext {φ ψ : Dual X V} (h : ∀ f, φ f = ψ f) : φ = ψ := DFunLike.ext _ _ h

instance : SMul (X → k) (Dual X V) := ⟨fun g φ => of (of.symm φ ∘ₗ .mulLeft k g)⟩

variable (φ ψ : Dual X V)

@[simp] theorem smul_apply : (g • φ) f = φ (g * f) := rfl
@[simp] theorem zero_apply : (0 : Dual X V) f = 0 := rfl
@[simp] theorem add_apply : (φ + ψ) f = φ f + ψ f := rfl
@[simp] theorem sub_apply : (φ - ψ) f = φ f - ψ f := rfl
@[simp] theorem neg_apply : (-φ) f = -φ f := rfl
@[simp] theorem sum_apply (s : Finset α) (φ : α → Dual X V) : (∑ a ∈ s, φ a) f = ∑ a ∈ s, φ a f := LinearMap.sum_apply ..
theorem const_mul (c : k) : φ ((fun _ => c) * f) = c • φ f := map_smul φ c f

instance : Module (X → k) (Dual X V) := .ofMinimalAxioms (by intros; ext; simp) (by intros; ext; simp [add_mul])
  (by intros; ext; simp [mul_assoc, mul_left_comm]) (by intros; ext; simp)

end Dual

variable (V) in
def null (d : Idx X →₀ ℕ) : AddSubgroup (Dual X V) where
  carrier := {φ | ∀ f, IsForm d f → φ f = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  neg_mem' := by simp

theorem mem_null {φ} : φ ∈ null V d ↔ ∀ f, IsForm d f → φ f = 0 := .rfl
theorem smul_null {φ} (h : IsForm e g) (m : φ ∈ null V (d + e)) : g • φ ∈ null V d := fun _ hf => m _ ((h.mul hf).cast (add_comm ..))

theorem exists_const (h : IsForm 0 f) : ∃ c : k, c • 1 = f := by
  have := Fintype.ofFinite (Idx X)
  refine Submodule.mem_span_singleton.1 (h.mem_of_monomials fun m e => ?_)
  simp [coordinateMonomialDegree] at e
  simp [coordinateMonomial, e, ← Pi.one_def]

theorem mem_null_zero {φ : Dual X V} : φ ∈ null V 0 ↔ φ 1 = 0 :=
  ⟨fun h => h _ (.const 1), fun h f hf => by obtain ⟨c, rfl⟩ := exists_const hf; simp [h]⟩

abbrev Bas (d : Idx X →₀ ℕ) : Type := Fin (Module.finrank k (forms d))

def bas (d : Idx X →₀ ℕ) (l : Bas d) : X → k := Module.finBasis k (forms d) l

theorem isForm_bas (l : Bas d) : IsForm d (bas d l) := (Module.finBasis k (forms d) l).2

theorem exists_coeff (h : IsForm d f) : ∃ c : Bas d → k, ∑ l, c l • bas d l = f :=
  ⟨_, by simpa only [Submodule.coe_sum, Submodule.coe_smul, bas] using congrArg Subtype.val ((Module.finBasis k (forms d)).sum_repr ⟨f, h⟩)⟩

theorem exists_dual (x : Bas d → V) : ∃ φ : Dual X V, ∀ l, φ (bas d l) = x l := by
  obtain ⟨φ, e⟩ := ((Module.finBasis k (forms d)).constr k x).exists_extend
  exact ⟨.of φ, fun l => by simpa [bas, -Module.Basis.constr_apply_fintype] using congr($e (Module.finBasis k _ l))⟩

theorem forall_forms {φ : ι → Dual X V} {W : Submodule k (ι → V)} : (∀ f, IsForm d f → (φ · f) ∈ W) ↔ ∀ l, (φ · (bas d l)) ∈ W := by
  refine ⟨fun h l => h _ (isForm_bas l), fun h f hf => ?_⟩
  obtain ⟨c, rfl⟩ := exists_coeff hf
  convert W.sum_smul_mem (t := .univ) c fun l _ => h l; simp

theorem mem_null_bas {φ} : φ ∈ null V d ↔ ∀ l, φ (bas d l) = 0 := by
  simpa [funext_iff, mem_null] using forall_forms (φ := fun _ : Unit => φ) (W := ⊥) (d := d)

theorem exists_bas_ne (d) (p : X) : ∃ l, bas d l p ≠ 0 := by
  obtain ⟨f, h, e⟩ := IsForm.exists_eq_one d p
  obtain ⟨c, rfl⟩ := exists_coeff h
  by_contra! z; simp [z] at e

def full (d : Idx X →₀ ℕ) (p : X) : Submodule k (Bas d → k) := k ∙ (bas d · p)

theorem subbundle_full [Ground k] (d : Idx X →₀ ℕ) : Subbundle (full d) := .span ⟨d, isForm_bas⟩ fun p => Function.ne_iff.2 (exists_bas_ne d p)

def table (d : Idx X →₀ ℕ) (φ : ι → Dual X V) (l : Bas d × ι) : V := φ l.2 (bas d l.1)

theorem table_surjective : (table (ι := ι) (V := V) d).Surjective := fun x => by
  choose φ h using fun i => exists_dual (d := d) fun l => x (l, i)
  exact ⟨φ, funext fun l => h _ _⟩

theorem table_eq_zero {φ : ι → Dual X V} : table d φ = 0 ↔ ∀ i, φ i ∈ null V d := by
  simp [funext_iff, table, mem_null_bas, forall_comm (α := ι)]

theorem Deg.exists_matrix [Fintype α] {A : X → Matrix ι α k} (h : Deg A a) (d) : ∃ g : Matrix (Bas d × ι) (Bas (d + a) × α) k,
    ∀ {V : Type} [AddCommGroup V] [Module k V] (φ : α → Dual X V), act g (table (d + a) φ) = table d (matrixAction₂ A φ) := by
  choose c e using fun (l : Bas d) i j => exists_coeff (f := (A · i j) * bas d l) (((h i j).mul (isForm_bas l)).cast (add_comm ..))
  exact ⟨.of fun l m => c l.1 l.2 m.2 m.1, fun φ => by ext; simp [act_apply, table, matrixAction_apply, ← e, Fintype.sum_prod_type_right]⟩

def atPoint (p : X) (w : ι → k) (i : ι) : Dual X k := .of (w i • LinearMap.proj p)

theorem matrixAction_atPoint [Fintype α] (A : X → Matrix ι α k) (p w) : matrixAction₂ A (atPoint p w) = atPoint p (A p *ᵥ w) := by
  ext; simp [matrixAction_apply, atPoint, mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_left_comm]

theorem table_atPoint {p : X} {w : ι → k} : table d (atPoint p w) = 0 ↔ w = 0 := by
  have := exists_bas_ne d p
  simp [funext_iff, table, atPoint]; grind

theorem mem_tensor_full {p : X} {S : Submodule k (ι → k)} {v} : v ∈ tensor (full d p) S ↔ ∃ w ∈ S, table d (atPoint p w) = v := by
  simp only [mem_tensor, full, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h, m⟩
    choose w e using h
    obtain rfl : table d (atPoint p w) = v := funext fun l => congrFun (e l.2) l.1
    obtain ⟨l, n⟩ := exists_bas_ne d p
    exact ⟨w, (S.smul_mem_iff n).1 (by convert m l; simp [table, atPoint, mul_comm]), rfl⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨fun i => ⟨w i, rfl⟩, fun l => by convert S.smul_mem (bas d l p) m; simp [table, atPoint, mul_comm]⟩

end GaussianFoundations.Points.Pencils
