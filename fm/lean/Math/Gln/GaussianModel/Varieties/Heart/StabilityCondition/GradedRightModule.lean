import Gln.GaussianModel.Varieties.MarkedSpace.Basic

noncomputable section
namespace GaussianVarieties.Heart
open GaussianCohomology Submodule MulOpposite
variable {Λ G R V V' ι κ μ : Type} [Ring Λ] [AddCommGroup G] [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [Fintype ι] [Fintype κ]

structure Probe (forms : G → AddSubgroup Λ) (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  act : Λᵐᵒᵖ →+* Module.End R V
  deg : G → Submodule R V
  mem {a b : G} {f : Λ} {v : V} : f ∈ forms (b - a) → v ∈ deg a → act (op f) v ∈ deg b
  [finite (a : G) : Module.Finite R (deg a)]

attribute [instance] Probe.finite

def Maps (forms : G → AddSubgroup Λ) (a b : G) {ι κ : Type} (m : Matrix ι κ Λ) : Prop := ∀ i j, m i j ∈ forms (b - a)

abbrev rows (ι : Type) (A : Submodule R V) : Submodule R (ι → V) := .pi .univ fun _ => A

@[simp] theorem mem_rows {A : Submodule R V} {v} : v ∈ rows μ A ↔ ∀ i, v i ∈ A := by simp

instance finite_rows (A : ι → Submodule R V) [∀ i, Module.Finite R (A i)] : Module.Finite R (Submodule.pi .univ A) := .equiv (Marked.piEquiv A).symm

namespace Probe
variable {forms : G → AddSubgroup Λ} (x : Probe forms R V) {y : Probe forms R V'} {a b : G} {m : Matrix ι μ Λ}

def mat (m : Matrix ι μ Λ) : (ι → V) →ₗ[R] μ → V := .pi fun j => ∑ i, x.act (op (m i j)) ∘ₗ .proj i

theorem mat_apply (m : Matrix ι μ Λ) (v j) : x.mat m v j = ∑ i, x.act (op (m i j)) (v i) := by simp [mat]

theorem mat_mul (m : Matrix ι κ Λ) (n : Matrix κ μ Λ) (v) : x.mat (m * n) v = x.mat n (x.mat m v) := funext fun _ => by
  simpa [mat_apply, Matrix.mul_apply] using Finset.sum_comm

@[simp] theorem mat_zero : x.mat (0 : Matrix ι μ Λ) = 0 := LinearMap.ext fun _ => funext (by simp [mat_apply])

@[simp] theorem mat_add (m n : Matrix ι μ Λ) : x.mat (m + n) = x.mat m + x.mat n := LinearMap.ext fun _ => funext (by simp [mat_apply, Finset.sum_add_distrib])

@[simp] theorem mat_sub (m n : Matrix ι μ Λ) : x.mat (m - n) = x.mat m - x.mat n := LinearMap.ext fun _ => funext (by simp [mat_apply])

@[simp] theorem mat_diagonal [DecidableEq ι] (d : ι → Λ) (v) : x.mat (.diagonal d) v = fun i => x.act (op (d i)) (v i) := funext fun a => by
  rw [mat_apply, Finset.sum_eq_single a] <;> simp +contextual

@[simp] theorem mat_one [DecidableEq ι] : x.mat (1 : Matrix ι ι Λ) = .id := LinearMap.ext fun _ => (x.mat_diagonal ..).trans (by simp)

theorem mat_mem (h : Maps forms a b m) {v} (k : v ∈ rows ι (x.deg a)) : x.mat m v ∈ rows μ (x.deg b) := fun j _ => by
  rw [mat_apply]; exact sum_mem fun i _ => x.mem (h i j) (k i trivial)

theorem mat_comm {g : V →ₗ[R] V'} (h : ∀ i j v, g (x.act (op (m i j)) v) = y.act (op (m i j)) (g v)) (v) : g.compLeft μ (x.mat m v) = y.mat m (g.compLeft ι v) :=
  funext (by simp [mat_apply, h])

abbrev ker (m : Matrix ι μ Λ) (a : G) : Submodule R (ι → V) := rows ι (x.deg a) ⊓ (x.mat m).ker

end Probe

instance finite_inf_ker [RegularRing R] [Module.Projective R V'] (A : Submodule R V) [Module.Finite R A] (g : V →ₗ[R] V') : Module.Finite R ↥(A ⊓ g.ker) := by
  rw [← map_comap_subtype, ← LinearMap.ker_comp]; infer_instance

end GaussianVarieties.Heart
