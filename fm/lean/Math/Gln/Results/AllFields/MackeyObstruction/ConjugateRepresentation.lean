import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

set_option autoImplicit false

theorem SectionsAndComplements.Close.Gu.exists_conj {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (ρ : G →ₜ* GL (Fin n) ℂ) (x : GL (Fin n) ℂ) :
    ∃ τ : G →ₜ* GL (Fin n) ℂ, ∀ g, (τ g).val = x.val * (ρ g).val * x⁻¹.val :=
  ⟨⟨(MulAut.conj x).toMonoidHom.comp ρ.toMonoidHom, (ρ.continuous_toFun.const_mul x).mul_const x⁻¹⟩, fun _ => rfl⟩
