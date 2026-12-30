import Gln.GaussianModel.SteinbergRankThree.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.Foundations.Hecke.Characters

namespace SteinbergRankThree.Analysis

open NumberField Filter GaussianFoundations.HeckeCharacters₂ SteinbergRankThree.Statement
open GaussianFoundations.Ideles (atFin)

variable {F : Type} [Field F] [NumberField F] {v : Place F} {χ : IdeleClassGroup (𝓞 F) F →ₜ* Circle}

theorem charAt_eq {z : ℂ} (h : ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → pull χ (atFin v ϖ) = z) : charAt v χ = z := by
  obtain ⟨ϖ, e⟩ := exists_uniformizer v
  unfold charAt; split_ifs with k
  exacts [(k.choose_spec ϖ e).symm.trans (h ϖ e), (k ⟨z, h⟩).elim]

@[simp] theorem charAt_one : charAt v 1 = 1 := charAt_eq fun _ _ => rfl

theorem charAt_ramified {u : (v.adicCompletion F)ˣ} (one : Valued.v u.1 = 1) (h : pull χ (atFin v u) ≠ 1) : charAt v χ = 0 := by
  obtain ⟨ϖ, e⟩ := exists_uniformizer v
  refine dite_eq_right fun ⟨z, k⟩ => h ?_
  have : pull χ (atFin v (u * ϖ)) = pull χ (atFin v ϖ) := Circle.ext ((k _ (by simp [one, e])).trans (k ϖ e).symm)
  rwa [map_mul, map_mul, mul_eq_right] at this

variable (χ) in
theorem exists_primitive : ∃ ψ : Hecke F, ψ.Primitive ∧ ∀ v, charAt v χ = ψ.χ v.asIdeal := by
  obtain ⟨φ, same, unram⟩ := exists_hecke (pull χ) (pull_diag χ)
  obtain ⟨ψ, prim, le, -, -, eq⟩ := φ.exists_primitive
  obtain ⟨η, triv, val, -⟩ := exists_idelic ψ
  have all := ext_uniformizer (pull_diag χ) triv φ.ne_bot fun v ϖ c e => Circle.ext <| by
    rw [same v ϖ c e, val v ϖ (GaussianFoundations.Statement.Hecke.coprime_mono c le), eq _ c]; simp [ord, e]
  refine ⟨ψ, prim, fun v => ?_⟩
  by_cases c : IsCoprime v.asIdeal ψ.𝔪
  · exact charAt_eq fun ϖ e => by rw [all, val v ϖ c]; simp [ord, e]
  obtain ⟨u, one, h⟩ := not_forall₂.1 fun h => c (GaussianFoundations.Statement.Hecke.coprime_mono ((unram v).1 h) le)
  rw [charAt_ramified one h, ψ.eq_zero _ c]

theorem exists_charAt (ψ : Hecke F) : ∃ χ, ∀ᶠ v in cofinite, charAt v χ = ψ.χ v.asIdeal :=
  ((sameCharacters F).2.1 ψ).imp fun _ h => (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun v n =>
    charAt_eq fun ϖ => h.1 v ϖ (coprime_iff.2 n)

end SteinbergRankThree.Analysis
