import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TateModuleStatements
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian

namespace Strict
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {ψ : LinearMap.BilinForm k V}

theorem adjoint_unique (hψ : ψ.Nondegenerate) {u v w : Module.End k V} (hv : ∀ a b, ψ (u a) b = ψ a (v b))
    (hw : ∀ a b, ψ (u a) b = ψ a (w b)) : v = w := by
  refine LinearMap.ext fun b => sub_eq_zero.1 (hψ.2 _ fun a => ?_)
  rw [map_sub, ← hv, ← hw, sub_self]

theorem trace_adjoint [FiniteDimensional k V] (hψ : ψ.Nondegenerate) {u v : Module.End k V}
    (h : ∀ a b, ψ (u a) b = ψ a (v b)) : LinearMap.trace k V u = LinearMap.trace k V v := by
  rw [← LinearMap.trace_transpose' v, ← LinearMap.trace_conj' u (ψ.toDual hψ)]
  congr 1
  refine LinearMap.ext fun l => ?_
  obtain ⟨a, rfl⟩ := (ψ.toDual hψ).surjective l
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact LinearMap.ext fun b => h a b

theorem slope_eq_zero {β t : ℚ} (h : ∀ a : ℤ, 0 ≤ a * β + t) : β = 0 := by
  by_contra hβ
  obtain ⟨n, hn⟩ := exists_nat_gt (t / |β|)
  rw [div_lt_iff₀ (abs_pos.2 hβ)] at hn
  have h₁ := h n
  have h₂ := h (-n)
  push_cast at h₁ h₂
  rcases abs_cases β with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hn <;> linarith

theorem trace_eq_zero [FiniteDimensional k V] [CharZero k] (ha : ψ.IsAlt) (hψ : ψ.Nondegenerate) {f f' g : Module.End k V}
    (hf : ∀ a b, ψ (f a) b = ψ a (f' b)) (h₀ : LinearMap.trace k V (f * f') = 0)
    (h : ∀ c : ℤ, ∃ (u : Module.End k V) (t : ℚ), (∀ a b, ψ ((c • f + g) a) b = ψ a (u b)) ∧ 0 ≤ t ∧
      LinearMap.trace k V ((c • f + g) * u) = t) : LinearMap.trace k V (f' * g) = 0 := by
  choose u t hu ht htr using h
  have hg : ∀ a b, ψ (g a) b = ψ a (u 0 b) := fun a b => by simpa using hu 0 a b
  have h₁ : LinearMap.trace k V (f * u 0) = LinearMap.trace k V (g * f') := trace_adjoint hψ fun a b => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hf, ← ha.neg_eq, ← hg, ha.neg_eq]
  have h₂ : LinearMap.trace k V (g * u 0) = t 0 := by simpa using htr 0
  have h₃ : ∀ c : ℤ, (t c : k) = c * (2 * LinearMap.trace k V (g * f')) + t 0 := fun c => by
    have e : u c = c • f' + u 0 := adjoint_unique hψ (hu c) fun a b => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul, hf, hg]
    rw [← htr c, e]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, map_add, map_zsmul, h₀, h₁, h₂]
    simp only [zsmul_eq_mul]
    ring
  have h₄ : 2 * LinearMap.trace k V (g * f') = ((t 1 - t 0 : ℚ) : k) := by
    rw [Rat.cast_sub, h₃ 1]
    simp
  have h₅ : t 1 - t 0 = 0 := slope_eq_zero (t := t 0) fun c => by
    have e : t c = c * (t 1 - t 0) + t 0 := by
      have := h₃ c
      rw [h₄] at this
      exact_mod_cast this
    rw [← e]
    exact ht c
  rw [h₅, Rat.cast_zero] at h₄
  rw [LinearMap.trace_mul_comm]
  exact (mul_eq_zero.1 h₄).resolve_left two_ne_zero

end Strict

theorem strict : StWeak → StTraceForm → StRosati := by
  intro hw ht K _ _ A ℓ _ n ρ S
  obtain ⟨ψ, ha, hψ, hσ, H⟩ := hw K A ℓ n ρ S
  refine ⟨ψ, ha, hψ, hσ, fun φ f hφ hf hf₀ => ?_⟩
  obtain ⟨φ', f', m, t, hφ', hm, hf', hadj, ht₀, htr⟩ := H φ f hφ hf
  refine ⟨φ', f', m, t, hφ', hm, hf', hadj, ht₀.lt_of_ne fun e => ?_, htr⟩
  have hf'₀ : m • f' ≠ 0 := fun h => hf₀ (LinearMap.ext fun a => hψ.1 _ fun b => by
    have h' : f' = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at h
      exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hm)
    rw [hadj, h', LinearMap.zero_apply, map_zero])
  obtain ⟨θ, g, hθ, hg, hne⟩ := ht K A ℓ n ρ S φ' _ hφ' hf' hf'₀
  have : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  let p : Multiplicative (Fin n → ℚ_[ℓ]) →* _ := MonoidHom.mk' (fun a => S.point a.toAdd) fun _ _ => S.point_add _ _
  refine hne ?_
  rw [smul_mul_assoc, map_nsmul, Strict.trace_eq_zero ha hψ hadj (by rw [htr, ← e, Rat.cast_zero]) fun c => ?_, smul_zero]
  have := MainClauses.AbelianCuspForms.EndomorphismRing.isMonHom_zpow φ c
  obtain ⟨-, u, -, s, -, -, -, h₁, h₂, h₃⟩ := H (φ ^ c * θ) (c • f + g) (MainClauses.AbelianCuspForms.EndomorphismRing.isMonHom_mul _ _) fun a => by
    rw [MonObj.comp_mul, GrpObj.comp_zpow, hf, hg, LinearMap.add_apply, S.point_add, LinearMap.smul_apply]
    exact congrArg (· * _) (map_zpow p (.ofAdd (f a)) c).symm
  exact ⟨u, s, h₁, h₂, h₃⟩

end AbelianMotives.ClassicalResults₂.Rosati
