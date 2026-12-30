import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex
open scoped ComplexOrder

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.Normal
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)

variable {G : Type} [Group G] {m : ℕ}

theorem exists_proj (W : Submodule ℂ (Fin m → ℂ)) : ∃ P : Matrix (Fin m) (Fin m) ℂ, Pᴴ = P ∧ (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := W.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) K.starProjection
  have v (v : Fin m → ℂ) : P *ᵥ v = (K.starProjection (WithLp.toLp 2 v)).ofLp := by rw [← e]; rfl
  refine ⟨P, EquivLike.injective (toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) ?_, fun y => ?_, fun y h => ?_⟩
  · rw [← star_eq_conjTranspose, map_star, e]
    exact (isSelfAdjoint_starProjection K).star_eq
  · rw [v]
    exact K.starProjection_apply_mem _
  · rw [v, (Submodule.starProjection_eq_self_iff (K := K)).2 h]

theorem commute {P M : Matrix (Fin m) (Fin m) ℂ} (s : Pᴴ = P) (i : P * P = P) (h : P * (M * P) = M * P) (c : M * Mᴴ = Mᴴ * M) : P * M = M * P := by
  have h' (X : Matrix (Fin m) (Fin m) ℂ) : P * (M * (P * X)) = M * (P * X) := by rw [← mul_assoc M, ← mul_assoc P, h]
  have k : P * (Mᴴ * P) = P * Mᴴ := by
    have := congrArg (·ᴴ) h
    simpa only [conjTranspose_mul, s, mul_assoc] using this
  refine sub_eq_zero.1 (trace_mul_conjTranspose_self_eq_zero_iff.1 ?_)
  have e : (P * M - M * P) * (P * M - M * P)ᴴ = P * (M * Mᴴ) * P - M * (P * Mᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_mul, s, sub_mul, mul_sub, mul_assoc, h', k]
    rw [← mul_assoc P P, i, sub_self, sub_zero]
  rw [e, trace_sub, trace_mul_comm _ P, ← mul_assoc P P, i, trace_mul_comm M, c, mul_assoc, sub_self]

theorem semisimple {τ : G →* GL (Fin m) ℂ} (T : GL (Fin m) ℂ) (h : ∀ g, ∃ M, (τ g).val * T.val = T.val * M ∧ M * Mᴴ = Mᴴ * M) : IsSemisimple τ := fun W st => by
  obtain ⟨P, s, a, b⟩ := exists_proj (W.comap T.val.mulVecLin)
  have p : LinearMap.IsProj W (T.val * P * T⁻¹.val).mulVecLin := ⟨fun v => by
    rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    exact a _, fun v w => by
    have e : T.val *ᵥ T⁻¹.val *ᵥ v = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, b _ (show T.val *ᵥ T⁻¹.val *ᵥ v ∈ W from e.symm ▸ w), e]⟩
  refine ⟨_, fun g v w => ?_, p.isCompl⟩
  obtain ⟨M, e, c⟩ := h g
  have k : P * M = M * P := commute s (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, b _ (a v)]) (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec]
    refine b _ (show T.val *ᵥ _ ∈ W from ?_)
    rw [mulVec_mulVec, ← mul_assoc, ← e, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact st g _ (a v)) c
  have e' : (τ g).val = T.val * M * T⁻¹.val := by rw [← e, Units.mul_inv_cancel_right]
  have z : T.val * P * T⁻¹.val * (τ g).val = (τ g).val * (T.val * P * T⁻¹.val) := by
    rw [e']
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc P, k, mul_assoc]
  rw [LinearMap.mem_ker, mulVecLin_apply] at w ⊢
  rw [mulVec_mulVec, z, ← mulVec_mulVec, w, mulVec_zero]

theorem normal {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} {x : Fin s → ℝ}
    {l : G →* ComplexLGroup k E n} (h : IsHolomorphic r) (p : ∀ g, ∃ (u : LocalLanglandsTheory.LGroup k E n) (y : ℂ), l g = compact u * central x y) : IsSemisimple (r.comp l) := by
  obtain ⟨⟨r₀, -, T, e⟩, -⟩ := blocks x st_blocks h
  let R : ComplexLGroup k E n →* GL (Fin m) ℂ := (MulAut.conj T⁻¹).toMonoidHom.comp r
  have val (a) : (R a).val = T⁻¹.val * (r a).val * T.val := rfl
  have u (a) : (R (compact a)).valᴴ = (R (compact a)⁻¹).val := by
    have v (a) : (R (compact a)).val = (r₀ a).val := by
      rw [val, e, Units.val_mul, Units.val_mul, mul_assoc, Units.inv_mul_cancel_right, Units.inv_mul_cancel_left]
      rfl
    rw [← map_inv, v, v, map_inv]
    rfl
  have c (a z) : (R a).val * (R (central x z)).val = (R (central x z)).val * (R a).val := by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, central_comm]
  have c' (a z) : (R (central x z)).valᴴ * (R (compact a)).val = (R (compact a)).val * (R (central x z)).valᴴ := by
    have := congrArg (·ᴴ) (c (compact a)⁻¹ z)
    simpa only [conjTranspose_mul, ← u, conjTranspose_conjTranspose] using this
  have d (p q) : Differentiable ℂ fun z => (r (central x z)).val p q := fun z => by
    obtain ⟨φ, hφ⟩ := h.2 p q
    let _ := fun i => Fintype.ofFinite (LocalLanglandsTheory.Emb k (E i))
    have d : Differentiable ℂ fun (z : ℂ) i (t : LocalLanglandsTheory.Emb k (E i)) p q => ((central x z : ComplexLGroup k E n).left i t).val p q := by
      simp only [central_val, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    exact ((hφ (central x z).left).1.comp z (d z)).congr_of_eventuallyEq (.of_forall fun z => (hφ (central x z).left).2)
  have c'' (y) : (R (central x y)).valᴴ * (R (central x y)).val = (R (central x y)).val * (R (central x y)).valᴴ :=
    Blocks.comm (h := fun z => (R (central x z)).val) (Blocks.diff _ _ d) (fun t => by
      obtain ⟨a, e⟩ := central_compact (k := k) (E := E) (n := n) x t
      rw [← e, c']) y
  refine semisimple T fun g => ⟨(R (l g)).val, by rw [val, mul_assoc, Units.mul_inv_cancel_left]; rfl, ?_⟩
  obtain ⟨a, y, e⟩ := p g
  rw [e, map_mul, Units.val_mul, conjTranspose_mul, u, map_inv, mul_assoc _ (R (compact a))⁻¹.val, Units.inv_mul_cancel_left, c, mul_assoc, ← mul_assoc (R (compact a)).val, ← c',
    Units.mul_inv_cancel_right, c'']

end SectionsAndComplements.Close.FunctorialLifts.Normal
