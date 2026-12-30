import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsStatement
import Gln.Results.AllFields.WeilDeligneOperations.InductionAwayFromEll
import Gln.Results.AllFields.WeilDeligneOperations.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations
open CharactersWithLocalConditions (Fld)

variable {k F : Fld} [NumberField k] [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep F ℓ n}

theorem inducedAt (g : IsGeometric ρ) {h : k ≤ F} {v : AutomorphicTensorProduct.Pl k} (maps : ∀ (c : Qb ≃ₐ[k] AlgebraicClosure k) res, IsRestriction h res →
    ∀ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ → ∀ U (V : ∀ w, ComplexWeilDeligne (ptV F w) n), (∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) → IsComplexWeilDeligneOf c σ τ v U →
    ∃ j : AutomorphicTensorProduct.Pl F → Matrix (Fin m) (Fin n) ℂ,
      (∀ w, PlaceLiesOver₆ h v w → ∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) U T ∧ T.N * j w = j w * (V w).N ∧ ∀ g, T.ρ g * j w = j w * (V w).ρ g) ∧
      ⨆ (w) (_ : PlaceLiesOver₆ h v w) (g), LinearMap.range (U.ρ g * j w).mulVecLin = ⊤) : InducedAt i σ ρ h v := fun c res r m τ ind U V hV hU => by
  obtain ⟨j, map, span⟩ := maps c res r m τ ind U V hV hU
  have dim : m = ∑ w ∈ (finite_placeLiesOver h v).toFinset, n * (ptV F w).W.relIndex (WW k (ptV F w).P) := by
    obtain ⟨A, p, -⟩ := (result.2.2.2.2.2.1 F i ℓ n σ ρ g).1
    obtain ⟨ρ₀, s⟩ := p.semisimplification.1
    have c₀ := (p.semisimplification.2 ρ₀ s).1
    obtain ⟨m₀, τ₀, ind₀⟩ := System.exists_induced r ρ₀
    obtain rfl : m = m₀ := Fin.equiv_iff_eq.1 ⟨ind.choose.symm.trans ind₀.choose⟩
    choose V₀ hV₀ using fun w => (c₀.weilDeligne w).1
    obtain ⟨U₀, hU₀⟩ := IsobaricReciprocityDirectSums.st_exists k c ℓ m τ₀ ((((MainClauses.ArithmeticGeometry.induction.1 k F h).2 res r ℓ σ n ρ₀ c₀.geometric c₀.semisimple).2 m τ₀ ind₀).1) v
    exact (exactLiftsMore.2.2.2.2.2.2.1 F i ℓ n σ ρ₀ A c₀ k c h res r m τ₀ ind₀ v _ V₀ hV₀ ⟨U₀, hU₀, rfl⟩).1
  refine ⟨?_, dim, j, map, span⟩
  have ov (a : (finite_placeLiesOver h v).toFinset) : PlaceLiesOver₆ h v a := (finite_placeLiesOver h v).mem_toFinset.1 a.2
  refine (WeilDeligneDictionary.indPar (ptV k v) (finite_placeLiesOver h v).toFinset (fun a => ptV F a) (fun a => mv (ptV k v) (ptV F a)) n m (fun a => V a) U (fun a => j a)
    (fun a => ⟨AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (ov a), ?_⟩) (dim.trans ((Finset.sum_coe_sort _ _).symm.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)))
    (top_le_iff.1 (span.ge.trans (iSup₂_le fun w o => le_iSup_of_le ⟨w, (finite_placeLiesOver h v).mem_toFinset.2 o⟩ le_rfl)))).trans
    (Finset.sum_coe_sort _ fun w => indP (ptV k v) (ptV F w) (mv (ptV k v) (ptV F w)) (V w).par)
  obtain ⟨T, t, N, e⟩ := map a (ov a)
  refine ⟨t.2 ▸ N, fun w' w q => ?_⟩
  obtain ⟨u, a', b'⟩ := t.1 w'
  obtain rfl : u = w := Subtype.ext (by rw [a', q]; group)
  rw [← b', e]

theorem moreAway : SubquotientsInductionsAwayFromEll := fun F _ i ℓ n _ σ ρ g => by
  refine ⟨fun v away m τ V U sub hV hU => ?_, fun k _ h v away => inducedAt g fun c res r m τ ind U V => induced_away away r ind⟩
  obtain ⟨Φ, t, a, b, c⟩ := (isComplexWeilDeligneOf_iff away).1 hV
  obtain ⟨U₁, ⟨X, xN, xρ⟩, u⟩ := exists_same away hU a b
  obtain ⟨e, P, s, one, k⟩ := exists_matrices sub
  obtain ⟨pN, pρ⟩ := c.pair (x := ptV F v) a (exists_ne away b) u (e := e.map σ.toRingHom) (P := P.map σ.toRingHom) fun w => by
    have := (k (i.autCongr ((exists_lift v).choose w))).imp (congrArg (Matrix.map · σ.toRingHom)) (congrArg (Matrix.map · σ.toRingHom))
    simp only [Matrix.map_mul] at this
    exact this
  replace one := congrArg (Matrix.map · σ.toRingHom) one
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at one
  generalize e.map σ.toRingHom = e, P.map σ.toRingHom = P, s.map σ.toRingHom = s at pN pρ one
  have push {M : LocalLanglandsTheory.Mat n} {B B' : LocalLanglandsTheory.Mat m} (p : e * (M * e) = M * e ∧ P * (M * e) = B * (P * e)) (q : X.val * B = B' * X.val) (y) :
      M *ᵥ e *ᵥ y ∈ LinearMap.range e.mulVecLin ∧ (X.val * P).mulVecLin (M *ᵥ e *ᵥ y) = B' *ᵥ (X.val * P).mulVecLin (e *ᵥ y) := by
    refine ⟨⟨M *ᵥ e *ᵥ y, ?_⟩, ?_⟩ <;> simp only [mulVecLin_apply, mulVec_mulVec]
    · rw [p.1]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, p.2, ← Matrix.mul_assoc X.val, q]
      simp only [Matrix.mul_assoc]
  refine ⟨LinearMap.range e.mulVecLin, (X.val * P).mulVecLin, eq_top_iff.2 fun y _ => ⟨_, ⟨s *ᵥ X⁻¹.val *ᵥ y, rfl⟩, ?_⟩, ?_⟩
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ e, mulVec_mulVec _ _ (e * s), Matrix.mul_assoc, one, mul_one, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rintro _ ⟨y, rfl⟩
    exact ⟨push pN xN y, fun w => push (pρ w) (xρ w) y⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
