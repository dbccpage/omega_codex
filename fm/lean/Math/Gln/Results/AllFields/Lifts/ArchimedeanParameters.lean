import Gln.Results.AllFields.BlockLifts.Statement
import Gln.Results.AllFields.Lifts.ArchimedeanWeilGroups
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.BlockDiagonalEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.Infinite
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations ArchimedeanWeilGroup.WeilGroupStructure Weil
open ArchimedeanLanglandsParameter (W)
open LocalLanglandsTheory (characterOnComplexUnits characterOnNontrivialCoset along)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicTensorProduct (Isob)

variable {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)]

section
variable {f : ∀ i, Isob (E i)} (p : Lift.LocalParameters k f) (P : Lift.Parameters k f) (e : Qb →+* ℂ)
include p P

theorem exists_parameters {w : InfinitePlace k} (h : along e 1 k = w.embedding) : ∃ P : Lift.Parameters k f, P.e w = e := by
  let e' (w : InfinitePlace k) := if along e 1 k = w.embedding then e else P.e w
  have lies (w) : along (e' w) 1 k = w.embedding := by
    by_cases c : along e 1 k = w.embedding
    · rwa [show e' w = e from if_pos c]
    · rw [show e' w = P.e w from if_neg c, P.lies]
  choose l hl using fun w => (p.inf (e' w)).1
  choose J hJ using fun w : AutomorphicRepresentationsGL.RP k => ((p.inf (e' w.1)).2 _ (hl w.1)).2.1 ((lies w.1).symm ▸ InfinitePlace.isReal_iff.1 w.2)
  exact ⟨⟨P.fin, P.isFin, e', lies, l, hl, J, hJ⟩, if_pos h⟩

theorem exists_along : ∃ (P : Lift.Parameters k f) (w : InfinitePlace k) (c : ℂˣ →* ℂˣ), (∀ u, ‖(c u : ℂ)‖ = ‖(u : ℂ)‖) ∧
    (∀ (K : Fld) [NumberField K] (B : Isob K) t u, characterOnComplexUnits B (along (P.e w) t K) (c u) = characterOnComplexUnits B (along e t K) u) ∧ (ArchimedeanWeilGroup.IsRealEmbedding (along e 1 k) → P.e w = e ∧ c = .id _ ∧ w.IsReal) := by
  by_cases h : (InfinitePlace.mk (along e 1 k)).embedding = along e 1 k
  · obtain ⟨Q, q⟩ := exists_parameters p P e h.symm
    exact ⟨Q, _, .id _, fun _ => rfl, fun _ _ _ _ _ => q.symm ▸ rfl, fun r => ⟨q, rfl, InfinitePlace.isReal_mk_iff.2 r⟩⟩
  · have c (t K) : along (ComplexEmbedding.conjugate e) t K = ComplexEmbedding.conjugate (along e t K) := RingHom.ext fun _ => rfl
    obtain ⟨Q, q⟩ := exists_parameters p P (ComplexEmbedding.conjugate e) ((c 1 k).trans ((InfinitePlace.embedding_mk_eq _).resolve_left h).symm)
    refine ⟨Q, .mk (along e 1 k), (starMulAut (R := ℂˣ)).toMonoidHom, fun u => norm_star (u : ℂ), fun K _ B t u => ?_, fun r => (h (InfinitePlace.embedding_mk_eq_of_isReal r)).elim⟩
    rw [q, c]
    exact trace_conjugate_star B _ u
end

variable {A : ∀ i, Isob (E i)} {n : Fin s → ℕ} (S : BlockLifts.Splitting k A n) (e : Qb →+* ℂ) {F : Type} [Field F] {τ : F →+* ℂ}

structure IsModel (L : W τ →* ComplexLGroup k (fun j => E (S.p j)) fun j => AutomorphicTensorProduct.rank (S.f j)) : Prop where
  form (w) : ∃ (a : _) (y : ℝ), L w = compact a * central S.x y
  complex (w u) : w.1 = complexUnitToQuat u → (L w).right = 1 ∧ ∀ i (t : Gal k), ((S.β (L w)).left i t).val.trace = characterOnComplexUnits (A i) (along e t (E i)) u
  real (w u) : w.1 = quatJUnit * complexUnitToQuat u → (∀ a, e ((L w).right.1 a) = conj (e a)) ∧
    ∀ i (t : Gal k), t.1⁻¹ * (L w).right.1 * t.1 ∈ Gal (E i) → ((S.β (L w)).left i t).val.trace = characterOnNontrivialCoset (A i) (along e t (E i)) u
  lift (m) (r : _ →* GL (Fin m) ℂ) (Y) : IsComplexLift S.f S.x r Y → HasCharacter (r.comp L) Y (along e 1 k)

theorem exists_model (p : Lift.LocalParameters k S.f) (P : Lift.Parameters k S.f) (par : ∀ l, BlockLifts.IsParameter S l) (re : ArchimedeanWeilGroup.IsRealEmbedding τ → ArchimedeanWeilGroup.IsRealEmbedding (along e 1 k)) :
    ∃ L, IsModel S e (τ := τ) L := by
  obtain ⟨P, v, c, nc, tc, rc⟩ := exists_along p P e
  obtain ⟨L, a, b⟩ := exists_hom (τ := τ) ((P.inf v).comp c) (if h : v.IsReal then P.J ⟨v, h⟩ else 1) fun r => by
    obtain ⟨-, rfl, h⟩ := rc (re r)
    rw [dif_pos h]
    exact ⟨(P.isReal ⟨v, h⟩).2.2.1, fun u => (P.isReal ⟨v, h⟩).2.2.2.1 u _ rfl⟩
  let M := Std.twist S.x L (fun w => 2 * Real.log ‖w.1.val‖) fun a b => by
    rw [Subgroup.coe_mul, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.1.ne_zero) (norm_ne_zero_iff.2 b.1.ne_zero), ofReal_add, mul_add]
  have val (w) : M w = compact (L w) * central S.x (2 * Real.log ‖w.1.val‖) := rfl
  replace a (w u) (q : w.1 = complexUnitToQuat u) : M w = normTwistComplex S.x P v (c u) := by
    rw [val, a w u q, q, norm_complexUnitToQuat, ← nc]
    rfl
  replace b (w u) (q : w.1 = quatJUnit * complexUnitToQuat u) : P.e v = e ∧ ∃ h, M w = normTwistReal S.x P ⟨v, h⟩ u := by
    obtain ⟨z, rfl, h⟩ := rc (re (Weil.real q))
    refine ⟨z, h, ?_⟩
    rw [val, b w u q, q, Units.val_mul, norm_mul, norm_j, one_mul, norm_complexUnitToQuat, twistR_eq, dif_pos h]
    rfl
  have one (u) : (normTwistComplex S.x P v u).right = 1 := (mul_one _).trans (P.isInf v u).1
  refine ⟨M, fun w => ⟨_, 2 * Real.log ‖w.1.val‖, by rw [val, ofReal_mul, ofReal_ofNat]⟩, fun w u q => ?_, fun w u q => ?_, fun m r Y y => ⟨fun w u q => ?_, fun w u q => ?_⟩⟩
  · rw [a w u q]
    exact ⟨one _, fun i t => ((par P).complex v _ i t).trans (tc ..)⟩
  · obtain ⟨rfl, h, z⟩ := b w u q
    have : (normTwistReal S.x P ⟨v, h⟩ u).right = (P.J ⟨v, h⟩).right := (congrArg ((P.J ⟨v, h⟩).right * ·) (one u)).trans (mul_one _)
    rw [z, this]
    exact ⟨(P.isReal ⟨v, h⟩).2.1, (par P).real ⟨v, h⟩ u⟩
  · rw [MonoidHom.comp_apply, a w u q, (y P).2.2, ← P.lies, tc]
  · obtain ⟨rfl, h, z⟩ := b w u q
    rw [MonoidHom.comp_apply, z, (y P).2.1, P.lies]

omit [NumberField k] in
theorem normal_entry (a) (y : ℂ) (i) (t : Gal k) {M} (h : M = ((S.β (compact a * central S.x y)).left i t).val) : M * Mᴴ = Mᴴ * M := by
  obtain ⟨q, b⟩ := S.isBlockEmbedding
  rw [h, (b _).2, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  refine congrArg (fun Z => (blockDiagonal' Z).submatrix _ _) (funext fun j => ?_)
  rw [mul_central, conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star _)]
  exact congrArg _ ((a.left j t).2.2.trans (a.left j t).2.1.symm)

end SectionsAndComplements.Close.FunctorialLifts.Infinite
