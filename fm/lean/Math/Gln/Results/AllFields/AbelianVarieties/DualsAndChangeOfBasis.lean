import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

set_option autoImplicit false

open Matrix AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.AbelGeometry.RepresentationIsomorphism

section
variable {G E : Type} [Group G] [Field E] {n r r' : ℕ} {T : G →* GL (Fin n) E} {R : G →* GL (Fin r) E} {R' : G →* GL (Fin r') E}

def Isomorphic (R' : G →* GL (Fin r') E) (R : G →* GL (Fin r) E) : Prop :=
  ∃ e : (Fin r' → E) →ₗ[E] Fin r → E, Function.Bijective e ∧ ∀ g v, e ((R' g).val *ᵥ v) = (R g).val *ᵥ e v

theorem Isomorphic.subquotient (h : Isomorphic R' R) (s : IsSubquotient T R) : IsSubquotient T R' := by
  obtain ⟨e, b, h⟩ := h
  obtain ⟨W, p, top, s⟩ := s
  refine ⟨W.comap e, p.comp e, ?_, fun g v m => ?_⟩
  · rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective b.2, top]
  · rw [Submodule.mem_comap, LinearMap.comp_apply, h]
    exact s g _ m

theorem Isomorphic.semisimple (h : Isomorphic R' R) (s : IsSemisimple R) : IsSemisimple R' := fun W st => by
  obtain ⟨e, b, h⟩ := h
  obtain ⟨U, u, c⟩ := s (W.map e) (by
    rintro g _ ⟨v, m, rfl⟩
    exact ⟨_, st g v m, h g v⟩)
  refine ⟨U.comap e, fun g v m => ?_, Submodule.disjoint_def.2 fun x p q => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rw [Submodule.mem_comap, h]
    exact u g _ m
  · exact b.1 ((Submodule.disjoint_def.1 c.disjoint (e x) ⟨x, p, rfl⟩ q).trans (map_zero e).symm)
  · obtain ⟨_, ⟨w, m, rfl⟩, y, m', sum⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := e x)))
    refine Submodule.mem_sup.2 ⟨w, m, x - w, ?_, add_sub_cancel w x⟩
    rw [Submodule.mem_comap, map_sub, ← sum, add_sub_cancel_left]
    exact m'

theorem isomorphic_of_bases {K V : Type} [Field K] [AddCommGroup V] [Module K V] (a : K →+* E) (u : G → V →ₗ[K] V) (b' : Module.Basis (Fin r') K V) (b : Module.Basis (Fin r) K V)
    (h' : ∀ g, (R' g).val = (LinearMap.toMatrix b' b' (u g)).map a) (h : ∀ g, (R g).val = (LinearMap.toMatrix b b (u g)).map a) : Isomorphic R' R := by
  refine ⟨((b.toMatrix b').map a).mulVecLin, Function.bijective_iff_has_inverse.2 ⟨((b'.toMatrix b).map a).mulVecLin, fun v => ?_, fun v => ?_⟩, fun g v => ?_⟩
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ a.map_zero a.map_one, one_mulVec]
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ a.map_zero a.map_one, one_mulVec]
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, h, h', ← Matrix.map_mul, ← Matrix.map_mul, basis_toMatrix_mul_linearMap_toMatrix,
      linearMap_toMatrix_mul_basis_toMatrix]

theorem dual_eq_one (g : G) : dual T g = 1 ↔ T g = 1 :=
  have k (S : G →* GL (Fin n) E) (h : S g = 1) : dual S g = 1 := (congrArg (inverseTranspose E n) h).trans (map_one _)
  ⟨fun h => (DFunLike.congr_fun (Dict.dual_dual T) g).symm.trans (k _ h), k T⟩

theorem irreducible_dual (h : IsIrreducible T) : IsIrreducible (dual T) := ⟨h.1, fun W st => by
  have st' := Dict.stable_orthogonal st
  rw [Dict.dual_dual] at st'
  have nd : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) E)).Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)
  have e := LinearMap.BilinForm.finrank_orthogonal nd W
  have le := W.finrank_le
  have pos := h.1
  have dim : Module.finrank E (Fin n → E) = n := Module.finrank_fin_fun E
  rcases h.2 _ st' with z | z
  · rw [z, finrank_bot] at e
    exact .inr (Submodule.eq_top_of_finrank_eq (by omega))
  · rw [z, finrank_top] at e
    exact .inl (Submodule.finrank_eq_zero.1 (by omega))⟩

theorem continuous_dual [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E] (h : Continuous T) : Continuous (dual T) := by
  have val : Continuous fun x => (dual T x).val := by
    rw [funext (DualFunctionalEquation.dual_val_eq T)]
    exact (Units.continuous_val.comp (h.comp continuous_inv)).matrix_transpose
  refine Units.continuous_iff.2 ⟨val, ?_⟩
  simp only [← map_inv]
  exact val.comp continuous_inv
end

theorem isomorphic {ℓ r r' i : ℕ} [Fact ℓ.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
    {R' : Gal(Ω/K) →* GL (Fin r') (PadicAlgCl ℓ)} {R : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)} (h' : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R') (h : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R) :
    Isomorphic R' R :=
  h'.elim fun b' e' => h.elim fun b e => isomorphic_of_bases _ _ b' b e' e

end MainClauses.ArithmeticGeometry.AbelGeometry.RepresentationIsomorphism
