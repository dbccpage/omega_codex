import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

set_option autoImplicit false

open Matrix Function LinearMap

namespace MainClauses.ArithmeticGeometry.Complete.Sub

variable {G E : Type} [Group G] [Field E]

section

variable {V V₁ V₂ : Type} [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
  {f : V →ₗ[E] V} {f₁ : V₁ →ₗ[E] V₁} {f₂ : V₂ →ₗ[E] V₂}

theorem det_eq (e : V₁ ≃ₗ[E] V₂) (h : ∀ x, e (f₁ x) = f₂ (e x)) : f₁.det = f₂.det :=
  (LinearMap.det_conj f₁ e).symm.trans (congrArg _ (LinearMap.ext fun x => (h (e.symm x)).trans (congrArg f₂ (e.apply_symm_apply x))))

variable [Module.Finite E V]

theorem det_exact {i : V₁ →ₗ[E] V} {q : V →ₗ[E] V₂} (inj : Injective i) (onto : Surjective q) (ex : range i = ker q)
    (hi : ∀ x, f (i x) = i (f₁ x)) (hq : ∀ x, q (f x) = f₂ (q x)) : f.det = f₁.det * f₂.det := by
  have st : ker q ≤ (ker q).comap f := fun x hx => by
    show q (f x) = 0
    rw [hq, show q x = 0 from hx, map_zero]
  have a : f₁.det = (f.restrict st).det := det_eq ((LinearEquiv.ofInjective i inj).trans (.ofEq _ _ ex)) fun x => Subtype.ext (hi x).symm
  have b : ((ker q).mapQ _ f st).det = f₂.det := det_eq (q.quotKerEquivOfSurjective onto) fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, quotKerEquivOfSurjective_apply_mk, quotKerEquivOfSurjective_apply_mk, hq]
  rw [a, ← b]
  exact LinearMap.det_eq_det_mul_det _ f st

theorem exists_coordinates (φ : Representation E G V) :
    ∃ (n : ℕ) (S : G →* GL (Fin n) E) (e : V ≃ₗ[E] Fin n → E), ∀ g x, e (φ g x) = (S g).val *ᵥ e x :=
  have b := Module.finBasis E V
  ⟨_, ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp φ).toHomUnits, b.equivFun,
    fun g x => (LinearMap.toMatrix_mulVec_repr b b (φ g) x).symm⟩

end

variable {r a b : ℕ} {R : G →* GL (Fin r) E} {S : G →* GL (Fin a) E} {T : G →* GL (Fin b) E}

variable (S R) in
def IsMap (i : (Fin a → E) →ₗ[E] Fin r → E) : Prop := ∀ g x, i ((S g).val *ᵥ x) = (R g).val *ᵥ i x

theorem IsMap.sub {i} (h : IsMap R S i) (inj : Injective i) : IsSubquotient S R := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.2 inj)
  have back (x) : p (i x) = x := LinearMap.congr_fun hp x
  refine ⟨range i, p, Submodule.eq_top_iff'.2 fun x => ⟨i x, ⟨x, rfl⟩, back x⟩, ?_⟩
  rintro g _ ⟨x, rfl⟩
  exact ⟨⟨_, h g x⟩, by rw [← h, back, back]⟩

theorem IsMap.quotient {q} (h : IsMap T R q) (onto : Surjective q) : IsSubquotient T R :=
  ⟨⊤, q, (Submodule.map_top q).trans (range_eq_top.2 onto), fun g v _ => ⟨trivial, h g v⟩⟩

theorem refl : IsSubquotient R R := IsMap.quotient (q := .id) (fun _ _ => rfl) surjective_id

theorem trans (h : IsSubquotient T S) (h' : IsSubquotient S R) : IsSubquotient T R := by
  obtain ⟨U, p, top, hp⟩ := h
  obtain ⟨W, q, top', hq⟩ := h'
  refine ⟨W ⊓ U.comap q, p ∘ₗ q, Submodule.eq_top_iff'.2 fun x => ?_, fun g v ⟨m, m'⟩ => ⟨⟨(hq g v m).1, ?_⟩, ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := Submodule.eq_top_iff'.1 top x
    obtain ⟨z, hz, rfl⟩ := Submodule.eq_top_iff'.1 top' y
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  · show q _ ∈ U
    rw [(hq g v m).2]
    exact (hp g _ m').1
  · exact (congrArg p (hq g v m).2).trans (hp g _ m').2

theorem exists_exact {W : Submodule E (Fin r → E)} (st : ∀ g, ∀ v ∈ W, (R g).val *ᵥ v ∈ W) :
    (∃ (a : ℕ) (S : G →* GL (Fin a) E) (i : _), IsMap R S i ∧ Injective i ∧ range i = W) ∧
    ∃ (b : ℕ) (T : G →* GL (Fin b) E) (q : _), IsMap T R q ∧ Surjective q ∧ ker q = W := by
  let φ : Representation E G (Fin r → E) := (Matrix.toLinAlgEquiv' (n := Fin r) (R := E)).toAlgHom.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp R)
  obtain ⟨a, S, e, he⟩ := exists_coordinates (φ.subrepresentation W st)
  obtain ⟨b, T, e', he'⟩ := exists_coordinates (φ.quotient W st)
  refine ⟨⟨a, S, W.subtype ∘ₗ e.symm.toLinearMap, fun g x => ?_, W.subtype_injective.comp e.symm.injective, ?_⟩,
    b, T, e'.toLinearMap ∘ₗ W.mkQ, fun g x => he' g (W.mkQ x), e'.surjective.comp W.mkQ_surjective, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [← he]
    show (e.symm (e _)).1 = _ *ᵥ (e.symm (e _)).1
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  · rw [LinearEquiv.range_comp, Submodule.range_subtype]
  · rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

variable [Infinite E]

theorem charpoly_exact {i q} (hi : IsMap R S i) (hq : IsMap T R q) (inj : Injective i) (onto : Surjective q) (ex : range i = ker q) (g : G) :
    (R g).val.charpoly = (S g).val.charpoly * (T g).val.charpoly := by
  refine Polynomial.funext fun t => ?_
  rw [Polynomial.eval_mul, ← charpoly_mulVecLin (R g).val, ← charpoly_mulVecLin (S g).val, ← charpoly_mulVecLin (T g).val,
    LinearMap.eval_charpoly, LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  refine det_exact inj onto ex (fun x => ?_) fun x => ?_
  · show t • i x - (R g).val *ᵥ i x = i (t • x - (S g).val *ᵥ x)
    rw [map_sub, map_smul, hi]
  · show q (t • x - (R g).val *ᵥ x) = t • q x - (T g).val *ᵥ q x
    rw [map_sub, map_smul, hq]

theorem exists_complement (h : IsSubquotient T R) : ∃ (a c e : ℕ) (W : G →* GL (Fin a) E) (U : G →* GL (Fin c) E) (Q : G →* GL (Fin e) E),
    IsSubquotient U R ∧ IsSubquotient Q R ∧ (∀ g, (W g).val.charpoly = (U g).val.charpoly * (T g).val.charpoly) ∧
      ∀ g, (R g).val.charpoly = (W g).val.charpoly * (Q g).val.charpoly := by
  obtain ⟨W, p, top, hp⟩ := h
  obtain ⟨⟨a, S, i, hi, inj, rfl⟩, e, Q, q, hq, onto, ex⟩ := exists_exact fun g v m => (hp g v m).1
  have hpi : IsMap T S (p ∘ₗ i) := fun g x => (congrArg p (hi g x)).trans (hp g _ ⟨x, rfl⟩).2
  obtain ⟨⟨c, U, j, hj, inj', ex'⟩, -⟩ := exists_exact (R := S) (W := ker (p ∘ₗ i)) fun g v m => by
    rw [mem_ker, hpi, mem_ker.1 m, mulVec_zero]
  exact ⟨a, c, e, S, U, Q, trans (hj.sub inj') (hi.sub inj), hq.quotient onto,
    charpoly_exact hj hpi inj' (range_eq_top.1 ((range_comp i p).trans top)) ex', charpoly_exact hi hq inj onto ex.symm⟩

theorem exists_smaller (pos : 0 < r) (h : ¬IsIrreducible R) : ∃ a < r, ∃ b < r, ∃ (S : G →* GL (Fin a) E) (T : G →* GL (Fin b) E),
    IsSubquotient S R ∧ IsSubquotient T R ∧ ∀ g, (R g).val.charpoly = (S g).val.charpoly * (T g).val.charpoly := by
  obtain ⟨W, hW⟩ := not_forall.1 (not_and.1 h pos)
  obtain ⟨st, ne⟩ := Classical.not_imp.1 hW
  obtain ⟨⟨a, S, i, hi, inj, ex⟩, b, T, q, hq, onto, ex'⟩ := exists_exact st
  have eq := charpoly_exact hi hq inj onto (ex.trans ex'.symm)
  have sum := congrArg Polynomial.natDegree (eq 1)
  rw [(Matrix.charpoly_monic _).natDegree_mul (Matrix.charpoly_monic _)] at sum
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at sum
  have ha : a ≠ 0 := by
    rintro rfl
    exact ne (.inl (ex.symm.trans (range_eq_bot.2 (LinearMap.ext fun x => (congrArg i (Subsingleton.elim x 0)).trans (map_zero i)))))
  have hb : b ≠ 0 := by
    rintro rfl
    exact ne (.inr (ex'.symm.trans (ker_eq_top.2 (LinearMap.ext fun _ => Subsingleton.elim _ _))))
  exact ⟨a, by omega, b, by omega, S, T, hi.sub inj, hq.quotient onto, eq⟩

end MainClauses.ArithmeticGeometry.Complete.Sub
