import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionStatement
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.CliffordRestriction
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.GeometricDirectSum
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine
import Gln.PadicHodgeTheory.DeRham.PeriodRings.GaloisDescentLattices

set_option autoImplicit false

open NumberField Matrix TensorProduct FontaineMazurTheory FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.System

theorem induced_mul_block {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} {res : H →* G} (inj : Function.Injective res)
    {ρ : H →* GL (Fin r) E} {τ : G →* GL (Fin n) E} {q : (G ⧸ res.range) × Fin r ≃ Fin n} (hq : ∀ g x y a b,
      (τ g).val (q (x, a)) (q (y, b)) = Function.extend res (fun s => (ρ s).val a b) 0 (x.out⁻¹ * g * y.out))
    {g : G} {y : G ⧸ res.range} {s : H} (eq : res s = y.out⁻¹ * g * y.out) :
    (τ g).val * (1 : Matrix (Fin n) (Fin n) E).submatrix id (fun b => q (y, b)) =
      (1 : Matrix (Fin n) (Fin n) E).submatrix id (fun b => q (y, b)) * (ρ s).val := by
  ext c b
  obtain ⟨⟨x, a⟩, rfl⟩ := q.surjective c
  have left : ((τ g).val * (1 : Matrix (Fin n) (Fin n) E).submatrix id (fun b => q (y, b))) (q (x, a)) b = (τ g).val (q (x, a)) (q (y, b)) := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [left, hq]
  by_cases k : x = y
  · subst k
    rw [← eq, inj.extend_apply]
    simp [Matrix.mul_apply, Matrix.one_apply]
  · rw [Function.extend_apply']
    · simp [Matrix.mul_apply, Matrix.one_apply, k]
    · rintro ⟨s', hs'⟩
      refine k ?_
      rw [← x.out_eq, ← y.out_eq]
      refine QuotientGroup.eq.2 ⟨s' * s⁻¹, ?_⟩
      rw [map_mul, map_inv, hs', eq]
      group

theorem exists_generator {F K : Type} [Field F] [Field K] [NumberField K] {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
    {j : AlgebraicClosure F ≃+* AlgebraicClosure K} (hr : ∀ g x, j (res g x) = g (j x)) :
    ∃ θ : AlgebraicClosure F, ∀ g, g ∈ res.range ↔ g θ = θ := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  refine ⟨j.symm (algebraMap K _ b.gen), fun g => ⟨?_, fun fix => ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact j.injective (by rw [hr, j.apply_symm_apply, s.commutes])
  · have all (x : K) : j (g (j.symm (algebraMap K _ x))) = algebraMap K _ x :=
      AlgHom.congr_fun (b.algHom_ext (f := (j.toRingHom.comp (g.toRingEquiv.toRingHom.comp (j.symm.toRingHom.comp (algebraMap K _)))).toRatAlgHom)
        (g := (algebraMap K (AlgebraicClosure K)).toRatAlgHom) ((congrArg j fix).trans (j.apply_symm_apply _))) x
    refine ⟨{ j.symm.trans (g.toRingEquiv.trans j) with commutes' := all }, AlgEquiv.ext fun x => j.injective ((hr _ x).trans ?_)⟩
    exact congrArg (fun y => j (g y)) (j.symm_apply_apply x)

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)}
  {ℓ r n : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)} {τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}

theorem isDeRham_induced (t : IsRestriction h res) (dR : IsDeRham ρ) (ind : IsInduced res ρ τ) : IsDeRham τ := by
  obtain ⟨j, -, hr⟩ := t
  obtain ⟨q, hq⟩ := ind
  have := Clifford.finiteIndex hr
  have := Fintype.ofFinite (Gal(AlgebraicClosure F/F) ⧸ res.range)
  have inj : Function.Injective res := fun a b k => AlgEquiv.ext fun x => by
    obtain ⟨x, rfl⟩ := j.surjective x
    rw [← hr, ← hr, k]
  obtain ⟨θ, hθ⟩ := exists_generator hr
  refine (isDeRham_iff τ).2 fun e => ?_
  have mul (a b) : restrict e (a * b) = restrict e a * restrict e b := AlgEquiv.ext fun x => e.injective <|
    (restrict_spec e _ x).trans ((restrict_spec e a _).trans (congrArg a.1 (restrict_spec e b x))).symm
  let rs : (localField e).fixingSubgroup →* Gal(AlgebraicClosure F/F) := MonoidHom.mk' (restrict e) mul
  refine (Submodule.span_span (R := DeRhamPeriods ℓ)).symm.trans ?_
  refine IsobaricReciprocityDirectSums.SemiGeo.span_eq_top (ι := Gal(AlgebraicClosure F/F) ⧸ res.range) (n := fun _ => r)
    (fun y => (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).submatrix id fun b => q (y, b))
    (fun y => (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).submatrix (fun b => q (y, b)) id) ?_
    (fun y => dR (e.comp (y.out.toRingEquiv.toRingHom.comp j.symm.toRingHom))) fun y d hd => ?_
  · ext a b
    rw [Matrix.sum_apply]
    let f (c : Fin n) : PadicAlgCl ℓ := (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) a c * (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) c b
    exact ((Fintype.sum_prod_type fun p => f (q p)).symm.trans (q.sum_comp f)).trans
      (congrFun₂ (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) a b)
  let U := res.range.comap ((MulAut.conj y.out⁻¹).toMonoidHom.comp rs)
  have mem (g) : g ∈ U ↔ y.out⁻¹ * restrict e g * y.out ∈ res.range := by
    change y.out⁻¹ * restrict e g * y.out⁻¹⁻¹ ∈ res.range ↔ _
    rw [inv_inv]
  have fixes (g) : g ∈ U ↔ g.1 (e (y.out θ)) = e (y.out θ) := by
    rw [mem, hθ, ← restrict_spec, e.injective.eq_iff]
    exact y.out.symm_apply_eq
  refine DeRhamLocal.DescentAux.mem_span_fixed (fun g : (localField e).fixingSubgroup => (action g.1).toRingHom)
    (fun g => (TensorProduct.map (action g.1).toLinearMap (localRep e τ g)).toAddMonoidHom) (fun a b v => ?_)
    (fun g b v => map_smul_left _ _ b v) U (embedding (e (y.out θ))) (fun g m => (action_embedding _ _).trans (congrArg _ ((fixes g).1 m)))
    (fun g m => ?_) fun g m => ?_
  · change TensorProduct.map _ _ v = TensorProduct.map _ _ (TensorProduct.map _ _ v)
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c w =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      refine congrArg₂ _ (action_mul a.1 b.1 c) ?_
      change (τ (restrict e (a * b))).val *ᵥ w = (τ (restrict e a)).val *ᵥ (τ (restrict e b)).val *ᵥ w
      rw [mul, map_mul, Units.val_mul, mulVec_mulVec]
    | add x z hx hz => simp only [map_add, hx, hz]
  · have : IsUnit (e (y.out θ) - g.1 (e (y.out θ))) := (sub_ne_zero.2 fun k => m ((fixes g).2 k.symm)).isUnit
    have := this.map (embedding (ℓ := ℓ))
    rwa [map_sub, ← action_embedding] at this
  · obtain ⟨s, hs⟩ := (mem g).1 m
    refine (IsobaricReciprocityDirectSums.SemiGeo.map_baseChange (action g.1).toLinearMap (induced_mul_block inj hq hs) d).trans
      (congrArg _ (hd g.1 s (action g.1) (fun x => ?_) ((isLift_iff _ _).2 rfl)))
    obtain ⟨x, rfl⟩ := j.surjective x
    change e (y.out (j.symm (s (j x)))) = g.1 (e (y.out (j.symm (j x))))
    rw [← hr, j.symm_apply_apply, j.symm_apply_apply, hs, ← restrict_spec]
    exact congrArg e (y.out.apply_symm_apply _)

end MainClauses.ArithmeticGeometry.System
