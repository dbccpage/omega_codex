import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps
import Gln.Results.Clauses.EtaleCohomology.Mixed.SemipurityCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.AffineSpaceOverLine

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Semi

section

open ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem exists_immersion {R : Type} [CommRing R] {B : CommRingCat.{0}} (s : Spec B ⟶ Spec (.of R)) [h : LocallyOfFiniteType s] :
    ∃ (n : ℕ) (g : Spec B ⟶ Space R n), IsImmersion g ∧ g ≫ Space.π R n = s := by
  obtain ⟨ρ, rfl⟩ := HomogeneousCoordinates.exists_base s
  have fin : ρ.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  let := ρ.toAlgebra
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (show Algebra.FiniteType R B from fin)
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := R)
  let a : Fin (n + 1) → B := Fin.cons 1 fun i => F (MvPolynomial.X i)
  have unit : IsUnit (a 0) := isUnit_one
  obtain ⟨g, hg, base⟩ := exists_of_coords (R := R) (Spec.map (CommRingCat.ofHom ρ)) unit
  refine ⟨n, g, ?_, base⟩
  rw [HomogeneousCoordinates.eq_chart hg base unit]
  have surj : Function.Surjective (HomogeneousCoordinates.lift (MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X 0) (HomogeneousCoordinates.unit_eval ρ unit)) := by
    intro b
    obtain ⟨p, rfl⟩ := hF b
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨_, ((HomogeneousCoordinates.lift_const _ r).trans (MvPolynomial.eval₂Hom_C _ _ _)).trans (F.commutes r).symm⟩
    | add p q hp hq =>
      obtain ⟨x, hx⟩ := hp
      obtain ⟨y, hy⟩ := hq
      exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    | mul_X p l hp =>
      obtain ⟨x, hx⟩ := hp
      have e := (mul_one _).symm.trans (HomogeneousCoordinates.lift_ratio ρ unit l.succ)
      exact ⟨x * ratio 0 l.succ, by rw [map_mul, map_mul, hx, e]; rfl⟩
  have key {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z) (_ : IsClosedImmersion i) (_ : IsOpenImmersion j) : IsImmersion (i ≫ j) := inferInstance
  exact key _ _ (IsClosedImmersion.spec_of_surjective _ surj) inferInstance

end

variable {κ : Type} [Field κ]

theorem exists_closure {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] :
    ∃ (S : Scheme.{0}) (s : S ⟶ Sp κ) (j : X ⟶ S), IsOpenImmersion j ∧ EtaleCohomologyTheory.IsProj s ∧ j ≫ s = f := by
  obtain ⟨n, g, _, base⟩ := exists_immersion (X.isoSpec.inv ≫ f)
  have : IsProper (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Space.π κ n) := inferInstanceAs (IsProper (ProjSpace.π κ n))
  have : QuasiCompact (g ≫ ReciprocityAllWeights.EtaleCohomologyOfVarieties.Space.π κ n) := inferInstance
  have : QuasiCompact g := .of_comp g (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Space.π κ n)
  refine ⟨g.image, g.imageι ≫ ReciprocityAllWeights.EtaleCohomologyOfVarieties.Space.π κ n, X.isoSpec.hom ≫ g.toImage, inferInstance, ⟨n, g.imageι, inferInstance, rfl⟩, ?_⟩
  rw [Category.assoc, g.toImage_imageι_assoc, base, Iso.hom_inv_id_assoc]

theorem exists_sq {X' X P S : Scheme.{0}} (a : X' ⟶ X) (f : X ⟶ S) (π : P ⟶ S) : ∃ m : pullback (a ≫ f) π ⟶ pullback f π,
    m ≫ pullback.snd _ _ = pullback.snd _ _ ∧ IsPullback m (pullback.fst _ _) (pullback.fst _ _) a := by
  refine ⟨pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition]), pullback.lift_snd _ _ _,
    IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f π).flip⟩
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback _ _).flip

theorem isRelProj_of_isPullback {X' X E' E : Scheme.{0}} {f : X ⟶ Sp κ} {q : E ⟶ X} {a : X' ⟶ X} {a' : E' ⟶ E} {q' : E' ⟶ X'} (h : IsRelProj f q)
    (sq : IsPullback a' q' q a) : IsRelProj (a ≫ f) q' := by
  obtain ⟨P, π, e, w, hπ, fin⟩ := h
  obtain ⟨m, hm, t⟩ := exists_sq a f π
  have w' : q' ≫ a ≫ f = (a' ≫ e) ≫ π := by rw [← sq.w_assoc, w, Category.assoc]
  refine ⟨P, π, a' ≫ e, w', hπ, MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_bot (h₁₁ := a') ?_ ?_ t) fin⟩
  · rwa [pullback.lift_fst, pullback.lift_fst]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, t.w, pullback.lift_fst_assoc, sq.w]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, hm, pullback.lift_snd]

theorem exists_finite {X E : Scheme.{0}} {f : X ⟶ Sp κ} {q : E ⟶ X} (h : IsRelProj f q) :
    ∃ (M : ℕ) (ι : E ⟶ pullback f (ProjSpace.π κ M)), IsFinite ι ∧ ι ≫ pullback.fst _ _ = q := by
  obtain ⟨P, _, e, w, ⟨M, i, hi, rfl⟩, fin⟩ := h
  let m : pullback f (i ≫ ProjSpace.π κ M) ⟶ pullback f (ProjSpace.π κ M) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i) (by rw [Category.assoc, pullback.condition])
  have sq : IsPullback (pullback.snd _ _) m i (pullback.snd _ _) := by
    refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback f _).flip
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback _ _).flip
  have : IsFinite m := MorphismProperty.of_isPullback (P := @IsFinite) sq hi
  exact ⟨M, pullback.lift q e w ≫ m, inferInstance, by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]⟩

theorem notMem_of_small {Y : Scheme.{0}} (g : Y ⟶ Sp κ) {T : Set Y} (h : IsSmall g T 0) (y : Y) : y ∉ T := fun hy => by
  let : Algebra κ (Y.residueField y) := (Spec.preimage (Y.fromSpecResidueField y ≫ g)).hom.toAlgebra
  have := h (Y.residueField y) (Y.fromSpecResidueField y) (Spec.map_preimage _).symm (inferInstanceAs (IsPreimmersion (Y.fromSpecResidueField y)))
    (Set.mem_of_eq_of_mem (Y.fromSpecResidueField_apply y _) hy)
  simp at this

theorem subsingleton_cohomology_of_isSmall {Λ : Type} [CommRing Λ] {l n : ℕ} [Coef Λ l n] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {Y : Scheme.{0}} (g : Y ⟶ Sp κ) [IsProper g] (hg : UniversalPushforwardBaseChange Λ g)
    {T : Set Y} (hT : IsClosed T) {d : ℕ} (h : IsSmall g T d) (G : D Λ Y) [G.IsGE 0] [G.IsLE 0] (hG : VanOn G Tᶜ) (m : ℤ) (hm : 2 * d - 1 ≤ m) :
    Subsingleton (EtaleHypercohomology G m) := by
  cases d with
  | zero => exact cpt_subsingleton (isZero_of_small G fun x _ => hG x (notMem_of_small g h _))
  | succ d =>
    refine cohomology_vanishing_of_trdeg_le (d := d) hl hg hT (fun Ω _ _ x w pre hx => ?_) G 0 0 hG m (by omega)
    exact Cardinal.lt_natCast_add_one_iff.1 (by exact_mod_cast h Ω x w pre (hx ⟨_, rfl⟩))

end Semi

open Semi

theorem semiAffine (bc : SchemeBaseChangeLaws) : St_SemiAffine := by
  intro Λ _ l n _ κ _ _ hl X E _ f d _ q hq hs L φ hφ i hi
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have unit : IsUnit ((l ^ n : ℕ) : κ) := by
    rw [Nat.cast_pow]
    exact hl.isUnit.pow n
  obtain ⟨S, s, j, _, proj, rfl⟩ := exists_closure f
  obtain ⟨M, ι, _, rfl⟩ := exists_finite hq
  obtain ⟨j', -, sq⟩ := exists_sq j s (ProjSpace.π κ M)
  have := proj.isProper'
  have pbc : UniversalPushforwardBaseChange Λ s := properBaseChange_of_isProj unit proj
  have good : Good Λ M (pullback.fst s (ProjSpace.π κ M)) :=
    good_of_isPullback ⟨EtaleDuality.ProjectiveSpaceDualityPieces.smooth_projectiveSpace κ M, inferInstance, properBaseChange_projSpace unit M⟩ (IsPullback.of_hasPullback _ _).flip
  have : IsQuasiCompactSeparated X := .of_isAffine
  have : IsQuasiCompactSeparated (pullback (j ≫ s) (ProjSpace.π κ M)) := .of_hom (pullback.fst _ _)
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have im : Set.range (ι ≫ j') = j' '' Set.range ι := by rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have small : IsSmall (pullback.fst s (ProjSpace.π κ M) ≫ s) (closure (Set.range (ι ≫ j'))) d := by
    rw [im]
    refine bc.closure _ _ d ?_ (ι.isClosedMap.isClosed_range.isLocallyClosed.image j'.isOpenEmbedding.isInducing j'.isOpenEmbedding.isOpen_range.isLocallyClosed)
    rw [← Set.inter_eq_self_of_subset_left (Set.image_subset_range j' _), ← bc.restrict, j'.isOpenEmbedding.injective.preimage_image, ← bc.finite, sq.w_assoc]
    rwa [Category.assoc] at hs
  exact core (d := d) hl s pbc j good sq ι hφ i fun G _ _ hG =>
    subsingleton_cohomology_of_isSmall hl _ (good.pbc.comp pbc) isClosed_closure small G (cpt_vanOn_mono hG (Set.compl_subset_compl.2 subset_closure)) _ (by omega)

theorem semi (bc : SchemeBaseChangeLaws) (aff : St_SemiAffine) : St_Semi := by
  intro Λ _ l n _ κ _ _ hl X E _ f d _ q hq hs L φ hφ
  refine of_affine L 1 fun U hU i hi => ?_
  have : IsAffine U := hU
  have : SmoothOfRelativeDimension d (U.ι ≫ f) := by
    have : SmoothOfRelativeDimension (0 + d) (U.ι ≫ f) := inferInstance
    rwa [zero_add] at this
  have sq := IsPullback.of_hasPullback q U.ι
  obtain ⟨φ', b⟩ := exists_isBC sq φ (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow U.ι L) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine (sub_iff b.c₂ _ _ (Category.id_comp _) i _).1
    (aff Λ κ hl (U.ι ≫ f) d _ (isRelProj_of_isPullback hq sq) ?_ _ φ' (baseChangeAlong_etale q U.ι _ _ _ _ b (bounded_single₂ _) hφ) i hi)
  rw [← sq.w_assoc]
  exact (bc.restrict (q ≫ f) _ Set.univ d).2 fun Ω _ _ x w pre _ => hs Ω x w pre trivial

end MainClauses.ArithmeticGeometry.Mixed
