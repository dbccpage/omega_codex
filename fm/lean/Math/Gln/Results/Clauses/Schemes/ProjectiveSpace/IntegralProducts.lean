import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.Product

variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem exists_point (A : Type) [CommRing A] [IsDomain A] [Algebra κ A] [Algebra.FiniteType κ A] (a : A) (ha : a ≠ 0) : ∃ χ : A →ₐ[κ] κ, χ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := κ)
  have h : a ∉ (⊥ : Ideal A).jacobson := by
    rw [IsJacobsonRing.out ‹_› (Ideal.IsPrime.isRadical inferInstance)]
    exact ha
  obtain ⟨m, hm, ham⟩ : ∃ m : Ideal A, m.IsMaximal ∧ a ∉ m := by
    by_contra hh
    exact h (Ideal.mem_sInf.2 fun {m} hm => not_not.1 fun ham => hh ⟨m, hm.2, ham⟩)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing κ (A ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId κ (A ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ m), fun h0 => ham (Ideal.Quotient.eq_zero_iff_mem.1 (e.symm.injective (h0.trans (map_zero _).symm)))⟩

theorem isDomain (A B : Type) [CommRing A] [IsDomain A] [Algebra κ A] [Algebra.FiniteType κ A] [CommRing B] [IsDomain B] [Algebra κ B] : IsDomain (A ⊗[κ] B) := by
  let b := Module.Basis.ofVectorSpace κ B
  let ev (χ : A →ₐ[κ] κ) : A ⊗[κ] B →ₐ[κ] B := Algebra.TensorProduct.lift ((Algebra.ofId κ B).comp χ) (AlgHom.id κ B) fun _ _ => Commute.all _ _
  have key : ∀ χ x i, b.repr (ev χ x) i = χ ((Algebra.TensorProduct.basis A b).repr x i) := fun χ x i => by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul a m => simp [ev, Algebra.TensorProduct.basis_repr_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
  have ex : ∀ x : A ⊗[κ] B, x ≠ 0 → ∃ i, (Algebra.TensorProduct.basis A b).repr x i ≠ 0 := fun x hx => by
    by_contra hh
    exact hx ((Algebra.TensorProduct.basis A b).ext_elem fun i => by simpa using fun h => hh ⟨i, h⟩)
  have : NoZeroDivisors (A ⊗[κ] B) := ⟨fun {x y} h => by
    by_contra hh
    obtain ⟨i, hi⟩ := ex x fun e => hh (Or.inl e)
    obtain ⟨j, hj⟩ := ex y fun e => hh (Or.inr e)
    obtain ⟨χ, hχ⟩ := exists_point (κ := κ) A _ (mul_ne_zero hi hj)
    rw [map_mul, ← key, ← key] at hχ
    have := congrArg (ev χ) h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with e | e <;> simp [e] at hχ⟩
  obtain ⟨χ, -⟩ := exists_point (κ := κ) A 1 one_ne_zero
  have := (ev χ).toRingHom.domain_nontrivial
  exact NoZeroDivisors.to_isDomain _

theorem affine {P : Scheme.{0}} {A B : CommRingCat.{0}} {p : P ⟶ Spec A} {q : P ⟶ Spec B} {f : Spec A ⟶ Sp κ} {g : Spec B ⟶ Sp κ} (h : IsPullback p q f g)
    [LocallyOfFiniteType f] [IsIntegral (Spec A)] [IsIntegral (Spec B)] : IsIntegral P := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  have : Algebra.FiniteType κ A := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).1 ‹_›
  have := (affine_isIntegral_iff A).1 ‹_›
  have := (affine_isIntegral_iff B).1 ‹_›
  have := isDomain (κ := κ) A B
  exact IsIntegral.of_isIso (h.isoPullback ≪≫ pullbackSpecIso κ A B).inv

theorem glue {X Y : Scheme.{0}} [IsIntegral X] (p : Y ⟶ X) (hp : IsOpenMap p)
    (h : ∀ (A : CommRingCat.{0}) (j : Spec A ⟶ X) [IsOpenImmersion j] [IsIntegral (Spec A)], IsIntegral (pullback p j)) : IsIntegral Y := by
  have h' : ∀ (A : CommRingCat.{0}) (j : Spec A ⟶ X) [IsOpenImmersion j], IsReduced (pullback p j) := fun A j _ => by
    rcases isEmpty_or_nonempty (pullback p j :) with e | ⟨⟨x⟩⟩
    · have : ∀ x : (pullback p j :), _root_.IsReduced ((pullback p j).presheaf.stalk x) := fun x => e.elim x
      exact isReduced_of_isReduced_stalk _
    · have : Nonempty (Spec A) := ⟨pullback.snd p j x⟩
      have := isIntegral_of_isOpenImmersion j
      have := h A j
      infer_instance
  have : IsReduced Y := (IsReduced.iff_of_openCover Y (X.affineOpenCover.openCover.pullback₁ p)).2 fun i : X.affineOpenCover.I₀ => h' _ (X.affineOpenCover.f i)
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨y, -⟩ := X.affineOpenCover.covers x
  let j := X.affineOpenCover.f (X.affineOpenCover.idx x)
  have : Nonempty (Spec (X.affineOpenCover.X (X.affineOpenCover.idx x))) := ⟨y⟩
  have := isIntegral_of_isOpenImmersion j
  have := h _ j
  have h1 : IsIrreducible (Set.range (pullback.fst p j)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (pullback.fst p j).continuous.continuousOn
  have h2 : Dense (Set.range (pullback.fst p j)) := by
    rw [Scheme.Pullback.range_fst]
    exact (j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)).preimage hp
  have : IrreducibleSpace Y := (irreducibleSpace_def _).2 (by
    have := h1.closure
    rwa [h2.closure_eq] at this)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {Z Z' : Scheme.{0}} (z : Z ⟶ Sp κ) (z' : Z' ⟶ Sp κ)

theorem isIntegral [IsIntegral Z] [IsIntegral Z'] [LocallyOfFiniteType z] : IsIntegral (pullback z z') := by
  refine glue (pullback.fst z z') (pullback.fst z z').isOpenMap fun A j _ _ => ?_
  have s := (IsPullback.of_hasPullback (pullback.fst z z') j).flip.paste_vert (IsPullback.of_hasPullback z z')
  have : UniversallyOpen (pullback.fst (pullback.fst z z') j ≫ pullback.snd z z') := inferInstance
  exact glue _ (pullback.fst (pullback.fst z z') j ≫ pullback.snd z z').isOpenMap fun B k _ _ =>
    affine ((IsPullback.of_hasPullback _ k).paste_horiz s)

variable {z z'}

omit [IsAlgClosed κ] in
theorem segre (maps : St_maps) {n n' : ℕ} {e : Z ⟶ Space κ n} {e' : Z' ⟶ Space κ n'} (he : IsClosedImmersion e) (he' : IsClosedImmersion e') (hz : e ≫ Space.π κ n = z)
    (hz' : e' ≫ Space.π κ n' = z') : ∃ (N : ℕ) (σ : _) (k : pullback z z' ⟶ Space κ N), IsClosedImmersion k ∧ k ≫ Space.π κ N = pullback.fst z z' ≫ z ∧
      IsSegre σ (pullback.fst z z' ≫ e) (pullback.snd z z' ≫ e') k := by
  obtain ⟨k, hk, hc, -⟩ := (maps κ).2.1 _ n n' (pullback.fst z z' ≫ e) (pullback.snd z z' ≫ e')
    (by rw [Category.assoc, Category.assoc, hz, hz', pullback.condition]) ((n + 1) * n' + n) (finProdFinEquiv (m := n + 1) (n := n' + 1)).symm
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsClosedImmersion := ⟨fun f g (_ : IsClosedImmersion f) (_ : IsClosedImmersion g) => (inferInstance : IsClosedImmersion (f ≫ g))⟩
  exact ⟨_, _, k, hc (MorphismProperty.pullbackMap (P := @IsClosedImmersion) he he' hz.symm hz'.symm), by rw [hk.1, Category.assoc, hz], hk⟩

theorem isPrime (maps : St_maps) {d d' : ℕ} (h : IsPrime d z) (h' : IsPrime d' z') : IsPrime (d + d') (pullback.fst z z' ≫ z) := by
  obtain ⟨i, ⟨n, e, he, hz⟩, U, hU, s⟩ := h
  obtain ⟨i', ⟨n', e', he', hz'⟩, U', hU', s'⟩ := h'
  have := Space.isProper κ n
  have : IsProper z := hz ▸ inferInstance
  have := isIntegral z z'
  obtain ⟨N, σ, k, hk, hk', -⟩ := segre maps he he' hz hz'
  let j := pullback.map (U.ι ≫ z) (U'.ι ≫ z') z z' U.ι U'.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have : IsOpenImmersion j := MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl
  have : Nonempty U.toScheme := hU.nonempty.to_subtype
  have : Nonempty U'.toScheme := hU'.nonempty.to_subtype
  refine ⟨inferInstance, ⟨N, k, hk, hk'⟩, j.opensRange, j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _), ?_⟩
  have : SmoothOfRelativeDimension d (pullback.snd (U.ι ≫ z) (U'.ι ≫ z')) := MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) (IsPullback.of_hasPullback _ _) s
  have e1 : j.opensRange.ι ≫ pullback.fst z z' ≫ z = j.isoOpensRange.inv ≫ pullback.snd (U.ι ≫ z) (U'.ι ≫ z') ≫ U'.ι ≫ z' := by
    rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι_assoc, ← pullback.condition, pullback.lift_fst_assoc, Category.assoc]
  rw [e1, ← zero_add (d + d')]
  infer_instance

end MainClauses.ArithmeticGeometry.Chow.Product
