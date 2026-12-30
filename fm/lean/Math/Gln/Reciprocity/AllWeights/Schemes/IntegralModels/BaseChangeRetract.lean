import Mathlib

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace Retract

theorem general {X W T B : Scheme.{0}} (f : X ⟶ T) (a : W ⟶ T) (g : T ⟶ B) (f₀ : X ⟶ B) (b : W ⟶ B) (e : f ≫ g = f₀) (e' : a ≫ g = b)
    [IsOpenImmersion (pullback.diagonal g)] [IsClosedImmersion (pullback.diagonal g)] (x : W ⟶ X) (hx : x ≫ f = a) :
    ∃ (c : pullback f a ⟶ pullback f₀ b) (r : pullback f₀ b ⟶ pullback f a), c ≫ r = 𝟙 _ ∧
      ∀ (σ : W ⟶ W) (u : pullback f a ⟶ pullback f a) (u₀ : pullback f₀ b ⟶ pullback f₀ b), σ ≫ a = a →
        u ≫ pullback.fst _ _ = pullback.fst _ _ → u ≫ pullback.snd _ _ = pullback.snd _ _ ≫ σ →
        u₀ ≫ pullback.fst _ _ = pullback.fst _ _ → u₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ σ →
        c ≫ u₀ = u ≫ c ∧ (σ ≫ x = x → u₀ ≫ r = r ≫ u) := by
  subst e e'
  obtain ⟨c, c₁, c₂⟩ : ∃ c : pullback f a ⟶ pullback (f ≫ g) (a ≫ g),
      c ≫ pullback.fst _ _ = pullback.fst _ _ ∧ c ≫ pullback.snd _ _ = pullback.snd _ _ :=
    ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _) (pullback.condition_assoc _), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨h, h₁, h₂⟩ : ∃ h : pullback (f ≫ g) (a ≫ g) ⟶ pullback g g,
      h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f ∧ h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a :=
    ⟨pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _ ≫ a) (by simpa only [Category.assoc] using pullback.condition),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨d, d₁, d₂, dop, dcl⟩ : ∃ d : T ⟶ pullback g g, d ≫ pullback.fst _ _ = 𝟙 _ ∧ d ≫ pullback.snd _ _ = 𝟙 _ ∧
      IsOpenImmersion d ∧ IsClosedImmersion d :=
    ⟨pullback.diagonal g, pullback.diagonal_fst g, pullback.diagonal_snd g, ‹_›, ‹_›⟩
  obtain ⟨s, s₁, s₂⟩ : ∃ s : W ⟶ pullback f a, s ≫ pullback.fst _ _ = x ∧ s ≫ pullback.snd _ _ = 𝟙 _ :=
    ⟨pullback.lift x (𝟙 _) (by rw [hx, Category.id_comp]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have w : (pullback.fst f a ≫ f) ≫ d = c ≫ h := by
    apply pullback.hom_ext
    · rw [Category.assoc, d₁, Category.comp_id, Category.assoc, h₁, reassoc_of% c₁]
    · rw [Category.assoc, d₂, Category.comp_id, Category.assoc, h₂, reassoc_of% c₂, pullback.condition]
  have key : ∀ {Z : Scheme.{0}} (p : Z ⟶ T) (q : Z ⟶ pullback (f ≫ g) (a ≫ g)), p ≫ d = q ≫ h →
      (q ≫ pullback.fst _ _) ≫ f = p ∧ (q ≫ pullback.snd _ _) ≫ a = p := by
    intro Z p q hpq
    constructor
    · rw [Category.assoc, ← h₁, ← reassoc_of% hpq, d₁, Category.comp_id]
    · rw [Category.assoc, ← h₂, ← reassoc_of% hpq, d₂, Category.comp_id]
  have P : IsPullback (pullback.fst f a ≫ f) c d h := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun t => pullback.lift (t.snd ≫ pullback.fst _ _) (t.snd ≫ pullback.snd _ _)
      ((key _ _ t.condition).1.trans (key _ _ t.condition).2.symm)) (fun t => ?_) (fun t => ?_) (fun t m _ hm => ?_)⟩⟩
    · rw [pullback.lift_fst_assoc]
      exact (key _ _ t.condition).1
    · apply pullback.hom_ext
      · rw [Category.assoc, c₁, pullback.lift_fst]
      · rw [Category.assoc, c₂, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [pullback.lift_fst, ← hm, Category.assoc, c₁]
      · rw [pullback.lift_snd, ← hm, Category.assoc, c₂]
  have cop : IsOpenImmersion c := MorphismProperty.of_isPullback (P := @IsOpenImmersion) P dop
  have ccl : IsClosedImmersion c := MorphismProperty.of_isPullback (P := @IsClosedImmersion) P dcl
  have mem : ∀ y, y ∈ Set.range c ↔ h y ∈ Set.range d := by
    intro y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst f a ≫ f) z, by rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]⟩
    · rintro ⟨t, ht⟩
      obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback P t y ht
      exact ⟨z, hz⟩
  let V : (pullback (f ≫ g) (a ≫ g)).Opens := ⟨(Set.range c)ᶜ, c.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : Set.range V.ι = (Set.range c)ᶜ := V.range_ι
  obtain ⟨H⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl c V.ι (by
    have : IsCompl (Set.range c) (Set.range V.ι) := hV ▸ isCompl_compl
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj] at this ⊢
    exact this)
  obtain ⟨r, r₁, r₂⟩ : ∃ r : pullback (f ≫ g) (a ≫ g) ⟶ pullback f a, c ≫ r = 𝟙 _ ∧ V.ι ≫ r = V.ι ≫ pullback.snd _ _ ≫ s :=
    ⟨_, (BinaryCofan.IsColimit.desc' H (𝟙 _) (V.ι ≫ pullback.snd _ _ ≫ s)).2⟩
  have ext : ∀ p q : pullback (f ≫ g) (a ≫ g) ⟶ pullback f a, c ≫ p = c ≫ q → V.ι ≫ p = V.ι ≫ q → p = q :=
    fun p q k₁ k₂ => BinaryCofan.IsColimit.hom_ext H k₁ k₂
  refine ⟨c, r, r₁, fun σ u u₀ hσ k₁ k₂ l₁ l₂ => ?_⟩
  have cu : c ≫ u₀ = u ≫ c := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, l₁, c₁, k₁]
    · rw [Category.assoc, Category.assoc, l₂, c₂, k₂, reassoc_of% c₂]
  refine ⟨cu, fun hσx => ext _ _ ?_ ?_⟩
  · rw [reassoc_of% cu, r₁, reassoc_of% r₁, Category.comp_id]
  · have uh : u₀ ≫ h = h := by
      apply pullback.hom_ext
      · rw [Category.assoc, h₁, reassoc_of% l₁]
      · rw [Category.assoc, h₂, reassoc_of% l₂, hσ]
    have sub : Set.range (V.ι ≫ u₀) ⊆ Set.range V.ι := by
      rintro _ ⟨y, rfl⟩
      have hy : V.ι y ∈ (Set.range c)ᶜ := hV ▸ Set.mem_range_self y
      rw [hV, Set.mem_compl_iff, mem, ← Scheme.Hom.comp_apply, Category.assoc, uh, Scheme.Hom.comp_apply, ← mem]
      exact hy
    have su : σ ≫ s = s ≫ u := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, s₁, k₁, s₁, hσx]
      · rw [Category.assoc, Category.assoc, s₂, k₂, reassoc_of% s₂, Category.comp_id]
    have hv := IsOpenImmersion.lift_fac V.ι (V.ι ≫ u₀) sub
    rw [← reassoc_of% hv, r₂, reassoc_of% hv, reassoc_of% l₂, reassoc_of% r₂, su]

theorem exists_point {F Ω : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] {X : Scheme.{0}} [Nonempty X]
    (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] :
    ∃ (x : Spec (.of Ω) ⟶ X) (S : Finset Ω), x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ∧
      ∀ σ : Ω ≃ₐ[F] Ω, (∀ s ∈ S, σ s = s) → Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x = x := by
  classical
  obtain ⟨R, i, _, y, -⟩ := X.exists_Spec_apply_eq (Classical.arbitrary X)
  have : Nontrivial R := y.nontrivial
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ f)
  have ft : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 (hφ ▸ inferInstance)
  let _ : Algebra F R := φ.hom.toAlgebra
  have : Algebra.FiniteType F R := ft
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  have : Module.Finite F (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m)
  let ψ : R →ₐ[F] Ω := (IsAlgClosed.lift : (R ⧸ m) →ₐ[F] Ω).comp (Ideal.Quotient.mkₐ F m)
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := F) (A := R)
  refine ⟨Spec.map (CommRingCat.ofHom (ψ : R →+* Ω)) ≫ i, G.image ψ, ?_, fun σ hσ => ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp]
    congr 1
    ext t
    exact ψ.commutes t
  · have : (σ : Ω →ₐ[F] Ω).comp ψ = ψ := AlgHom.ext_of_adjoin_eq_top hG fun t ht => hσ _ (Finset.mem_image_of_mem _ ht)
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    ext t
    exact DFunLike.congr_fun this t

end Retract

variable {K F Ω : Type} [Field K] [CharZero K] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra K F] [FiniteDimensional K F] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower K F Ω]

theorem exists_retraction {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (f₀ : X ⟶ Spec (.of K))
    (e : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) = f₀) :
    ∃ (c : pullback f (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) ⟶ pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
      (r : pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap F Ω))))
      (S : Finset Ω), c ≫ r = 𝟙 _ ∧ ∀ (σ : Ω ≃ₐ[F] Ω) u u₀, u ≫ pullback.fst _ _ = pullback.fst _ _ →
        u ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) → u₀ ≫ pullback.fst _ _ = pullback.fst _ _ →
        u₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) →
        c ≫ u₀ = u ≫ c ∧ ((∀ s ∈ S, σ s = s) → u₀ ≫ r = r ≫ u) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h₁ : IsEmpty ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))) := ⟨fun y => hX.false (pullback.fst f _ y)⟩
    have h₂ : IsEmpty ↥(pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) := ⟨fun y => hX.false (pullback.fst f₀ _ y)⟩
    exact ⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.to _, ∅, isInitialOfIsEmpty.hom_ext _ _, fun _ _ _ _ _ _ _ =>
      ⟨isInitialOfIsEmpty.hom_ext _ _, fun _ => isInitialOfIsEmpty.hom_ext _ _⟩⟩
  obtain ⟨x, S, hx, hS⟩ := Retract.exists_point (Ω := Ω) f
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap K F))) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).2
      (RingHom.formallyUnramified_algebraMap.2 (Algebra.FormallyUnramified.of_isSeparable K F))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K F))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨c, r, hcr, H⟩ := Retract.general f (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) _ f₀
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) e
    (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) x hx
  refine ⟨c, r, S, hcr, fun σ u u₀ k₁ k₂ l₁ l₂ => ?_⟩
  have := H _ u u₀ (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext t
    exact σ.commutes t) k₁ k₂ l₁ l₂
  exact ⟨this.1, fun h => this.2 (hS σ h)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
