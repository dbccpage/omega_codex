import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnionSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.SegreEmbedding

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R]

theorem extend_zero_map {ι κ A B : Type} [Zero A] [Zero B] (σ : ι → κ) (a : ι → A) (φ : A → B) (zero : φ 0 = 0) :
    (fun l => φ (Function.extend σ a 0 l)) = Function.extend σ (fun i => φ (a i)) 0 := by
  classical
  funext l
  rw [Function.extend_def, Function.extend_def]
  split_ifs
  · rfl
  · exact zero

theorem exists_extend {n M : ℕ} {σ : Fin (n + 1) → Fin (M + 1)} (inj : σ.Injective) :
    ∃ μ : Space R n ⟶ Space R M, μ ≫ Space.π R M = Space.π R n ∧
      ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Space R n) (a : Fin (n + 1) → B), HasCoords g a → HasCoords (g ≫ μ) (Function.extend σ a 0) := by
  have step : ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ Space R n) (a : Fin (n + 1) → B), HasCoords g a →
      ∃ h : Spec B ⟶ Space R M, HasCoords h (Function.extend σ a 0) ∧ h ≫ Space.π R M = g ≫ Space.π R n := fun B g a ha => by
    obtain ⟨i, hi⟩ := ha.unit
    exact exists_of_coords _ (i := σ i) (by rwa [inj.extend_apply])
  have total : ∀ x : Space R n, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ Space R n) (h : Spec B ⟶ Space R M), IsOpenImmersion g ∧ x ∈ Set.range g ∧
      ∃ a, HasCoords g a ∧ HasCoords h (Function.extend σ a 0) ∧ h ≫ Space.π R M = g ≫ Space.π R n := fun x => by
    obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near (𝟙 _) x
    rw [Category.comp_id] at ha
    obtain ⟨h, hh⟩ := step B j a ha
    exact ⟨B, j, h, hj, hx, a, ha, hh⟩
  obtain ⟨μ, hμ⟩ := exists_glue (X := Space R n) (Y := Space R M)
    (fun B g h => ∃ a, HasCoords g a ∧ HasCoords h (Function.extend σ a 0) ∧ h ≫ Space.π R M = g ≫ Space.π R n)
    (by
      rintro B C φ g h ⟨a, h₁, h₂, h₃⟩
      refine ⟨_, h₁.comp φ, ?_, by rw [Category.assoc, h₃, Category.assoc]⟩
      rw [← extend_zero_map σ a φ.hom (map_zero _)]
      exact h₂.comp φ)
    (by
      rintro B g h h' ⟨a, h₁, h₂, h₃⟩ ⟨a', h₁', h₂', h₃'⟩
      obtain ⟨u, hu, e⟩ := h₁.exists_unit h₁'
      obtain rfl : a' = fun l => u * a l := funext e
      rw [← extend_zero_map σ a (u * ·) (mul_zero _)] at h₂'
      exact (h₂.scale hu).ext h₂' (h₃.trans h₃'.symm))
    total
  refine ⟨μ, ProjectiveSpaceGluing.ext_near fun x => ?_, fun B g a ha => ?_⟩
  · obtain ⟨B, g, h, hg, hx, a, h₁, h₂, h₃⟩ := total x
    exact ⟨B, g, hg, hx, by rw [← Category.assoc, hμ B g h ⟨a, h₁, h₂, h₃⟩, h₃]⟩
  · obtain ⟨h, h₁, h₂⟩ := step B g a ha
    rw [hμ B g h ⟨a, ha, h₁, h₂⟩]
    exact h₁

theorem exists_subspace {n M : ℕ} {σ : Fin (n + 1) → Fin (M + 1)} (inj : σ.Injective) :
    ∃ μ : Space R n ⟶ Space R M, IsClosedImmersion μ ∧ μ ≫ Space.π R M = Space.π R n ∧
      ∀ x l, μ x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) (MvPolynomial.X l) → ∃ i, σ i = l := by
  obtain ⟨μ, base, hμ⟩ := exists_extend (R := R) inj
  refine ⟨μ, (IsClosedImmersion.iff_isProper_and_mono μ).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩, base, fun x l hl => ?_⟩
  · have := Space.isProper R M
    have : IsProper (μ ≫ Space.π R M) := base ▸ Space.isProper R n
    exact IsProper.of_comp μ (Space.π R M)
  · refine ProjectiveSpaceGluing.ext_near fun x => ?_
    obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near u x
    obtain ⟨C, φ, b, hj', hx', hb⟩ := SegreEmbedding.exists_shrink v hj hx
    refine ⟨C, _, hj', hx', ?_⟩
    have ha' := SegreEmbedding.coords_comp ha φ
    have h := hμ _ _ _ ha'
    rw [Category.assoc, huv, ← Category.assoc] at h
    obtain ⟨w, hw, e⟩ := h.exists_unit (hμ _ _ _ hb)
    obtain rfl : b = fun i => w * φ.hom (a i) := funext fun i => by simpa only [inj.extend_apply] using e (σ i)
    refine (ha'.scale hw).ext hb ?_
    rw [← base, Category.assoc _ u, Category.assoc _ v, ← Category.assoc u, huv, Category.assoc v]
  · obtain ⟨B, j, a, -, ⟨z, rfl⟩, ha⟩ := exists_coords_near (𝟙 _) x
    rw [Category.comp_id] at ha
    obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base ((j ≫ μ) ≫ Space.π R M)
    rw [← Scheme.Hom.comp_apply, (hμ _ _ _ ha).mem_basicOpen hρ (MvPolynomial.isHomogeneous_X R l) one_pos, MvPolynomial.eval₂_X] at hl
    by_contra off
    rw [Function.extend_apply' _ _ _ off] at hl
    exact hl (zero_mem _)

theorem isClosedImmersion_of_cover {T P : Scheme.{0}} (𝒰 : T.OpenCover.{0}) [Finite 𝒰.I₀] (h : T ⟶ P) (closed : ∀ k, IsClosedImmersion (𝒰.f k ≫ h))
    (apart : ∀ k k' x x', (𝒰.f k ≫ h) x = (𝒰.f k' ≫ h) x' → k = k') : IsClosedImmersion h := by
  have : SurjectiveOnStalks h := IsZariskiLocalAtSource.of_openCover (P := @SurjectiveOnStalks) 𝒰 fun k => (closed k).toSurjectiveOnStalks
  refine ⟨.of_continuous_injective_isClosedMap h.continuous (fun x x' e => ?_) fun Z hZ => ?_⟩
  · obtain ⟨k, x, rfl⟩ := 𝒰.exists_eq x
    obtain ⟨k', x', rfl⟩ := 𝒰.exists_eq x'
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at e
    obtain rfl := apart _ _ _ _ e
    rw [(closed k).isClosedEmbedding.injective e]
  · have : h '' Z = ⋃ k, (𝒰.f k ≫ h) '' (𝒰.f k ⁻¹' Z) := by
      refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun k => ?_)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨k, x, rfl⟩ := 𝒰.exists_eq x
        exact Set.mem_iUnion.2 ⟨k, x, hx, Scheme.Hom.comp_apply _ _ _⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hx, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun k => (closed k).isClosedEmbedding.isClosedMap _ (hZ.preimage (𝒰.f k).continuous)

theorem isVariety_of_cover {T : Scheme.{0}} (f : T ⟶ Spec (.of R)) (d : ℕ) (𝒰 : T.OpenCover.{0}) [Finite 𝒰.I₀]
    (glue : ∀ (P : Scheme.{0}) (μ : ∀ k, 𝒰.X k ⟶ P), ∃ h : T ⟶ P, ∀ k, 𝒰.f k ≫ h = μ k) (hf : ∀ k, IsVariety d (𝒰.f k ≫ f)) : IsVariety d f := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  refine ⟨IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) 𝒰 fun k => (hf k).1, ?_⟩
  choose n e closed he using fun k => (hf k).2
  obtain ⟨M, ⟨τ⟩⟩ := Finite.exists_equiv_fin (Σ k, Fin (n k + 1))
  have inj : Function.Injective fun s => (τ s).succ := (Fin.succ_injective M).comp τ.injective
  choose μ closed' base off using fun k => exists_subspace (R := R) (σ := fun i => (τ ⟨k, i⟩).succ) (inj.comp sigma_mk_injective)
  obtain ⟨h, hh⟩ := glue (Space R M) fun k => e k ≫ μ k
  refine ⟨M, h, isClosedImmersion_of_cover 𝒰 h (fun k => hh k ▸ inferInstance) fun k k' x x' eq => ?_, 𝒰.hom_ext _ _ fun k => ?_⟩
  · rw [hh, hh, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at eq
    obtain ⟨l, hl⟩ := HomogeneousCoordinates.exists_chart (μ k (e k x))
    obtain ⟨i, hi⟩ := off k _ l hl
    obtain ⟨i', hi'⟩ := off k' _ l (eq ▸ hl)
    exact congrArg Sigma.fst (inj (hi.trans hi'.symm))
  · change 𝒰.f k ≫ h ≫ Space.π R M = _
    rw [← Category.assoc, hh, Category.assoc, base]
    exact he k

theorem isVariety_sigmaDesc {ι : Type} [Finite ι] {X : ι → Scheme.{0}} (f : ∀ k, X k ⟶ Spec (.of R)) (d : ℕ) (hf : ∀ k, IsVariety d (f k)) :
    IsVariety d (Sigma.desc f) :=
  have : Finite (sigmaOpenCover X).I₀ := ‹Finite ι›
  isVariety_of_cover _ d (sigmaOpenCover X) (fun _ μ => ⟨Sigma.desc μ, Sigma.ι_comp_desc μ⟩) fun k => (Sigma.ι_comp_desc f k).symm ▸ hf k

theorem union : St_Union := fun K _ d => by
  refine ⟨⟨⟨fun x => isEmptyElim x⟩, 0, Scheme.emptyTo _, inferInstance, Scheme.empty_ext _ _⟩, fun {Y Z} g h hg hh => ?_⟩
  have : Finite (coprodOpenCover.{0, 0} Y Z).I₀ := inferInstanceAs (Finite (PUnit ⊕ PUnit))
  refine isVariety_of_cover _ d (coprodOpenCover.{0, 0} Y Z) (fun P μ => ⟨coprod.desc (μ (.inl ⟨⟩)) (μ (.inr ⟨⟩)), ?_⟩) ?_
  · rintro (_ | _)
    exacts [coprod.inl_desc _ _, coprod.inr_desc _ _]
  · rintro (_ | _)
    · exact (congrArg (IsVariety d) (coprod.inl_desc g h)).mpr hg
    · exact (congrArg (IsVariety d) (coprod.inr_desc g h)).mpr hh

end MainClauses.ArithmeticGeometry.Proper
