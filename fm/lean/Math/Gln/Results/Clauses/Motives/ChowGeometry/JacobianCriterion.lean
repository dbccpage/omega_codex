import Mathlib

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential

namespace MainClauses.ArithmeticGeometry.Chow.Jacobian

theorem etale_of_unramified (K A T : Type) [CommRing K] [CommRing A] [CommRing T] [Algebra K A] [Algebra A T] [Algebra K T]
    [IsScalarTower K A T] [Nontrivial T] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    [Algebra.IsStandardSmoothOfRelativeDimension d K T] [Algebra.FormallyUnramified A T] : Algebra.Etale A T := by
  have : Nontrivial A := (algebraMap A T).domain_nontrivial
  have : Algebra.IsStandardSmooth K A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.IsStandardSmooth K T := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have surj : Function.Surjective (mapBaseChange K A T) := fun x =>
    (exact_mapBaseChange_map K A T x).mp (Subsingleton.elim _ _)
  have rA : Module.finrank A Ω[A⁄K] = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  have rT : Module.finrank T Ω[T⁄K] = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  have inj := (OrzechProperty.bijective_of_surjective_of_finrank_le (mapBaseChange K A T) surj
    (by rw [Module.finrank_baseChange, rA, rT])).1
  have h1 : Subsingleton (Algebra.H1Cotangent A T) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have e : Algebra.H1Cotangent.δ K A T x = 0 :=
      inj (((Algebra.H1Cotangent.exact_δ_mapBaseChange K A T).apply_apply_eq_zero x).trans (map_zero _).symm)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ K A T x).mp e
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨⟨inferInstance, h1⟩, .of_restrict_scalars_finitePresentation K A T⟩

theorem subsingleton_fibre {A B κ : Type} [CommRing A] [CommRing B] [Field κ] [Algebra A B] [Algebra B κ] [Algebra A κ]
    [IsScalarTower A B κ] (h : ∀ δ : Derivation A B κ, δ = 0) : Subsingleton (κ ⊗[B] Ω[B⁄A]) := by
  refine subsingleton_of_forall_eq 0 fun x => (Module.forall_dual_apply_eq_zero_iff κ x).mp fun l => ?_
  have e : (l.restrictScalars B) ∘ₗ TensorProduct.mk B κ Ω[B⁄A] 1 = 0 :=
    (linearMapEquivDerivation A B).injective ((h _).trans (h _).symm)
  induction x with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul c w =>
    have e' : l (1 ⊗ₜ w) = 0 := LinearMap.congr_fun e w
    have e'' : c ⊗ₜ[B] w = c • ((1 : κ) ⊗ₜ[B] w) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e'', map_smul, e', smul_zero]

def vector {A B κ L : Type} [CommRing A] [CommRing B] [Field κ] [Field L] [Algebra A B] [Algebra B κ] [Algebra A κ]
    (ι : κ →+* L) (δ : Derivation A B κ) : B →+* DualNumber L where
  toFun b := TrivSqZeroExt.inl (ι (algebraMap B κ b)) + TrivSqZeroExt.inr (ι (δ b))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]

theorem exists_etale {K A B L : Type} [CommRing K] [CommRing A] [CommRing B] [Field L] {d : ℕ} (ρ : K →+* A) (ψ : A →+* B) (σ : B →+* L)
    (hA : ρ.IsStandardSmoothOfRelativeDimension d) (hB : (ψ.comp ρ).IsStandardSmoothOfRelativeDimension d)
    (h : ∀ τ : B →+* DualNumber L, (TrivSqZeroExt.fstHom L L L).toRingHom.comp τ = σ →
      τ.comp ψ = (algebraMap L (DualNumber L)).comp (σ.comp ψ) → τ = (algebraMap L (DualNumber L)).comp σ) :
    ∃ g : B, σ g ≠ 0 ∧ ((algebraMap B (Localization.Away g)).comp ψ).Etale := by
  algebraize [ρ, ψ, ψ.comp ρ]
  have : Algebra.IsStandardSmooth K B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType K A B
  have hp : (RingHom.ker σ).IsPrime := RingHom.ker_isPrime σ
  let ι : (RingHom.ker σ).ResidueField →+* L := Ideal.ResidueField.lift _ σ le_rfl fun x hx => IsUnit.mk0 (σ x) hx
  have hι (b : B) : ι (algebraMap _ _ b) = σ b := Ideal.ResidueField.lift_algebraMap _ _ _ _ b
  have zero (δ : Derivation A B (RingHom.ker σ).ResidueField) : δ = 0 := by
    have e := h (vector ι δ) (by ext b; simp [vector, hι]) (by
      refine RingHom.ext fun a => ?_
      have e0 : δ (ψ a) = 0 := δ.map_algebraMap a
      ext <;> simp [vector, hι, e0, TrivSqZeroExt.algebraMap_eq_inl])
    ext b
    have e1 := congrArg TrivSqZeroExt.snd (RingHom.congr_fun e b)
    simpa [vector, TrivSqZeroExt.algebraMap_eq_inl] using e1
  have fibre := subsingleton_fibre zero
  have unram : Algebra.IsUnramifiedAt A (RingHom.ker σ) := by
    change (⟨RingHom.ker σ, hp⟩ : PrimeSpectrum B) ∈ Algebra.unramifiedLocus A B
    rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr fibre
  obtain ⟨g, hg, H⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := A) (RingHom.ker σ)
  refine ⟨g, hg, ?_⟩
  have : Nontrivial (Localization.Away g) := (IsLocalization.Away.lift (S := Localization.Away g) g (IsUnit.mk0 (σ g) hg)).domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension d K (Localization.Away g) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap, IsScalarTower.algebraMap_eq K B]
    exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway d).right _ g _ hB
  have e := RingHom.etale_algebraMap.mpr (etale_of_unramified K A (Localization.Away g) d)
  rwa [IsScalarTower.algebraMap_eq A B] at e

theorem mem_away {B : Type} [CommRing B] (g : B) (p : Spec (.of B)) (h : g ∉ p.asIdeal) :
    p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))) := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away g)))
  rw [PrimeSpectrum.localization_away_comap_range _ g]
  exact h

theorem exists_chart {K : Type} [CommRing K] {X : Scheme.{0}} (d : ℕ) (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f] (x : X) :
    ∃ (B : Type) (_ : CommRing B) (j : Spec (.of B) ⟶ X) (ρ : K →+* B), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      j ≫ f = Spec.map (CommRingCat.ofHom ρ) ∧ ρ.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hW : IsAffineOpen W := hW
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hW.fromSpec ≫ f)
  have sm : SmoothOfRelativeDimension (0 + d) (hW.fromSpec ≫ f) := inferInstance
  rw [zero_add, ← hφ] at sm
  obtain ⟨s, top, hs⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mp sm
  obtain ⟨p, rfl⟩ : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hx
  obtain ⟨t, ht, hp⟩ : ∃ t ∈ s, t ∉ p.asIdeal := by
    by_contra! hc
    exact p.isPrime.ne_top (top_le_iff.mp (top ▸ Ideal.span_le.mpr hc))
  obtain ⟨q, hq⟩ := mem_away t p hp
  refine ⟨Localization.Away t, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ hW.fromSpec, _, inferInstance,
    ⟨q, ?_⟩, ?_, hs t ht⟩
  · rw [← hq]; rfl
  · rw [Category.assoc, ← hφ, ← Spec.map_comp]; rfl

theorem exists_hom {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}} (a : Spec (.of A) ⟶ X) [IsOpenImmersion a]
    (b : Spec (.of B) ⟶ X) (h : Set.range b ⊆ Set.range a) : ∃ ψ : A →+* B, Spec.map (CommRingCat.ofHom ψ) ≫ a = b := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift a b h)
  exact ⟨φ.hom, by rw [CommRingCat.ofHom_hom, hφ, IsOpenImmersion.lift_fac]⟩

theorem etale_near {K L : Type} [CommRing K] [Field L] {Z P : Scheme.{0}} (d : ℕ) (π : P ⟶ Spec (.of K)) (φ : Z ⟶ P) (U : Z.Opens)
    [SmoothOfRelativeDimension d π] [SmoothOfRelativeDimension d (U.ι ≫ φ ≫ π)] (s : Spec (.of L) ⟶ Z) (hs : Set.range s ⊆ U)
    (h : ∀ y : Spec (.of (DualNumber L)) ⟶ Z, Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom) ≫ y = s ∧
      y ≫ φ = Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L))) ≫ s ≫ φ →
        y = Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L))) ≫ s) :
    ∃ O : Z.Opens, Set.range s ⊆ O ∧ Etale (O.ι ≫ φ) := by
  have sub : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let o : Spec (.of L) := (⊥ : PrimeSpectrum L)
  obtain ⟨A, _, a, ρ, _, ha, eA, hA⟩ := exists_chart d π (φ (s o))
  let W : Z.Opens := U ⊓ φ ⁻¹ᵁ a.opensRange
  have sm : SmoothOfRelativeDimension (0 + d) (Z.homOfLE (inf_le_left : W ≤ U) ≫ U.ι ≫ φ ≫ π) := inferInstance
  rw [zero_add, Scheme.homOfLE_ι_assoc] at sm
  obtain ⟨B, _, j, ρ', _, ⟨q, hq⟩, eB, hB⟩ := exists_chart d (W.ι ≫ φ ≫ π) ⟨s o, hs ⟨o, rfl⟩, ha⟩
  obtain ⟨ψ, hψ⟩ := exists_hom a ((j ≫ W.ι) ≫ φ) (by rintro _ ⟨z, rfl⟩; exact (j z).2.2)
  obtain ⟨σ, hσ⟩ := exists_hom (j ≫ W.ι) s (by
    rintro _ ⟨z, rfl⟩
    exact ⟨q, by rw [Subsingleton.elim z o]; exact congrArg Subtype.val hq⟩)
  rw [← Category.assoc] at eB
  have : IsOpenImmersion (j ≫ W.ι) := inferInstance
  generalize j ≫ W.ι = b at *
  have e : ψ.comp ρ = ρ' := by
    have e : Spec.map (CommRingCat.ofHom (ψ.comp ρ)) = Spec.map (CommRingCat.ofHom ρ') := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← eA, ← eB, reassoc_of% hψ]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  obtain ⟨g, hg, H⟩ := exists_etale ρ ψ σ hA (e ▸ hB) fun τ h1 h2 => by
    have e1 := h (Spec.map (CommRingCat.ofHom τ) ≫ b) ⟨by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1, hσ], by
      rw [← hσ, Category.assoc, Category.assoc, ← hψ]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [h2]⟩
    rw [← hσ, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at e1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
  have et : Etale (Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away g)).comp ψ))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr H
  let c := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g))) ≫ b
  refine ⟨c.opensRange, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨r, hr⟩ := mem_away g (Spec.map (CommRingCat.ofHom σ) o) hg
    exact ⟨r, by rw [Subsingleton.elim z o, ← hσ]; exact congrArg b hr⟩
  · have e2 : c ≫ φ = Spec.map (CommRingCat.ofHom ((algebraMap B (Localization.Away g)).comp ψ)) ≫ a := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, hψ]
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, e2]
    infer_instance

end MainClauses.ArithmeticGeometry.Chow.Jacobian
