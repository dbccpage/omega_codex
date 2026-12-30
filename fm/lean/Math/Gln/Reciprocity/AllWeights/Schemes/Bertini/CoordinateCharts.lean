import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace CoordinateChartCover

attribute [local instance] MvPolynomial.gradedAlgebra

open HomogeneousLocalization

theorem span_D {O B ι : Type} [CommRing O] [CommRing B] [Algebra O B] (u : ι → B)
    (h : ∀ b : B, ∃ F G : MvPolynomial ι O, IsUnit (MvPolynomial.aeval u G) ∧ MvPolynomial.aeval u G * b = MvPolynomial.aeval u F) :
    Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤ := by
  set M := Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l))
  have poly : ∀ F : MvPolynomial ι O, KaehlerDifferential.D O B (MvPolynomial.aeval u F) ∈ M := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C r => simp
    | add F G hF hG => rw [map_add, map_add]; exact M.add_mem hF hG
    | mul_X F l hF =>
      rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz]
      exact M.add_mem (M.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)) (M.smul_mem _ hF)
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨F, G, hG, e⟩ := h b
  have h₁ := poly F
  rw [← e, Derivation.leibniz] at h₁
  have h₂ := (M.add_mem_iff_left (M.smul_mem b (poly G))).mp h₁
  obtain ⟨c, hc⟩ := hG.exists_left_inv
  have h₃ := M.smul_mem c h₂
  rwa [smul_smul, hc, one_smul] at h₃

theorem exists_quotient {X Y : Scheme.{0}} (e : X ⟶ Y) [IsClosedImmersion e] {A : CommRingCat.{0}} (k : Spec A ⟶ Y) [IsOpenImmersion k]
    {x : X} (hx : e x ∈ Set.range k) : ∃ (C : CommRingCat.{0}) (φ : A ⟶ C) (j : Spec C ⟶ X), Function.Surjective φ.hom ∧
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ j ≫ e = Spec.map φ ≫ k := by
  obtain ⟨I, ε, hε⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion (pullback.snd e k))
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  refine ⟨.of (A ⧸ I), CommRingCat.ofHom (Ideal.Quotient.mk I), ε.inv ≫ pullback.fst e k, Ideal.Quotient.mk_surjective,
    inferInstance, ⟨ε.hom z, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc, hz]
  · rw [Category.assoc, pullback.condition, hε]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {O : Type} [CommRing O] {N n : ℕ}

theorem ratio_self (i : Fin (N + 1)) : ratio (R := O) i i = 1 := by
  apply val_injective
  rw [ratio, Away.val_mk, val_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp)) |>.trans Localization.mk_one

theorem exists_chart {X : Scheme.{0}} (e : X ⟶ Space O N) [IsClosedImmersion e]
    [SmoothOfRelativeDimension n (e ≫ Space.π O N)] (x : X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (j : Spec (.of B) ⟶ X) (u : Fin (N + 1) → B), x ∈ Set.range j ∧ IsOpenImmersion j ∧
        j ≫ e ≫ Space.π O N = Spec.map (CommRingCat.ofHom (algebraMap O B)) ∧
        Algebra.IsStandardSmoothOfRelativeDimension n O B ∧ HasCoords (B := .of B) (j ≫ e) u ∧ (∃ i, u i = 1) ∧
        Submodule.span B (Set.range fun l => KaehlerDifferential.D O B (u l)) = ⊤ := by
  obtain ⟨i, hi⟩ : ∃ i, e x ∈ Set.range (Proj.awayι _ (MvPolynomial.X i) (X_mem (R := O) i) one_pos) := by
    obtain ⟨B, j, a, -, ⟨y, rfl⟩, i, ψ, h, -⟩ := exists_coords_near e x
    refine ⟨i, Spec.map (CommRingCat.ofHom ψ) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  obtain ⟨C, φ, j, surj, hj, ⟨y, rfl⟩, fac⟩ := exists_quotient e _ hi
  let σ : O →+* Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) O) (MvPolynomial.X i) :=
    (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) O 0) _).comp (algebraMap O _)
  have base : j ≫ e ≫ Space.π O N = Spec.map (CommRingCat.ofHom σ ≫ φ) := by
    rw [← Category.assoc, fac, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have smooth : SmoothOfRelativeDimension (0 + n) (j ≫ e ≫ Space.π O N) := inferInstance
  rw [zero_add, base, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)] at smooth
  obtain ⟨s, hs, std⟩ := smooth
  obtain ⟨t, ht, hy⟩ : ∃ t ∈ s, t ∉ y.asIdeal := by
    by_contra! h
    exact y.2.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  let B := Localization.Away t
  let ψ : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) O) (MvPolynomial.X i) →+* B := (algebraMap C B).comp φ.hom
  letI : Algebra O B := (ψ.comp σ).toAlgebra
  have one : ψ (ratio i i) = 1 := by rw [ratio_self, map_one]
  have gen : ∀ c : C, ∃ F : MvPolynomial (Fin (N + 1)) O, MvPolynomial.aeval (fun l => ψ (ratio i l)) F = algebraMap C B c := by
    intro c
    obtain ⟨a, rfl⟩ := surj c
    obtain ⟨F, rfl⟩ := exists_eval₂_ratio i a
    exact ⟨F, (MvPolynomial.eval₂_comp_left ψ σ (ratio i) F).symm⟩
  refine ⟨B, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ j, fun l => ψ (ratio i l), ?_,
    inferInstance, ?_, std t ht, ⟨i, ψ, ?_, ?_, fun l => ?_⟩, ⟨i, one⟩, span_D _ fun b => ?_⟩
  · obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap C B)) := by
      rw [PrimeSpectrum.localization_away_comap_range B t]
      exact hy
    exact ⟨z, (Scheme.Hom.comp_apply _ _ _).trans (congrArg j hz)⟩
  · rw [Category.assoc, base, ← Spec.map_comp]
    rfl
  · rw [Category.assoc, fac, ← Category.assoc, ← Spec.map_comp]
    rfl
  · change IsUnit (ψ (ratio i i))
    rw [one]
    exact isUnit_one
  · change ψ (ratio i l) * ψ (ratio i i) = ψ (ratio i l)
    rw [one, mul_one]
  · obtain ⟨⟨c, d⟩, h⟩ := IsLocalization.surj (Submonoid.powers t) b
    obtain ⟨F, hF⟩ := gen c
    obtain ⟨G, hG⟩ := gen d
    refine ⟨F, G, ?_, ?_⟩
    · rw [hG]
      exact IsLocalization.map_units B d
    · rw [hG, hF, mul_comm]
      exact h

end CoordinateChartCover

theorem exists_charts {O : Type} [CommRing O] {N n : ℕ} {X : Scheme.{0}} (e : X ⟶ Space O N) [IsClosedImmersion e]
    [SmoothOfRelativeDimension n (e ≫ Space.π O N)] :
    ∃ (I : Type) (_ : Finite I) (B : I → Type) (_ : ∀ s, CommRing (B s)) (_ : ∀ s, Algebra O (B s)) (j : ∀ s, Spec (.of (B s)) ⟶ X)
      (u : ∀ s, Fin (N + 1) → B s), (∀ x, ∃ s, x ∈ Set.range (j s)) ∧ ∀ s, IsOpenImmersion (j s) ∧
        j s ≫ e ≫ Space.π O N = Spec.map (CommRingCat.ofHom (algebraMap O (B s))) ∧
        Algebra.IsStandardSmoothOfRelativeDimension n O (B s) ∧ HasCoords (B := .of (B s)) (j s ≫ e) (u s) ∧ (∃ i, u s i = 1) ∧
        Submodule.span (B s) (Set.range fun l => KaehlerDifferential.D O (B s) (u s l)) = ⊤ := by
  haveI := Space.isProper O N
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (e ≫ Space.π O N)
  choose B _ _ j u hx h using CoordinateChartCover.exists_chart (n := n) e
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (j x))
    (fun x => haveI := (h x).1; (j x).isOpenEmbedding.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, inferInstance, fun x => B x, inferInstance, inferInstance, fun x => j x, fun x => u x, fun x => ?_, fun x => h x⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
