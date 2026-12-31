import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace LinearFormHyperplane

attribute [local instance] MvPolynomial.gradedAlgebra

theorem mem_range_iff {X Y X' Y' : Scheme.{0}} {c : Y ⟶ X} {c' : Y' ⟶ X'} {q : Y' ⟶ Y} {p : X' ⟶ X}
    (square : IsPullback q c' c p) (x : X') : x ∈ Set.range c' ↔ p x ∈ Set.range c := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨q y, by rw [← Scheme.Hom.comp_apply, square.w, Scheme.Hom.comp_apply]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback square y x hy
    exact ⟨z, hz⟩

variable {R : Type} [CommRing R] {N : ℕ}

theorem exists_graph (t : Fin (N + 1) → R) : ∃ μ : Space R N ⟶ Space R (N + 1),
    ∀ (B : CommRingCat.{0}) (ρ : CommRingCat.of R ⟶ B) (g : Spec B ⟶ Space R N) (a : Fin (N + 1) → B), HasCoords g a →
      g ≫ Space.π R N = Spec.map ρ →
        HasCoords (g ≫ μ) (Fin.cons (∑ l, ρ.hom (t l) * a l) a : Fin (N + 1 + 1) → B) ∧ (g ≫ μ) ≫ Space.π R (N + 1) = Spec.map ρ := by
  have ex : ∀ (B : CommRingCat.{0}) (ρ : CommRingCat.of R ⟶ B) (g : Spec B ⟶ Space R N) (a : Fin (N + 1) → B), HasCoords g a →
      ∃ h : Spec B ⟶ Space R (N + 1), HasCoords h (Fin.cons (∑ l, ρ.hom (t l) * a l) a : Fin (N + 1 + 1) → B) ∧
        h ≫ Space.π R (N + 1) = Spec.map ρ := by
    intro B ρ g a ha
    obtain ⟨i, hi⟩ := ha.unit
    exact exists_of_coords (Spec.map ρ) (i := i.succ) (by simpa using hi)
  obtain ⟨μ, hμ⟩ := exists_glue (X := Space R N) (Y := Space R (N + 1))
    (fun B g h => ∃ (ρ : CommRingCat.of R ⟶ B) (a : Fin (N + 1) → B), HasCoords g a ∧ g ≫ Space.π R N = Spec.map ρ ∧
      HasCoords h (Fin.cons (∑ l, ρ.hom (t l) * a l) a : Fin (N + 1 + 1) → B) ∧ h ≫ Space.π R (N + 1) = Spec.map ρ)
    (by
      rintro B C φ g h ⟨ρ, a, ha, hg, hb, hh⟩
      refine ⟨ρ ≫ φ, fun l => φ.hom (a l), ha.comp φ, by rw [Category.assoc, hg, Spec.map_comp], ?_,
        by rw [Category.assoc, hh, Spec.map_comp]⟩
      have e : (Fin.cons (∑ l, (ρ ≫ φ).hom (t l) * φ.hom (a l)) (fun l => φ.hom (a l)) : Fin (N + 1 + 1) → C) =
          fun l => φ.hom ((Fin.cons (∑ l, ρ.hom (t l) * a l) a : Fin (N + 1 + 1) → B) l) := by
        funext l
        refine Fin.cases ?_ (fun l => ?_) l <;> simp [map_sum]
      rw [e]
      exact hb.comp φ)
    (by
      rintro B g h h' ⟨ρ, a, ha, hg, hb, hh⟩ ⟨ρ', a', ha', hg', hb', hh'⟩
      obtain rfl : ρ = ρ' := Spec.map_injective (hg.symm.trans hg')
      obtain ⟨u, hu, hua⟩ := ha.exists_unit ha'
      refine (hb.scale hu).ext ?_ (hh.trans hh'.symm)
      have e : (fun l => u * (Fin.cons (∑ l, ρ.hom (t l) * a l) a : Fin (N + 1 + 1) → B) l) =
          (Fin.cons (∑ l, ρ.hom (t l) * a' l) a' : Fin (N + 1 + 1) → B) := by
        funext l
        refine Fin.cases ?_ (fun l => ?_) l
        · simp only [Fin.cons_zero, hua, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        · simp [hua]
      rw [e]
      exact hb')
    (by
      intro x
      obtain ⟨B, j, a, hj, hx, ha⟩ := exists_coords_near (𝟙 (Space R N)) x
      rw [Category.comp_id] at ha
      obtain ⟨ρ, hρ⟩ := Spec.map_surjective (j ≫ Space.π R N)
      obtain ⟨h, hb, hh⟩ := ex B ρ j a ha
      exact ⟨B, j, h, hj, hx, ρ, a, ha, hρ.symm, hb, hh⟩)
  refine ⟨μ, fun B ρ g a ha hg => ?_⟩
  obtain ⟨h, hb, hh⟩ := ex B ρ g a ha
  rw [hμ B g h ⟨ρ, a, ha, hg, hb, hh⟩]
  exact ⟨hb, hh⟩

theorem exists_pair (t : Fin (N + 1) → R) : ∃ μ ν : Space R N ⟶ Space R (N + 1),
    ∀ (B : CommRingCat.{0}) (ρ : CommRingCat.of R ⟶ B) (g : Spec B ⟶ Space R N) (a : Fin (N + 1) → B), HasCoords g a →
      g ≫ Space.π R N = Spec.map ρ → (g ≫ μ = g ≫ ν ↔ ∑ l, ρ.hom (t l) * a l = 0) := by
  obtain ⟨μ, hμ⟩ := exists_graph (fun _ : Fin (N + 1) => (0 : R))
  obtain ⟨ν, hν⟩ := exists_graph t
  refine ⟨μ, ν, fun B ρ g a ha hg => ?_⟩
  obtain ⟨h1, h2⟩ := hμ B ρ g a ha hg
  obtain ⟨h3, h4⟩ := hν B ρ g a ha hg
  simp only [map_zero, zero_mul, Finset.sum_const_zero] at h1
  constructor
  · intro e
    rw [← e] at h3
    obtain ⟨u, -, hu⟩ := h1.exists_unit h3
    simpa using hu 0
  · intro e
    rw [e] at h3
    exact h1.ext h3 (h2.trans h4.symm)

theorem isPullback_equalizer {X Y : Scheme.{0}} (μ ν : X ⟶ Y) [IsClosedImmersion (equalizer.ι μ ν)] {B : Type} [CommRing B]
    (g : Spec (.of B) ⟶ X) (b : B)
    (hb : ∀ (C : CommRingCat.{0}) (φ : CommRingCat.of B ⟶ C), (Spec.map φ ≫ g) ≫ μ = (Spec.map φ ≫ g) ≫ ν ↔ φ.hom b = 0) :
    ∃ g' : Spec (.of (B ⧸ Ideal.span {b})) ⟶ equalizer μ ν,
      IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) (equalizer.ι μ ν) g := by
  have h0 := (hb (.of (B ⧸ Ideal.span {b})) (CommRingCat.ofHom (Ideal.Quotient.mk _))).2
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self b))
  haveI : IsAffine (pullback (equalizer.ι μ ν) g) := isAffine_of_isAffineHom (pullback.snd _ _)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((pullback (equalizer.ι μ ν) g).isoSpec.inv ≫ pullback.snd (equalizer.ι μ ν) g)
  have h1 : φ.hom b = 0 := by
    refine (hb _ φ).1 ?_
    have e : pullback.snd (equalizer.ι μ ν) g ≫ g ≫ μ = pullback.snd (equalizer.ι μ ν) g ≫ g ≫ ν := by
      rw [← pullback.condition_assoc, ← pullback.condition_assoc, equalizer.condition]
    simp only [hφ, Category.assoc, e]
  let ψ : CommRingCat.of (B ⧸ Ideal.span {b}) ⟶ Γ(pullback (equalizer.ι μ ν) g, ⊤) :=
    CommRingCat.ofHom (Ideal.Quotient.lift _ φ.hom fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, h1, mul_zero])
  have h2 : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})) ≫ ψ = φ := by
    ext x
    rfl
  have h3 : ((pullback (equalizer.ι μ ν) g).isoSpec.hom ≫ Spec.map ψ) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) = pullback.snd (equalizer.ι μ ν) g := by
    rw [Category.assoc, ← Spec.map_comp, h2, hφ, Iso.hom_inv_id_assoc]
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨equalizer.lift _ h0, ⟨equalizer.lift_ι _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.fst s.snd s.condition ≫ (pullback (equalizer.ι μ ν) g).isoSpec.hom ≫ Spec.map ψ) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← cancel_mono (equalizer.ι μ ν), Category.assoc, equalizer.lift_ι, Category.assoc, ← Category.assoc _ _ g, h3,
      pullback.lift_snd_assoc, s.condition]
  · intro s
    rw [Category.assoc, h3, pullback.lift_snd]
  · intro s m _ hm
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))), hm, Category.assoc, h3, pullback.lift_snd]

theorem exists_hyperplane (t : Fin (N + 1) → R) : ∃ (H : Scheme.{0}) (c : H ⟶ Space R N), IsAmpleSection c ∧
    ∀ (B : Type) [CommRing B] (ρ : R →+* B) (g : Spec (.of B) ⟶ Space R N) (a : Fin (N + 1) → B), HasCoords (B := .of B) g a →
      g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ) → ∃ g' : Spec (.of (B ⧸ Ideal.span {∑ l, ρ (t l) * a l})) ⟶ H,
        IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) c g := by
  obtain ⟨μ, ν, h⟩ := exists_pair t
  have key : ∀ (B : Type) [CommRing B] (ρ : R →+* B) (g : Spec (.of B) ⟶ Space R N) (a : Fin (N + 1) → B),
      HasCoords (B := .of B) g a → g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ) →
      ∃ g' : Spec (.of (B ⧸ Ideal.span {∑ l, ρ (t l) * a l})) ⟶ equalizer μ ν,
        IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) (equalizer.ι μ ν) g := by
    intro B _ ρ g a ha hg
    refine isPullback_equalizer μ ν g _ fun C φ => ?_
    rw [h C (CommRingCat.ofHom ρ ≫ φ) (Spec.map φ ≫ g) _ (ha.comp φ) (by rw [Category.assoc, hg, Spec.map_comp])]
    simp [map_sum]
  have form : (∑ l, MvPolynomial.C (t l) * MvPolynomial.X l : MvPolynomial (Fin (N + 1)) R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => (MvPolynomial.isHomogeneous_X R l).C_mul _
  refine ⟨equalizer μ ν, equalizer.ι μ ν, ⟨inferInstance, Proj.basicOpen _ (∑ l, MvPolynomial.C (t l) * MvPolynomial.X l),
    Proj.isAffineOpen_basicOpen _ _ form one_pos, ?_⟩, key⟩
  ext x
  obtain ⟨B, j, a, hj, ⟨z, rfl⟩, ha⟩ := exists_coords_near (𝟙 (Space R N)) x
  rw [Category.comp_id] at ha
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (j ≫ Space.π R N)
  obtain ⟨g', hg'⟩ := key B ρ.hom j a ha hρ.symm
  have h1 := ha.mem_basicOpen (ρ := ρ.hom) hρ.symm form one_pos z
  have h2 := mem_range_iff hg' z
  have h3 : z ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {∑ l, ρ.hom (t l) * a l}))) ↔
      ∑ l, ρ.hom (t l) * a l ∈ z.asIdeal := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
    exact Set.singleton_subset_iff
  have h4 : (∑ l, MvPolynomial.C (t l) * MvPolynomial.X l : MvPolynomial (Fin (N + 1)) R).eval₂ ρ.hom a = ∑ l, ρ.hom (t l) * a l := by
    simp [MvPolynomial.eval₂_sum]
  rw [h4] at h1
  exact h1.trans (not_congr (h3.symm.trans h2))

end LinearFormHyperplane

theorem exists_hyperplane {R : Type} [CommRing R] {N : ℕ} (t : Fin (N + 1) → R) : ∃ (H : Scheme.{0}) (c : H ⟶ Space R N), IsAmpleSection c ∧
    ∀ (B : Type) [CommRing B] (ρ : R →+* B) (g : Spec (.of B) ⟶ Space R N) (a : Fin (N + 1) → B), HasCoords (B := .of B) g a →
      g ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ) → ∃ g' : Spec (.of (B ⧸ Ideal.span {∑ l, ρ (t l) * a l})) ⟶ H,
        IsPullback g' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))) c g :=
  LinearFormHyperplane.exists_hyperplane t

theorem IsAmpleSection.of_isPullback {X Y X' Y' : Scheme.{0}} {c : Y ⟶ X} (h : IsAmpleSection c) {c' : Y' ⟶ X'} {q : Y' ⟶ Y} {p : X' ⟶ X}
    [IsAffineHom p] (square : IsPullback q c' c p) : IsAmpleSection c' := by
  obtain ⟨hc, U, hU, e⟩ := h
  refine ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion) square hc, p ⁻¹ᵁ U, hU.preimage p, ?_⟩
  ext x
  rw [Set.mem_compl_iff, LinearFormHyperplane.mem_range_iff square, ← Set.mem_compl_iff, ← e]
  rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
