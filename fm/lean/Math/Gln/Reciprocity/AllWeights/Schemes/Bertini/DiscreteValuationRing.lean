import Gln.Reciprocity.AllWeights.Schemes.Bertini.HyperplaneSection
import Gln.Reciprocity.AllWeights.Schemes.Bertini.CoordinateCharts
import Gln.Reciprocity.AllWeights.Schemes.Bertini.Chart

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace BertiniDVR

open TensorProduct

theorem chart {O R B : Type} [CommRing O] [CommRing R] [CommRing B] [Algebra O R] [Algebra O B] {N d : ℕ} {X : Scheme.{0}}
    {e : X ⟶ Space O N} {t : Fin (N + 1) → R} {X₁ Y : Scheme.{0}} {f₁ : X₁ ⟶ Spec (.of R)} {p : X₁ ⟶ X} {c : Y ⟶ X₁}
    (h : IsSection e (algebraMap O R) t f₁ p c) (j : Spec (.of B) ⟶ X) (hj : IsOpenImmersion j) {u : Fin (N + 1) → B}
    (base : j ≫ e ≫ Space.π O N = Spec.map (CommRingCat.ofHom (algebraMap O B))) (co : HasCoords (B := .of B) (j ≫ e) u)
    (smooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap R ((R ⊗[O] B) ⧸ Ideal.span {∑ l, t l ⊗ₜ[O] u l}))) :
    ∃ (Z : Scheme.{0}) (g' : Z ⟶ Y), IsOpenImmersion g' ∧ SmoothOfRelativeDimension d (g' ≫ c ≫ f₁) ∧
      ∀ y : Y, p (c y) ∈ Set.range j → ∃ z, g' z = y := by
  have T := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct O R B)).flip
  rw [← base] at T
  obtain ⟨g, hp, hf⟩ : ∃ g : Spec (.of (R ⊗[O] B)) ⟶ X₁,
      g ≫ p = Spec.map (CommRingCat.ofHom (S := R ⊗[O] B) Algebra.TensorProduct.includeRight.toRingHom) ≫ j ∧
      g ≫ f₁ = Spec.map (CommRingCat.ofHom (S := R ⊗[O] B) Algebra.TensorProduct.includeLeftRingHom) :=
    ⟨h.square.lift _ _ (by rw [Category.assoc]; exact T.w), h.square.lift_fst _ _ _, h.square.lift_snd _ _ _⟩
  have sq : IsPullback (Spec.map (CommRingCat.ofHom (S := R ⊗[O] B) Algebra.TensorProduct.includeRight.toRingHom)) g j p :=
    IsPullback.of_bot (by rw [hf]; exact T) hp.symm h.square
  have hg : IsOpenImmersion g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq hj
  have co' : HasCoords (B := .of (R ⊗[O] B)) (g ≫ p ≫ e) (fun l => (1 : R) ⊗ₜ[O] u l) := by
    rw [← Category.assoc, hp, Category.assoc]
    exact co.comp (CommRingCat.ofHom (S := R ⊗[O] B) Algebra.TensorProduct.includeRight.toRingHom)
  obtain ⟨g', sq'⟩ := h.cut (R ⊗[O] B) _ g _ co' hf
  have sum : ∑ l, t l ⊗ₜ[O] u l =
      ∑ l, (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] B) (t l) * (1 : R) ⊗ₜ[O] u l := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [sum] at smooth
  refine ⟨_, g', MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq'.flip hg, ?_, ?_⟩
  · rw [← Category.assoc, sq'.w, Category.assoc, hf, ← Spec.map_comp,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
    exact smooth
  · rintro y ⟨b, hb⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback sq b (c y) hb
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq' y w hw.symm
    exact ⟨z, hz⟩

end BertiniDVR

theorem exists_bertini {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N d : ℕ} {X : Scheme.{0}} (e : X ⟶ Space O N)
    [IsClosedImmersion e] [SmoothOfRelativeDimension (d + 1) (e ≫ Space.π O N)] :
    ∃ Δ : MvPolynomial (Fin (N + 1)) O, Δ.map (IsLocalRing.residue O) ≠ 0 ∧
      ∀ {R : Type} [CommRing R] {ψ : O →+* R} {t : Fin (N + 1) → R}, IsUnit (Δ.eval₂ ψ t) →
        ∀ {X₁ Y : Scheme.{0}} {f₁ : X₁ ⟶ Spec (.of R)} {p : X₁ ⟶ X} {c : Y ⟶ X₁}, IsSection e ψ t f₁ p c → IsVariety d (c ≫ f₁) := by
  obtain ⟨I, _, B, _, _, j, u, cover, H⟩ := exists_charts (n := d + 1) e
  have := Fintype.ofFinite I
  have disc := fun s => by
    obtain ⟨-, -, _, -, one, span⟩ := H s
    exact exists_discriminant (O := O) (d := d) one.choose_spec span
  choose D ne hD using disc
  refine ⟨∏ s, D s, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun s _ => ne s
  intro R _ ψ t unit X₁ Y f₁ p c h
  let := ψ.toAlgebra
  have unit' : ∀ s, IsUnit (MvPolynomial.aeval t (D s)) := fun s =>
    isUnit_of_dvd_unit (map_dvd (MvPolynomial.aeval t) (Finset.dvd_prod_of_mem D (Finset.mem_univ s))) unit
  have ch := fun s => BertiniDVR.chart (d := d) h (j s) (H s).1 (H s).2.1 (H s).2.2.2.1 (hD s R t (unit' s))
  choose Z g' op sm cov using ch
  have hX : IsVariety (d + 1) (e ≫ Space.π O N) := ⟨inferInstance, N, e, inferInstance, rfl⟩
  obtain ⟨-, n, e₁, he₁, eq⟩ := hX.baseChange h.square
  have := h.ample.1
  refine ⟨?_, n, c ≫ e₁, inferInstance, by rw [Category.assoc, eq]⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} d)
    (Scheme.Cover.mkOfCovers I Z g' (fun y => ?_) op) sm
  obtain ⟨s, hs⟩ := cover (p (c y))
  exact ⟨s, cov s y hs⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
