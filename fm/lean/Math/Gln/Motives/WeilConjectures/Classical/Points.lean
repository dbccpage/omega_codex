import Gln.Motives.WeilConjectures.Statement

open AlgebraicGeometry CategoryTheory Function MvPolynomial TensorProduct Algebra.TensorProduct

universe u
noncomputable section

variable {F : Type u} [CommRing F] {X : Over (Spec (.of F))} {A B E : Type u} [CommRing A]
  [CommRing B] [CommRing E] [Algebra F A] [Algebra F B] [Algebra F E] {σ τ : Type}

@[simp] theorem MvPolynomial.aeval_algHom_comp (ψ : A →ₐ[F] E) (v : σ → A) (f : MvPolynomial σ F) :
    aeval (ψ ∘ v) f = ψ (aeval v f) :=
  (comp_aeval_apply ..).symm

namespace Algebra

theorem Presentation.forall_aeval_relation (P : Presentation F A σ τ) {x : σ → E} :
    (∀ k, aeval x (P.relation k) = 0) ↔ ∃ φ : A →ₐ[F] E, φ ∘ P.val = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨φ, hφ⟩ k ↦ by simp [← hφ]⟩
  have ker_le : P.ker ≤ RingHom.ker (aeval x) := by
    rwa [← P.span_range_relation_eq_ker, Ideal.span_le, Set.range_subset_iff]
  exact ⟨_, funext fun k ↦ by
    simpa using AlgHom.liftOfSurjective_apply _ P.aeval_val_surjective _
      (P.ker_eq_ker_aeval_val.ge.trans ker_le) (.X k)⟩

theorem Generators.comp_val_injective (P : Generators F A σ) :
    Injective fun ψ : A →ₐ[F] E ↦ ψ ∘ P.val :=
  fun _ _ h ↦ AlgHom.ext fun s ↦ by simpa using congr(aeval $h (P.σ s))

variable (F A) in
theorem Etale.isReduced [IsDomain F] [Etale F A] : IsReduced A :=
  let K := FractionRing F
  have := FormallyUnramified.isReduced_of_field K (K ⊗[F] A)
  isReduced_of_injective _ (includeRight_injective (IsFractionRing.injective F K))

end Algebra

namespace Weil

open IsLocalization
variable {s : A}

@[simp] theorem liftAlgHom_comp {ψ : A →ₐ[F] E} (unit : IsUnit (ψ s)) :
    (Away.liftAlgHom s unit).comp (IsScalarTower.toAlgHom F A (Localization.Away s)) = ψ :=
  AlgHom.ext (by simp)

variable (F) in
theorem exists_clear [Finite σ] (e : σ → Localization.Away s) : ∃ (n : ℕ) (t : σ → A),
    ∀ ⦃E : Type u⦄ [Field E] [Algebra F E] (φ : A →ₐ[F] E) (ne : φ s ≠ 0) i,
      φ (t i) = φ s ^ n * Away.liftAlgHom s ne.isUnit (e i) := by
  obtain ⟨⟨_, n, rfl⟩, ht⟩ := exist_integer_multiples_of_finite (.powers s) e
  choose t ht using ht
  exact ⟨n, t, fun E _ _ φ ne i ↦ by
    simpa [Algebra.smul_def] using congr(Away.liftAlgHom s ne.isUnit $(ht i))⟩

variable (X A) in
abbrev Points : Type u := .mk (Spec.map <| CommRingCat.ofHom <| algebraMap F A) ⟶ X

variable (i : Points X A) [IsOpenImmersion i.left]

namespace Points

def map (φ : A →ₐ[F] E) (x : Points X A) : Points X E :=
  (algSpec (.of F)).map (CommAlgCat.ofHom φ).op ≫ x

@[simp]
theorem map_map (φ : A →ₐ[F] B) (ψ : B →ₐ[F] E) (x : Points X A) :
    (x.map φ).map ψ = x.map (ψ.comp φ) :=
  Over.OverMorphism.ext (Spec.map_comp_assoc ..).symm

theorem map_injective : Injective (i.map (E := E)) := by
  intro φ ψ same
  have := Over.mono_of_mono_left i
  have spec := (cancel_mono i).1 same
  exact congr($(algSpec.fullyFaithful.map_injective spec).unop.hom)

theorem exists_map_eq {x : Points X E} (inside : ⊤ ≤ x.left ⁻¹ᵁ i.left.opensRange) :
    ∃ φ, i.map φ = x := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    (IsOpenImmersion.lift i.left x.left (Set.range_subset_iff.2 fun _ ↦ inside trivial))
  have fac : Spec.map φ ≫ i.left = x.left := hφ ▸ IsOpenImmersion.lift_fac ..
  have linear : CommRingCat.ofHom (algebraMap F A) ≫ φ = CommRingCat.ofHom (algebraMap F E) :=
    Spec.map_injective (by simpa using! fac =≫ X.hom)
  exact ⟨⟨φ.hom, fun c ↦ congr($linear c)⟩, Over.OverMorphism.ext fac⟩

end Points
open PrimeSpectrum

variable (X) in
structure Chart (d : ℕ) where
  A : CommAlgCat F
  [free : Algebra (MvPolynomial (Fin d) F) A]
  [tower : IsScalarTower F (MvPolynomial (Fin d) F) A]
  etale : Algebra.IsStandardEtale (MvPolynomial (Fin d) F) A
  π : Points X A
  isOpen : IsOpenImmersion π.left
  nonempty : (Set.range π.left).Nonempty

attribute [instance] Chart.free Chart.tower Chart.etale Chart.isOpen

def Chart.P {d : ℕ} (U : Chart X d) :
    Algebra.SubmersivePresentation F U.A (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Empty) :=
  U.etale.1.some.toSubmersivePresentation.comp {
    toGenerators := .mvPolynomial ..
    relation := nofun
    span_range_relation_eq_ker := by simp [Algebra.Generators.ker_mvPolynomial]
    map := nofun
    map_inj := nofun
    jacobian_isUnit := by simp [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det] }

variable (d : ℕ) [SmoothOfRelativeDimension d X.hom]

theorem exists_chart {p : X.left} {W} (hW : W ∈ nhds p) :
    ∃ U : Chart X d, .range U.π.left ∈ nhds p ∧ .range U.π.left ⊆ W := by
  obtain ⟨A, i, _, ⟨q, rfl⟩, le⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := .interior W) (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ X.hom)
  have smooth : SmoothOfRelativeDimension d (Spec.map φ) :=
    hφ ▸ HasRingHomProperty.comp_of_isOpenImmersion _ i _ ‹_›
  have span_eq := (HasRingHomProperty.Spec_iff.1 smooth).span_eq_top
  obtain ⟨s, standard, ne⟩ :=
    Set.not_subset.1 (mt Ideal.span_le.2 (span_eq ▸ q.2.ne_top.lt_top.not_ge))
  obtain ⟨r, rfl⟩ := (localization_away_comap_range (Localization.Away s) s).ge ne
  algebraize [φ.hom]
  obtain ⟨g, g_etale⟩ := ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).1
    standard).exists_etale_mvPolynomial
  algebraize [g.toRingHom]
  obtain ⟨t, ht, etale⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := MvPolynomial (Fin d) F) r.asIdeal
  obtain ⟨𝔭, rfl⟩ := (localization_away_comap_range (Localization.Away t) t).ge ht
  let j := Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away t))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) ≫ i
  exact ⟨⟨.of F (Localization.Away t), etale,
      Over.homMk j (by simp [j, ← hφ, ← Spec.map_comp]; rfl), .comp .., _, 𝔭, rfl⟩,
    j.opensRange.2.mem_nhds ⟨𝔭, rfl⟩, Set.range_subset_iff.2 fun _ ↦ interior_subset (le ⟨_, rfl⟩)⟩

variable (X) in
theorem exists_finite_charts [QuasiCompact X.hom] : ∃ (N : ℕ) (U : Fin N → Chart X d),
    ∀ {E : Type u} [CommRing E] [IsLocalRing E] [Algebra F E] (x : Points X E),
      ∃ a φ, (U a).π.map φ = x := by
  choose U mem _ using fun p : X.left ↦ exists_chart d (nhds p).univ_sets
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨t, cover⟩ := finite_cover_nhds mem
  refine ⟨_, U ∘ t.toList.get, fun x ↦ ?_⟩
  obtain ⟨p, hp, inside⟩ := Set.iUnion₂_eq_univ_iff.1 cover (x.left (IsLocalRing.closedPoint _))
  obtain ⟨a, rfl⟩ := List.get_of_mem (Finset.mem_toList.2 hp)
  exact ⟨a, Points.exists_map_eq _ (Scheme.preimage_eq_top_of_closedPoint_mem _ inside).ge⟩

attribute [local instance] gradedAlgebra in
theorem IsProjective.isProper (h : IsProjective X) : IsProper X.hom := by
  obtain ⟨N, ι, _, hι⟩ := h
  let 𝒜₀ := homogeneousSubmodule (Fin (N + 1)) F 0
  have : Algebra.FiniteType 𝒜₀ (MvPolynomial (Fin (N + 1)) F) :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap F 𝒜₀)
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (algebraMap F 𝒜₀))
    fun p ↦ by simpa [𝒜₀, Subtype.ext_iff] using p.2
  exact hι ▸ inferInstance

end Weil
