import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties TopologicalSpace
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Projection

theorem exists_open {Z P : Scheme.{0}} [IrreducibleSpace P] (φ : Z ⟶ P) [IsFinite φ]
    (h : ∀ x : Z, ∃ η, η ⤳ x ∧ ∃ O : Z.Opens, η ∈ O ∧ Etale (O.ι ≫ φ)) :
    ∃ V : P.Opens, Nonempty V ∧ Etale (φ ∣_ V) ∧ Dense ((φ ⁻¹ᵁ V : Z.Opens) : Set Z) := by
  let E : Z.Opens := ⨆ O : {O : Z.Opens // Etale (O.ι ≫ φ)}, O.1
  let V : P.Opens := ⟨(φ '' (E : Set Z)ᶜ)ᶜ, (φ.isClosedMap _ E.isOpen.isClosed_compl).isOpen_compl⟩
  have gen : genericPoint P ∈ V := by
    rintro ⟨x, hx, e⟩
    obtain ⟨η, sp, O, hO, et⟩ := h x
    have e' : φ η = genericPoint P :=
      (Specializes.antisymm (e ▸ sp.map φ.continuous) (genericPoint_specializes _)).eq
    have := (φ.isDiscrete_preimage_singleton (genericPoint P)).to_subtype
    have sp' : (⟨η, e'⟩ : φ ⁻¹' {genericPoint P}) ⤳ ⟨x, e⟩ := (subtype_specializes_iff _ _).mpr sp
    obtain rfl : η = x := congrArg Subtype.val sp'.eq
    exact hx (Opens.mem_iSup.mpr ⟨⟨O, et⟩, hO⟩)
  refine ⟨V, ⟨⟨_, gen⟩⟩, ?_, ?_⟩
  · have : Etale (φ ∣_ V ≫ V.ι) := by
      rw [morphismRestrict_ι]
      have : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
      refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale)
        (fun O : {O : Z.Opens // Etale (O.ι ≫ φ)} => (φ ⁻¹ᵁ V).ι ⁻¹ᵁ O.1) (top_le_iff.mp fun x _ => ?_) fun O => ?_
      · have : x.1 ∈ E := by
          by_contra no
          exact x.2 ⟨x.1, no, rfl⟩
        obtain ⟨O, hO⟩ := Opens.mem_iSup.mp this
        exact Opens.mem_iSup.mpr ⟨O, hO⟩
      · have := O.2
        rw [← morphismRestrict_ι_assoc]
        infer_instance
    exact Etale.of_comp _ V.ι
  · rw [dense_iff_inter_open]
    rintro A hA ⟨x, hx⟩
    obtain ⟨η, sp, O, hO, et⟩ := h x
    have op := (O.ι ≫ φ).isOpenMap _ (hA.preimage O.ι.continuous)
    obtain ⟨y, hy, e⟩ := (genericPoint_specializes ((O.ι ≫ φ) ⟨η, hO⟩)).mem_open op ⟨⟨η, hO⟩, sp.mem_open hA hx, rfl⟩
    refine ⟨O.ι y, hy, ?_⟩
    change φ (O.ι y) ∈ V
    rw [← Scheme.Hom.comp_apply, e]
    exact gen

theorem exists_finite {Z : Scheme.{0}} [NoetherianSpace Z] (U : Z.Opens) (hU : Dense (U : Set Z)) :
    ∃ S : Set U.toScheme, S.Finite ∧ ∀ x : Z, ∃ η ∈ S, U.ι η ⤳ x := by
  have : NoetherianSpace U.toScheme := U.ι.isEmbedding.isInducing.noetherianSpace
  have fin : (genericPoints U.toScheme).Finite := genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  refine ⟨_, fin, fun x => ?_⟩
  have dr : DenseRange U.ι := by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hU
  have := dr.dense_image U.ι.continuous (dense_iff_closure_eq.mpr genericPoints.closure) x
  rw [Set.image_eq_iUnion, fin.closure_biUnion] at this
  obtain ⟨η, hη, h⟩ := Set.mem_iUnion₂.mp this
  exact ⟨η, hη, specializes_iff_mem_closure.mpr h⟩

theorem dual_eq {L : Type} [Field L] (z z' : PrimeSpectrum (DualNumber L)) : z = z' := by
  have h : ∀ (z : PrimeSpectrum (DualNumber L)) (a : DualNumber L), a ∈ z.asIdeal ↔ a.fst = 0 := fun z a => by
    constructor
    · intro h
      by_contra ne
      exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 _ ne)))
    · intro h
      have : a * a = 0 := by
        ext <;> simp [h]
      exact (z.2.mem_or_mem (this ▸ z.asIdeal.zero_mem)).elim id id
  ext a
  rw [h, h]

theorem exists_span {K B L : Type} [CommRing K] [CommRing B] [Algebra K B] [Field L] {d n : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d K B] (x : B →+* L) (u : Fin (n + 1) → B) :
    ∃ W : Submodule L (Fin (n + 1) → L), Module.finrank L W ≤ d + 1 ∧ (fun l => x (u l)) ∈ W ∧
      ∀ y : B →+* DualNumber L, (∀ b, (y b).fst = x b) → (∀ r, (y (algebraMap K B r)).snd = 0) → (fun l => (y (u l)).snd) ∈ W := by
  have : Nontrivial B := x.domain_nontrivial
  have : Algebra.IsStandardSmooth K B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have hr : Module.finrank B (KaehlerDifferential K B) = d :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)
  let b := Module.finBasisOfFinrankEq B (KaehlerDifferential K B) hr
  let v : Option (Fin d) → Fin (n + 1) → L := fun j l => x (j.elim (u l) fun j => b.repr (KaehlerDifferential.D K B (u l)) j)
  refine ⟨Submodule.span L (Set.range v), (finrank_range_le_card v).trans (by simp), Submodule.subset_span ⟨none, rfl⟩, fun y fst snd => ?_⟩
  let _ : Algebra B L := x.toAlgebra
  let _ : Algebra K L := (x.comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have mul : ∀ p q : B, (y (p * q)).snd = x p * (y q).snd + x q * (y p).snd := fun p q => by
    rw [map_mul, DualNumber.snd_mul, fst, fst, mul_comm (x q)]
  let δ : Derivation K B L := Derivation.mk'
    { toFun := fun p => (y p).snd
      map_add' := fun p q => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r p => by
        rw [Algebra.smul_def, mul, snd, mul_zero, add_zero]
        rfl } mul
  have e : (fun l => (y (u l)).snd) = ∑ j, δ.liftKaehlerDifferential (b j) • v (some j) := by
    funext l
    have : (y (u l)).snd = δ.liftKaehlerDifferential (KaehlerDifferential.D K B (u l)) := (δ.liftKaehlerDifferential_comp_D (u l)).symm
    rw [this, ← b.sum_repr (KaehlerDifferential.D K B (u l)), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {K : Type} [CommRing K] {d n : ℕ}

theorem exists_chart {X : Scheme.{0}} (e : X ⟶ Space K n) [SmoothOfRelativeDimension d (e ≫ Space.π K n)] (x : X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (j : Sp B ⟶ X) (u : Fin (n + 1) → B), x ∈ Set.range j ∧ IsOpenImmersion j ∧
      j ≫ e ≫ Space.π K n = spectrumMap₂ (algebraMap K B) ∧ Algebra.IsStandardSmoothOfRelativeDimension d K B ∧ HasCoords (B := .of B) (j ≫ e) u := by
  obtain ⟨C, j, a, hj, ⟨y, rfl⟩, ha⟩ := exists_coords_near e x
  obtain ⟨σ, base⟩ := Spec.map_surjective (j ≫ e ≫ Space.π K n)
  have smooth : SmoothOfRelativeDimension (0 + d) (j ≫ e ≫ Space.π K n) := inferInstance
  rw [zero_add, ← base, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)] at smooth
  obtain ⟨s, hs, std⟩ := smooth
  obtain ⟨t, ht, hy⟩ : ∃ t ∈ s, t ∉ y.asIdeal := by
    by_contra! h
    exact y.2.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  let B := Localization.Away t
  let _ : Algebra K B := ((algebraMap C B).comp σ.hom).toAlgebra
  refine ⟨B, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ j, _, ?_,
    inferInstance, ?_, std t ht, ha.comp (CommRingCat.ofHom (algebraMap C B))⟩
  · obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap C B)) := by
      rw [PrimeSpectrum.localization_away_comap_range B t]
      exact hy
    exact ⟨z, (Scheme.Hom.comp_apply _ _ _).trans (congrArg j hz)⟩
  · rw [Category.assoc, ← base, ← Spec.map_comp]
    rfl

structure Datum (K : Type) [CommRing K] (d n : ℕ) where
  L : Type
  [field : Field L]
  ρ : K →+* L
  W : Submodule L (Fin (n + 1) → L)
  rank : Module.finrank L W ≤ d + 1

attribute [instance] Datum.field

theorem exists_tangent {X Z : Scheme.{0}} (ι : X ⟶ Z) [IsOpenImmersion ι] (e : Z ⟶ Space K n)
    [SmoothOfRelativeDimension d ((ι ≫ e) ≫ Space.π K n)] (x : X) :
    ∃ (D : Datum K d n) (s : Sp D.L ⟶ X), x ∈ Set.range s ∧ (s ≫ ι) ≫ e ≫ Space.π K n = spectrumMap₂ D.ρ ∧
      ∀ y, IsVector (e ≫ Space.π K n) (s ≫ ι) y → ∃ c : Fin (n + 1) → DualNumber D.L, HasCoords (B := .of (DualNumber D.L)) (y ≫ e) c ∧
        (fun l => (c l).fst) ∈ D.W ∧ (fun l => (c l).snd) ∈ D.W := by
  obtain ⟨B, _, _, j, u, ⟨p, rfl⟩, hj, base, std, hu⟩ := exists_chart (d := d) (ι ≫ e) x
  let q : PrimeSpectrum B := p
  let L := q.asIdeal.ResidueField
  obtain ⟨W, rank, mem, hW⟩ := exists_span (K := K) (d := d) (algebraMap B L) u
  have base' : (j ≫ ι) ≫ e ≫ Space.π K n = spectrumMap₂ (algebraMap K B) := by simpa only [Category.assoc] using base
  refine ⟨⟨L, (algebraMap B L).comp (algebraMap K B), W, rank⟩, spectrumMap₂ (algebraMap B L) ≫ j, ⟨(⊥ : PrimeSpectrum L), ?_⟩, ?_, fun y hy => ?_⟩
  · refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg j (PrimeSpectrum.ext ?_))
    exact Ideal.ker_algebraMap_residueField q.asIdeal
  · rw [Category.assoc _ j, Category.assoc, base', ← Spec.map_comp]
    rfl
  · obtain ⟨h1, h2⟩ := hy
    have range : Set.range y ⊆ Set.range (j ≫ ι) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨o⟩ : Nonempty (Sp L) := ⟨(⊥ : PrimeSpectrum L)⟩
      rw [dual_eq z (spectrumMap₂ (TrivSqZeroExt.fstHom L L L).toRingHom o), ← Scheme.Hom.comp_apply, h1, Category.assoc,
        Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (j ≫ ι) y range)
    obtain rfl : Spec.map ψ ≫ j ≫ ι = y := by rw [hψ, IsOpenImmersion.lift_fac]
    rw [Category.assoc _ j, ← Category.assoc, cancel_mono, ← Spec.map_comp] at h1
    rw [Category.assoc _ j, Category.assoc, Category.assoc _ (j ≫ ι), base', ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h2
    have h1 : ∀ b, (ψ.hom b).fst = algebraMap B L b := fun b => congrArg (fun f => f.hom b) (Spec.map_injective h1)
    have h2 : ∀ r, ψ.hom (algebraMap K B r) = algebraMap L (DualNumber L) (algebraMap B L (algebraMap K B r)) :=
      fun b => congrArg (fun f => f.hom b) (Spec.map_injective h2)
    refine ⟨fun l => ψ.hom (u l), ?_, ?_, hW ψ.hom h1 fun r => ?_⟩
    · simpa only [Category.assoc] using hu.comp ψ
    · simpa only [h1] using mem
    · rw [h2]
      rfl

theorem vector_eq {Z : Scheme.{0}} {e : Z ⟶ Space K n} [Mono e] {M : Matrix (Fin (d + 1)) (Fin (n + 1)) K} {φ : Z ⟶ Space K d}
    (lin : IsLinearBy M e φ) {L : Type} [Field L] {ρ : K →+* L} {W : Submodule L (Fin (n + 1) → L)}
    (inj : ∀ w ∈ W, M.map ρ *ᵥ w = 0 → w = 0) {s : Sp L ⟶ Z} (base : s ≫ e ≫ Space.π K n = spectrumMap₂ ρ)
    (h : ∀ y, IsVector (e ≫ Space.π K n) s y → ∃ c : Fin (n + 1) → DualNumber L, HasCoords (B := .of (DualNumber L)) (y ≫ e) c ∧
      (fun l => (c l).fst) ∈ W ∧ (fun l => (c l).snd) ∈ W) (y) (hy : IsVector φ s y) : y = spectrumMap₂ (algebraMap L (DualNumber L)) ≫ s := by
  have h2 : y ≫ e ≫ Space.π K n = spectrumMap₂ (algebraMap L (DualNumber L)) ≫ s ≫ e ≫ Space.π K n := by
    rw [← lin.1, ← Category.assoc, hy.2, Category.assoc, Category.assoc]
  obtain ⟨c, hc, fst, snd⟩ := h y ⟨hy.1, h2⟩
  have ha : HasCoords (B := .of L) (s ≫ e) fun l => (c l).fst := by
    rw [← hy.1, Category.assoc]
    exact hc.comp (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom)
  have p1 := (lin.2 L ρ s _ base ha).comp (CommRingCat.ofHom (algebraMap L (DualNumber L)))
  have p2 := lin.2 (DualNumber L) ((algebraMap L _).comp ρ) y c (by rw [h2, base, ← Spec.map_comp]; rfl) hc
  rw [hy.2] at p2
  obtain ⟨t, -, ht⟩ := p1.exists_unit p2
  have ht : ∀ l, (M.map ((algebraMap L (DualNumber L)).comp ρ) *ᵥ c) l = (t : DualNumber L) * TrivSqZeroExt.inl ((M.map ρ *ᵥ fun l => (c l).fst) l) := ht
  have zero := inj _ (W.sub_mem snd (W.smul_mem (TrivSqZeroExt.snd t) fst)) (by
    rw [mulVec_sub, mulVec_smul, sub_eq_zero]
    funext l
    have := congrArg TrivSqZeroExt.snd (ht l)
    simpa [mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl] using this)
  have unit : IsUnit (1 + TrivSqZeroExt.inr (TrivSqZeroExt.snd t) : DualNumber L) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simp)
  have p3 := (ha.comp (CommRingCat.ofHom (algebraMap L (DualNumber L)))).scale unit
  rw [← cancel_mono e, Category.assoc]
  refine hc.ext ?_ (by simpa only [Category.assoc] using h2)
  have : c = fun l => (1 + TrivSqZeroExt.inr (TrivSqZeroExt.snd t) : DualNumber L) * TrivSqZeroExt.inl (c l).fst := by
    funext l
    have := sub_eq_zero.mp (congrFun zero l)
    ext
    · simp
    · simpa [mul_comm] using this
  rw [this]
  exact p3

end Projection

open Projection

theorem st_projection (maps : St_maps) (etale : St_etale) (dim : St_dimension) (forms : St_forms) : St_projection := by
  intro K _ _ d n Z e _ pure W rank
  obtain ⟨U, dense, smooth⟩ := pure.2
  have := Space.isProper K n
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (e ≫ Space.π K n)
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian (e ≫ Space.π K n) }
  have : IsIntegral (Space K d) := DeRhamComparison.integral_proj K d
  obtain ⟨S, fin, hS⟩ := exists_finite U dense
  have := fin.to_subtype
  have : SmoothOfRelativeDimension d ((U.ι ≫ e) ≫ Space.π K n) := by rwa [Category.assoc]
  choose D s mem base tan using exists_tangent (d := d) U.ι e
  let F : Option S → Datum K d n := fun i => i.elim ⟨K, RingHom.id K, W, rank⟩ fun η => D η.1
  obtain ⟨M, inj, ne⟩ := forms K d n Z e (dim K d Z _ pure) (Option S) (fun i => (F i).L) (fun i => (F i).ρ) (fun i => (F i).W) fun i => (F i).rank
  obtain ⟨O, -, -, hO, all⟩ := (maps K).1 Z n d M e
  obtain ⟨φ, lin, finite⟩ := all (top_le_iff.mp fun x _ => by
    let p : Sp (Z.residueField x) ⟶ Z := Z.fromSpecResidueField x
    obtain ⟨τ, hτ⟩ := HomogeneousCoordinates.exists_base (p ≫ e ≫ Space.π K n)
    obtain ⟨a, ha⟩ := exists_coords_field (p ≫ e)
    exact (hO _ τ p a hτ ha).mpr (ne _ τ p a hτ ha) ((Z.range_fromSpecResidueField x).ge rfl))
  have := finite inferInstance
  obtain ⟨V, h1, h2, h3⟩ := exists_open φ fun x => by
    obtain ⟨η, hη, sp⟩ := hS x
    obtain ⟨O, hO, et⟩ := etale K d Z φ U (by rwa [lin.1]) _ (s η ≫ U.ι) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (s η z).2) (vector_eq lin (inj (some ⟨η, hη⟩)) (base η) (tan η))
    obtain ⟨z, hz⟩ := mem η
    exact ⟨_, sp, O, hO ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩, et⟩
  exact ⟨M, φ, V, lin, this, h1, h2, h3, inj none⟩

end MainClauses.ArithmeticGeometry.Chow
