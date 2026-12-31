import Gln.Results.Clauses.Motives.ChowGeometry.KrullDimension

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace

namespace MainClauses.ArithmeticGeometry.Chow.Dimension

theorem topologicalKrullDim_le_of_cover {X : Type} [TopologicalSpace X] (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (U : Type) (_ : TopologicalSpace U) (i : U → X), IsOpenEmbedding i ∧ x ∈ Set.range i ∧ topologicalKrullDim U ≤ n) :
    topologicalKrullDim X ≤ n := by
  rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨U, _, i, hi, ⟨u, rfl⟩, hU⟩ := h x
  obtain ⟨W, hW⟩ := (IrreducibleCloseds.orderIsoOfIsOpenEmbedding i hi).surjective ⟨Z, u, hx⟩
  obtain rfl : IrreducibleCloseds.map i hi.continuous W = Z := congrArg Subtype.val hW
  rw [hi.coheight_map]
  exact (coheight_le_krullDim W).trans hU

theorem topologicalKrullDim_spec (A : CommRingCat.{0}) : topologicalKrullDim (Spec A) = ringKrullDim A :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A

theorem topologicalKrullDim_le_of_charts {X : Scheme.{0}} (n : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧ ringKrullDim A ≤ n) :
    topologicalKrullDim X ≤ n := by
  refine topologicalKrullDim_le_of_cover n fun x => ?_
  obtain ⟨A, i, _, hx, hA⟩ := h x
  exact ⟨Spec A, inferInstance, i, i.isOpenEmbedding, hx, (topologicalKrullDim_spec A).trans_le hA⟩

theorem exists_chart {k : Type} [CommRing k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    ∃ (A : CommRingCat.{0}) (_ : Algebra k A) (i : Spec A ⟶ X), Algebra.FiniteType k A ∧ IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨A, i, hi, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) trivial
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ f)
  have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
  exact ⟨A, φ.hom.toAlgebra, i, HasRingHomProperty.Spec_iff.mp this, hi, hx⟩

theorem ringKrullDim_le_of_isInducing (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {X : Type} [TopologicalSpace X] (j : PrimeSpectrum A → X) (hj : IsInducing j) (U : Set X) (hU : IsOpen U) (p : PrimeSpectrum A) (hp : j p ∈ U) :
    ringKrullDim A ≤ topologicalKrullDim U := by
  obtain ⟨_, ⟨r, rfl⟩, hr, hrU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := p) (u := j ⁻¹' U) hp
    (hU.preimage hj.continuous)
  have h0 : r ≠ 0 := by
    rintro rfl
    exact hr (Ideal.zero_mem _)
  refine (ringKrullDim_le_away k A r h0).trans ?_
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine ((hj.comp (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away r) r).isInducing).codRestrict
    (s := U) fun q => hrU ?_).topologicalKrullDim_le
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨q, rfl⟩

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

theorem dense [LocallyOfFiniteType f] (U : Set X) (hU : IsOpen U) (hd : Dense U) : topologicalKrullDim U = topologicalKrullDim X := by
  refine le_antisymm (topologicalKrullDim_subspace_le X U) (topologicalKrullDim_le_of_charts _ fun x => ?_)
  obtain ⟨A, _, i, _, hi, hx⟩ := exists_chart f x
  refine ⟨A, i, hi, hx, ringKrullDim_le_of_minimalPrimes A _ fun P hP => ?_⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : P.IsPrime := hP.1.1
  let j : PrimeSpectrum A → X := i
  have hj : IsOpenEmbedding j := i.isOpenEmbedding
  obtain ⟨O, hO, hne, hOP⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent (PrimeSpectrum.zeroLocus (P : Set A))
    (PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents.mpr (by rwa [this.radical]))
  obtain ⟨q, hq, hqO⟩ := (hd.preimage hj.isOpenMap).exists_mem_open hO hne
  obtain ⟨p, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hOP hqO
  exact ringKrullDim_le_of_isInducing k (A ⧸ P) _
    (hj.isInducing.comp (PrimeSpectrum.comap_isInducing_of_surjective _ _ Ideal.Quotient.mk_surjective)) U hU p hq

theorem ringKrullDim_of_appLE (d : ℕ) {U : (Spec (.of k)).Opens} {V : X.Opens} {x : X} (hx : x ∈ V) (e : V ≤ f ⁻¹ᵁ U)
    (hs : RingHom.IsStandardSmoothOfRelativeDimension d (f.appLE U V e).hom) : ringKrullDim Γ(X, V) = d := by
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun y _ => (Subsingleton.elim (f x) y) ▸ e hx
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hs' := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hs
  let := ((f.appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.toRingHom).toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d k Γ(X, V) := hs'
  exact ringKrullDim_of_isStandardSmooth k _ d

theorem smooth_le (d : ℕ) [h : SmoothOfRelativeDimension d f] : topologicalKrullDim X ≤ d := by
  refine topologicalKrullDim_le_of_charts _ fun x => ?_
  obtain ⟨U, -, V, hV, hx, e, hs⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  exact ⟨Γ(X, V), hV.fromSpec, inferInstance, hV.range_fromSpec.ge hx, (ringKrullDim_of_appLE f d hx e hs).le⟩

theorem smoothOfRelativeDimension [PreirreducibleSpace X] [Smooth f] (d : ℕ) (h : topologicalKrullDim X = d) : SmoothOfRelativeDimension d f := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨_, _, _, _, ⟨P⟩⟩ := hs
    exact ⟨_, P.isStandardSmoothOfRelativeDimension rfl⟩
  have h₁ := ringKrullDim_of_appLE f n hx e hn
  have h₂ : topologicalKrullDim (Spec Γ(X, V)) = topologicalKrullDim (V : Set X) :=
    (IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph).symm
  rw [← topologicalKrullDim_spec, h₂, dense f V V.isOpen (V.isOpen.dense ⟨x, hx⟩), h] at h₁
  obtain rfl : d = n := by exact_mod_cast h₁
  exact ⟨U, hU, V, hV, hx, e, hn⟩

theorem exists_dense_smooth [PerfectField k] [IsIntegral X] [LocallyOfFiniteType f] (d : ℕ) (h : topologicalKrullDim X = d) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ SmoothOfRelativeDimension d (U.ι ≫ f) := by
  have hd := f.dense_smoothLocus_of_perfectField
  have : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    simp
  have : Nonempty f.smoothLocus := hd.nonempty.to_subtype
  exact ⟨_, hd, smoothOfRelativeDimension _ d ((dense f _ f.smoothLocus.isOpen hd).trans h)⟩

end MainClauses.ArithmeticGeometry.Chow.Dimension
