import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])}

section Product

variable {ι : Type} [Finite ι] {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℤ_[p] (R i)] {v : ∀ i, Spec (.of (R i)) ⟶ X}

theorem IsNear.pi (h : ∀ i, IsNear f (v i)) :
    ∃ w : Spec (.of (∀ i, R i)) ⟶ X, IsNear f w ∧ ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i := by
  let w : Spec (.of (∀ i, R i)) ⟶ X := inv (sigmaSpec fun i => CommRingCat.of (R i)) ≫ Sigma.desc v
  have hw (i : ι) : Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i := by
    rw [← ι_sigmaSpec fun i => CommRingCat.of (R i), Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]
  have (i : ι) : Algebra.FinitePresentation ℤ_[p] (R i) := Algebra.FinitePresentation.of_finiteType.1 (h i).finite
  refine ⟨w, ⟨?_, inferInstance, ?_⟩, hw⟩
  · rw [DeRhamComparison.Charts.eq_desc (w ≫ f), DeRhamComparison.Charts.eq_desc (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (∀ i, R i))))]
    congr 2
    funext i
    rw [← Category.assoc, hw, (h i).base, ← Spec.map_comp]
    rfl
  · obtain ⟨e, he⟩ := DeRhamComparison.Charts.exists_equiv (R := R) p
    refine DeRhamComparison.Charts.of_iso @Etale (Spec.map e.toCommRingCatIso.hom) _ (DeRhamComparison.Charts.of_pi @Etale _ fun i => ?_)
    have := (h i).etale
    rw [← hw, ← Spec.map_comp_assoc] at this
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    convert this using 3
    ext a
    exact he a i

theorem FramedOn.pi {d : ℕ} {T : Set X} {w : Spec (.of (∀ i, R i)) ⟶ X}
    (hw : ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i) (h : ∀ i, FramedOn p d (v i) T) : FramedOn p d w T := by
  classical
  choose S _ _ r surj fr cut using h
  refine ⟨∀ i, S i, inferInstance, inferInstance, AlgHom.pi fun i => (r i).comp (Pi.evalAlgHom ℤ_[p] R i), fun s => ?_,
    DeRhamComparison.Charts.framed_pi fr, fun q hq => ?_⟩
  · choose a ha using fun i => surj i (s i)
    exact ⟨a, funext ha⟩
  · obtain ⟨i, q, rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq q
    have e : v i q = w (PrimeSpectrum.comap (Pi.evalRingHom R i) q) := by
      rw [← hw]
      exact Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i))) w q
    refine (iff_of_eq (congrArg (· ∈ T) e)).symm.trans ((cut i q hq).trans ⟨fun le a ha => le (congrFun ha i), fun le a ha => ?_⟩)
    have : (Pi.single i a : ∀ i, R i) i ∈ q.asIdeal := le (funext fun j => by
      change r j ((Pi.single i a : ∀ i, R i) j) = 0
      rcases eq_or_ne j i with rfl | ne
      · rw [Pi.single_eq_same]
        exact ha
      · rw [Pi.single_eq_of_ne ne, map_zero])
    rwa [Pi.single_eq_same] at this

end Product

theorem IsStratum.exists_ideal [LocallyOfFiniteType f] {d : ℕ} {T : Set X} (h : IsStratum f d T) {S : Type} [CommRing S]
    [Algebra ℤ_[p] S] (j : Spec (.of S) ⟶ X) [IsOpenImmersion j] (base : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S))) :
    ∃ I : Ideal S, LocallyFramed p d (S ⧸ I) ∧ ∀ q : PrimeSpectrum S, (p : S) ∉ q.asIdeal → (j q ∈ T ↔ I ≤ q.asIdeal) := by
  obtain ⟨-, Z, i, ⟨_, cut⟩, sm⟩ := h
  obtain ⟨I, φ, hφ⟩ := (IsClosedImmersion.Spec_iff (R := .of S) (f := pullback.snd i j)).mp inferInstance
  refine ⟨I, locallyFramed_of_smooth sm (φ.inv ≫ pullback.fst i j) ?_, fun q hq => ?_⟩
  · rw [Category.assoc, pullback.condition_assoc, hφ, Category.assoc, Iso.inv_hom_id_assoc, base, ← Spec.map_comp]
    rfl
  · have range : Set.range (pullback.snd i j) = PrimeSpectrum.zeroLocus (I : Set S) := by
      rw [hφ, Scheme.Hom.comp_base, TopCat.coe_comp, φ.hom.surjective.range_comp]
      exact (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans (by rw [Ideal.mk_ker])
    rw [Scheme.Pullback.range_snd] at range
    refine (cut (j q) fun e => hq ?_).trans (Set.ext_iff.mp range q)
    have e' : (p : ℤ_[p]) ∈ ((j ≫ f) q).asIdeal := (congrArg (fun z => (p : ℤ_[p]) ∈ z.asIdeal) (Scheme.Hom.comp_apply j f q)).mpr e
    rw [base] at e'
    exact map_natCast (algebraMap ℤ_[p] S) p ▸ e'

theorem patch_affine (charts : St_Charts p) [LocallyOfFiniteType f] {ι : Type} [Finite ι] {d : ι → ℕ} {T : ι → Set X}
    (hT : ∀ t, IsStratum f (d t) (T t)) {S : CommRingCat.{0}} (j : Spec S ⟶ X) [IsOpenImmersion j] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (v : Spec (.of R) ⟶ X), IsNear f v ∧ (∀ t, FramedOn p (d t) v (T t)) ∧
      ∀ (A : Type) [CommRing A], Valuative p A → ∀ x : Spec (.of A) ⟶ Spec S,
        ∃ y : R →+* A, Spec.map (CommRingCat.ofHom y) ≫ v = x ≫ j := by
  obtain ⟨g, hg⟩ := Spec.map_surjective (j ≫ f)
  letI : Algebra ℤ_[p] S := g.hom.toAlgebra
  have base : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S)) := hg.symm
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S))) := base ▸ inferInstance
  choose I fr cut using fun t => (hT t).exists_ideal (S := S) j base
  obtain ⟨m, R, _, _, φ, hR, lift⟩ := charts S d I
    (RingHom.finiteType_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 ft)) fr
  have h : ∀ l, IsNear f (Spec.map (CommRingCat.ofHom (φ l).toRingHom) ≫ j) := fun l =>
    { base := by
        rw [Category.assoc, base, ← Spec.map_comp]
        exact congrArg (fun u => Spec.map (CommRingCat.ofHom u)) (φ l).comp_algebraMap
      finite := (hR l).1
      etale := by
        rw [← Spec.map_comp_assoc]
        exact @Etale.etale_comp _ _ _ _ _ ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (hR l).2.1) inferInstance }
  obtain ⟨w, hw, ev⟩ := IsNear.pi h
  refine ⟨_, _, _, w, hw, fun t => FramedOn.pi ev fun l => ?_, fun A _ hA x => ?_⟩
  · refine ⟨_, _, _, Ideal.Quotient.mkₐ ℤ_[p] _, Ideal.Quotient.mkₐ_surjective _ _, (hR l).2.2 t, fun q hq => ?_⟩
    refine (iff_of_eq (congrArg (· ∈ T t) (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (φ l).toRingHom)) j q))).trans
      ((cut t (PrimeSpectrum.comap (φ l).toRingHom q) fun e => hq (map_natCast (φ l).toRingHom p ▸ e)).trans ?_)
    have k : RingHom.ker (Ideal.Quotient.mkₐ ℤ_[p] ((I t).map (φ l))) = (I t).map (φ l) := Ideal.mk_ker
    rw [k, Ideal.map_le_iff_le_comap]
    rfl
  · obtain ⟨u, rfl⟩ := Spec.map_surjective x
    obtain ⟨e, he, H⟩ := lift A hA u.hom
    refine Patch.glue he ev fun l => ?_
    obtain ⟨y, hy⟩ := H l
    refine ⟨l, y, ?_⟩
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    exact congrArg (fun u => Spec.map (CommRingCat.ofHom u) ≫ j) hy

theorem patch (p : ℕ) [Fact p.Prime] (charts : St_Charts p) : St_Patch p := by
  intro X f _ _ ι _ d T hT
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs, cov⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.1 ⟨isCompact_univ (X := X), isOpen_univ⟩
  have := hs.to_subtype
  have hU : ∀ i : s, IsAffineOpen i.1.1 := fun i => i.1.2
  choose R _ _ v hv fr lift using fun i : s => patch_affine charts hT (hU i).fromSpec
  obtain ⟨w, hw, ev⟩ := IsNear.pi hv
  refine ⟨_, _, _, w, hw, fun t => FramedOn.pi ev fun i => fr i t, fun A _ hA hr x => ?_⟩
  obtain ⟨n, e, k, he, H⟩ := hr X x s (fun i => i.1.1) fun q => by
    obtain ⟨i, hi, hq⟩ := Set.mem_iUnion₂.1 (cov.subset (Set.mem_univ q))
    exact ⟨⟨i, hi⟩, hq⟩
  refine Patch.glue he ev fun j => ?_
  obtain ⟨z, hz⟩ := H j _ (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e j}))) (by
    have : Ideal.Quotient.mk (Ideal.span {1 - e j}) 1 = Ideal.Quotient.mk _ (e j) :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    exact this ▸ isUnit_one.map (Ideal.Quotient.mk (Ideal.span {1 - e j})))
  obtain ⟨y, hy⟩ := lift (k j) _ (hA.quotient (he.idem j)) (z ≫ (hU (k j)).isoSpec.hom)
  exact ⟨k j, y, by rw [hy, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hz]⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
