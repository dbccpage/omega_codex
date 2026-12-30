import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.EtaleCoordinates

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

def Refines (A : Type) [CommRing A] : Prop :=
  ∀ (X : Scheme.{0}) (x : Spec (.of A) ⟶ X) (ι : Type) (U : ι → X.Opens), (∀ q : X, ∃ i, q ∈ U i) →
    ∃ (n : ℕ) (e : Fin n → A) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j (S : CommRingCat.{0}) (g : .of A ⟶ S), IsUnit (g (e j)) → ∃ y : Spec S ⟶ U (k j), y ≫ (U (k j)).ι = Spec.map g ≫ x

namespace Patch

theorem hom_ext {A : Type} [CommRing A] {n : ℕ} {e : Fin n → A} (he : CompleteOrthogonalIdempotents e) {X : Scheme.{0}}
    {a b : Spec (.of A) ⟶ X} (h : ∀ j, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e j}))) ≫ a =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e j}))) ≫ b) : a = b := by
  let E := (RingEquiv.ofBijective _ he.bijective_pi).toCommRingCatIso
  let s := sigmaSpec fun j => CommRingCat.of (A ⧸ Ideal.span {1 - e j})
  have key : ∀ j, Sigma.ι _ j ≫ s ≫ Spec.map E.hom =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - e j}))) := fun j => by
    rw [ι_sigmaSpec_assoc]
    exact (Spec.map_comp _ _).symm
  rw [← cancel_epi (s ≫ Spec.map E.hom)]
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [← Category.assoc _ _ a, ← Category.assoc _ _ b, key, h]

theorem glue {A : Type} [CommRing A] {n : ℕ} {e : Fin n → A} (he : CompleteOrthogonalIdempotents e) {X : Scheme.{0}}
    {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] {v : ∀ i, Spec (.of (R i)) ⟶ X} {w : Spec (.of (∀ i, R i)) ⟶ X}
    (hw : ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i)) ≫ w = v i) {x : Spec (.of A) ⟶ X}
    (h : ∀ j, ∃ (i : ι) (y : R i →+* A ⧸ Ideal.span {1 - e j}), Spec.map (CommRingCat.ofHom y) ≫ v i =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ x) :
    ∃ y : (∀ i, R i) →+* A, Spec.map (CommRingCat.ofHom y) ≫ w = x := by
  choose k y hy using h
  let E := RingEquiv.ofBijective _ he.bijective_pi
  refine ⟨E.symm.toRingHom.comp (RingHom.pi fun j => (y j).comp (Pi.evalRingHom R (k j))), hom_ext he fun j => ?_⟩
  rw [← hy, ← hw, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  exact congrFun (E.apply_symm_apply fun j => y j (r (k j))) j

theorem affine {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} [LocallyOfFiniteType f]
    (sm : SmoothOfRelativeDimension d (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))))
    {S : CommRingCat.{0}} (j : Spec S ⟶ X) [IsOpenImmersion j] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (v : Spec (.of R) ⟶ X), IsPatch d f v ∧
      ∀ (A : Type) [CommRing A], Valuative p A → ∀ x : Spec (.of A) ⟶ Spec S,
        ∃ y : R →+* A, Spec.map (CommRingCat.ofHom y) ≫ v = x ≫ j := by
  obtain ⟨g, hg⟩ := Spec.map_surjective (j ≫ f)
  letI : Algebra ℤ_[p] S := g.hom.toAlgebra
  have base : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] S)) := hg.symm
  obtain ⟨m, R, _, _, φ, hR, lift⟩ := (locallyFramed_of_smooth sm (S := S) j base).exists_charts
  have h : ∀ l, IsPatch d f (Spec.map (CommRingCat.ofHom (φ l).toRingHom) ≫ j) := fun l =>
    { base := by
        rw [Category.assoc, base, ← Spec.map_comp]
        exact congrArg (fun u => Spec.map (CommRingCat.ofHom u)) (φ l).comp_algebraMap
      framed := (hR l).1
      etale := by
        rw [← Spec.map_comp_assoc]
        exact @Etale.etale_comp _ _ _ _ _ ((HasRingHomProperty.Spec_iff (P := @Etale)).2 (hR l).2) inferInstance }
  obtain ⟨w, hw, ev⟩ := IsPatch.pi h
  refine ⟨_, _, _, w, hw, fun A _ hA x => ?_⟩
  obtain ⟨u, rfl⟩ := Spec.map_surjective x
  obtain ⟨e, he, H⟩ := lift A hA u.hom
  refine glue he ev fun l => ?_
  obtain ⟨y, hy⟩ := H l
  refine ⟨l, y, ?_⟩
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact congrArg (fun u => Spec.map (CommRingCat.ofHom u) ≫ j) hy

end Patch

theorem exists_patch {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} [LocallyOfFiniteType f] [QuasiCompact f]
    (sm : SmoothOfRelativeDimension d (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (v : Spec (.of R) ⟶ X), IsPatch d f v ∧
      ∀ (A : Type) [CommRing A], Valuative p A → Refines A → ∀ x : Spec (.of A) ⟶ X,
        ∃ y : R →+* A, Spec.map (CommRingCat.ofHom y) ≫ v = x := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs, cov⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.1 ⟨isCompact_univ (X := X), isOpen_univ⟩
  have := hs.to_subtype
  have hU : ∀ i : s, IsAffineOpen i.1.1 := fun i => i.1.2
  choose R _ _ v hv lift using fun i : s => Patch.affine sm (hU i).fromSpec
  obtain ⟨w, hw, ev⟩ := IsPatch.pi hv
  refine ⟨_, _, _, w, hw, fun A _ hA hr x => ?_⟩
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

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
