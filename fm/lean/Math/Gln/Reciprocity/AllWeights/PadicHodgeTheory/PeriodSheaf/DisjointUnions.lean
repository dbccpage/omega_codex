import Mathlib

set_option maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.OntoB

theorem sigmaDesc (P : MorphismProperty Scheme.{0}) (Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop)
    [HasRingHomProperty P Q] {X : Scheme.{0}} {I : Type} {Y : I → Scheme.{0}} (f : ∀ i, Y i ⟶ X) (hf : ∀ i, P (f i)) :
    P (Sigma.desc f) := IsZariskiLocalAtSource.sigmaDesc hf

theorem exists_sum {Y : Scheme.{0}} {I : Type} (V : I → Y.Etale) :
    ∃ (W : Y.Etale) (i : ∀ j, V j ⟶ W), Sieve.ofArrows _ i ∈ Y.smallEtaleTopology W ∧ (∀ j, Mono (i j)) ∧
      ∀ (Z : Y.Etale) j l (a : Z ⟶ V j) (b : Z ⟶ V l), a ≫ i j = b ≫ i l → j ≠ l → IsEmpty Z.left := by
  let π : (∐ fun j => (V j).left) ⟶ Y := Sigma.desc fun j => (V j).hom
  have hπ : Etale π := sigmaDesc @Etale RingHom.Etale _ (fun j => (V j).prop)
  refine ⟨Scheme.Etale.mk π,
    fun j => MorphismProperty.Over.homMk (Sigma.ι (fun j => (V j).left) j) (Sigma.ι_desc _ _) trivial, ?_, fun j => ⟨fun a b h => ?_⟩,
    fun Z j l a b w hjl => ?_⟩
  · refine (Scheme.ofArrows_mem_smallEtaleTopology_iff ..).2 (Set.eq_univ_of_forall fun z => ?_)
    obtain ⟨j, w, hw⟩ := (sigmaOpenCover (fun j => (V j).left)).exists_eq z
    exact Set.mem_iUnion.2 ⟨j, w, hw⟩
  · exact (Scheme.Etale.forget Y).map_injective (Over.OverMorphism.ext
      ((cancel_mono (Sigma.ι (fun j => (V j).left) j)).1 (congrArg (fun t => t.left) h)))
  · exact isEmpty_of_commSq_sigmaι_of_ne (g := fun j => (V j).left) (a := a.left) (b := b.left)
      ⟨congrArg (fun t => t.left) w⟩ hjl

theorem exists_open {S X Y : Scheme.{0}} (g : Y ⟶ X) (Z : Set X) (hZ : IsClosed Z) (U : Y.Etale) (e : U.left ⟶ Y) (he : e = U.hom)
    (s : S ⟶ U.left) (hs : ∀ q, (s ≫ e ≫ g) q ∉ Z) :
    ∃ (W : Y.Etale) (i : W ⟶ U) (t : S ⟶ W.left), t ≫ i.left = s ∧ ∀ x : W.left, ((i.left ≫ e) ≫ g) x ∉ Z := by
  have : Etale e := he ▸ U.prop
  let V : U.left.Opens := (e ≫ g) ⁻¹ᵁ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hr : Set.range s ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q, rfl⟩
    exact hs q
  obtain ⟨t, ht⟩ : ∃ t : S ⟶ V, t ≫ V.ι = s := ⟨_, IsOpenImmersion.lift_fac V.ι s hr⟩
  exact ⟨Scheme.Etale.mk (V.ι ≫ e), MorphismProperty.Over.homMk V.ι (congrArg (V.ι ≫ ·) he.symm) trivial,
    t, ht, fun x => x.2⟩

theorem away_notMem {A P : Type} [CommRing A] [CommRing P] [Algebra A P] (w : A) [IsLocalization.Away w P] {X : Scheme.{0}}
    (x : Spec (.of A) ⟶ X) (Z : Set X) (off : ∀ q : PrimeSpectrum A, w ∉ q.asIdeal → x q ∉ Z) (q : Spec (.of P)) :
    (Spec.map (CommRingCat.ofHom (algebraMap A P)) ≫ x) q ∉ Z :=
  off (PrimeSpectrum.comap (algebraMap A P) q) fun hq =>
    q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq (IsLocalization.Away.algebraMap_isUnit w))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.OntoB
