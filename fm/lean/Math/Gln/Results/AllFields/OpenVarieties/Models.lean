import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Schemes
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace Tower RelativeEtaleCohomology₂)

section

variable {G G' G'' K : Type} [Field K]

def Along (θ : G → G') (A : OperatorSpace G' K) (B : OperatorSpace G K) : Prop := ∃ e : A.V ≃ₗ[K] B.V, ∀ g x, e (A.act (θ g) x) = B.act g (e x)

variable {θ : G → G'} {A A' : OperatorSpace G' K} {B B' : OperatorSpace G K}

theorem Along.symm {η : G' → G} (h : Along θ A B) (inv : ∀ g, θ (η g) = g) : Along η B A := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g x => e.symm_apply_eq.2 (by rw [← congrArg A.act (inv g), he, e.apply_symm_apply])⟩

theorem Along.trans {η : G'' → G} {C : OperatorSpace G'' K} (h : Along θ A B) (h' : Along η B C) : Along (θ ∘ η) A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g x => (congrArg e' (he _ x)).trans (he' g _)⟩

theorem Along.iso (h : Along θ A B) (h' : Along θ A' B') (onto : Function.Surjective θ) (i : B.Iso B') : A.Iso A' := by
  obtain ⟨η, inv⟩ := onto.hasRightInverse
  obtain ⟨e, he⟩ := (h.trans (η := id) i).trans (h'.symm inv)
  exact ⟨e, fun g x => (congrArg (fun g => e (A.act g x)) (inv g).symm).trans (he g x)⟩

theorem Along.character (h : Along θ A B) (g : G) : character A (θ g) = character B g := by
  obtain ⟨e, he⟩ := h
  have : e.conj (A.act (θ g)) = B.act g := LinearMap.ext fun x => (he g _).trans (congrArg _ (e.apply_symm_apply x))
  exact (LinearMap.trace_conj' _ e).symm.trans (congrArg _ this)

end

theorem Along.hasMatrix {G G' : Type} [Group G] [Group G'] {ℓ r : ℕ} [Fact ℓ.Prime] {θ : G → G'} {A : OperatorSpace G' ℚ_[ℓ]} {B : OperatorSpace G ℚ_[ℓ]} (h : Along θ A B)
    {ρ : G' →* GL (Fin r) (PadicAlgCl ℓ)} {ρ' : G →* GL (Fin r) (PadicAlgCl ℓ)} (same : ∀ g, ρ' g = ρ (θ g)) (m : A.HasMatrix ρ) : B.HasMatrix ρ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨b, hb⟩ := m
  refine ⟨b.map e, fun g => ?_⟩
  rw [same, hb]
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply, ← he, e.symm_apply_apply]

namespace Move

theorem exists_chart (F : Type) [Field F] [NumberField F] :
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (σ : k ≃+* F) (θ : Gal(CharactersWithLocalConditions.Qb/k) ≃* Gal(AlgebraicClosure F/F)), Field.IsChart σ θ :=
  have e := (IsAlgClosed.lift : F →ₐ[ℚ] CharactersWithLocalConditions.Qb).equivFieldRange.toRingEquiv
  haveI := NumberField.of_ringEquiv _ _ e
  ⟨_, this, e.symm, (Field.st_galois F _ e.symm).2.2.2.1⟩

theorem space {G G' : Type} {ℓ : ℕ} [Fact ℓ.Prime] (θ : G → G') (A : Tower G' ℓ) (B : Tower G ℓ) (h : B.Iso ⟨A.M, A.red, fun g => A.act (θ g)⟩) :
    Along θ A.space B.space :=
  ((Mixed.towerLimitLaws_holds Mixed.filt G ℓ).iso ((Mixed.towerLimitLaws_holds Mixed.filt G ℓ).symm h)).1

section

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (g : Gal(Ω/K))

theorem gal_fst : galMap f (algebraMap K Ω) (g : Ω →+* Ω) ≫ pullback.fst f _ = pullback.fst f _ := EtaleCohomologyTheory.galMap_fst f _ _ (RingHom.ext g.commutes)

theorem gal_snd : galMap f (algebraMap K Ω) (g : Ω →+* Ω) ≫ pullback.snd f _ = pullback.snd f _ ≫ spectrumMap₂ (g : Ω →+* Ω) :=
  EtaleCohomologyTheory.galMap_snd f _ _ (RingHom.ext g.commutes)

end

theorem le {X Y Z : Scheme.{0}} {a : Z ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ X} (h : a ≫ b = c) (U : X.Opens) : a ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ c ⁻¹ᵁ U :=
  (congrArg (fun t : Z ⟶ X => t ⁻¹ᵁ U) h).le

theorem fibre {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] (σ : K ≃+* K') (J : Ω ≃+* Ω')
    (hJ : ∀ a, J (algebraMap K Ω a) = algebraMap K' Ω' (σ a)) {X : Scheme.{0}} (f : X ⟶ Spec (.of K')) :
    ∃ c : bc f (algebraMap K' Ω') ≅ bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω), c.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      ∀ (g : Gal(Ω/K)) (g' : Gal(Ω'/K')), (∀ z, g' (J z) = J (g z)) →
        galMap f (algebraMap K' Ω') (g' : Ω' →+* Ω') ≫ c.hom = c.hom ≫ galMap (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω) (g : Ω →+* Ω) := by
  have big := Field.Geometry.square σ J hJ (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap K' Ω')))
  refine ⟨big.isoPullback, big.isoPullback_hom_fst, fun g g' h => pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, gal_fst, IsPullback.isoPullback_hom_fst, gal_fst]
  · rw [Category.assoc, Category.assoc, gal_snd, IsPullback.isoPullback_hom_snd, ← Category.assoc, gal_snd,
      IsPullback.isoPullback_hom_snd_assoc, Category.assoc, Category.assoc, Functor.specMap_comp_of_comp_eq rfl, Functor.specMap_comp_of_comp_eq rfl]
    exact congrArg (fun x => _ ≫ spectrumMap₂ x) (RingHom.ext h)

theorem bijective {Λ : Type} [CommRing Λ] {X Y Z : Scheme.{0}} (c : Z ≅ Y) {b : Y ⟶ X} {a : Z ⟶ X} (h : c.hom ≫ b = a) (U : X.Opens) (M : ModuleCat.{0} Λ) (i : ℕ) :
    Function.Bijective (RelativeEtaleCohomology₂.pull c.hom (b ⁻¹ᵁ U) (a ⁻¹ᵁ U) M i) := by
  have H := Mixed.hrs Mixed.subs Λ
  have h' : c.inv ≫ a = b := by rw [← h, c.inv_hom_id_assoc]
  refine Function.bijective_iff_has_inverse.2 ⟨RelativeEtaleCohomology₂.pull c.inv (a ⁻¹ᵁ U) (b ⁻¹ᵁ U) M i, fun x => ?_, fun x => ?_⟩
  · rw [← H.pull_comp _ _ _ _ _ _ _ _ (le h U) (le h' U), c.inv_hom_id, H.pull_id]
  · rw [← H.pull_comp _ _ _ _ _ _ _ _ (le h' U) (le h U), c.hom_inv_id, H.pull_id]

theorem lawful {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : (tower f U ℓ i).Lawful :=
  have H := Mixed.hrs Mixed.subs ℤ_[ℓ]
  { refl := fun n x => (congrArg (RelativeEtaleCohomology₂.map _ · i x) (EtaleCohomologyTheory.zn_r_refl n)).trans (H.map_id _ _ i x)
    trans := fun h h' x => (H.map_comp _ _ _ i x).symm.trans (congrArg (RelativeEtaleCohomology₂.map _ · i x) (EtaleCohomologyTheory.zn_r_comp h h'))
    act := fun g _ _ h x => (H.pull_map _ _ _ (EtaleCohomologyTheory.Zn.r h) i x (le (gal_fst f g) U)).symm }

theorem along {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} (θ : Gal(CharactersWithLocalConditions.Qb/k) → Gal(AlgebraicClosure F/F)) {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (f' : X ⟶ Spec (.of k))
    (c : bc f (algebraMap F (AlgebraicClosure F)) ≅ Mixed.fibre f') (fst : c.hom ≫ pullback.fst _ _ = pullback.fst _ _)
    (key : ∀ g, galMap f (algebraMap F (AlgebraicClosure F)) (θ g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ c.hom = c.hom ≫ Mixed.gal f' g)
    (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Along θ (cohomology f U ℓ i) (Mixed.relative f' U ℓ i) := by
  have H := Mixed.hrs Mixed.subs ℤ_[ℓ]
  have L := lawful f U ℓ i
  rw [cohomology, Mixed.relative]
  refine space θ _ _ ⟨fun n => RelativeEtaleCohomology₂.pull c.hom _ _ (EtaleCohomologyTheory.Zn ℓ n) i,
    ⟨Mixed.Rel.lawful H _ U i, ⟨L.refl, L.trans, fun g => L.act (θ g)⟩, fun r x => (H.pull_map _ _ _ (EtaleCohomologyTheory.Zn.r r) i x (le fst U)).symm, fun g n x => ?_⟩,
    fun n => bijective c fst U _ i⟩
  exact (H.pull_comp _ _ _ _ _ _ i x (le (gal_fst f' g) U) (le fst U)).symm.trans
    ((congrArg (RelativeEtaleCohomology₂.pull · _ _ (EtaleCohomologyTheory.Zn ℓ n) i x) (key g).symm).trans (H.pull_comp _ _ _ _ _ _ i x (le fst U) (le (gal_fst f (θ g)) U)))

end Move

theorem move : St_Move := fun F _ k σ θ ⟨J, hJ, hθ⟩ X f U ℓ _ i => by
  obtain ⟨c, fst, key⟩ := Move.fibre σ J hJ f
  exact Move.along θ f (Field.toModel f σ) c fst (fun g => key g (θ g) (hθ g)) U ℓ i

end MainClauses.ArithmeticGeometry.FiniteType
