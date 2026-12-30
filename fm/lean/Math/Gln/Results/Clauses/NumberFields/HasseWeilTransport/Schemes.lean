import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Field.Geometry

variable {R R' K K' : Type} [CommRing R] [CommRing R'] {X Y : Scheme.{0}}

theorem isIso (s : R ≃+* R') : IsIso (spectrumMap₂ s.toRingHom) := inferInstanceAs (IsIso (Spec.map s.toCommRingCatIso.hom))

theorem cancel (s : R ≃+* R') (f : X ⟶ Spec (.of R')) : (f ≫ spectrumMap₂ s.toRingHom) ≫ spectrumMap₂ s.symm.toRingHom = f := by
  rw [Category.assoc, Functor.specMap_comp_of_comp_eq (a' := RingHom.id R') (RingHom.ext s.apply_symm_apply)]
  exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

theorem variety (s : R ≃+* R') {f : X ⟶ Spec (.of R')} {d : ℕ} (h : IsVariety d f) : IsVariety d (f ≫ spectrumMap₂ s.toRingHom) :=
  haveI := isIso s.symm
  h.baseChange (ψ := s.symm.toRingHom) (p := 𝟙 X) (IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, cancel]⟩)

theorem square [CommRing K] [CommRing K'] (s : R ≃+* R') (t : K ≃+* K') {φ : R →+* K} {φ' : R' →+* K'} (h : ∀ a, t (φ a) = φ' (s a))
    {p : X ⟶ Y} {f : X ⟶ Spec (.of K')} {f₀ : Y ⟶ Spec (.of R')} (sq : IsPullback p f f₀ (spectrumMap₂ φ')) :
    IsPullback p (f ≫ spectrumMap₂ t.toRingHom) (f₀ ≫ spectrumMap₂ s.toRingHom) (spectrumMap₂ φ) :=
  haveI := isIso s
  haveI := isIso t
  sq.paste_vert (IsPullback.of_vert_isIso ⟨(Functor.specMap_comp_of_comp_eq rfl).trans (Functor.specMap_comp_of_comp_eq (RingHom.ext h)).symm⟩)

theorem square_back [CommRing K] [CommRing K'] (s : R ≃+* R') (t : K ≃+* K') {φ : R →+* K} {φ' : R' →+* K'} (h : ∀ a, t (φ a) = φ' (s a))
    {p : X ⟶ Y} {f : X ⟶ Spec (.of K')} {f₀ : Y ⟶ Spec (.of R)} (sq : IsPullback p (f ≫ spectrumMap₂ t.toRingHom) f₀ (spectrumMap₂ φ)) :
    IsPullback p f (f₀ ≫ spectrumMap₂ s.symm.toRingHom) (spectrumMap₂ φ') := by
  have key := square s.symm t.symm (φ := φ') (φ' := φ) (fun a => by rw [t.symm_apply_eq, h, s.apply_symm_apply]) sq
  rwa [cancel] at key

theorem space (s : R ≃+* R') {n : ℕ} (e : X ⟶ Space R' n) (he : IsClosedImmersion e) : ∃ e' : X ⟶ Space R n, IsClosedImmersion e' ∧
    e' ≫ Space.π R n = (e ≫ Space.π R' n) ≫ spectrumMap₂ s.toRingHom ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) (a : Fin (n + 1) → B), HasCoords (g ≫ e') a ↔ HasCoords (g ≫ e) a := by
  obtain ⟨m, hm, hc⟩ := Space.exists_isPullback s.toRingHom n
  have : IsIso m := hm.isIso_fst_of_isIso (isIso s)
  refine ⟨e ≫ m, inferInstance, ?_, fun B g a => ?_⟩
  · rw [Category.assoc e m, hm.w, ← Category.assoc e]
  · rw [← Category.assoc, ← hc]

theorem point [CommRing K] (s : R ≃+* R') (f : X ⟶ Spec (.of R')) (φ : R' →+* K) (x : Spec (.of K) ⟶ X) :
    x ≫ f ≫ spectrumMap₂ s.toRingHom = spectrumMap₂ (φ.comp s.toRingHom) ↔ x ≫ f = spectrumMap₂ φ := by
  have := isIso s
  rw [← Functor.specMap_comp_of_comp_eq (j := φ) (a := s.toRingHom) rfl, ← Category.assoc, cancel_mono]

theorem card_points [Field K] (s : R ≃+* R') (f : X ⟶ Spec (.of R')) (φ : R' →+* K) :
    Nat.card (Points (f ≫ spectrumMap₂ s.toRingHom) (φ.comp s.toRingHom)) = Nat.card (Points f φ) :=
  Nat.card_congr (Equiv.subtypeEquivRight (point s f φ))

theorem counts [Field K] [Field K'] (s : R ≃+* R') (t : K ≃+* K') {φ : R →+* K} {φ' : R' →+* K'} (h : ∀ a, t (φ a) = φ' (s a))
    {f : X ⟶ Spec (.of R')} {d m : ℕ} {E : ℕ → Multiset ℂ} (c : Counts d (f ≫ spectrumMap₂ s.toRingHom) φ E m) : Counts d f φ' E m := by
  intro L _ e card
  have key := c L (e.comp t.toRingHom) (by rw [card, Nat.card_congr t.toEquiv])
  have same : (e.comp t.toRingHom).comp φ = (e.comp φ').comp s.toRingHom := RingHom.ext fun a => congrArg e (h a)
  rwa [same, card_points] at key

variable {ℓ r : ℕ} [Fact ℓ.Prime]

theorem pull_id (i : ℕ) : (EtaleCohomologyTheory.W ℓ).pull (𝟙 X) i = LinearMap.id :=
  (congrArg (LinearMap.baseChange ℚ_[ℓ]) (integralCohomologyPullback_id (ℓ := ℓ) (X := X) i)).trans LinearMap.baseChange_id

theorem pull_comp {Z : Scheme.{0}} (g : X ⟶ Y) (g' : Y ⟶ Z) (i : ℕ) : (EtaleCohomologyTheory.W ℓ).pull (g ≫ g') i = (EtaleCohomologyTheory.W ℓ).pull g i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull g' i := by
  refine (pull_eq _ i).trans ?_
  rw [integralCohomologyPullback_comp]
  exact LinearMap.baseChange_comp _ _

theorem basis (c : X ≅ Y) (i : ℕ) (b : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H X i)) : ∃ b' : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H Y i),
    ∀ (u : X ⟶ X) (u' : Y ⟶ Y), u ≫ c.hom = c.hom ≫ u' → LinearMap.toMatrix b b ((EtaleCohomologyTheory.W ℓ).pull u i) = LinearMap.toMatrix b' b' ((EtaleCohomologyTheory.W ℓ).pull u' i) := by
  refine ⟨b.map (LinearEquiv.ofLinearMap ((EtaleCohomologyTheory.W ℓ).pull c.inv i) ((EtaleCohomologyTheory.W ℓ).pull c.hom i) (by rw [← pull_comp, c.inv_hom_id, pull_id])
    (by rw [← pull_comp, c.hom_inv_id, pull_id])), fun u u' h => ?_⟩
  have eq : u = c.hom ≫ u' ≫ c.inv := by rw [← Category.assoc, ← h, Category.assoc, c.hom_inv_id, Category.comp_id]
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, eq, pull_comp, pull_comp]
  rfl

variable {Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']

theorem cohomology_of_iso {f : X ⟶ Spec (.of K')} {f' : Y ⟶ Spec (.of K)} (c : bc f (algebraMap K' Ω') ≅ bc f' (algebraMap K Ω)) (θ : Gal(Ω/K) → Gal(Ω'/K'))
    (key : ∀ g, galMap f (algebraMap K' Ω') (θ g : Ω' →+* Ω') ≫ c.hom = c.hom ≫ galMap f' (algebraMap K Ω) (g : Ω →+* Ω)) {i : ℕ}
    {ρ : Gal(Ω'/K') →* GL (Fin r) (PadicAlgCl ℓ)} {ρ' : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)} (same : ∀ g, ρ' g = ρ (θ g)) (h : IsCohomology f i ρ) :
    IsCohomology f' i ρ' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := basis c i b
  exact ⟨b', fun g => (congrArg Units.val (same g)).trans ((hb (θ g)).trans (congrArg (Matrix.map · (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (hb' _ _ (key g))))⟩

theorem fibre (σ : K ≃+* K') (J : Ω ≃+* Ω') (hJ : ∀ a, J (algebraMap K Ω a) = algebraMap K' Ω' (σ a)) (f : X ⟶ Spec (.of K')) :
    ∃ c : bc f (algebraMap K' Ω') ≅ bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω), ∀ (g : Gal(Ω/K)) (g' : Gal(Ω'/K')), (∀ z, g' (J z) = J (g z)) →
      galMap f (algebraMap K' Ω') (g' : Ω' →+* Ω') ≫ c.hom = c.hom ≫ galMap (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω) (g : Ω →+* Ω) := by
  have big := square σ J hJ (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap K' Ω')))
  refine ⟨big.isoPullback, fun g g' h => ?_⟩
  rw [galMap_eq_along (RingHom.ext g'.commutes), galMap_eq_along (RingHom.ext g.commutes)]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Functor.along_fst, IsPullback.isoPullback_hom_fst, Functor.along_fst]
  · rw [Category.assoc, Category.assoc, Functor.along_snd, IsPullback.isoPullback_hom_snd, Functor.along_snd_assoc,
      IsPullback.isoPullback_hom_snd_assoc, Category.assoc, Functor.specMap_comp_of_comp_eq rfl, Functor.specMap_comp_of_comp_eq rfl]
    exact congrArg (fun x => _ ≫ spectrumMap₂ x) (RingHom.ext h)

theorem cohomology (σ : K ≃+* K') (J : Ω ≃+* Ω') (hJ : ∀ a, J (algebraMap K Ω a) = algebraMap K' Ω' (σ a)) (θ : Gal(Ω/K) ≃* Gal(Ω'/K'))
    (hθ : ∀ g z, θ g (J z) = J (g z)) (f : X ⟶ Spec (.of K')) (i : ℕ) (ρ : Gal(Ω'/K') →* GL (Fin r) (PadicAlgCl ℓ)) :
    IsCohomology f i ρ ↔ IsCohomology (f ≫ spectrumMap₂ σ.toRingHom) i (ρ.comp θ.toMonoidHom) := by
  obtain ⟨c, key⟩ := fibre σ J hJ f
  refine ⟨cohomology_of_iso c θ (fun g => key g _ (hθ g)) fun _ => rfl,
    cohomology_of_iso c.symm θ.symm (fun g => ?_) fun g => congrArg ρ (θ.apply_symm_apply g).symm⟩
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← key (θ.symm g) g fun z => by rw [← hθ, θ.apply_symm_apply], Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end MainClauses.ArithmeticGeometry.Field.Geometry
