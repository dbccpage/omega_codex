import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ galMap bcMap)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Natural

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z Z' : Scheme.{0}} {κ : Type} [Field κ] {d : ℕ}

theorem pull_pull (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull a i (pull b i x) = pull (a ≫ b) i x :=
  (LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp a b i) x).symm

theorem pull_id (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x := LinearMap.congr_fun ((EtaleCohomologyTheory.weilCoh ℓ).pull_id X i) x

theorem pull_inv (a : X ⟶ Y) [IsIso a] (i : ℕ) (x : H ℓ X i) : pull a i (pull (inv a) i x) = x := by
  rw [pull_pull, IsIso.hom_inv_id, pull_id]

theorem inv_pull (a : X ⟶ Y) [IsIso a] (i : ℕ) (x : H ℓ Y i) : pull (inv a) i (pull a i x) = x := by
  rw [pull_pull, IsIso.inv_hom_id, pull_id]

theorem isIso_specMap_of_ringEquiv (σ : κ ≃+* κ) : IsIso (spectrumMap₂ σ.toRingHom) :=
  inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))

theorem degree (s : Sp κ ⟶ Sp κ) [IsIso s] (m : Space κ d ⟶ Space κ d) [IsIso m] (hm : m ≫ Space.π κ d = Space.π κ d ≫ s)
    (δ : Z ⟶ Z') [IsIso δ] {φ : Z' ⟶ Space κ d} {n : ℕ} (h : HasDegree φ n) : HasDegree (δ ≫ φ ≫ m) n := by
  obtain ⟨V', ⟨⟨x, hx⟩⟩, fin, et, card⟩ := h
  obtain ⟨V, rfl⟩ : ∃ V, V' = m ⁻¹ᵁ V := ⟨inv m ⁻¹ᵁ V', by rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]⟩
  refine ⟨V, ⟨⟨m x, hx⟩⟩, ?_, ?_, fun p hp sub => ?_⟩
  · rw [morphismRestrict_comp, morphismRestrict_comp]
    exact MorphismProperty.comp_mem @IsFinite _ _ (inferInstanceAs (IsFinite (δ ∣_ _))) (inferInstanceAs (IsFinite (φ ∣_ m ⁻¹ᵁ V ≫ m ∣_ V)))
  · rw [morphismRestrict_comp, morphismRestrict_comp]
    exact (inferInstance : Etale (δ ∣_ (φ ⁻¹ᵁ (m ⁻¹ᵁ V)) ≫ φ ∣_ (m ⁻¹ᵁ V) ≫ m ∣_ V))
  have hm' : inv m ≫ Space.π κ d = Space.π κ d ≫ inv s := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← card (s ≫ p ≫ inv m) (by rw [Category.assoc, Category.assoc, hm', ← Category.assoc p, hp, Category.id_comp, IsIso.hom_inv_id]) ?_]
  · refine Nat.card_congr ⟨fun y => ⟨s ≫ y.1 ≫ δ, ?_⟩, fun y => ⟨inv s ≫ y.1 ≫ inv δ, ?_⟩, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
    · obtain ⟨y, rfl⟩ := y
      simp
    · obtain ⟨y, hy⟩ := y
      simp [reassoc_of% hy]
    · simp
    · simp
  · rintro _ ⟨t, rfl⟩
    change m ((s ≫ p ≫ inv m) t) ∈ V
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_apply]
    exact sub ⟨_, rfl⟩

theorem primeTrace_pull (prime : St_prime) [IsAlgClosed κ] (hℓ : (ℓ : κ) ≠ 0) (s : Sp κ ⟶ Sp κ) [IsIso s] (m : Space κ d ⟶ Space κ d) [IsIso m]
    (hm : m ≫ Space.π κ d = Space.π κ d ≫ s) {z : Z ⟶ Sp κ} {z' : Z' ⟶ Sp κ} (γ : Z' ⟶ Z) [IsIso γ] (hz : IsPrime d z) (hz' : IsPrime d z')
    (hγ : γ ≫ z = z' ≫ s) (x : H ℓ Z (2 * d)) : primeTrace ℓ d z' (pull γ _ x) = pull m _ (primeTrace ℓ d z x) := by
  have key : IsTrace z' (pull m (2 * d) ∘ₗ primeTrace ℓ d z ∘ₗ pull (inv γ) (2 * d)) := fun φ hφ n hn y => by
    have one := ((prime κ ℓ hℓ d Z).1 z hz).1 (inv γ ≫ φ ≫ m)
      (by rw [Category.assoc, Category.assoc, hm, ← Category.assoc φ, hφ, ← hγ, IsIso.inv_hom_id_assoc]) n (degree s m hm _ hn) (pull (inv m) _ y)
    change primeTrace ℓ d z (pull _ _ _) = _ at one
    rw [← pull_pull, ← pull_pull, pull_inv] at one
    change pull m _ (primeTrace ℓ d z (pull (inv γ) _ (pull φ _ y))) = _
    rw [one, map_smul, pull_inv]
  rw [← ((prime κ ℓ hℓ d Z').1 z' hz').2.1 _ key, LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

theorem image_mem {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) {s : Set A} (hs : s ∈ irreducibleComponents A) :
    h '' s ∈ irreducibleComponents B := by
  refine ⟨hs.1.image h h.continuous.continuousOn, fun t ht le y hy => ?_⟩
  exact ⟨h.symm y, hs.2 (ht.image h.symm h.symm.continuous.continuousOn) (fun x hx => ⟨h x, le ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩) ⟨y, hy, rfl⟩,
    h.apply_symm_apply y⟩

def components {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) : irreducibleComponents A ≃ irreducibleComponents B where
  toFun C := ⟨h '' C.1, image_mem h C.2⟩
  invFun C := ⟨h.symm '' C.1, image_mem h.symm C.2⟩
  left_inv C := Subtype.ext (by simp [Set.image_image])
  right_inv C := Subtype.ext (by simp [Set.image_image])

theorem exists_iso (γ : Z' ⟶ Z) [IsIso γ] (C' : irreducibleComponents Z') (C : irreducibleComponents Z) (h : γ '' C'.1 = C.1) :
    ∃ ε, IsIso ε ∧ ε ≫ component C = component C' ≫ γ := by
  have key : (component C).ker = (component C' ≫ γ).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    change C.1 = closure (γ '' C'.1)
    rw [h, (isClosed_of_mem_irreducibleComponents C.1 C.2).closure_eq]
  exact ⟨_, IsClosedImmersion.isIso_lift _ _ key, IsClosedImmersion.lift_fac _ _ _⟩

theorem isPure {R : Type} [CommRing R] {f : X ⟶ Sp R} (h : IsVariety d f) : IsPure d f := by
  refine ⟨h.2, ⊤, dense_univ, ?_⟩
  have := h.1
  have key : SmoothOfRelativeDimension (0 + d) ((⊤ : X.Opens).ι ≫ f) := inferInstance
  rwa [zero_add] at key

theorem gysin_pull (ring : Cup) (natural : St_natural) (duality : St_duality) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : IsVariety d f) {b : Z ⟶ X} (hb : IsPure d (b ≫ f))
    (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (γ : X ⟶ X) [IsIso γ] (δ : Z ⟶ Z) [IsIso δ] (hγ : γ ≫ f = f ≫ spectrumMap₂ σ.toRingHom) (hδ : δ ≫ b = b ≫ γ) (i : ℕ) (x : H ℓ Z i) :
    gysin ℓ d f b i (pull δ i x) = pull γ i (gysin ℓ d f b i x) := by
  obtain ⟨⟨m, _, hm⟩, nat⟩ := natural CharactersWithLocalConditions.Qb ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) d σ
  have natX := LinearMap.congr_fun (nat m hm X X f f γ (isPure hf) (isPure hf) hγ)
  have natZ := LinearMap.congr_fun (nat m hm Z Z _ _ δ hb hb (by rw [reassoc_of% hδ, hγ, Category.assoc]))
  simp only [LinearMap.comp_apply] at natX natZ
  have unique := (duality ℓ d X f hf).2.2.1 Z b i
  have one : IsGysin d f b (gysin ℓ d f b i) := Classical.epsilon_spec unique.exists
  have two : IsGysin d f b (pull γ i ∘ₗ gysin ℓ d f b i ∘ₗ pull (inv δ) i) := fun j h u v => by
    obtain ⟨u, rfl⟩ : ∃ u', u = pull δ i u' := ⟨_, (pull_inv δ i u).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = pull γ j v' := ⟨_, (pull_inv γ j v).symm⟩
    have swap : pull b j (pull γ j v) = pull δ j (pull b j v) := by rw [pull_pull, pull_pull, hδ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull, ← (ring ℓ).pull_cup, natX, one j h, ← natZ, (ring ℓ).pull_cup]
    exact congrArg (fun w => Chow.trace ℓ d (b ≫ f) (adicCupProduct _ h (pull δ i u) w)) swap.symm
  refine (LinearMap.congr_fun (unique.unique one two) _).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

section galois

variable {R : Type} [CommRing R] {φ : R →+* κ} {σ : κ →+* κ} (fix : σ.comp φ = φ) (f : X ⟶ Sp R)
include fix

theorem gal_fst : galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [galMap, dite_eq_left fix]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem gal_snd : galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ σ := by
  rw [galMap, dite_eq_left fix]
  exact pullback.lift_snd _ _ _

theorem isIso_gal [IsIso (spectrumMap₂ σ)] : IsIso (galMap f φ σ) := by
  rw [galMap, dite_eq_left fix]
  infer_instance

omit fix
variable {f} {g : Z ⟶ Sp R} {c : Z ⟶ X} (hc : c ≫ f = g)

theorem map_fst : bcMap φ c hc ≫ pullback.fst _ _ = pullback.fst _ _ ≫ c := pullback.lift_fst _ _ _

theorem map_snd : bcMap φ c hc ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

include fix in
theorem gal_map : galMap g φ σ ≫ bcMap φ c hc = bcMap φ c hc ≫ galMap f φ σ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, gal_fst fix, map_fst, ← Category.assoc, gal_fst fix]
  · rw [Category.assoc, Category.assoc, gal_snd fix, map_snd, ← Category.assoc, map_snd, gal_snd fix]

end galois

theorem commute (ring : Cup) (natural : St_natural) (duality : St_duality) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : IsVariety d f) {a b : Z ⟶ X} (hb : IsPure d (b ≫ f))
    (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb) (γ : X ⟶ X) [IsIso γ] (δ : Z ⟶ Z) [IsIso δ] (hγ : γ ≫ f = f ≫ spectrumMap₂ σ.toRingHom) (ha : δ ≫ a = a ≫ γ) (hδ : δ ≫ b = b ≫ γ) (i : ℕ) :
    Commute (gysin ℓ d f b i ∘ₗ pull a i) (pull γ i) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← gysin_pull ring natural duality hf hb σ γ δ hγ hδ,
    pull_pull a γ, pull_pull δ a, ha]

attribute [local irreducible] EtaleCohomologyTheory.W gysin

theorem commute_gal (ring : Cup) (natural : St_natural) (duality : St_duality) {R : Type} [CommRing R] {f : X ⟶ Sp R} {g : Z ⟶ Sp R} {a b : Z ⟶ X}
    (ha : a ≫ f = g) (hb : b ≫ f = g) (φ : R →+* CharactersWithLocalConditions.Qb) (hf : IsVariety d f) (hg : IsPure d (pullback.snd g (spectrumMap₂ φ))) (σ : CharactersWithLocalConditions.Qb ≃+* CharactersWithLocalConditions.Qb)
    (τ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) (same : τ = σ.toRingHom) (fix : τ.comp φ = φ) (i : ℕ) :
    Commute (gysin (X := UnitarySimilitudeShimura.bc f φ) (Z := UnitarySimilitudeShimura.bc g φ) ℓ d (pullback.snd f (spectrumMap₂ φ)) (bcMap φ b hb) i ∘ₗ pull (bcMap φ a ha) i) (pull (galMap f φ τ) i) := by
  subst same
  have := isIso_specMap_of_ringEquiv σ
  have := isIso_gal fix f
  have := isIso_gal fix g
  have pure : IsPure d (bcMap φ b hb ≫ pullback.snd f (spectrumMap₂ φ)) := by rwa [map_snd]
  exact commute (X := UnitarySimilitudeShimura.bc f φ) (Z := UnitarySimilitudeShimura.bc g φ) ring natural duality (hf.baseChange (IsPullback.of_hasPullback f (spectrumMap₂ φ))) pure σ _ _ (gal_snd fix f) (gal_map fix ha) (gal_map fix hb) i

variable {k : CharactersWithLocalConditions.Fld}

theorem fixes (g : Gal(CharactersWithLocalConditions.Qb/k)) : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext fun x => g.commutes x

theorem coe_eq (g : Gal(CharactersWithLocalConditions.Qb/k)) : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) = g.toRingEquiv.toRingHom := RingHom.ext fun _ => rfl

theorem pure_fibre (sheets : SheetsOfFiniteMap) {g : Z ⟶ Spec (.of k)} (h : IsPure d g) : IsPure d (pullback.snd g (spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) :=
  ((sheets k d Z).2 g h).2.2.2 CharactersWithLocalConditions.Qb (algebraMap k CharactersWithLocalConditions.Qb)

set_option maxHeartbeats 800000 in
theorem commute_act (ring : Cup) (sheets : SheetsOfFiniteMap) (natural : St_natural) (duality : St_duality) {f : X ⟶ Spec (.of k)} (hf : IsVariety d f)
    (c : Correspondence d f) (i : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : Commute (c.act ℓ i) (Projector.galois f ℓ i g) :=
  (commute_gal (ℓ := ℓ) ring natural duality c.ha c.hb (algebraMap k CharactersWithLocalConditions.Qb) hf (pure_fibre sheets c.pure) g.toRingEquiv _ (coe_eq g) (fixes g) i :)

end Natural

open Natural

theorem st_natural (_cup : Cup) (sheets : SheetsOfFiniteMap) (prime : St_prime) : St_natural := by
  intro κ _ _ ℓ _ hℓ d σ
  have := isIso_specMap_of_ringEquiv σ
  refine ⟨?_, fun m _ hm Z Z' z z' γ _ hz hz' hγ => ?_⟩
  · obtain ⟨m, hm, -⟩ := Space.exists_isPullback σ.toRingHom d
    exact ⟨m, hm.isIso_fst_of_isIso, hm.w⟩
  obtain ⟨_, pz, -⟩ := (sheets κ d Z).2 z hz
  obtain ⟨_, pz', -⟩ := (sheets κ d Z').2 z' hz'
  have := Fintype.ofFinite (irreducibleComponents Z)
  have := Fintype.ofFinite (irreducibleComponents Z')
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Chow.trace, Chow.trace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (components γ.homeomorph) _ _ fun C => ?_
  obtain ⟨ε, _, hε⟩ := Natural.exists_iso γ C (components γ.homeomorph C) rfl
  change primeTrace ℓ d _ (pull _ _ (pull _ _ x)) = pull m _ (primeTrace ℓ d _ (pull _ _ x))
  rw [pull_pull, ← hε, ← pull_pull]
  exact primeTrace_pull prime hℓ _ m hm ε (pz _) (pz' C) (by rw [reassoc_of% hε, hγ, Category.assoc]) _

theorem st_commute (cup : Cup) (sheets : SheetsOfFiniteMap) (natural : St_natural) (duality : St_duality) : St_commute :=
  fun _ _ _ _ hf c _ _ i g => commute_act cup sheets natural duality hf c i g

end MainClauses.ArithmeticGeometry.Chow
