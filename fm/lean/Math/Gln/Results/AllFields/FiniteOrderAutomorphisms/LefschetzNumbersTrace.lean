import Gln.Results.AllFields.FiniteOrderAutomorphisms.ActionLaws
import Gln.Results.AllFields.FiniteOrderAutomorphisms.LefschetzNumbersSubfieldTrace

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory Limits Filter UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (Tower RelativeEtaleCohomology₂)
open Complete (Pair)
open Complete.Lefschetz (withAct)

namespace Action

theorem character_withAct {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (T : Tower G ℓ) (a : G → ∀ n, T.M n →ₗ[ℤ_[ℓ]] T.M n) (g) :
    character (withAct T a).space g = LinearMap.trace ℚ_[ℓ] T.space.V (T.spaceMap T (a g)) := rfl

variable {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {U : X.Opens} (e : End (Over.mk f))

variable (U) in
def twisted (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Tower Gal(AlgebraicClosure F/F) ℓ :=
  withAct (tower f U ℓ i) fun g => level U ℓ i (map e ≫ gal f g)

theorem character_eq (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (g) : character (twisted U e ℓ i).space g = LinearMap.trace ℚ_[ℓ] _ (pull U ℓ i (map e ≫ gal f g)) := by
  unfold twisted pull cohomology
  exact character_withAct _ _ g

def pair {f' : X ⟶ Spec (.of k)} (w : e.left ≫ f' = f') (h : IsProper f') : Pair k := ⟨X, f', e.left, w, h⟩

theorem along (he : (show X ⟶ X from e.left) ⁻¹ᵁ U ≤ U) (θ : Gal(CharactersWithLocalConditions.Qb/k) → Gal(AlgebraicClosure F/F)) {f' : X ⟶ Spec (.of k)} (w : e.left ≫ f' = f') (h : IsProper f')
    (c : fibre f ≅ Mixed.fibre f') (fst : c.hom ≫ pullback.fst _ _ = pullback.fst _ _) (key : ∀ g, (map e ≫ gal f (θ g)) ≫ c.hom = c.hom ≫ (pair e w h).act g)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Along θ (twisted U e ℓ i).space ((pair e w h).tower U ℓ i).space := by
  have H := Mixed.hrs Mixed.subs ℤ_[ℓ]
  have L := Move.lawful f U ℓ i
  have le (g) : (map e ≫ gal f g) ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U := fun _ hx => map_le he (gal_le U g hx)
  refine Move.space θ _ _ ⟨fun n => RelativeEtaleCohomology₂.pull c.hom _ _ (EtaleCohomologyTheory.Zn ℓ n) i,
    ⟨Complete.Lefschetz.lawful (A := pair e w h) he i, ⟨L.refl, L.trans, fun g _ _ => red ℓ i (le (θ g)) _ _⟩,
      fun r x => (H.pull_map _ _ _ (EtaleCohomologyTheory.Zn.r r) i x (Move.le fst U)).symm, fun g n x => ?_⟩, fun n => Move.bijective c fst U _ i⟩
  exact (H.pull_comp _ _ _ _ _ _ i x (Complete.Lefschetz.act_le (A := pair e w h) he g) (Move.le fst U)).symm.trans
    ((congrArg (RelativeEtaleCohomology₂.pull · _ _ (EtaleCohomologyTheory.Zn ℓ n) i x) (key g).symm).trans (H.pull_comp _ _ _ _ _ _ i x (Move.le fst U) (le (θ g))))

theorem model {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] (σ : K ≃+* K') (J : Ω ≃+* Ω')
    (hJ : ∀ a, J (algebraMap K Ω a) = algebraMap K' Ω' (σ a)) (f : X ⟶ Spec (.of K')) (a : X ⟶ X) (w : a ≫ f = f) (w' : a ≫ f ≫ spectrumMap₂ σ.toRingHom = f ≫ spectrumMap₂ σ.toRingHom) :
    ∃ c : bc f (algebraMap K' Ω') ≅ bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω), c.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      ∀ (g : Gal(Ω/K)) (g' : Gal(Ω'/K')), (∀ z, g' (J z) = J (g z)) →
        (bcMap _ a w ≫ galMap f (algebraMap K' Ω') (g' : Ω' →+* Ω')) ≫ c.hom = c.hom ≫ bcMap _ a w' ≫ galMap (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap K Ω) (g : Ω →+* Ω) := by
  have big := Field.Geometry.square σ J hJ (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap K' Ω')))
  refine ⟨big.isoPullback, big.isoPullback_hom_fst, fun g g' h => pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Move.gal_fst, IsPullback.isoPullback_hom_fst, Move.gal_fst, ShimuraTowerCohomology.bcMap_fst, ShimuraTowerCohomology.bcMap_fst,
      IsPullback.isoPullback_hom_fst_assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Move.gal_snd, IsPullback.isoPullback_hom_snd, reassoc_of% Move.gal_snd f g',
      reassoc_of% ShimuraTowerCohomology.bcMap_snd a w, reassoc_of% ShimuraTowerCohomology.bcMap_snd a w', IsPullback.isoPullback_hom_snd_assoc, Category.assoc, Functor.specMap_comp_of_comp_eq rfl, Functor.specMap_comp_of_comp_eq rfl]
    exact congrArg (fun x => _ ≫ spectrumMap₂ x) (RingHom.ext h)

theorem move (hf : IsProper f) (he : Keeps U e) {σ : k ≃+* F} {θ} (t : Field.IsChart σ θ) : ∃ (f' : X ⟶ Spec (.of k)) (w : e.left ≫ f' = f') (h : IsProper f'),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (g), LinearMap.trace ℚ_[ℓ] _ (pullBack U ℓ i e * (cohomology f U ℓ i).act (θ g) ^ r) =
      character ((pair e w h).tower U ℓ i).space (g ^ r) := by
  obtain ⟨J, hJ, hθ⟩ := t
  have w : e.left ≫ f ≫ spectrumMap₂ σ.toRingHom = f ≫ spectrumMap₂ σ.toRingHom := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w e))
  have : IsIso (spectrumMap₂ σ.toRingHom) := inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))
  obtain ⟨c, fst, key⟩ := model σ J hJ f e.left (Over.w e) w
  refine ⟨_, w, inferInstance, fun ℓ _ i r g => ?_⟩
  rw [← (along e he.2.le θ w inferInstance c fst (fun g => key g (θ g) (hθ g)) ℓ i).character, character_eq, pull_comp ℓ i (map_le he.2.le) (gal_le U _),
    ← act_pow, map_pow, pullBack_eq, act_eq]

end Action

open FiniteType.Action in
theorem traces (F : Type) [Field F] [NumberField F] : Traces F := by
  intro X f U d hf hd e he
  refine ⟨fun ℓ _ i => ⟨limMap_levelPullBack ℓ i he.2.le, pullBack_commute ℓ i he.2.le⟩, ?_⟩
  obtain ⟨k, _, σ, θ, t⟩ := Move.exists_chart F
  obtain ⟨norm, -, -, -, rest⟩ := Field.st_galois F k σ
  obtain ⟨f', w, h, same⟩ := Action.move e hf he t
  filter_upwards [(AutomorphicRepresentationsGL.plE σ).injective.tendsto_cofinite.eventually
    (rational (pair e w h) (((Over.forget _).mapEnd (Over.mk f)).isOfFinOrder he.1) (U := U) he.2.le hd)] with v hv 𝔓 max lies g frob r
  obtain ⟨g, rfl⟩ := θ.surjective g
  obtain ⟨𝔔, max', lies', iff⟩ := (rest θ t).2.1 v 𝔓 max lies
  refine (hv g ⟨𝔔, max', lies', (norm v).1 ▸ (iff g _).1 frob⟩ r).imp fun a ha ℓ _ away => ?_
  rw [← ha ℓ (mt ((norm v).2 ℓ).1 away), ← map_inv]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (same ℓ i r g⁻¹)

end MainClauses.ArithmeticGeometry.FiniteType
