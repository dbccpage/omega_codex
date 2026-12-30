import Gln.Results.AllFields.AffineReduction.UniversallyAcyclicGluing

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Aff

open AffCoh

theorem chg (hC : St_Chg) (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : γ ⁻¹ᵁ U ≤ V) (i : ℕ)
    (H : ∀ n, Bijective (RelativeEtaleCohomology₂.pull γ U V (ModuleCat.of (ZMod (ℓ ^ (n + 1))) (ZMod (ℓ ^ (n + 1)))) i)) (n : ℕ) : Bijective (RelativeEtaleCohomology₂.pull γ U V (Zn ℓ n) i) := by
  obtain ⟨z, e, he⟩ := hC ℓ n
  cases n with
  | zero => exact ⟨fun x y _ => (z U i).elim x y, fun y => ⟨0, (z V i).elim _ _⟩⟩
  | succ n => exact (bij_iff (e U i).bijective (e V i).bijective fun x => he γ U V i x h).1 (H n)

theorem inv (ℓ : ℕ) [h : Fact ℓ.Prime] (K : Type) [Field K] [CharZero K] : Inv ℓ (Sp K) := by
  have := (IsUnit.mk0 (ℓ : K) (Nat.cast_ne_zero.2 h.out.ne_zero)).map (Scheme.ΓSpecIso (.of K)).inv.hom
  rwa [map_natCast] at this

theorem self {X : Scheme.{0}} (U : X.Opens) : IsAcyclicOn U U.ι := by
  refine ⟨fun y => y.2, fun Λ _ l n _ T T' _ t t' m' _ ht sq => ?_⟩
  have : IsIso m' := (isIso_iff_isOpenImmersion_and_surjective m').2 ⟨MorphismProperty.of_isPullback sq inferInstance, ⟨fun y => by
    have : y ∈ Set.range m' := by rw [range_snd sq, Scheme.Opens.range_ι]; exact ht y
    exact this⟩⟩
  exact ac_iso m'

theorem exist (hG : St_AffGeom) (hA : St_AffCoh) {κ : Type} [Field κ] {X : Scheme.{0}} (f : X ⟶ Sp κ) (hf : IsSeparatedOfFiniteType f) :
    ∃ (M : Scheme.{0}) (m : M ⟶ X), IsAffine M ∧ LocallyOfFiniteType m ∧ IsAcyclicOn ⊤ m := by
  obtain ⟨_, _, _⟩ := id hf
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  refine compact_open_induction_on (P := fun U => ∃ (M : Scheme.{0}) (m : M ⟶ X), IsAffine M ∧ LocallyOfFiniteType m ∧ IsAcyclicOn U m) ⊤ isCompact_univ
    ⟨_, (⊥ : X.Opens).ι, isAffineOpen_bot X, inferInstance, self ⊥⟩ ?_
  rintro S - U ⟨M₁, m₁, _, _, h₁⟩
  have : IsAffine U.1 := U.2
  obtain ⟨M, m, _, _, hg⟩ := hG κ f m₁ U.1.ι hf
  exact ⟨M, m, ‹_›, ‹_›, hA κ f m m₁ U.1.ι S U.1 hf hg h₁ (self U.1)⟩

theorem rel {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) (hL : EtaleTripleLongExactSequence) {l n : ℕ} [Coef Λ l n] {X M T T' : Scheme.{0}} {m : M ⟶ X} (h : IsAcyclicOn ⊤ m) [IsQuasiCompactSeparated T]
    {t : T ⟶ X} {t' : T' ⟶ M} {m' : T' ⟶ T} (hl : Inv l T) (sq : IsPullback t' m' m t) (V : T.Opens) (V' : T'.Opens) (hV : m' ⁻¹ᵁ V = V') (i : ℕ) :
    Bijective (RelativeEtaleCohomology₂.pull m' V V' (ModuleCat.of Λ Λ) i) := by
  subst hV
  obtain ⟨Z, z, _, hz⟩ : ∃ (Z : Scheme.{0}) (z : Z ⟶ T), IsClosedImmersion z ∧ (V : Set T) = (Set.range z)ᶜ :=
    ⟨_, (Scheme.IdealSheafData.vanishingIdeal ⟨(V : Set T)ᶜ, V.2.isClosed_compl⟩).subschemeι, inferInstance, by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact (compl_compl _).symm⟩
  have : IsQuasiCompactSeparated Z := IsQuasiCompactSeparated.of_hom z
  have s := IsPullback.of_hasPullback m' z
  obtain ⟨δ, hδ⟩ := hL Λ
  have t₁ := triple z V hz
  have t₂ := triple (pullback.fst m' z) (m' ⁻¹ᵁ V) (by rw [range_snd s.flip, ← Set.preimage_compl, ← hz]; rfl)
  obtain ⟨i₁, e₁⟩ := (hδ _ _ _ _ t₁).1 (ModuleCat.of Λ Λ)
  obtain ⟨i₂, e₂⟩ := (hδ _ _ _ _ t₂).1 (ModuleCat.of Λ Λ)
  have b₁ (j) := (pull_top H m' _ j).2 (h.2 Λ t t' m' hl (fun _ => trivial) sq j)
  have b₂ (j) := (pull_top H (pullback.snd m' z) _ j).2 (h.2 Λ _ _ _ (hl.pull z) (fun _ => trivial) (s.paste_horiz sq) j)
  have c₁ (j) : (RelativeEtaleCohomology₂.pull (𝟙 T') (m' ⁻¹ᵁ V) ⊤ (ModuleCat.of Λ Λ) j).comp (RelativeEtaleCohomology₂.pull m' V _ _ j) = (RelativeEtaleCohomology₂.pull m' ⊤ ⊤ _ j).comp (RelativeEtaleCohomology₂.pull (𝟙 T) V ⊤ _ j) :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← H.pull_comp _ _ _ _ _ _ _ _ le_rfl le_top, ← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top,
        Category.id_comp, Category.comp_id]
  have c₂ (j) : (RelativeEtaleCohomology₂.pull (pullback.fst m' z) ⊤ ⊤ (ModuleCat.of Λ Λ) j).comp (RelativeEtaleCohomology₂.pull m' ⊤ ⊤ _ j) = (RelativeEtaleCohomology₂.pull (pullback.snd m' z) ⊤ ⊤ _ j).comp (RelativeEtaleCohomology₂.pull z ⊤ ⊤ _ j) :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, ← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, s.w]
  cases i with
  | zero => exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _ (c₁ 0) (c₂ 0) (e₁ 0).1 (e₂ 0).1 (b₁ 0) (b₂ 0).1 i₁ i₂
  | succ i =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (c₂ i)
      (LinearMap.ext ((hδ _ _ _ _ t₁).2.2 _ _ _ _ t₂ m' _ s.w.symm le_top le_rfl _ i)) (c₁ _) (c₂ _)
      (e₁ i).2.1 (e₁ i).2.2 (e₁ _).1 (e₂ i).2.1 (e₂ i).2.2 (e₂ _).1 (b₁ i).2 (b₂ i) (b₁ _) (b₂ _).1

end Aff

open Aff in
theorem aff : RelativeCohomologyLawsAllRings → EtaleTripleLongExactSequence → St_Chg → St_Rels → St_AffGeom → St_AffCoh → St_Aff := by
  intro H hL hC hR hG hA k X f hf
  obtain ⟨M, m, _, _, h⟩ := exist hG hA f hf
  refine ⟨M, m, ‹_›, ‹_›, fun ℓ _ V i n => ?_⟩
  obtain ⟨_, _, _⟩ := hf
  obtain ⟨e, sq, -⟩ := (hR k ℓ).preimage (f := f) m rfl V
  have : IsQuasiCompactSeparated (fibre f) := IsQuasiCompactSeparated.of_hom (pullback.snd f _)
  exact chg hC ℓ _ _ _ e.le i (fun n => rel (H _) hL h ((inv ℓ CharactersWithLocalConditions.Qb).pull (pullback.snd f _)) sq _ _ e i) n

end MainClauses.ArithmeticGeometry.Mixed
