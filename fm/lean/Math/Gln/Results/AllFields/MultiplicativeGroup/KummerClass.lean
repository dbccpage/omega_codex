import Gln.Results.AllFields.MultiplicativeGroup.KummerInjectivity
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Gm

structure IsKummer {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) (N : ℕ)
    (κ : ∀ {X : Scheme.{0}} (W : X.Opens) {ζ s : Γ(X, ⊤)}, Prim N ζ → IsUnit s → ∀ i : ℕ, RelativeEtaleCohomology₂ W M i →+ RelativeEtaleCohomology₂ W M (i + 1)) : Prop where
  tor {X : Scheme.{0}} (W : X.Opens) (i) (x : RelativeEtaleCohomology₂ W M i) : N • x = 0
  nat {X Y : Scheme.{0}} (γ : Y ⟶ X) (U V) {ζ s ζ' s'} (hζ : Prim N ζ) (hs : IsUnit s) (hζ' : Prim N ζ') (hs' : IsUnit s') (i x) : γ ⁻¹ᵁ U ≤ V → ζ' = fn γ ζ → s' = fn γ s →
    κ V hζ' hs' i (RelativeEtaleCohomology₂.pull γ U V M i x) = RelativeEtaleCohomology₂.pull γ U V M (i + 1) (κ U hζ hs i x)
  pow {X : Scheme.{0}} (W : X.Opens) {ζ s} (hζ : Prim N ζ) (hs : IsUnit s) (a : ℕ) (ha : Prim N (ζ ^ a)) (i x) : a • κ W ha hs i x = κ W hζ hs i x
  one {X : Scheme.{0}} (W : X.Opens) {ζ} (hζ : Prim N ζ) (i x) : κ W hζ isUnit_one i x = 0
  inj {O G : Scheme.{0}} [IsQuasiCompactSeparated O] {q : G ⟶ O} {s} (h : IsGm q s) (V) {ζ} (hζ : Prim N ζ) (i x) : κ (q ⁻¹ᵁ V) (hζ.fn q) h.1 i (RelativeEtaleCohomology₂.pull q V _ M i x) = 0 → x = 0

theorem level (hS : OpenClosedFunctorLaws) (hH : RelativeCohomologyLawsAllRings) (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] : ∃ κ, IsKummer (ModuleCat.of Λ Λ) (l ^ k) κ := by
  obtain ⟨e, he⟩ := (hH Λ).arrow
  obtain ⟨κ, hκ⟩ : ∃ κ : ∀ {X : Scheme.{0}} (W : X.Opens) {ζ s : Γ(X, ⊤)}, Prim (l ^ k) ζ → IsUnit s → ∀ i : ℕ, RelativeEtaleCohomology₂ W (ModuleCat.of Λ Λ) i →+ RelativeEtaleCohomology₂ W (ModuleCat.of Λ Λ) (i + 1),
      ∀ {X : Scheme.{0}} (W : X.Opens) {ζ s : Γ(X, ⊤)} (hζ : Prim (l ^ k) ζ) (hs : IsUnit s) (i : ℕ) (x),
        e W _ (i + 1) (κ W hζ hs i x) = (kap (l ^ k) hζ hs _).act (e W _ i x) ((i + 1 : ℕ) : ℤ) :=
    ⟨fun W _ _ hζ hs i => ((e W _ (i + 1)).symm.toLinearMap ∘ₗ (kap (l ^ k) hζ hs _).actLinearMap i ((i + 1 : ℕ) : ℤ) ∘ₗ (e W _ i).toLinearMap).toAddMonoidHom,
      fun W _ _ hζ hs i x => (e W _ (i + 1)).apply_symm_apply _⟩
  refine ⟨κ, fun W i x => ?_, fun γ U V _ _ _ _ hζ hs hζ' hs' i x _ e₁ e₂ => (e V _ (i + 1)).injective ?_, fun W _ _ hζ hs a ha i x => (e W _ (i + 1)).injective ?_,
    fun W _ hζ i x => (e W _ (i + 1)).injective ?_, fun {O G} _ q s h V _ hζ i x hx => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul]
  · rw [hκ, he, he, hκ, DerivedArrowOver.act_act _ _ _ (Category.id_comp γ) (zero_add _) (by omega) (d := 0 + 1) rfl, kap_nat hζ hs _ hζ' hs' e₁ e₂, Int.negOnePow_zero, one_smul,
      DerivedArrowOver.act_act _ _ _ (Category.comp_id γ) (by omega) (zero_add _) rfl]
  · rw [map_nsmul, hκ, hκ, ← kap_pow hζ hs a ha, DerivedArrowOver.smul_act, Nat.cast_smul_eq_nsmul]
  · rw [hκ, kap_zero hζ _ 1 (one_pow _), map_zero, DerivedArrowOver.act_id_map, DerivedArrowOver.zero_comp]
  · obtain ⟨c, hc⟩ := (hS Λ).iso q V
    have : IsIso (subPull q V (q ⁻¹ᵁ V) ((cst Λ O).obj (ModuleCat.of Λ Λ))) := by rw [← hc]; exact (c.app _).isIso_hom
    have E := hκ (q ⁻¹ᵁ V) (hζ.fn q) h.1 i (RelativeEtaleCohomology₂.pull q V _ _ i x)
    rw [hx, map_zero, he] at E
    exact (e V _ i).map_eq_zero_iff.1 (Gm.inj h hζ (bounded_single₂ _) ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.comp_isIso' this inferInstance)) _ E.symm)

theorem adic (hS : OpenClosedFunctorLaws) (hH : RelativeCohomologyLawsAllRings) (C : St_Chg) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : ∃ κ, IsKummer (Zn ℓ (n + 1)) (ℓ ^ (n + 1)) κ := by
  obtain ⟨-, e, he⟩ := C ℓ (n + 1)
  obtain ⟨κ₀, K⟩ := level hS hH (ZMod (ℓ ^ (n + 1)))
  obtain ⟨κ, hκ⟩ : ∃ κ : ∀ {X : Scheme.{0}} (W : X.Opens) {ζ s : Γ(X, ⊤)}, Prim (ℓ ^ (n + 1)) ζ → IsUnit s → ∀ i : ℕ, RelativeEtaleCohomology₂ W (Zn ℓ (n + 1)) i →+ RelativeEtaleCohomology₂ W (Zn ℓ (n + 1)) (i + 1),
      ∀ {X : Scheme.{0}} (W : X.Opens) {ζ s : Γ(X, ⊤)} (hζ : Prim (ℓ ^ (n + 1)) ζ) (hs : IsUnit s) (i : ℕ) (x), κ W hζ hs i (e W i x) = e W (i + 1) (κ₀ W hζ hs i x) :=
    ⟨fun W _ _ hζ hs i => (e W (i + 1)).toAddMonoidHom.comp ((κ₀ W hζ hs i).comp (e W i).symm.toAddMonoidHom),
      fun W _ _ hζ hs i x => congrArg (fun y => e W (i + 1) (κ₀ W hζ hs i y)) ((e W i).symm_apply_apply x)⟩
  refine ⟨κ, fun W i x => ?_, fun γ U V _ _ _ _ hζ hs hζ' hs' i x h e₁ e₂ => ?_, fun W _ _ hζ hs a ha i x => ?_, fun W _ hζ i x => ?_, fun h V _ hζ i x hx => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := (e _ i).surjective x
  · rw [← map_nsmul, K.tor, map_zero]
  · rw [← he γ U V i x h, hκ, hκ, K.nat γ U V hζ hs hζ' hs' i x h e₁ e₂, he γ U V _ _ h]
  · rw [hκ, hκ, ← map_nsmul, K.pow]
  · rw [hκ, K.one, map_zero]
  · rw [← he _ V _ i x le_rfl, hκ, (e _ _).map_eq_zero_iff] at hx
    rw [K.inj h V hζ i x hx, map_zero]

theorem smul_eq {ℓ n : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] (c : ℤ_[ℓ]) (y : M) (h : ℓ ^ n • y = 0) :
    c • y = (PadicInt.toZModPow n c).val • y := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have m : c - ((PadicInt.toZModPow n c).val : ℕ) ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[ℓ] →+* ZMod (ℓ ^ n)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at m
  obtain ⟨b, hb⟩ := m
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_eq_zero, ← sub_smul, ← hb, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h, smul_zero]

theorem galois_pullback_const {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (g : Gal(CharactersWithLocalConditions.Qb/k)) (ζ : CharactersWithLocalConditions.Qb) :
    fn (gal f g) (cn (X := fibre f) (pullback.snd _ _) ζ) = cn (X := fibre f) (pullback.snd _ _) (g ζ) := by
  rw [cn, ← gam_fn_comp, galMap_snd f _ _ (RingHom.ext g.commutes), gam_fn_comp]
  exact congrArg (fn _) (congrArg (fun φ => φ.hom ζ) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)))).symm

end Gm

open Gm in
theorem gmLevel : OpenClosedFunctorLaws → RelativeCohomologyLawsAllRings → St_Chg → St_Rels → St_GmLevel := by
  intro hS hH C R k ℓ hℓ O G f q s V i n hf h
  rcases n with _ | n
  · have z := @(C ℓ 0).1
    exact ⟨0, fun _ _ _ => (z _ i).elim _ _, fun _ _ => (z _ (i + 1)).elim _ _, fun _ _ _ _ _ => (z _ (i + 1)).elim _ _⟩
  have := Over.qs hf
  obtain ⟨κ, K⟩ := adic hS hH C ℓ n
  obtain ⟨ζ, hζ⟩ := exists_prim_pow_of_isAlgClosed (κ := CharactersWithLocalConditions.Qb) (l := ℓ) (k := n + 1) (Nat.cast_ne_zero.2 hℓ.out.ne_zero)
  obtain ⟨e₁, sq, e₂⟩ := (R k ℓ).preimage (f := f) q rfl V
  have h' := Gm.bc h sq
  have hO := hζ.cn (X := fibre f) (pullback.snd _ _)
  have hG := hO.fn (UnitarySimilitudeShimura.bcMap (f := q ≫ f) _ q rfl)
  refine ⟨(κ _ hG h'.1 i).comp (relPull f ℓ q rfl V (q ⁻¹ᵁ V) i (n + 1)).toAddMonoidHom, (injective_iff_map_eq_zero _).2 fun x hx => K.inj h' _ hO i x ?_,
    fun g x => ?_, fun e he he' hs x => ?_⟩
  · rw [e₁]
    exact hx
  · have E : fn (UnitarySimilitudeShimura.bcMap (f := q ≫ f) _ q rfl) (cn (X := fibre f) (pullback.snd _ _) ζ) ^ (PadicInt.toZModPow (n + 1) (chi ℓ k 1 g)).val =
        fn (gal (q ≫ f) g) (fn (UnitarySimilitudeShimura.bcMap (f := q ≫ f) _ q rfl) (cn (X := fibre f) (pullback.snd _ _) ζ)) := by
      rw [← gam_fn_comp, (e₂ g).2, gam_fn_comp, galois_pullback_const, show g ζ = _ from cyclotomicCharacter.spec ℓ g.toRingEquiv ζ hζ.1, chi, pow_one]
      simp only [cn, fn, map_pow]
    have N := K.nat (gal (q ≫ f) g) _ _ hG h'.1 (E ▸ hG.fn _) h'.1 i (relPull f ℓ q rfl V (q ⁻¹ᵁ V) i (n + 1) x)
      (((R k ℓ).preimage (f := q ≫ f) (𝟙 G) rfl (q ⁻¹ᵁ V)).2.2 g).1.le E (by rw [← gam_fn_comp, gal_fst])
    refine (congrArg (κ _ hG h'.1 i) (((R k ℓ).pull q rfl V _ i le_rfl).act g (n + 1) x)).trans ((K.pow _ hG h'.1 _ (E ▸ hG.fn _) i _).symm.trans ?_)
    exact (congrArg (_ • ·) N).trans (smul_eq _ _ (K.tor _ _ _)).symm
  · obtain ⟨r₁, sq', -⟩ := (R k ℓ).preimage (f := q ≫ f) e he (q ⁻¹ᵁ V)
    rw [← Scheme.Hom.comp_preimage e q, he', Scheme.Hom.id_preimage] at r₁
    exact (K.nat _ _ _ hG h'.1 (hG.fn _) isUnit_one i _ r₁.le rfl (by rw [← gam_fn_comp, ← sq'.w, gam_fn_comp, hs]; exact (map_one _).symm)).symm.trans (K.one _ _ _ _)

end MainClauses.ArithmeticGeometry.Mixed
