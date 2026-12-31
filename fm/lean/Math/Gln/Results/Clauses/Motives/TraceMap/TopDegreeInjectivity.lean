import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GysinClasses

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated lcEquiv IsWt)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Prime

variable {Λ : Type} [CommRing Λ] {X C : Scheme.{0}}

abbrev val (y : EtaleHypercohomology (done Λ X) 0) : LocallyConstant X (ModuleCat.of Λ Λ) := lcEquiv X (ModuleCat.of Λ Λ) y

theorem val_act (f : C ⟶ X) (y : EtaleHypercohomology (done Λ X) 0) (x : C) : val ((DerivedArrowOver.u f).act y 0) x = val y (f x) := EtaleCohomologyTheory.lcEquiv_act f _ y x

theorem exists_pull {T : Scheme.{0}} (g : T ⟶ X) {P : EtaleCohomologyTheory.D Λ X} (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) :
    ∃ τ' : DerivedArrowOver (𝟙 T) 0 (done Λ T) _, τ'.comp (DerivedArrowOver.cartesianArrow g P) g 0 = (DerivedArrowOver.u g).comp τ g 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree g P).bij (𝟙 T) g (Category.id_comp _) 0 0 rfl _).2 _

variable {Ω : Type} [Field Ω] {c : C ⟶ X} {P : EtaleCohomologyTheory.D Λ X} {u : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}

theorem isWt_congr {x : Sp Ω ⟶ X} {m m' : (Sp Ω ⟶ C) → Λ} (h : IsWt u τ x m) (e : ∀ z, z ≫ c = x → m z = m' z) : IsWt u τ x m' := by
  intro X' g' c' P' φ' χ hb τ' hτ n w
  rw [h φ' χ hb τ' hτ n w]
  refine finsum_congr fun a => ?_
  rw [e _ (by rw [Category.assoc, hb.sq.w, ← Category.assoc, a.2, Category.id_comp])]

theorem val_eq {x : Sp Ω ⟶ X} {m : (Sp Ω ⟶ C) → Λ} (h : IsWt u τ x m) (w : EtaleHypercohomology P 0) (b : Sp Ω ⟶ C) (hb : b ≫ c = x)
    (h₀ : ∀ b' : Sp Ω ⟶ C, b' ≫ c = x → b' ≠ b → val (u.act w 0) (b' (EtaleCohomologyTheory.Loc.pt Ω)) = 0)
    (h₁ : val (u.act w 0) (b (EtaleCohomologyTheory.Loc.pt Ω)) = (1 : Λ)) : val (τ.act w 0) (x (EtaleCohomologyTheory.Loc.pt Ω)) = m b := by
  have sq := IsPullback.of_hasPullback c x
  obtain ⟨φ₁, hφ⟩ := EtaleCohomologyTheory.exists_isBC sq u (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow x P) (EtaleCohomologyTheory.Loc.isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨τ₁, hτ⟩ := exists_pull x τ
  have H := h φ₁ _ hφ τ₁ hτ 0 ((DerivedArrowOver.cartesianArrow x P).act w 0)
  have e : ((EtaleCohomologyTheory.baseChangeSectionEquiv sq).symm ⟨b, hb⟩).1 ≫ pullback.fst c x = b := congrArg Subtype.val ((EtaleCohomologyTheory.baseChangeSectionEquiv sq).apply_symm_apply ⟨b, hb⟩)
  rw [EtaleCohomologyTheory.act_act_eq_u_act_of_comp_eq hτ, hφ.baseChange_act_comm, finsum_eq_single _ ((EtaleCohomologyTheory.baseChangeSectionEquiv sq).symm ⟨b, hb⟩)] at H
  · rw [← val_act, H, val, map_smul, LocallyConstant.smul_apply, val_act, val_act, ← Scheme.Hom.comp_apply, e, h₁]
    exact mul_one _
  · intro a ha
    have : (DerivedArrowOver.u a.1).act ((DerivedArrowOver.u (pullback.fst c x)).act (u.act w 0) 0) 0 = 0 := by
      apply (lcEquiv _ (ModuleCat.of Λ Λ)).injective
      ext p
      obtain rfl : p = EtaleCohomologyTheory.Loc.pt Ω := Subsingleton.elim _ _
      rw [val_act, val_act, ← Scheme.Hom.comp_apply, map_zero]
      exact h₀ _ (EtaleCohomologyTheory.baseChangeSectionEquiv sq a).2 fun e' => ha ((EtaleCohomologyTheory.baseChangeSectionEquiv sq).eq_symm_apply.2 (Subtype.ext e'))
    rw [this, smul_zero]

theorem exists_val [IsFinite c] [IsAlgClosed Ω] (hu : u.IsPush) (V : X.Opens) [Etale (c ∣_ V)] :
    ∃ w : EtaleHypercohomology ((EtaleCohomologyTheory.derivedEtalePullback Λ (c ∣_ V ≫ V.ι)).obj P) 0, ∀ (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) _),
      τ'.comp (DerivedArrowOver.cartesianArrow (c ∣_ V ≫ V.ι) P) (c ∣_ V ≫ V.ι) 0 = (DerivedArrowOver.u (c ∣_ V ≫ V.ι)).comp τ (c ∣_ V ≫ V.ι) 0 →
      ∀ (z : Sp Ω ⟶ (c ⁻¹ᵁ V).toScheme) m, IsWt u τ (z ≫ c ∣_ V ≫ V.ι) m → val (τ'.act w 0) (z (EtaleCohomologyTheory.Loc.pt Ω)) = m (z ≫ (c ⁻¹ᵁ V).ι) := by
  have sq := (IsPullback.of_hasPullback (c ∣_ V) (c ∣_ V)).paste_horiz (isPullback_morphismRestrict c V).flip
  obtain ⟨φ₁, hφ⟩ := EtaleCohomologyTheory.exists_isBC sq u (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow _ P) (EtaleCohomologyTheory.Loc.isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h₁ : φ₁.IsPush := EtaleCohomologyTheory.baseChangeAlong_integral c _ φ₁ u _ _ hφ (EtaleCohomologyTheory.Loc.bdd_one _) hu
  have hc : IsClopen (Set.range (pullback.diagonal (c ∣_ V))) :=
    ⟨(pullback.diagonal (c ∣_ V)).isClosedEmbedding.isClosed_range, (pullback.diagonal (c ∣_ V)).isOpenEmbedding.isOpen_range⟩
  obtain ⟨w, hw⟩ := h₁.wtSurj 0 ((lcEquiv _ (ModuleCat.of Λ Λ)).symm (LocallyConstant.charFn Λ hc))
  refine ⟨w, fun τ τ' hτ z m hm => ?_⟩
  have := val_eq ((EtaleCohomologyTheory.IsWt.bc hφ hτ z m).1 hm) w (z ≫ pullback.diagonal (c ∣_ V)) (by simp) (fun b hb hne => ?_) ?_
  · simpa using this
  · rw [hw, val, LinearEquiv.apply_symm_apply]
    refine Set.indicator_of_notMem (fun h => hne ?_) _
    obtain ⟨b', rfl⟩ := EtaleCohomologyTheory.Loc.lift_pt _ b h
    rw [← hb]
    simp
  · rw [hw, val, LinearEquiv.apply_symm_apply]
    rw [Scheme.Hom.comp_apply]
    exact Set.indicator_of_mem (Set.mem_range_self _) _

theorem separate (l k : ℕ) [h : Coef Λ l k] {H : Type*} [AddCommGroup H] [Module Λ H] (y : H) (hy : ∀ φ : H →ₗ[Λ] Λ, φ y = 0) : y = 0 := by
  obtain ⟨hl, hk, ⟨e⟩⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hk
  have : Fact l.Prime := ⟨hl⟩
  let : Module (ZMod (l ^ (n + 1))) H := Module.compHom H e.symm.toRingHom
  refine DeRhamComparison.Duality.separate (p := l) (n := n) y fun φ => e.symm.injective ?_
  rw [map_zero]
  refine hy ⟨⟨fun x => e.symm (φ x), fun a b => by rw [map_add, map_add]⟩, fun r x => ?_⟩
  have : r • x = e r • x := by
    change _ = e.symm (e r) • x
    rw [e.symm_apply_apply]
  simp only [this, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, RingHom.id_apply]

end Prime

open Chow.Prime in
theorem st_injective (space : All SpaceLevel) (generic : All Generic) : All Injective := by
  intro Λ _ l k _ κ _ _ hl d T _ φ _ P u hu V hV hφ τ hτ
  have key : ∀ σ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P, ∃ c : Λ, σ = c • τ := fun σ => by
    obtain ⟨w, hw⟩ := exists_val (Ω := κ) hu V
    obtain ⟨σ', hσ'⟩ := exists_pull (φ ∣_ V ≫ V.ι) σ
    obtain ⟨τ', hτ'⟩ := exists_pull (φ ∣_ V ≫ V.ι) τ
    have : PreirreducibleSpace (φ ⁻¹ᵁ V).toScheme := (φ ⁻¹ᵁ V).ι.isOpenEmbedding.preirreducibleSpace
    obtain ⟨c, hc⟩ := (val (σ'.act w 0)).exists_eq_const
    obtain ⟨V', hV', h'⟩ := hτ
    have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
    have h0 : σ + (-(c : Λ)) • τ = 0 := by
      refine (generic Λ l k κ hl d T φ P u hu V hV hφ).2 _ ⟨V ⊓ V', ?_, fun p hp hpV => ?_⟩
      · obtain ⟨x⟩ := hV
        obtain ⟨x'⟩ := hV'
        obtain ⟨y, hy⟩ := nonempty_preirreducible_inter V.2 V'.2 ⟨x.1, x.2⟩ ⟨x'.1, x'.2⟩
        exact ⟨⟨y, hy⟩⟩
      · obtain ⟨m, hm⟩ := EtaleCohomologyTheory.exists_wt hu (σ + (-(c : Λ)) • τ) p
        refine isWt_congr hm fun z hz => ?_
        obtain ⟨z, rfl⟩ := EtaleCohomologyTheory.Loc.lift_pt (φ ⁻¹ᵁ V).ι z (by
          rw [Scheme.Opens.range_ι]
          exact (hpV ⟨EtaleCohomologyTheory.Loc.pt κ, by rw [← hz, Scheme.Hom.comp_apply]⟩).1)
        rw [Category.assoc, ← morphismRestrict_ι] at hz
        subst hz
        have e₁ := hw τ τ' hτ' z _ (h' _ hp fun x hx => (hpV hx).2)
        rw [← hw _ (σ' + (-(c : Λ)) • τ') (by rw [DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, hσ', hτ']) z m hm,
          DerivedArrowOver.add_act _ _ _ (zero_add 0), DerivedArrowOver.smul_act _ _ _ (zero_add 0), val, map_add, map_smul, LocallyConstant.add_apply, LocallyConstant.smul_apply, e₁]
        change val (σ'.act w 0) _ + _ = _
        rw [hc]
        change (c : Λ) + -(c : Λ) * 1 = 0
        ring
    exact ⟨c, by rw [neg_smul, add_neg_eq_zero] at h0; exact h0⟩
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := Λ) hl d
  obtain ⟨a, ha⟩ := hu.bdd (EtaleCohomologyTheory.Loc.bdd_one _)
  have := EtaleCohomologyTheory.isLE_push_integral4h φ _ hu
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨w, rfl⟩ := hu.wtSurj _ y
  rw [EtaleCohomologyTheory.trL_act_of_isPush] at hy
  have : w = 0 := separate (Λ := Λ) l k w fun f => by
    obtain ⟨σ, rfl⟩ := (ht _ (space Λ l k κ hl d).1 P a 0 _ 0 (zero_add _)).2 f
    obtain ⟨c, rfl⟩ := key σ
    change t _ ((c • τ).act w _ (zero_add _)) = 0
    rw [DerivedArrowOver.smul_act _ _ _ (zero_add _), hy, smul_zero, map_zero]
  rw [this, EtaleCohomologyTheory.Loc.act_zero]

end MainClauses.ArithmeticGeometry.Chow
