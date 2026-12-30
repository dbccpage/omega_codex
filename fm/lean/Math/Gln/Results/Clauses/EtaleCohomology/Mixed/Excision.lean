import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory Function

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Excision₂

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}}

theorem isZero_derivedEtalePullback_single (γ : Y ⟶ X) {F : Sh Λ X} (h : IsZero ((pb Λ γ).obj F)) : IsZero ((derivedEtalePullback Λ γ).obj ((singleTerm₂ Λ X).obj F)) :=
  ((singleTerm₂ Λ Y).map_isZero h).of_iso (((pb Λ γ).mapDerivedCategorySingleFunctor 0).app F)

theorem zero_push {f : Y ⟶ X} {K : D Λ Y} {L : D Λ X} {φ : DerivedArrowOver f 0 K L} (h : φ.IsPush) (hK : IsZero K) : IsZero L :=
  (IsZero.iff_id_eq_zero L).2 (((DerivedArrowOver.isPush_iff_univ φ).1 h L).1 (((shiftFunctor _ (0 : ℤ)).map_isZero hK).eq_of_tgt _ _))

theorem isPush [IsQuasiCompactSeparated X] (π : Y ⟶ X) (V : X.Opens) (hπ : UniversalPushforwardBaseChange Λ π) [IsIso (π ∣_ V)] {K : D Λ Y} {J : D Λ X} [K.IsGE 0]
    (φ : DerivedArrowOver π 0 K J) (hφ : φ.IsCartesianOfDegree) (hJ : ∀ x : GPt X, x.pt ∉ V → IsZero ((derivedEtalePullback Λ x.x).obj J))
    (hK : ∀ {T : Scheme.{0}} (g : T ⟶ Y), (∀ y, π (g y) ∉ V) → IsZero ((derivedEtalePullback Λ g).obj K)) : φ.IsPush := by
  obtain ⟨L, ψ, -, hψ⟩ := DerivedArrowOver.exists_push π K 0
  obtain ⟨τ, hτ⟩ := (hψ 0 0 rfl J).2 φ
  obtain ⟨t, rfl⟩ := ofD₀_surj4j τ
  replace hτ : ψ.comp (DerivedArrowOver.ofD₀ t) π 0 = φ := hτ
  have bc : ∀ x : GPt X, BCAlong Λ π x.x := fun x => by
    have : IsQuasiCompactSeparated (Sp x.Ω) := ⟨inferInstance, inferInstance⟩
    exact hπ π (𝟙 _) (𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) x.x
  have : IsIso t := isIso_of_small4j t fun x _ => by
    by_cases h : x.pt ∈ V
    · obtain ⟨y, hy⟩ := lift3e V.ι x.x ⟨⟨_, h⟩, rfl⟩
      have sq := (IsPullback.of_hasPullback (π ∣_ V) y).paste_horiz (isPullback_morphismRestrict π V).flip
      rw [hy] at sq
      obtain ⟨ψ', H⟩ := exists_isBC_cart sq ψ
      have c := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ').1 (bc x _ _ _ _ H ⟨0, inferInstance⟩ hψ)
      have c₁ := c.comp H.c₂ sq.w.symm (add_zero 0)
      refine isIso_derivedPullback_map_of_factor (y := inv (pullback.snd (π ∣_ V) y)) ((IsIso.inv_comp_eq _).2 sq.w) t
        (isIso_map_of_comp4j _ t c₁ ?_)
      have w := H.w
      rw [w, DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id π) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hτ]
      exact H.c₁.comp hφ _ _
    · have sq := IsPullback.of_hasPullback π x.x
      obtain ⟨ψ', H⟩ := exists_isBC_cart sq ψ
      refine (hJ x h).isIso (zero_push (bc x _ _ _ _ H ⟨0, inferInstance⟩ hψ) (hK _ fun y hy => h ?_)) _
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply,
        Subsingleton.elim (α := PrimeSpectrum x.Ω) (pullback.snd π x.x y) (IsLocalRing.closedPoint x.Ω)] at hy
      exact hy
  rw [← hτ]
  exact hψ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofD₀_isCartesianOfDegree t).2 this)) _ _

end Excision₂

theorem exc (hS : OpenClosedFunctorLaws) (hH : RelativeCohomologyLawsAllRings) : St_Exc := by
  intro Λ _ X Y _ π V hπ hV M i
  obtain ⟨e, he⟩ := (hH Λ).arrow
  obtain ⟨c, hc⟩ := (hS Λ).iso π V
  have : IsIso (subPull π V (π ⁻¹ᵁ V) ((cst Λ X).obj M)) := by rw [← hc]; exact (c.app _).isIso_hom
  have hp := Excision₂.isPush π V hπ (DerivedArrowOver.ofSh (subPull π V (π ⁻¹ᵁ V) _ ≫ (sub Λ (π ⁻¹ᵁ V)).map ((constantSheafPullbackIso Λ π).hom.app M)))
    ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 (IsIso.comp_isIso' this inferInstance))
    (fun x h => Excision₂.isZero_derivedEtalePullback_single _ ((hS Λ).outside x.x V _ fun t ht => h (by
      rw [Subsingleton.elim (α := PrimeSpectrum x.Ω) t (IsLocalRing.closedPoint x.Ω)] at ht; exact ht)))
    fun g h => Excision₂.isZero_derivedEtalePullback_single _ ((hS Λ).outside g _ _ h)
  have hb := (hp.acyc i i (zero_add _)).comp (e V M i).bijective
  refine (Bijective.of_comp_iff' (e (π ⁻¹ᵁ V) M i).bijective _).1 ?_
  convert hb using 1
  funext x
  exact he π V _ M i x

end MainClauses.ArithmeticGeometry.Mixed
