import Gln.PCurvature.GrothendieckKatz.Cover.Normalization.Construction

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace GrothendieckKatz.Normalization

theorem exists_extension_fractionRing {R S : Type} (T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [IsFractionRing S T]
    (D : Derivation R S S) :
    ∃ D' : Derivation R T T, ∀ s, D' (algebraMap S T s) = algebraMap S T (D s) := by
  have : Algebra.FormallyEtale S T := .of_isLocalization (nonZeroDivisors S)
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale R S T
  refine ⟨(h.lift (Algebra.linearMap S T ∘ₗ D.liftKaehlerDifferential)).compDer
    (KaehlerDifferential.D R T), fun s => ?_⟩
  change h.lift (Algebra.linearMap S T ∘ₗ D.liftKaehlerDifferential)
    (KaehlerDifferential.D R T (algebraMap S T s)) = _
  rw [← KaehlerDifferential.map_D R R S T, h.lift_eq]
  simp

variable {X : Scheme.{0}} [IsIntegral X] {M : Type} [Field M] [Algebra X.functionField M]
  (N : Normalization X M) {U V : X.Opens}

theorem section_ext {a b : Γ(N.Y, N.π ⁻¹ᵁ U)} (h : ∀ _ : Nonempty U, N.embed U a = N.embed U b) :
    a = b := by
  by_cases hU : Nonempty U
  · exact N.embed_injective U (h hU)
  · have hbot : N.π ⁻¹ᵁ U = ⊥ := le_bot_iff.1 fun y hy => hU ⟨⟨N.π y, hy⟩⟩
    have : Subsingleton Γ(N.Y, N.π ⁻¹ᵁ U) := hbot ▸ inferInstance
    exact Subsingleton.elim a b

section Nonempty

variable [Nonempty U]

theorem range_embed_mono [Nonempty V] (h : V ≤ U) : (N.embed U).range ≤ (N.embed V).range := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, N.embed_map U V (homOfLE (N.π.preimage_mono h)) a⟩

theorem mem_range_of_locally {z : M}
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (_ : Nonempty V), x ∈ V ∧ V ≤ U ∧ z ∈ (N.embed V).range) :
    z ∈ (N.embed U).range := by
  simp only [RingHom.mem_range] at h
  choose V hV hx hle a ha using fun x : U => h x.1 x.2
  have hcompat : TopCat.Presheaf.IsCompatible N.Y.presheaf (fun x => N.π ⁻¹ᵁ V x) a := fun x y =>
    N.section_ext (U := V x ⊓ V y) fun _ =>
      ((N.embed_map (V x) (V x ⊓ V y) _ (a x)).trans (ha x)).trans
        ((N.embed_map (V y) (V x ⊓ V y) _ (a y)).trans (ha y)).symm
  obtain ⟨b, hb, -⟩ := N.Y.sheaf.existsUnique_gluing' (fun x => N.π ⁻¹ᵁ V x) (N.π ⁻¹ᵁ U)
    (fun x => homOfLE (N.π.preimage_mono (hle x)))
    (fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨N.π y, hy⟩, hx ⟨N.π y, hy⟩⟩) a hcompat
  have x : U := ⟨_, genericPoint_mem U⟩
  exact ⟨b, (N.embed_map U (V x) (homOfLE (N.π.preimage_mono (hle x))) b).symm.trans
    ((congrArg (N.embed (V x)) (hb x)).trans (ha x))⟩

scoped instance appAlgebra (U : X.Opens) : Algebra Γ(X, U) Γ(N.Y, N.π ⁻¹ᵁ U) :=
  (N.π.app U).hom.toAlgebra

scoped instance embedAlgebra : Algebra Γ(N.Y, N.π ⁻¹ᵁ U) M := (N.embed U).toAlgebra

scoped instance isScalarTower_embed : IsScalarTower Γ(X, U) Γ(N.Y, N.π ⁻¹ᵁ U) M :=
  .of_algebraMap_eq fun f => (N.embed_app U f).symm

theorem isIntegralClosure (hU : IsAffineOpen U) :
    IsIntegralClosure Γ(N.Y, N.π ⁻¹ᵁ U) Γ(X, U) M := by
  refine ⟨N.embed_injective U, fun {z} => ⟨N.mem_range U hU z, ?_⟩⟩
  rintro ⟨a, rfl⟩
  have ha : _root_.IsIntegral Γ(X, U) a := IsIntegralHom.isIntegral_app N.π U hU a
  exact ha.algebraMap

theorem exists_derivation_embed [FiniteDimensional X.functionField M] (hU : IsAffineOpen U)
    (D : Derivation ℤ Γ(N.Y, N.π ⁻¹ᵁ U) Γ(N.Y, N.π ⁻¹ᵁ U)) :
    ∃ D' : Derivation ℤ M M, ∀ a, D' (N.embed U a) = N.embed U (D a) := by
  have := N.isIntegralClosure hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := (N.embed_injective U).isDomain
  have := IsIntegralClosure.isFractionRing_of_finite_extension Γ(X, U) X.functionField M
    Γ(N.Y, N.π ⁻¹ᵁ U)
  exact exists_extension_fractionRing M D

end Nonempty

theorem etale (h : ∀ x : X, ∃ (U : X.Opens) (_ : Nonempty U),
    x ∈ U ∧ IsAffineOpen U ∧ Algebra.Etale Γ(X, U) (integralClosure Γ(X, U) M)) : Etale N.π := by
  have hloc : RingHom.HoldsForLocalizationAway.{0} RingHom.Etale := fun R S _ _ _ r _ =>
    RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway hloc).1).2
    fun y => ?_
  obtain ⟨U, _, hy, hU, _⟩ := h (N.π y)
  have := N.isIntegralClosure hU
  have happ : (N.π.app U).hom.Etale := Algebra.Etale.of_equiv
    (IsIntegralClosure.equiv Γ(X, U) (integralClosure Γ(X, U) M) M Γ(N.Y, N.π ⁻¹ᵁ U))
  rw [Scheme.Hom.app_eq_appLE] at happ
  exact ⟨⟨U, hU⟩, ⟨N.π ⁻¹ᵁ U, hU.preimage N.π⟩, hy, le_rfl, happ⟩

end GrothendieckKatz.Normalization
