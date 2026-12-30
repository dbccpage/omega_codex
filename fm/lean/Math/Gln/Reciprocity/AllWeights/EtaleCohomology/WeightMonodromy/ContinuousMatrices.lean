import Mathlib

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Finite

variable {F L Ω : Type} [Field F] [Field L] [Field Ω]

theorem exists_finset [Algebra F Ω] (E : IntermediateField F Ω) [FiniteDimensional F E] :
    ∃ S : Finset Ω, ∀ γ : Gal(Ω/F), (∀ s ∈ S, γ s = s) → ∀ x : E, γ x = x := by
  classical
  refine ⟨Finset.univ.image fun j => (Module.finBasis F E j : Ω), fun γ hγ x => ?_⟩
  have key : γ.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    (Module.finBasis F E).ext fun j => hγ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact LinearMap.congr_fun key x

theorem continuous_restrictScalars [Algebra F L] [Algebra L Ω] [Algebra F Ω] [IsScalarTower F L Ω] [Algebra.IsIntegral L Ω] :
    Continuous fun γ : Gal(Ω/L) => (γ.restrictScalars F : Gal(Ω/F)) := by
  refine continuous_of_continuousAt_one (AlgEquiv.restrictScalarsHom F : Gal(Ω/L) →* Gal(Ω/F)) fun U hU => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hU⟩ := hU
  obtain ⟨S, hS⟩ := exists_finset E
  have near : ∀ᶠ γ : Gal(Ω/L) in nhds 1, ∀ s ∈ S, γ s = s :=
    (Filter.eventually_all_finset S).2 fun s _ =>
      (stabilizer_isOpen_of_isIntegral (K := L) s).mem_nhds (MulAction.stabilizer Gal(Ω/L) s).one_mem
  rw [Filter.mem_map]
  filter_upwards [near] with γ hγ
  exact hU ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hS (γ.restrictScalars F) hγ ⟨x, hx⟩)

theorem exists_factor {A : Type} [CommRing A] [Algebra L Ω] (a : A →+* Ω) (mem : ∀ x, a x ∈ Set.range (algebraMap L Ω)) :
    ∃ a₀ : A →+* L, (algebraMap L Ω).comp a₀ = a := by
  choose c hc using mem
  have inj := (algebraMap L Ω).injective
  exact ⟨{ toFun := c
           map_one' := inj (by simp [hc])
           map_mul' := fun x y => inj (by simp [hc])
           map_zero' := inj (by simp [hc])
           map_add' := fun x y => inj (by simp [hc]) }, RingHom.ext hc⟩

theorem exists_matrices {Γ V : Type} [Group Γ] [AddCommGroup V] [Module F V] {r : ℕ} (b : Module.Basis (Fin r) F V) (φ : F →+* L)
    (u : Γ → V →ₗ[F] V) (one : u 1 = LinearMap.id) (mul : ∀ g h, u (g * h) = u g ∘ₗ u h) :
    ∃ ρ : Γ →* GL (Fin r) L, ∀ g, (ρ g).val = (LinearMap.toMatrix b b (u g)).map φ := by
  let m : Γ →* Matrix (Fin r) (Fin r) L :=
    { toFun := fun g => (LinearMap.toMatrix b b (u g)).map φ
      map_one' := by rw [one, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero φ) (map_one φ)]
      map_mul' := fun g h => by rw [mul, LinearMap.toMatrix_comp b b b, Matrix.map_mul] }
  exact ⟨m.toHomUnits, fun g => rfl⟩

theorem continuous_of_entries {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace L] {r : ℕ}
    (ρ : Γ →* GL (Fin r) L) (h : ∀ i j, Continuous fun g => (ρ g).val i j) : Continuous ρ := by
  have hv : Continuous fun g => (ρ g).val := continuous_matrix h
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp continuous_inv

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Finite
