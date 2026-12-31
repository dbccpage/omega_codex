import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Family

noncomputable section

open Polynomial IsDedekindDomain PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

theorem Jets.injective_of_hasDifferent {O Γ : Type} [CommRing O] [Fintype Γ] [DecidableEq Γ] {𝔭 : Ideal O} {z : Γ → O}
    {𝔡 : ℕ} (h : Jet.HasDifferent 𝔭 z 𝔡) : Function.Injective z := fun γ γ' e => by_contra fun ne => (h γ').2 <| by
  rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩) (sub_eq_zero.2 e.symm)]
  exact zero_mem _

theorem Jets.cyclotomic_eq_prod {O Γ : Type} [CommRing O] [IsDomain O] [Fintype Γ] {ζ : Γ → O} {N : ℕ} (pos : 0 < N)
    (inj : Function.Injective ζ) (prim : ∀ γ, IsPrimitiveRoot (ζ γ) N) (card : Fintype.card Γ = N.totient) :
    cyclotomic N O = ∏ γ, (X - C (ζ γ)) := by
  obtain ⟨γ⟩ := Fintype.card_pos_iff.1 (card ▸ Nat.totient_pos.2 pos)
  have : Finset.univ.map ⟨ζ, inj⟩ = primitiveRoots N O := Finset.eq_of_subset_of_card_le
    (Finset.forall_mem_map.2 fun γ _ => (mem_primitiveRoots pos).2 (prim γ)) (by simp [(prim γ).card_primitiveRoots, card])
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (prim γ), ← this, Finset.prod_map]
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]} {w : ℕ}

theorem HasWeightsIn.exists_systems (h : HasWeightsIn ρ w) (cont : Continuous ρ) (pos : 0 < w) :
    ∃ (a b k : ℕ) (C : Fin k → Matrix n n ℤ_[ℓ]),
    ∀ {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Finite ℤ O] (𝔭 : HeightOneSpectrum O) (j : O →+* PadicAlgClosureIntegers₄ ℓ)
      {e : ℕ}, Function.Injective j → (∀ x, IsUnit (j x) ↔ x ∉ 𝔭.asIdeal) →
      (ℓ : O) ∈ 𝔭.asIdeal ^ e → (ℓ : O) ∉ 𝔭.asIdeal ^ (e + 1) →
    ∀ {Γ Γ' : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Γ'] [DecidableEq Γ'] {z : Γ → O} {ζ : Γ' → O} {t : O}
      {𝔡 𝔡' m : ℕ}, Jet.HasDifferent 𝔭.asIdeal z 𝔡 → Jet.HasDifferent 𝔭.asIdeal (fun γ => ζ γ + t) 𝔡' →
      (∀ γ, IsEisenstein (∏ g, (X - Polynomial.C (j (z g)))) (j (z γ))) →
      (∀ γ, IsPrimitiveRoot (ζ γ) (ℓ ^ (m + 1))) → Fintype.card Γ' = (ℓ ^ (m + 1)).totient →
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (c Δ : ℕ) (Y : ℕ → Submodule O (β → O[X]))
      (σ : β → GalK ℚ_[ℓ]) (κ : Fin k → β → ℤ_[ℓ]), Jet.IsSystem 𝔭.asIdeal c Δ Y ∧
      (∀ s, σ s ∈ inertia ℤ_[ℓ] ℚ_[ℓ]) ∧ (∀ i s, IsUnit (κ i s)) ∧
      (∀ s, (ℓ : ℤ_[ℓ]) ^ a • ρ (σ s)⁻¹ = ∑ i, κ i s ^ w • C i) ∧
      (∃ π, CoversDisc 𝔭.asIdeal (e * b) Δ Y z 𝔡 π ∧ ∀ γ s, j (z (π γ s)) = σ s • j (z γ)) ∧
      ∀ i, ∃ π, CoversDisc 𝔭.asIdeal (e * b) Δ Y (fun γ => ζ γ + t) 𝔡' π ∧
        ∀ γ s, ζ (π γ s) = ζ γ ^ (κ i s).appr (m + 1) := by
  obtain ⟨S, _, _, _, _, _, _⟩ := exists_monicsSplit (PadicAlgClosureIntegers₄ ℓ)[X]
  let _ : Algebra (PadicAlgClosureIntegers₄ ℓ) S := ((algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S).comp C).toAlgebra
  have : IsScalarTower (PadicAlgClosureIntegers₄ ℓ) (PadicAlgClosureIntegers₄ ℓ)[X] S := .of_algebraMap_eq' rfl
  obtain ⟨a, b, k, C, σ, κ, inert, units, formula, move, roots⟩ := h.exists_tower S cont pos
  refine ⟨a, b, k, C, ?_⟩
  intro O _ _ _ 𝔭 j e inj unit mem notMem Γ Γ' _ _ _ _ z ζ t 𝔡 𝔡' m hz hζ eisenstein prim card
  choose c v eq cop value using fun γ => move _ _ (eisenstein γ)
  choose u v' eq' cop' value' using fun γ => roots m _ ((prim γ).map_of_injective inj)
  let c' (γ : Γ') (i : Fin k) := u γ i + algebraMap (PadicAlgClosureIntegers₄ ℓ) S (j t)
  replace value' (γ : Γ') (i : Fin k) (p : Centre ℓ S) : p.1 (c' γ i) = j (ζ γ ^ (κ i p).appr (m + 1) + t) := by
    rw [map_add, value', p.1.commutes, map_add, map_pow]; rfl
  obtain ⟨β, _, _, N, Y, s, system, covers⟩ := exists_system_of_finite 𝔭 inj unit mem notMem
    (((Set.finite_range c).union (Set.finite_range v)).union
      ((Set.finite_range (Function.uncurry c')).union (Set.finite_range (Function.uncurry v')))) (2 * 𝔡 + 2 * 𝔡')
  refine ⟨β, ‹_›, ‹_›, N, _, Y, fun a => σ (s a), fun i a => κ i (s a), system, fun _ => inert _, fun _ _ => units ..,
    fun _ => formula _, ?_, fun i => ?_⟩
  · refine (covers (b := b) hz le_self_add c v (fun γ => ⟨.inl (.inl ⟨γ, rfl⟩), .inl (.inr ⟨γ, rfl⟩)⟩) cop
      (fun γ => by simpa only [map_prod, map_sub, aeval_X, aeval_C] using eq γ) fun p γ γ' h => ?_).imp
      fun π h => ⟨h.1, fun γ a => (h.2 γ a).trans (value ..)⟩
    exact Jets.injective_of_hasDifferent hz (inj (MulAction.injective (σ p) ((value γ p).symm.trans (h.trans (value γ' p)))))
  have injζ : Function.Injective ζ := fun _ _ h => Jets.injective_of_hasDifferent hζ (congrArg (· + t) h)
  refine (covers (b := b) hζ le_add_self (c' · i) (v' · i) (fun γ => ⟨.inr (.inl ⟨(γ, i), rfl⟩), .inr (.inr ⟨(γ, i), rfl⟩)⟩)
    (cop' · i) (fun γ => ?_) fun p γ γ' h => ?_).imp
    fun π h => ⟨h.1, fun γ a => add_right_cancel (inj ((h.2 γ a).trans (value' ..)))⟩
  · rw [← eq', ← map_cyclotomic _ ((algebraMap (PadicAlgClosureIntegers₄ ℓ) S).comp j),
      Jets.cyclotomic_eq_prod (pow_pos (Fact.out : ℓ.Prime).pos _) injζ prim card]
    simp only [c', map_add, add_sub_add_right_eq_sub, eval_map, eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C,
      RingHom.comp_apply]
  obtain ⟨inv, one⟩ := (units i p).exists_right_inv
  have back (γ : Γ') : (ζ γ ^ (κ i p).appr (m + 1)) ^ inv.appr (m + 1) = ζ γ := by
    rw [← pow_mul, pow_eq_pow_of_natCast_eq (j := 1) (prim γ).pow_eq_one, pow_one]
    rw [Nat.cast_mul, natCast_appr, natCast_appr, ← map_mul, one, map_one, Nat.cast_one]
  exact injζ (by rw [← back γ, add_right_cancel (inj ((value' γ i p).symm.trans (h.trans (value' γ' i p)))), back])

end FontaineMazurTheory.DeRham.Kummer
