import Mathlib

noncomputable section

open Function

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Cyclic

theorem exists_form {B : Type} [AddCommGroup B] [Module (ZMod ℓ) B] {b : B} (hb : b ≠ 0) :
    ∃ φ : B →+ ZMod ℓ, φ b ≠ 0 := by
  by_contra h
  exact hb ((Module.forall_dual_apply_eq_zero_iff (ZMod ℓ) _).1 fun φ =>
    by_contra fun h' => h ⟨φ.toAddMonoidHom, h'⟩)

theorem exists_character_of_additive {Γ A : Type} [Group Γ] [AddCommGroup A] (f : Γ → A)
    (add : ∀ γ δ, f (γ * δ) = f γ + f δ) (tors : ∀ γ, ℓ • f γ = 0) {γ₀ : Γ} (ne : f γ₀ ≠ 0) :
    ∃ χ : Γ →* Multiplicative (ZMod ℓ), χ ≠ 1 ∧ ∀ γ, f γ = 0 → χ γ = 1 := by
  let B : AddSubgroup A := (nsmulAddMonoidHom (α := A) ℓ).ker
  have hB : ∀ b : B, ℓ • b = 0 := fun b => Subtype.ext b.2
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let g : Γ → B := fun γ => ⟨f γ, tors γ⟩
  have hg : g γ₀ ≠ 0 := fun h => ne (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ := @exists_form ℓ _ B _ (AddCommGroup.zmodModule hB) _ hg
  have gadd : ∀ γ δ, g (γ * δ) = g γ + g δ := fun γ δ => Subtype.ext (add γ δ)
  refine ⟨MonoidHom.mk' (fun γ => Multiplicative.ofAdd (φ (g γ))) fun γ δ => by
    rw [gadd, map_add, ofAdd_add], fun h => hφ ?_, fun γ h => ?_⟩
  · exact DFunLike.congr_fun h γ₀
  · have : g γ = 0 := Subtype.ext h
    change Multiplicative.ofAdd (φ (g γ)) = 1
    rw [this, map_zero, ofAdd_zero]

theorem eq_zero_of_divisible {T : Type} [AddCommGroup T] [Module ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T] (x : T)
    (h : ∀ n : ℕ, ∃ s, x = (ℓ : ℤ_[ℓ]) ^ n • s) : x = 0 := by
  have hI : IsLocalRing.maximalIdeal ℤ_[ℓ] ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hℓ : (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  rw [← Submodule.mem_bot ℤ_[ℓ], ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := T) _ hI, Submodule.mem_iInf]
  intro n
  obtain ⟨s, rfl⟩ := h n
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hℓ n) Submodule.mem_top

theorem exists_resolvent {M L : Type} [Field M] [Field L] [Algebra M L] [FiniteDimensional M L]
    (ψ : Gal(L/M) →* Mˣ) : ∃ α : L, α ≠ 0 ∧ ∀ τ : Gal(L/M), τ α = algebraMap M L (ψ τ) * α := by
  classical
  have inj : Injective (fun σ : Gal(L/M) => (σ : L →* L)) := fun σ τ h =>
    AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have ind := (linearIndependent_monoidHom L L).comp _ inj
  obtain ⟨x, hx⟩ : ∃ x : L, ∑ σ : Gal(L/M), algebraMap M L (ψ σ⁻¹) * σ x ≠ 0 := by
    by_contra h
    have h0 := Fintype.linearIndependent_iff.1 ind (fun σ => algebraMap M L (ψ σ⁻¹)) (by
      funext x
      rw [Finset.sum_apply]
      exact by_contra fun h' => h ⟨x, h'⟩) 1
    simp at h0
  refine ⟨_, hx, fun τ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [map_mul, AlgEquiv.commutes, Equiv.coe_mulLeft, ← mul_assoc, ← map_mul, ← Units.val_mul, AlgEquiv.mul_apply,
    mul_inv_rev, map_mul, mul_comm (ψ σ⁻¹), ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem exists_embedding {M : Type} [Field M] {ζ : M} (root : IsPrimitiveRoot ζ ℓ) :
    ∃ c : Multiplicative (ZMod ℓ) →* Mˣ, Injective c := by
  have hu := root.isUnit_unit (Fact.out : ℓ.Prime).ne_zero
  refine ⟨(Subgroup.subtype _).comp (AddEquiv.toMultiplicativeLeft hu.zmodEquivZPowers).toMonoidHom, ?_⟩
  exact Subtype.val_injective.comp (AddEquiv.toMultiplicativeLeft hu.zmodEquivZPowers).injective

end Cyclic

theorem exists_character {Γ T : Type} [Group Γ] [AddCommGroup T] [Module ℤ_[ℓ] T] [Module.Finite ℤ_[ℓ] T]
    (ρ : Γ →* Module.End ℤ_[ℓ] T) (level : ∀ γ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) • s) (ne : ρ ≠ 1) :
    ∃ (χ : Γ →* Multiplicative (ZMod ℓ)) (n : ℕ), χ ≠ 1 ∧ ∀ γ, (∀ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) ^ n • s) → χ γ = 1 := by
  classical
  have ex : ∃ n : ℕ, ¬ ∀ γ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) ^ n • s := by
    by_contra h
    refine ne (MonoidHom.ext fun γ => LinearMap.ext fun t => ?_)
    exact sub_eq_zero.1 (Cyclic.eq_zero_of_divisible (ℓ := ℓ) _ fun n =>
      (by_contra fun h' => h ⟨n, h'⟩ : ∀ γ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) ^ n • s) γ t)
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, (∀ γ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) ^ n • s) ∧
      ¬ ∀ γ t, ∃ s, ρ γ t - t = (ℓ : ℤ_[ℓ]) ^ (n + 1) • s := by
    by_contra h
    obtain ⟨m, hm⟩ := ex
    refine hm ?_
    induction m with
    | zero => exact fun γ t => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ m ih => exact by_contra fun h' => h ⟨m, by_contra fun h'' => h'' (ih h''), h'⟩
  obtain ⟨γ₀, hi⟩ := not_forall.1 hi
  obtain ⟨t, hi⟩ := not_forall.1 hi
  let N : Submodule ℤ_[ℓ] T := LinearMap.range ((ℓ : ℤ_[ℓ]) ^ (n + 1) • LinearMap.id)
  have hN : ∀ x : T, N.mkQ x = 0 ↔ ∃ s, x = (ℓ : ℤ_[ℓ]) ^ (n + 1) • s := fun x => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨s, h⟩ => ⟨s, h.symm⟩, fun ⟨s, h⟩ => ⟨s, h.symm⟩⟩
  obtain ⟨χ, h1, h2⟩ := Cyclic.exists_character_of_additive (ℓ := ℓ) (fun γ => N.mkQ (ρ γ t - t))
    (fun γ δ => by
      obtain ⟨s, hs⟩ := lo δ t
      obtain ⟨s', hs'⟩ := level γ s
      rw [← map_add, ← sub_eq_zero, ← map_sub, hN]
      refine ⟨s', ?_⟩
      rw [pow_succ, mul_smul, ← hs', smul_sub, ← map_smul, ← hs, map_mul, Module.End.mul_apply, map_sub]
      abel)
    (fun γ => by
      obtain ⟨s, hs⟩ := lo γ t
      rw [← map_nsmul, hN]
      refine ⟨s, ?_⟩
      rw [hs, pow_succ', mul_smul, Nat.cast_smul_eq_nsmul])
    (γ₀ := γ₀) (fun h => hi ((hN _).1 h))
  exact ⟨χ, n + 1, h1, fun γ h => h2 γ ((hN _).2 (h t))⟩

theorem exists_kummer {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] [IsGalois M Ω] {ζ : M} (root : IsPrimitiveRoot ζ ℓ)
    (χ : Gal(Ω/M) →* Multiplicative (ZMod ℓ)) (S : Finset Ω) (smooth : ∀ γ : Gal(Ω/M), (∀ s ∈ S, γ s = s) → χ γ = 1) :
    ∃ (α : Ω) (u : M), α ^ ℓ = algebraMap M Ω u ∧ ∀ γ : Gal(Ω/M), γ α = α ↔ χ γ = 1 := by
  classical
  let L := FiniteGaloisIntermediateField.adjoin M (S : Set Ω)
  let r : Gal(Ω/M) →* Gal(L/M) := AlgEquiv.restrictNormalHom L
  have surj : Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hr : ∀ (γ : Gal(Ω/M)) (x : L), ((r γ x : L) : Ω) = γ x := fun γ x =>
    AlgEquiv.restrictNormalHom_apply L.1 γ x
  have ker : r.ker ≤ χ.ker := fun γ h => smooth γ fun s hs => by
    have := hr γ ⟨s, FiniteGaloisIntermediateField.subset_adjoin M (S : Set Ω) hs⟩
    rw [MonoidHom.mem_ker.1 h] at this
    exact this.symm
  let χ' : Gal(L/M) →* Multiplicative (ZMod ℓ) := r.liftOfSurjective surj ⟨χ, ker⟩
  have hχ : ∀ γ, χ' (r γ) = χ γ := fun γ => r.liftOfRightInverse_comp_apply _ _ _ γ
  obtain ⟨c, hc⟩ := Cyclic.exists_embedding root
  obtain ⟨α, h0, hα⟩ := Cyclic.exists_resolvent (c.comp χ')
  have h0' : (α : Ω) ≠ 0 := fun h => h0 (Subtype.ext h)
  have act : ∀ γ : Gal(Ω/M), γ α = algebraMap M Ω (c (χ γ)) * α := fun γ => by
    rw [← hr, hα, ← hχ]
    rfl
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) ((α : Ω) ^ ℓ)).2 fun γ => by
    have : χ γ ^ ℓ = 1 := by
      apply Multiplicative.toAdd.injective
      simp
    rw [map_pow, act, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, this]
    simp
  refine ⟨α, u, hu.symm, fun γ => ?_⟩
  rw [act, mul_eq_right₀ h0', map_eq_one_iff _ (algebraMap M Ω).injective, Units.val_eq_one, map_eq_one_iff _ hc]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
