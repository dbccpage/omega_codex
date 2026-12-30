import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.TwoClusters
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Main

noncomputable section

open Matrix NumberField FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Transfer IsCyclotomicExtension.Rat

namespace FontaineMazurTheory.DeRham

theorem exists_compares {Ω m : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype m] [DecidableEq m]
    {ℓ w : ℕ} [Fact ℓ.Prime] {τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]} (hτ : Continuous τ) (hw : 0 < w)
    (weights : Kummer.WeightsIn w τ) : ∃ (k a : ℕ) (C : ℝ), 0 < k ∧ 0 < a ∧
    ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : FontaineMazurTheory.Places Λ} {models}, HasAllLines G V models →
    ∀ {F F' : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] [Field F'] [NumberField F'] [IsGalois ℚ F']
      {n M : ℕ} [NeZero M] [IsCyclotomicExtension {ℓ ^ (n + a) * M} ℚ F'] {σ : F →+* _} {σ' : F' →+* _}
      (D : FieldLoss G ℓ V σ) (D' : FieldLoss G ℓ V σ'), ℓ.Coprime M →
    ∀ {A : Type} [AddCommGroup A] [Finite A] [DistribMulAction Gal(F/ℚ) A] (f : (m → ℤ_[ℓ]) →+ A),
      Function.Surjective f → (∀ v : A, ℓ ^ n • v = 0) → (∀ g v, restrict Ω F g • f v = f (τ g *ᵥ v)) →
      Loss.Compares A (fun κ : (ZMod (ℓ ^ (n + a) * M))ˣ => (κ.1.val : ZMod (ℓ ^ (n + a))) ^ w)
        (fun κ => (κ.1.val : ZMod M)) k C D.L fun y => D'.L fun γ => y (galEquivZMod _ F' γ) := by
  classical
  have prime : ℓ.Prime := Fact.out
  have e : Ω →+* PadicAlgCl ℓ := (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl ℓ)
  obtain ⟨a, b, k, C, systems⟩ := (weights.hasWeightsIn e).exists_systems (hτ.comp (Kummer.continuous_decomposition e)) hw
  refine ⟨max k 1, a + 1, b * (16 * k ^ 2), by omega, a.succ_pos, ?_⟩
  intro Λ G _ V models all F F' _ _ _ _ _ _ _ n M _ _ σ σ' D D' coprime A _ _ _ f onto kills acts
  obtain ⟨F₁, _, _, _, _, _, σ₁, eq, eq'⟩ := Loss.exists_common_field σ σ'
  obtain ⟨_, _⟩ : ∃ _ : Algebra F₁ Ω, IsScalarTower F F₁ Ω := ⟨(IsAlgClosed.lift : F₁ →ₐ[F] Ω).toAlgebra, .of_algHom _⟩
  obtain ⟨W, Φ, lines⟩ := all F₁ σ₁
  obtain ⟨z, hz⟩ := exists_isCoordinate F prime
  have order : ℓ ^ (n + (a + 1)) * M = ℓ ^ (n + a + 1) * M := rfl
  obtain ⟨z', ζ, hz', root, raises, constant⟩ := Loss.exists_cyclotomic_coordinate F' order coprime
  rw [D.eq_meanLoss eq lines hz, D'.eq_meanLoss eq' lines hz']
  apply Loss.compares_meanLoss Φ prime
  intro 𝔏 mem γ₀ γ₀'
  obtain ⟨g, j, H⟩ := Loss.exists_induces e mem
  obtain ⟨t, ht⟩ := constant _ (under_over F' mem) γ₀'
  have inj := FaithfulSMul.algebraMap_injective (𝓞 F') (𝓞 F₁)
  have points : clusterPoints z' 𝔏 γ₀' = fun γ => algebraMap (𝓞 F') (𝓞 F₁) (γ.1 • ζ) + algebraMap (𝓞 F') (𝓞 F₁) t :=
    funext fun γ => by rw [clusterPoints, ht _ γ.2, map_add]
  have different := hasDifferent_cluster (γ₀ := γ₀') fun γ _ => hz'.ord _ (under_over F' mem) γ
  rw [points] at different
  obtain ⟨β, _, _, c, Δ, Y, s, κ, system, -, -, formula, covers, covers'⟩ := systems 𝔏 j (m := n + a) H.injective H.isUnit
    ((Loss.natCast_mem_pow_iff prime mem).2 le_rfl) ((Loss.natCast_mem_pow_iff prime mem).not.2 (Nat.not_succ_le_self _))
    (hasDifferent_cluster (γ₀ := γ₀) fun γ _ => hz.ord _ (under_over F mem) γ) different (H.isEisenstein mem hz γ₀)
    (fun γ => (root.map_of_injective (f := MulSemiringAction.toRingHom _ _ γ.1) (MulAction.injective γ.1)).map_of_injective inj)
    (by rw [Fintype.card_coe, card_cluster, Loss.index_eq_totient order coprime (under_over F' mem)])
  rw [← points] at covers'
  rw [← mul_assoc, ← Nat.cast_mul]
  intro Z ι _ _ _ seed
  refine Loss.compares_clusterLoss Φ mem hz hz' system (s := galEquivZMod (ℓ ^ (n + (a + 1)) * M) F') (ψ := fun κ => (κ.1.val : ZMod M))
    (χ := fun κ => (κ.1.val : ZMod (ℓ ^ (n + (a + 1)))) ^ w) (κ := fun i b => (κ i b ^ w).toZModPow _)
    (σ := fun b => AlgEquiv.restrictNormalHom F (g⁻¹ * AlgEquiv.restrictNormalHom F₁ (Kummer.decomposition e (s b)) * g))
    (covers.imp fun π h => ⟨h.1, fun γ b => Loss.eq_restrict_mul hz (H.injective ((h.2 γ b).trans (H.smul ..)))⟩)
    (fun i => (covers' i).imp fun π h => ⟨h.1, fun γ b => ?_⟩)
    (fun κ => ((ZMod.isUnit_iff_coprime _ _).2 (ZMod.val_coe_unit_coprime κ).coprime_mul_right_right).pow w)
    (fun γ => Loss.cast_eq_of_mem_cluster (dvd_mul_left ..) prime coprime (under_over F' mem)) (fun r zero v => ?_) seed
  · have := h.2 γ b
    rw [← map_pow, inj.eq_iff, raises, raises, ← pow_mul] at this
    rw [map_pow, ← mul_pow]
    exact congrArg (· ^ w) ((Loss.natCast_eq_of_pow_eq root this).trans (Nat.cast_mul ..))
  obtain ⟨u, hu⟩ := onto (AlgEquiv.restrictNormalHom F g • v)
  rw [← smul_eq_zero_iff_eq (AlgEquiv.restrictNormalHom F g), Finset.smul_sum, ← Loss.sum_eq_zero_of_formula formula (by omega) zero f kills u]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MonoidHom.comp_apply, ← acts, hu, smul_comm]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_smul, smul_inv_smul, ← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply]

end FontaineMazurTheory.DeRham
