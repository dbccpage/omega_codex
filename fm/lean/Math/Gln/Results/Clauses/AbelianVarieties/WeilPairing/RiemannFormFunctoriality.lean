import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian

namespace WeilPairingPoints
variable {k : Type} [Field k] {A : AbelianVariety k}

theorem form_add [IsAlgClosed k] {ℓ n : ℕ} [Fact ℓ.Prime] {S : Coord ℓ n A.Pt} {ζ : ℕ → k} {𝓛 𝓜 𝓝 : A.X.left.Modules} {Ψ Ψ' : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hℓ : (ℓ : k) ≠ 0)
    (hζ : IsRootSystem ℓ ζ) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h : IsForm A S 𝓛 ζ Ψ) (h' : IsForm A S 𝓜 ζ Ψ') (e : Nonempty (𝓝 ≅ 𝓛 ⊗ 𝓜)) :
    IsForm A S 𝓝 ζ (Ψ + Ψ') := by
  obtain ⟨hA, hc, -, -⟩ := to_bundle.1 k A
  refine ⟨fun i j => norm_add_le (h.1 i j) (h'.1 i j), fun m c a b ha hb hm => ?_⟩
  obtain ⟨c₁, h₁⟩ := exists_nat _ (norm_dot ha (norm_mulVec h.1 hb)) m
  obtain ⟨c₂, h₂⟩ := exists_nat _ (norm_dot ha (norm_mulVec h'.1 hb)) m
  have hz : ζ m ^ c = ζ m ^ c₁ * ζ m ^ c₂ := by
    rw [← pow_add, pow_eq_iff (hζ m).1]
    have e : (c : ℚ_[ℓ]) - (c₁ + c₂ : ℕ) = -(a ⬝ᵥ (Ψ + Ψ') *ᵥ b - c) + ((a ⬝ᵥ Ψ *ᵥ b - c₁) + (a ⬝ᵥ Ψ' *ᵥ b - c₂)) := by
      rw [add_mulVec, dotProduct_add]; push_cast; ring
    rw [e]
    exact norm_add_le (by rwa [norm_neg]) (norm_add_le h₁ h₂)
  rw [hz]
  exact RiemannForm.isLevelPairingValue_mul_of_iso_tensor k A.X.hom (law A.X) hc hA 𝓛 h𝓛 𝓜 h𝓜 𝓝 e (ℓ ^ m) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) (pt hc _) (pt hc _)
    ((nsmul_pt hc _ _).2 (p_torsion S ha m)) ((nsmul_pt hc _ _).2 (p_torsion S hb m)) _ _ (h.2 m c₁ a b ha hb h₁) (h'.2 m c₂ a b ha hb h₂)

end WeilPairingPoints
open WeilPairingPoints

theorem form_functor (h₁ : St_pairing_pull) (h₂ : St_form) : St_form_functor := by
  intro k _ _ A ℓ n _ S ζ 𝓛 Ψ hℓ hζ h𝓛 h
  refine ⟨fun 𝓜 𝓝 Ψ' h𝓜 h' e => form_add hℓ hζ h𝓛 h𝓜 h h' e, fun m => ?_, fun x F hx hF => ?_⟩
  · induction m with
    | zero =>
      intro 𝓝 ⟨e⟩
      have hu : Scheme.Modules.IsInvertible (𝟙_ A.X.left.Modules) := h𝓛.tensorPow_monoidalV2 0
      obtain ⟨Ψ₁, h1, hu1⟩ := ((h₂ k ℓ hℓ).2 A n S _ ζ hu hζ).1
      have h0 : Ψ₁ + Ψ₁ = Ψ₁ := hu1 _ (form_add hℓ hζ hu hu h1 h1 ⟨(λ_ _).symm⟩)
      have := form_add hℓ hζ hu hu h1 h1 ⟨e ≪≫ (λ_ _).symm⟩
      rwa [h0, add_eq_left.1 h0, ← zero_nsmul Ψ] at this
    | succ m ih =>
      intro 𝓝 e
      rw [succ_nsmul]
      exact form_add hℓ hζ (h𝓛.tensorPow_monoidalV2 m) h𝓛 (ih _ ⟨Iso.refl _⟩) h e
  · have hi := induces_integral S (u := (· ≫ x)) (MonObj.one_comp x) hF
    refine ⟨norm_mul_entry (norm_mul_entry (fun i j => hi j i) h.1) hi, fun m c a b ha hb hm => ?_⟩
    refine h₁ k A x 𝓛 (ℓ ^ m) _ _ _ hx h𝓛 (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) (p_torsion S ha m) (p_torsion S hb m) ?_
    have hp : ∀ v : Fin n → ℚ_[ℓ], S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • v)) ≫ x = S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • F *ᵥ v)) := fun v => by
      rw [← mulVec_smul]; exact (hF _).symm
    rw [hp, hp]
    refine h.2 m c _ _ (norm_mulVec hi ha) (norm_mulVec hi hb) ?_
    rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hm

end MainClauses.AbelianCuspForms
