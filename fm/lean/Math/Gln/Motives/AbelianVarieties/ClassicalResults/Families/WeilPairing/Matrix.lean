import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Lemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem law homAsPoint specAlongRingHom)

namespace WeilPairingMatrixChange
open MainClauses.AbelianCuspForms.WeilPairingPoints
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

def up (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : Matrix (Fin (g + g)) (Fin (g + g)) ℚ_[ℓ] := reindex finSumFinEquiv finSumFinEquiv (Ψ.map (↑))

theorem up_apply (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (i j : HomologyBasisIndex g) : up Ψ (finSumFinEquiv i) (finSumFinEquiv j) = Ψ i j :=
  congrArg₂ (fun a b => (Ψ a b : ℚ_[ℓ])) (finSumFinEquiv.symm_apply_apply i) (finSumFinEquiv.symm_apply_apply j)

theorem up_injective : Function.Injective (up (ℓ := ℓ) (g := g)) := fun Ψ Ψ' h =>
  Matrix.ext fun i j => Subtype.ext (by rw [← up_apply, ← up_apply, h])

theorem norm_up (Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (i j : Fin (g + g)) : ‖up Ψ i j‖ ≤ 1 := (Ψ _ _).2

theorem exists_up (Φ : Matrix (Fin (g + g)) (Fin (g + g)) ℚ_[ℓ]) (h : ∀ i j, ‖Φ i j‖ ≤ 1) : ∃ Ψ, up Ψ = Φ :=
  ⟨Matrix.of fun i j => ⟨Φ (finSumFinEquiv i) (finSumFinEquiv j), h _ _⟩,
    Matrix.ext fun i j => congrArg₂ Φ (finSumFinEquiv.apply_symm_apply i) (finSumFinEquiv.apply_symm_apply j)⟩

theorem up_mul (F G : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : up (F * G) = up F * up G := by
  have e : (F * G).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = F.map (↑) * G.map (↑) := Matrix.map_mul (f := PadicInt.Coe.ringHom)
  rw [up, e]
  exact (submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _).symm

theorem up_transpose (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : up Fᵀ = (up F)ᵀ := rfl

theorem up_neg (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : up (-F) = -up F := rfl

theorem up_smul (c : ℤ_[ℓ]) (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : up (c • F) = (c : ℚ_[ℓ]) • up F := rfl

variable {k : Type} [Field k] {B : AV k} {n : ℕ} {S T : Coord ℓ n B.Pt} {𝓛 : B.X.left.Modules} {ζ ζ' : ℕ → k} {Ψ F : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

theorem isForm_coord (h : IsForm B S 𝓛 ζ Ψ) (hi : ∀ i j, ‖F i j‖ ≤ 1) (hF : ∀ x, T.p (.ofAdd x) = S.p (.ofAdd (F *ᵥ x))) :
    IsForm B T 𝓛 ζ (Fᵀ * Ψ * F) := by
  refine ⟨norm_mul_entry (norm_mul_entry (fun i j => hi j i) h.1) hi, fun m c a b ha hb hm => ?_⟩
  rw [hF, hF, mulVec_smul, mulVec_smul]
  refine h.2 m c _ _ (norm_mulVec hi ha) (norm_mulVec hi hb) ?_
  rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hm

theorem isForm_roots (h : IsForm B S 𝓛 ζ Ψ) (c : ℤ_[ℓ]) (hζ' : IsRootSystem ℓ ζ') (e : ∀ m, ζ m = ζ' m ^ c.appr m) :
    IsForm B S 𝓛 ζ' ((c : ℚ_[ℓ]) • Ψ) := by
  refine ⟨fun i j => ?_, fun m d a b ha hb hm => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans (h.1 i j)
  obtain ⟨c₁, h₁⟩ := exists_nat _ (norm_dot ha (norm_mulVec h.1 hb)) m
  have h₂ : ‖(c : ℚ_[ℓ]) - c.appr m‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ := (MainClauses.AbelianCuspForms.WeilPairingSystem.toZModPow_eq_iff_norm m c _).1 rfl
  have hz : ζ' m ^ d = ζ m ^ c₁ := by
    rw [e, ← pow_mul, pow_eq_iff (hζ' m).1]
    have e' : (d : ℚ_[ℓ]) - (c.appr m * c₁ : ℕ) = -(a ⬝ᵥ ((c : ℚ_[ℓ]) • Ψ) *ᵥ b - d) + (c * (a ⬝ᵥ Ψ *ᵥ b - c₁) + c₁ * ((c : ℚ_[ℓ]) - c.appr m)) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [e']
    refine MainClauses.AbelianCuspForms.WeilPairingPoints.norm_add_le (by rwa [norm_neg]) (MainClauses.AbelianCuspForms.WeilPairingPoints.norm_add_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans h₁
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ c₁)).trans h₂
  rw [hz]
  exact h.2 m c₁ a b ha hb h₁

end WeilPairingMatrixChange

open WeilPairingMatrixChange in
theorem formChange (ℓ : ℕ) [Fact ℓ.Prime] (_h : HomomorphismMatrix ℓ) : LFormChange ℓ := by
  intro g k _ _ B S 𝓛 ζ hℓ h𝓛 hζ
  obtain ⟨⟨Φ, hΦ, hu⟩, hs⟩ := (MainClauses.AbelianCuspForms.form k ℓ hℓ).2 B _ S 𝓛 ζ h𝓛 hζ
  obtain ⟨Ψ₀, rfl⟩ := exists_up Φ hΦ.1
  refine ⟨⟨Ψ₀, hΦ, fun Ψ h => up_injective (hu (up Ψ) h)⟩, fun Ψ h => ⟨up_injective (hs (up Ψ) h), fun T F hF => ?_, fun ζ' c hζ' e => ?_⟩⟩
  · change IsForm B T 𝓛 ζ (up _)
    rw [up_mul, up_mul, up_transpose]
    refine isForm_coord (S := S) h (norm_up F) fun x => ?_
    have e₁ : cpt T (x ∘ finSumFinEquiv) = T.p (.ofAdd x) :=
      congrArg (fun z => T.p (.ofAdd z)) (funext fun i => congrArg x (finSumFinEquiv.apply_symm_apply i))
    rw [← e₁, hF]
    exact congrArg (fun z => S.p (.ofAdd z)) (submatrix_mulVec_equiv (F.map (↑)) x finSumFinEquiv.symm finSumFinEquiv.symm).symm
  · change IsForm B S 𝓛 ζ' (up _)
    rw [up_smul]
    exact isForm_roots h c hζ' e

end AbelianMotives.ClassicalResults₂.VersalFamily
