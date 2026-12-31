import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormDeterminant
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (Coord IsForm IsRootSystem)

namespace TateModuleSymplecticBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem residue_eq_zero_iff (x : ℤ_[ℓ]) : IsLocalRing.residue ℤ_[ℓ] x = 0 ↔ ‖((ℓ : ℚ_[ℓ]) ^ 1)⁻¹ * (x : ℚ_[ℓ])‖ ≤ 1 := by
  have h0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, pow_one]
  constructor
  · rintro ⟨y, rfl⟩
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, inv_mul_cancel_left₀ h0]
    exact y.2
  · intro h
    obtain ⟨y, hy⟩ : ∃ y : ℤ_[ℓ], (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ])⁻¹ * (x : ℚ_[ℓ]) := ⟨⟨_, h⟩, rfl⟩
    have e : (x : ℚ_[ℓ]) = ((ℓ * y : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, hy, mul_inv_cancel_left₀ h0]
    exact ⟨y, Subtype.ext e⟩

theorem isUnit_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ_[ℓ])
    (h : ∀ b : n → ℚ_[ℓ], (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖(M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ (((ℓ : ℚ_[ℓ]) ^ 1)⁻¹ • b)) i‖ ≤ 1) →
      ∀ i, ‖(((ℓ : ℚ_[ℓ]) ^ 1)⁻¹ • b) i‖ ≤ 1) : IsUnit M.det := by
  classical
  by_contra hM
  have h0 : (M.map (IsLocalRing.residue ℤ_[ℓ])).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, IsLocalRing.residue_eq_zero_iff]
    exact hM
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  choose b hb using fun i => IsLocalRing.residue_surjective (v i)
  have hvb : v = IsLocalRing.residue ℤ_[ℓ] ∘ b := funext fun i => (hb i).symm
  refine hv (funext fun i => ?_)
  rw [← hb i, Pi.zero_apply, residue_eq_zero_iff]
  refine h (fun j => (b j : ℚ_[ℓ])) (fun j => (b j).2) (fun j => ?_) i
  have h1 : IsLocalRing.residue ℤ_[ℓ] ((M *ᵥ b) j) = 0 := by
    rw [RingHom.map_mulVec, ← hvb, hMv, Pi.zero_apply]
  have h2 : (((M *ᵥ b) j : ℤ_[ℓ]) : ℚ_[ℓ]) = (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun j => (b j : ℚ_[ℓ])) j :=
    RingHom.map_mulVec PadicInt.Coe.ringHom M b j
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← h2]
  exact (residue_eq_zero_iff _).1 h1

theorem isUnit_form {g d : ℕ} {k : Type} [Field k] [IsAlgClosed k] {B : AV k} {𝓛 : B.X.left.Modules} {ζ : ℕ → k} (hℓ : (ℓ : k) ≠ 0)
    (hd : ¬ ℓ ∣ d) (h𝓛 : OfType B 𝓛 g d) (hζ : IsRootSystem ℓ ζ) {S : Coord ℓ (g + g) B.Pt} {Ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]}
    (h : Form B S 𝓛 ζ Ψ) : IsUnit Ψ := by
  have h' : IsForm B S 𝓛 ζ ((reindex finSumFinEquiv finSumFinEquiv Ψ).map (↑)) := h
  rw [isUnit_iff_isUnit_det, ← det_reindex_self finSumFinEquiv]
  refine isUnit_det _ fun b hb hM => (S.ker _).1 ?_
  have h1 := (h𝓛.kernel _).1 ((MainClauses.AbelianCuspForms.WeilPairingPoints.mem_kernel_iff hℓ hζ h𝓛.ample.1 h' 1 b hb).2 hM)
  have h2 := MainClauses.AbelianCuspForms.WeilPairingPoints.p_torsion S hb 1
  have hc : Nat.Coprime (ℓ ^ 1) d := by rw [pow_one]; exact ((Fact.out : ℓ.Prime).coprime_iff_not_dvd).2 hd
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h1))

end TateModuleSymplecticBasis

theorem tate (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : HomomorphismMatrix ℓ) (h₂ : LFormChange ℓ) (h₃ : LSymplectic ℓ) : TateModuleSymplecticBasis₂ ℓ := by
  intro g d k _ _ B 𝓛 ζ hℓ hd h𝓛 hζ
  have := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  obtain ⟨S⟩ : Nonempty (Coord ℓ (g + g) B.Pt) := MainClauses.AbelianCuspForms.coord_exists ℓ _ _ (fun a b => mul_comm a b) fun m => by
    rw [← two_mul]
    exact MainClauses.AbelianCuspForms.count k k _ B g _ h𝓛.dim (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ)
  obtain ⟨⟨Ψ, hΨ, -⟩, H⟩ := h₂ g k B S 𝓛 ζ hℓ h𝓛.ample.1 hζ
  obtain ⟨hskew, hch, -⟩ := H Ψ hΨ
  obtain ⟨F, hF, hJ⟩ := h₃ g Ψ hskew (TateModuleSymplecticBasis.isUnit_form hℓ hd h𝓛 hζ hΨ)
  obtain ⟨T, hT⟩ := (h₁ g B.Pt S).2.2.2.1 F hF
  exact ⟨T, hJ ▸ hch T F hT⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
