import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E)

namespace CanonicalLiftTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {g p : ℕ} {P : Polynomial ℤ} {j : Polynomial ℝ} {X : Family ℓ g} {D : DeligneModule g p P j}

theorem intMat_one (R : Type) [Ring R] : intMat R (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem isometry (B : Basic' X) {x x' e u} (hx : X.IsPointOfBase x) (h : IsIso X x x' e u) :
    ∃ (f f' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (L : E g →L[ℂ] E g), f' * f = 1 ∧ (∀ w, ‖L w‖ = ‖w‖) ∧
      (∀ a, L (X.period (e ∘ x) a) = X.period (e ∘ x') (intMat ℝ f *ᵥ a)) ∧
      u * X.betti x e = X.betti x' e * intMat ℤ_[ℓ] f := by
  obtain ⟨u', hu, ⟨f, L, n, l, b⟩, f', L', n', l', b'⟩ := h
  have k : f' * f = 1 := by
    refine Matrix.map_injective (Int.cast_injective (α := ℤ_[ℓ])) ((B.isUnit_betti hx e).mul_left_cancel ?_)
    change _ * intMat ℤ_[ℓ] (f' * f) = _ * intMat ℤ_[ℓ] 1
    rw [intMat_mul, intMat_one, ← Matrix.mul_assoc, ← b', Matrix.mul_assoc, ← b, ← Matrix.mul_assoc, hu, one_mul, mul_one]
  refine ⟨f, f', L, k, fun w => le_antisymm (by simpa using L.le_of_opNorm_le n w) ?_, l, b⟩
  have : L' (L w) = w := by
    obtain ⟨a, rfl⟩ := (X.period (e ∘ x)).surjective w
    rw [l, l', mulVec_mulVec, ← intMat_mul, k, intMat_one, one_mulVec]
  simpa [this] using L'.le_of_opNorm_le n' (L w)

theorem similar {x x' e c θ} (h : X.IsSimilar D x e c θ) {f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ} {L : E g →L[ℂ] E g} (n : ∀ w, ‖L w‖ = ‖w‖)
    (l : ∀ a, L (X.period (e ∘ x) a) = X.period (e ∘ x') (f *ᵥ a)) : X.IsSimilar D x' e c (f * θ) where
  complex a := by rw [← mulVec_mulVec, ← mulVec_mulVec, ← l, ← l, h.complex, map_smul]
  length a := by rw [← mulVec_mulVec, ← l, n, h.length]

theorem rat_mul (R : Type) [Field R] [CharZero R] (f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (θ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ) :
    (intMat ℚ f * θ).map ((↑) : ℚ → R) = intMat R f * θ.map ((↑) : ℚ → R) := by
  ext i k
  simp [Matrix.mul_apply]

end CanonicalLiftTransport
open CanonicalLiftTransport

theorem lLiftMove : LLiftMove := by
  intro ℓ _ g p P j X D v e x f x' u B R h hx' hv hu hσ
  obtain ⟨f₁, f₂, L, k, n, l, b⟩ := isometry B h.on hu
  refine ⟨f₁ * f, hx', (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 k)).mul h.unit, ?_, hv, fun s => (hσ _ s).1, fun {σ} s => ?_,
    fun σ s => ?_⟩
  · rw [intMat_mul]
    exact similar h.similar n l
  · rw [Matrix.mul_assoc f₁, intMat_mul _ f₁, intMat_mul _ f₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (X.gal σ x'),
      ← b, ← Matrix.mul_assoc, (hσ _ s).2, Matrix.mul_assoc u, Matrix.mul_assoc u, Matrix.mul_assoc u, h.frobenius s]
  · obtain ⟨θ, c, I, I', s, hθ, sim, hI, hI', hII, eq⟩ := h.conjugate σ s
    obtain ⟨u', hu, h₁, h₂⟩ := hu
    obtain ⟨f₃, f₄, L', k', n', l', b'⟩ := isometry B h.on (e := e.comp σ)
      ⟨u', hu, R _ _ _ _ _ _ h.on hx' h₁, R _ _ _ _ _ _ hx' h.on h₂⟩
    have kq : intMat ℚ f₄ * intMat ℚ f₃ = 1 := by rw [← intMat_mul, k', intMat_one]
    refine ⟨intMat ℚ f₃ * θ, c, I, I', s, (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 kq)).mul hθ, ?_,
      fun a ha => ⟨(hI a ha).1, ?_⟩, fun a ha => ⟨(hI' a ha).1, ?_⟩, hII, ?_⟩
    · rw [rat_mul]
      exact similar sim n' l'
    · obtain ⟨w, hw⟩ := (hI a ha).2
      exact ⟨f₃ * w, by rw [Matrix.mul_assoc, hw, intMat_mul]⟩
    · obtain ⟨w, hw⟩ := (hI' a ha).2
      exact ⟨w * f₄, by rw [Matrix.mul_inv_rev, inv_eq_left_inv kq, ← Matrix.mul_assoc, hw, intMat_mul]⟩
    · have un : IsUnit ((X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) :=
        IsUnit.of_mul_eq_one _ (by rw [← coe_mul, B.gal_mul_inv h.on σ, coe_one])
      rw [B.betti_gal h.on, Matrix.mul_assoc, coe_mul, coe_mul (X.gal σ x), Matrix.mul_assoc, Matrix.mul_assoc] at eq
      have eq := un.mul_left_cancel eq
      have b'' := congrArg (fun M => M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) b'
      simp only [coe_mul] at b''
      rw [B.betti_gal hx', rat_mul, intMat_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X.betti x' e), ← b, Matrix.mul_assoc u,
        coe_mul, coe_mul u, eq, coe_mul, ← Matrix.mul_assoc (u.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])), b'']
      simp only [Matrix.mul_assoc]
      rfl

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
