import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.EisensteinTheorem

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial Filter
open ShtukaTheory.Abelian

namespace Conjugation
variable {g : ℕ}

theorem exists_inv {k : Type} [Field k] (A : Subalgebra k (Mx g k)) {t : Mx g k} (h : t ∈ A) (u : IsUnit t) :
    ∃ b ∈ A, t * b = 1 := by
  have inj : Function.Injective (LinearMap.mulLeft k (⟨t, h⟩ : A)) := fun a b e =>
    Subtype.ext (u.mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 inj 1
  exact ⟨b, b.2, congrArg Subtype.val hb⟩

theorem exists_den (θ : Mx g ℚ) : ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, N ∣ M → ∃ w, M • θ = intMat ℚ w := by
  refine ⟨∏ a : HomologyBasisIndex g × HomologyBasisIndex g, (θ a.1 a.2).den, Finset.prod_pos fun a _ => Rat.den_pos _, fun M hM => ?_⟩
  have key (i j) : ∃ z : ℤ, (M : ℚ) * θ i j = z := by
    obtain ⟨c, rfl⟩ := (Finset.dvd_prod_of_mem (fun a : HomologyBasisIndex g × HomologyBasisIndex g => (θ a.1 a.2).den) (Finset.mem_univ (i, j))).trans hM
    refine ⟨(θ i j).num * c, ?_⟩
    push_cast
    linear_combination (c : ℚ) * Rat.mul_den_eq_num (θ i j)
  choose w hw using key
  exact ⟨of w, Matrix.ext fun i j => by simpa using hw i j⟩

theorem exists_verschiebung {p : ℕ} {P j} (D : DeligneModule g p P j) (hp : 0 < p) : ∃ V, D.F * V = p • (1 : Mx g ℤ) := by
  have u : IsUnit D.ψ.det := by simp [D.principal]
  have l : D.ψ⁻¹ * D.Fᵀ * D.ψ * D.F = p • (1 : Mx g ℤ) := by
    rw [mul_assoc D.ψ⁻¹, mul_assoc D.ψ⁻¹, D.similitude, mul_smul_comm, nonsing_inv_mul _ u]
  have n : D.F.det ≠ 0 := fun z => by
    have := congrArg det l
    rw [det_mul, z, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hp.ne') this.symm
  refine ⟨D.ψ⁻¹ * D.Fᵀ * D.ψ, (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero n).left).right ?_⟩
  show D.F * _ * D.F = _ * D.F
  rw [mul_assoc, l, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_isMove {X : Family ℓ g} (B : Basic' X) {x} (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) (σ : GalQ) : ∃ S, IsMove X x e σ S := by
  obtain ⟨b, hb⟩ := B.isUnit_betti (hx.gal σ) e
  exact ⟨b⁻¹ * (X.gal σ x * X.betti x e), by rw [IsMove, ← hb, Units.mul_inv_cancel_left]⟩

theorem keeps {P j e} {σ : GalQ} (h : ∀ a : Qbar, aeval a P = 0 → σ a = a) : Keeps P j e σ := fun a ha k => by rwa [h a ha]

end Conjugation
open Conjugation

theorem fConjugate (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : FIsogeny ℓ) (h₂ : FFrobenius ℓ) (h₃ : OpenSubgroupActsThroughFrobeniusLift ℓ) (h₄ : ADense) (h₅ : ATrace)
    (h₆ : AIdeal) : FConjugate ℓ := by
  intro X g p P j D e x f hg hp B pair tr ft sep cm σ hσ
  obtain ⟨H, hH, act⟩ := h₃ g p (X g) P j D e x f B tr sep cm
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_all.2 fun i => Curves.Eisenstein.eventually_le (x i))
  obtain ⟨r, w, τ, hw, le, fr, mem⟩ := h₄ H σ (max n (ℓ + 1)) hH
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = σ * ρ := ⟨σ⁻¹ * τ, (mul_inv_cancel_left σ τ).symm⟩
  rw [inv_mul_cancel_left] at mem
  obtain ⟨fix, root, s₁, hs₁⟩ := act ρ mem
  have same : (σ * ρ : GalQ) ∘ x = σ ∘ x := congrArg (σ ∘ ·) fix
  obtain ⟨S, hS⟩ := exists_isMove B cm.on e σ
  obtain ⟨T, hT⟩ := exists_isMove B cm.on e (σ * ρ)
  obtain ⟨θ, unit, sim, hθ⟩ := h₂ X g p P j D e x f r 1 w (σ * ρ) T hg B pair tr ft sep cm
    (keeps fun a ha => by rw [AlgEquiv.mul_apply, root a ha, hσ a ha]) hT hw (by omega)
    (fun i => hn r (by omega) i w hw) (by rwa [pow_one])
  obtain ⟨N, hN, den⟩ := exists_den θ
  obtain ⟨N', hN', den'⟩ := exists_den θ⁻¹
  obtain ⟨u, s₂, ne, cop, -, hu⟩ := h₁ g p (X g) P j D e x f σ S (N * N') B tr sep cm (keeps hσ) hS (mul_pos hN hN')
  obtain ⟨V, hV⟩ := exists_verschiebung D hp
  rw [IsMove] at hS hT
  rw [same, B.gal_mul cm.on, fix] at hT
  rw [same] at sim
  let φ : Mx g ℚ →+* Mx g ℚ_[ℓ] := (Rat.castHom ℚ_[ℓ]).mapMatrix
  have hφ (a : Mx g ℚ) : a.map ((↑) : ℚ → ℚ_[ℓ]) = φ a := rfl
  have hφ' (a : Mx g ℤ) : intMat ℚ_[ℓ] a = φ (intMat ℚ a) := Matrix.ext fun i k => by simp [← hφ]
  have ub : IsUnit (((X g).betti (σ ∘ x) e).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) :=
    (B.isUnit_betti (cm.on.gal σ) e).map (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix
  have key : φ θ = intMat ℚ_[ℓ] u * aeval (intMat ℚ_[ℓ] D.F) (s₂ * s₁) := by
    refine ub.mul_left_cancel ?_
    have hS' := congrArg (·.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) hS
    have hT' := congrArg (·.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) hT
    rw [map_mul, ← mul_assoc (intMat ℚ_[ℓ] u), ← hu, ← hφ, ← hθ]
    simp only [ShtukaTheory.Abelian.coe_mul, ← mul_assoc] at hS' hT' hs₁ ⊢
    rw [← hT', ← hS']
    simp only [mul_assoc] at hs₁ ⊢
    rw [hs₁]
  have ut : IsUnit (aeval (intMat ℚ_[ℓ] D.F) (s₂ * s₁)) := by
    have := (isUnit_iff_isUnit_det _).1 (unit.map φ)
    rw [key, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  obtain ⟨b, hb, inv⟩ := exists_inv _ (aeval_mem_adjoin_singleton ℚ_[ℓ] (intMat ℚ_[ℓ] D.F)) ut
  have eu : intMat ℚ_[ℓ] u = φ θ * b := by rw [key, mul_assoc, inv, mul_one]
  have eb : φ (θ⁻¹ * intMat ℚ u) = b := by
    rw [map_mul, ← hφ', eu, ← mul_assoc, ← map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 unit), map_one, one_mul]
  obtain ⟨a, ha, ea⟩ := h₅ g D.F P ℚ_[ℓ] b sep D.root hb fun i => ⟨(intMat ℚ D.F ^ i * (θ⁻¹ * intMat ℚ u)).trace, by
    rw [← eb, hφ', ← map_pow, ← map_mul, ← hφ]
    simp only [trace, diag_apply, map_apply, Rat.cast_sum]⟩
  obtain rfl : θ⁻¹ * intMat ℚ u = a := map_injective (Rat.cast_injective (α := ℚ_[ℓ])) (eb.trans ea)
  obtain ⟨I, I', hI, hI', mul⟩ := h₆ g p (N * N') D.F V u θ hp (mul_pos hN hN') hV unit (den _ (dvd_mul_right _ _))
    (den' _ (dvd_mul_left _ _)) ne cop ha
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨s, hs⟩ := hb
  refine ⟨θ, _, I, I', s * s₂, unit, sim, hI, hI', mul, ?_⟩
  have hs : aeval (intMat ℚ_[ℓ] D.F) s = b := hs
  rw [hS, mul_assoc, ShtukaTheory.Abelian.coe_mul, hu, eu, map_mul, hs, hφ θ, mul_assoc, mul_assoc]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
