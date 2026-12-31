import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (Same HomologyBasisIndex Qbar GalQ intMat Family)
open HConjTor

namespace FTransportAux
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem norm_le_iff (a : ℤ_[ℓ]) (j : ℕ) : ‖a‖ ≤ (ℓ : ℝ)⁻¹ ^ j ↔ (ℓ : ℤ_[ℓ]) ^ j ∣ a := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem point_div (z : Fin X.m → ℂ) (a : HomologyBasisIndex g → ℤ) (j : ℕ) :
    point X z (fun i => a i / (ℓ ^ j : ℕ)) = X.theta z (X.period z fun i => a i / ℓ ^ j) :=
  congrArg (fun v => X.theta z (X.period z v)) (funext fun i => by push_cast; rfl)

theorem move_congr (B : Basic' X) {x} {e : Qbar →+* ℂ} {σ : GalQ} {S} {τ : ℂ →+* ℂ} {κ} (hx : X.IsPointOfBase x) (hS : IsMove X x e σ S)
    (hτ : ∀ a, τ (e a) = e (σ a)) (hκ : Carries X τ (e ∘ x) κ) {j : ℕ} {G : Mx g ℤ} (hG : ∀ a, κ (fr g (ℓ ^ j) a) = fr g (ℓ ^ j) (G *ᵥ a)) :
    ∃ w, S = intMat ℤ_[ℓ] G + ℓ ^ j • w := by
  have comp {ι : Type} (y : ι → Qbar) : τ ∘ e ∘ y = e ∘ σ ∘ y := funext fun i => hτ _
  have key (a : HomologyBasisIndex g → ℤ) : ‖((X.betti (σ ∘ x) e * S).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ j) -
      (X.betti (σ ∘ x) e * intMat ℤ_[ℓ] G).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ j‖ ≤ 1 := by
    have h₁ := hκ _ _ (hG a)
    rw [comp, point_div, point_div] at h₁
    have h₂ := (B.betti_torsion e a j hx).map τ
    rw [comp] at h₂
    rw [← show _ = _ from hS, ShtukaTheory.Abelian.coe_mul, ShtukaTheory.Abelian.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      show (intMat ℤ_[ℓ] G).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] G from rfl, mulVec_div]
    exact (B.same_torsion (hx.gal σ)).1 <| .of_map e <| ((B.gal_torsion σ _ hx).map e).symm.trans <| h₂.trans <| h₁.trans
      (B.betti_torsion e _ j (hx.gal σ)).symm
  choose w hw using fun i k => (norm_le_iff _ j).1 (ShtukaTheory.Abelian.norm_sub_le_of_torsion i k (key _))
  obtain ⟨β, hβ⟩ := B.isUnit_betti (hx.gal σ) e
  have h₃ : (β : Mx g ℤ_[ℓ]) * S - β * intMat ℤ_[ℓ] G = ℓ ^ j • Matrix.of w := Matrix.ext fun i k => by
    rw [hβ, Matrix.sub_apply, hw, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    rfl
  refine ⟨(β⁻¹ : (Mx g ℤ_[ℓ])ˣ) * Matrix.of w, ?_⟩
  rw [← mul_smul_comm, ← h₃, ← mul_sub, Units.inv_mul_cancel_left, add_sub_cancel]

theorem move_comm (B : Basic' X) (x) (e : Qbar →+* ℂ) (σ : GalQ) (S) (τ : ℂ →+* ℂ) (κ) (c c' : Mx g ℤ) (hx : X.IsPointOfBase x) (hS : IsMove X x e σ S)
    (hτ : ∀ a, τ (e a) = e (σ a)) (hκ : Carries X τ (e ∘ x) κ) (h : ∀ t, κ (act c t) = act c' (κ t)) :
    S * intMat ℤ_[ℓ] c = intMat ℤ_[ℓ] c' * S := by
  refine Matrix.ext fun i k => sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    ge_of_tendsto' ShtukaTheory.Abelian.tendsto_inv_pow fun j => (norm_le_iff _ j).2 ?_
  have hM : 0 < ℓ ^ j := pow_pos (Fact.out : ℓ.Prime).pos j
  obtain ⟨G, hG⟩ := exists_matrix hM κ.toAddMonoidHom
  obtain ⟨w, hw⟩ := move_congr B hx hS hτ hκ hG
  obtain ⟨v, hv⟩ := comm_of_fr hM hG h
  have hv' : intMat ℤ_[ℓ] G * intMat ℤ_[ℓ] c - intMat ℤ_[ℓ] c' * intMat ℤ_[ℓ] G = ℓ ^ j • intMat ℤ_[ℓ] v := by
    have := congrArg (Int.castRingHom ℤ_[ℓ]).mapMatrix hv
    rw [map_sub, map_mul, map_mul, map_nsmul] at this
    exact this
  have : S * intMat ℤ_[ℓ] c - intMat ℤ_[ℓ] c' * S = ℓ ^ j • (intMat ℤ_[ℓ] v + (w * intMat ℤ_[ℓ] c - intMat ℤ_[ℓ] c' * w)) := by
    rw [smul_add, ← hv', hw, add_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  rw [← Matrix.sub_apply, this, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  exact dvd_mul_right _ _

end FTransportAux

theorem fTransport (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : VersalFamily.EmbeddingsDifferByEndomorphism) : FTransport ℓ := by
  refine fun g X B => ⟨FTransportAux.move_comm B, fun z τ κ κ' hz h h' => AddEquiv.ext fun t => ?_, fun hC x e σ S M hx hS hM => ?_⟩
  · obtain ⟨a, rfl⟩ := cls_surjective t
    obtain ⟨b, hb⟩ := cls_surjective (κ (cls a))
    obtain ⟨b', hb'⟩ := cls_surjective (κ' (cls a))
    rw [← hb, ← hb', cls_eq_iff_real]
    exact (B.theta_same _ _ (hz.map τ)).1 ((h a b hb.symm).symm.trans (h' a b' hb'.symm))
  · obtain ⟨τ, hτ⟩ := h₁ e (e.comp (σ : Qbar →+* Qbar))
    have hτ' (a) : τ (e a) = e (σ a) := RingHom.congr_fun hτ a
    obtain ⟨κ, hκ, H⟩ := hC (e ∘ x) τ (hx.map e)
    obtain ⟨G, hG⟩ := exists_matrix hM κ.toAddMonoidHom
    refine ⟨G, τ, coprime_of_fr hM hG, hτ', fun c L h => ?_⟩
    obtain ⟨c', L', i, k, l⟩ := H c L h
    rw [show τ ∘ e ∘ x = e ∘ σ ∘ x from funext fun _ => hτ' _] at i
    exact ⟨c', L', i, FTransportAux.move_comm B x e σ S τ κ c c' hx hS hτ' hκ k, comm_of_fr hM hG k, l⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
