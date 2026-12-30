import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.AutomorphismAction
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.CanonicalLiftTransport

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame Frames Pts)
open AutActionOnTori CanonicalLiftTransport

namespace TateModuleEquivariance
variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ}

theorem approx {ι : Type} [Fintype ι] (M : Matrix ι ι ℤ_[ℓ]) (a : ι → ℤ) (j : ℕ) : ∃ a' : ι → ℤ, ∀ C : Matrix ι ι ℤ_[ℓ],
    ‖((C * M).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun i => a i / ℓ ^ j) - C.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun i => a' i / ℓ ^ j‖ ≤ 1 := by
  choose w hw using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (∑ k, M i k * (a k : ℤ_[ℓ])))
  refine ⟨fun i => PadicInt.appr (∑ k, M i k * (a k : ℤ_[ℓ])) j, fun C => ?_⟩
  have k : ((M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun i => a i / ℓ ^ j) -
      fun i => (((PadicInt.appr (∑ k, M i k * (a k : ℤ_[ℓ])) j : ℕ) : ℤ) : ℚ_[ℓ]) / ℓ ^ j) = PadicInt.Coe.ringHom ∘ w := by
    funext i
    have h := congrArg PadicInt.Coe.ringHom (hw i)
    have n : (ℓ : ℚ_[ℓ]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
    simp only [map_sub, map_sum, map_mul, map_intCast, map_natCast, map_pow] at h
    simp only [Pi.sub_apply, mulVec, dotProduct, coe_eq, map_apply, ← mul_div_assoc, ← Finset.sum_div, Function.comp_apply]
    rw [Int.cast_natCast, ← sub_div, h, mul_div_cancel_left₀ _ n]
  rw [coe_mul, ← mulVec_mulVec, ← mulVec_sub, k]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [coe_eq, ← RingHom.map_mulVec]
  exact PadicInt.norm_le_one _

variable {X : Family ℓ g} {Φ : Frames X d}

theorem betti (B : Basic' X) {x : Fin X.m → Qbar} {e : Qbar →+* ℂ} (h : X.IsPointOfBase (e ∘ x)) (a : HomologyBasisIndex g → ℤ) (j : ℕ) :
    Same (e ∘ X.torsion x ((X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ j))
      ((Φ.fr ⟨_, h⟩).θ (X.period (e ∘ x) fun i => a i / ℓ ^ j)) :=
  (B.betti_torsion e a j ((Family.on_map_iff e).1 h)).trans (Φ.theta ⟨_, h⟩ _)

end TateModuleEquivariance
open TateModuleEquivariance

theorem lEqui (hM : LMoved) : EquivarianceOfAction := by
  rintro ℓ _ g d X Φ B A x x' e ⟨_, hz⟩ ⟨_, hz'⟩ y P γ rfl rfl hP hγ mv
  have hx := (Family.on_map_iff e).1 hz
  have hx' := (Family.on_map_iff e).1 hz'
  obtain ⟨L, _, ⟨f, rfl⟩, l, hL⟩ := hM _ _ _ _ _ _ _ (two_pos.trans_le Φ.two) (hγ.map e.mapMatrix) mv
  rw [Φ.period, Φ.period] at l
  obtain ⟨b, hb⟩ := B.isUnit_betti hx e
  obtain ⟨b', hb'⟩ := B.isUnit_betti hx' e
  have k (R : Type) [Ring R] : intMat R f.1 * intMat R (f⁻¹).1 = 1 := by rw [← intMat_mul, f.mul_inv, intMat_one]
  refine ⟨b' * intMat ℤ_[ℓ] f.1 * (b⁻¹).1, ⟨b * intMat ℤ_[ℓ] (f⁻¹).1 * (b'⁻¹).1, ?_,
    ⟨f, L.toLinearIsometry.toContinuousLinearMap, LinearIsometry.norm_toContinuousLinearMap_le _, l, ?_⟩,
    (f⁻¹).1, L.symm.toLinearIsometry.toContinuousLinearMap, LinearIsometry.norm_toContinuousLinearMap_le _, fun a => ?_, ?_⟩,
    fun σ s s' sP sγ => ?_⟩
  · simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (intMat _ _), mul_eq_one_comm.1 (k ℤ_[ℓ]), one_mul, b.mul_inv]
  · rw [← hb, ← hb', Units.inv_mul_cancel_right]
  · refine L.symm_apply_eq.2 (Eq.trans ?_ (l _).symm)
    rw [mulVec_mulVec, k, one_mulVec]
  · rw [← hb, ← hb', Units.inv_mul_cancel_right]
  obtain ⟨τ, hτ⟩ := complexAutomorphismExtension_holds.1 e (e.comp σ)
  have c {ι : Type} (Q : ι → Qbar) : τ ∘ e ∘ Q = e ∘ σ ∘ Q := funext fun i => hτ _
  obtain ⟨t, ht, add, -⟩ := A.1 τ ⟨_, hz⟩ ⟨_, hz⟩ (by rw [c, s])
  have ty : cl (Φ.fr ⟨_, hz⟩).Ω (t y) = cl _ y := by
    have := same_map hP τ
    rw [c, sP] at this
    exact (same_cl _).1 ((this.trans (ht y)).symm.trans hP)
  have tγ : (γ.map e).map τ = γ.map e := by
    ext i j
    exact (hτ _).trans (congrArg e (congrFun (congrFun sγ i) j))
  have gal {x : Fin X.m → Qbar} (hx : X.IsPointOfBase x) (s : σ ∘ x = x) (a) :
      Same (e ∘ X.torsion x ((X.gal σ x).map (↑) *ᵥ a)) (τ ∘ e ∘ X.torsion x a) := by
    have := (B.gal_torsion σ a hx).map e
    rw [s, ← c] at this
    exact this.symm
  have mov (a : HomologyBasisIndex g → ℤ) (j : ℕ) : Same (e ∘ X.torsion x' ((b' * intMat ℤ_[ℓ] f.1).map (↑) *ᵥ fun i => a i / ℓ ^ j))
      (γ.map e *ᵥ (Φ.fr ⟨_, hz⟩).θ (y + X.period (e ∘ x) fun i => a i / ℓ ^ j)) := by
    refine Same.trans ?_ (hL _).symm
    rw [l, intMat_mulVec_div, coe_mul, ← mulVec_mulVec, show (intMat ℤ_[ℓ] f.1).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] f.1 from rfl,
      intMat_mulVec_div, hb']
    exact betti B hz' _ j
  have key : X.gal σ x' * (b' * intMat ℤ_[ℓ] f.1) = b' * intMat ℤ_[ℓ] f.1 * ((b⁻¹).1 * (X.gal σ x * b.1)) := ext_torsion fun a j => by
    obtain ⟨a', ha⟩ := approx ((b⁻¹).1 * (X.gal σ x * b.1)) a j
    have h₁ := ((B.same_torsion hx).2 (ha b)).map e
    rw [Units.mul_inv_cancel_left, coe_mul, ← mulVec_mulVec, hb] at h₁
    have h₂ := (same_cl _).1 (((gal hx s _).trans ((same_map (betti B hz a j) τ).trans (ht _))).symm.trans
      (h₁.trans (betti B hz a' j)))
    have h₃ := same_map (mov a j) τ
    rw [comp_mulVec, tγ] at h₃
    rw [coe_mul, ← mulVec_mulVec]
    refine (B.same_torsion hx').1 (Same.trans (.of_map e ?_) ((B.same_torsion hx').2 (ha _)).symm)
    refine (same_mulVec ((gal hx' s' _).trans h₃) ((ht _).trans ((same_cl _).2 ?_))).trans (mov a' j).symm
    rw [cl_eq.2 (add _ _), map_add, map_add, ty, h₂]
  rw [← mul_assoc, key]
  simp only [mul_assoc, Units.mul_inv, mul_one]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
