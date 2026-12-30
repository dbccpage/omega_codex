import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.InertiaFixesThetaPoint
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IsogenyToConjugate

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial
open ComplexMultiplication (Mx Sep Tor cls act Carries IsCM Induces)
open ComplexMultiplication.OrdinaryFrobeniusFactorisation ComplexMultiplication.HConjTor
open SiegelFamily (sym siegel pos HasPeriod chg)
open Fixed

namespace CMType
variable {g : ℕ}

theorem cast_cong {N : ℕ} {A B : Mx g ℤ} (h : Cong N A B) : intMat (ZMod N) A = intMat (ZMod N) B := by
  obtain ⟨w, hw⟩ := h
  have := congrArg (Int.castRingHom (ZMod N)).mapMatrix hw
  rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, map_sub, sub_eq_zero] at this

theorem eq_of_cast {A B : Mx g ℤ} (h : ∀ N : ℕ, 0 < N → intMat (ZMod N) A = intMat (ZMod N) B) : A = B := by
  ext i k
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i k) (B i k) ((B i k - A i k).natAbs + 1)).1
    (congrFun (congrFun (h _ (Nat.succ_pos _)) i) k)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem isUnit_cast {N : ℕ} {A : Mx g ℤ} (h : IsCoprime A.det N) : IsUnit (intMat (ZMod N) A) := by
  rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime] at h
  rw [isUnit_iff_isUnit_det]
  exact (show (A.det : ZMod N) = (intMat (ZMod N) A).det from (Int.castRingHom (ZMod N)).map_det A) ▸ h

theorem similitude {R : Type} [CommRing R] {u F F' ψ : Mx g R} {k : ℤ} {p : ℕ} (hu : IsUnit u) (h : u * F = F' * u)
    (m : uᵀ * ψ * u = k • ψ) (s : Fᵀ * ψ * F = p • ψ) : F'ᵀ * ψ * F' = p • ψ := by
  refine hu.mul_right_cancel (((isUnit_transpose _).2 hu).mul_left_cancel ?_)
  calc uᵀ * (F'ᵀ * ψ * F' * u) = (F' * u)ᵀ * ψ * (F' * u) := by simp only [transpose_mul, mul_assoc]
    _ = Fᵀ * (uᵀ * ψ * u) * F := by simp only [← h, transpose_mul, mul_assoc]
    _ = p • (uᵀ * ψ * u) := by rw [m, mul_smul_comm, smul_mul_assoc, s, smul_comm]
    _ = _ := by rw [smul_mul_assoc, mul_smul_comm, mul_assoc]

end CMType
open CMType

theorem fType (ty : ComplexMultiplication.CMTypeOfTangentCharpoly) : FType := by
  intro g X cj ti p Q j D e x f T τ τ' u σ sep cm s m fix
  obtain ⟨k, hk⟩ := cm.unit.exists_left_inv
  have cf : f * D.F * k * f = f * D.F := by rw [mul_assoc, hk, mul_one]
  generalize f * D.F * k = c at cf
  obtain ⟨L, i, n⟩ := induces_of_similar cm (c := c) (y := x) (r := p) (by rw [cf, intMat_mul]; exact similar_mul cm.similar)
  obtain ⟨κ, hκ, H⟩ := cj (e ∘ x) σ (cm.on.map e)
  obtain ⟨c', L', i', com, ch⟩ := H c L i
  obtain ⟨T', s', t⟩ := ti _ σ κ T τ τ' u (cm.on.map e) hκ s m
  obtain ⟨F, hF⟩ := exists_quot s.1 (c * T)
  obtain ⟨F', hF'⟩ := exists_quot s'.1 (c' * T')
  obtain ⟨S, hS⟩ := exists_quot s.1 1
  have sim := form_of s s i n hF
  have root : aeval F Q = 0 := by
    have : aeval c Q = 0 := cm.unit.mul_right_cancel (by rw [← mul_aeval cf.symm, D.root, mul_zero, zero_mul])
    exact s.1.mul_left_cancel (by rw [mul_aeval hF.symm, this, mul_zero, zero_mul])
  have unit (N : ℕ) (hN : 0 < N) : IsUnit (intMat (ZMod N) (u N)) := by
    have := coprime_of_fr hN (κ := κ) (G := T' * u N * S) fun a => by
      rw [← act_fr, act_mul, ← t N _ hN (torsion_act (nsmul_fr hN a) S), ← act_mul, ← hS, act_one]
    rw [det_mul, det_mul] at this
    exact isUnit_cast this.of_mul_left_left.of_mul_left_right
  have int (N : ℕ) (hN : 0 < N) : intMat (ZMod N) (u N) * intMat (ZMod N) F = intMat (ZMod N) F' * intMat (ZMod N) (u N) := by
    rw [← intMat_mul, ← intMat_mul]
    refine cast_cong (cong_of hN s'.1 fun a ha => ?_)
    rw [← mul_assoc, ← mul_assoc, ← hF', act_mul, ← t N _ hN (torsion_act ha F), ← act_mul, ← hF, act_mul, com, t N _ hN ha,
      ← act_mul, mul_assoc]
  have root' : aeval F' Q = 0 := eq_of_cast fun N hN => (unit N hN).mul_right_cancel (by
    rw [← intMat_aeval, ← mul_aeval (int N hN), intMat_aeval, root]
    simp)
  have fR : IsUnit (intMat ℝ f) := cm.unit.map (Int.castRingHom ℝ).mapMatrix
  have fF := ComplexMultiplication.Isog.cast_eq ℝ cf.symm
  have TF := ComplexMultiplication.Isog.cast_eq ℝ hF'.symm
  have cx := ty g Q j L L' σ sep (ComplexMultiplication.Isog.aeval_eq_zero i fR fF D.root)
    (ComplexMultiplication.Isog.aeval_eq_zero i' (s'.1.map (Int.castRingHom ℝ).mapMatrix) TF root') ch
    (fun z hz h => by rw [show (σ : ℂ →+* ℂ) z = z from fix z hz, h])
    (LinearMap.ext fun v => by
      obtain ⟨a, rfl⟩ := ComplexMultiplication.Isog.exists_eq (X.period (e ∘ x)) fR v
      rw [ComplexMultiplication.Isog.aeval_apply i, mulVec_mulVec, ← mul_aeval fF, ← mulVec_mulVec, cm.similar.complex]
      rfl)
  refine ⟨m.tgt, F', eq_of_cast fun N hN => ?_, fun a => ?_⟩
  · obtain ⟨l, -, hl⟩ := m.mul N hN
    have h₁ := cast_cong hl
    have h₂ := congrArg (intMat (ZMod N)) sim
    rw [intMat_mul, intMat_mul, intMat_nsmul] at h₂ ⊢
    rw [intMat_mul, intMat_mul] at h₁
    exact similitude (unit N hN) (int N hN) (h₁.trans (map_zsmul (Int.castRingHom (ZMod N)).mapMatrix l _)) h₂
  · obtain ⟨A, hA⟩ := s'.2.2
    refine A.injective ?_
    rw [map_smul, ← hA, ← hA, chg, chg, mulVec_mulVec, mul_aeval TF, ← mulVec_mulVec]
    refine (ComplexMultiplication.Isog.aeval_apply i' j _).symm.trans ?_
    rw [cx]
    rfl

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
