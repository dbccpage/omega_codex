import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex)

namespace Unimodular
variable {g : ℕ}

theorem act_mul (A B : Mx g ℤ) (t : Tor g) : act (A * B) t = act A (act B t) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem act_one (t : Tor g) : act 1 t = t := by
  funext i
  simp [act, Matrix.one_apply]

theorem add_act (A B : Mx g ℤ) (t : Tor g) : act (A + B) t = act A t + act B t := by
  funext i
  simp [act, add_smul, Finset.sum_add_distrib]

theorem nsmul_act (n : ℕ) (A : Mx g ℤ) (t : Tor g) : act (n • A) t = n • act A t := by
  funext i
  simp only [act, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum, smul_assoc]

theorem act_nsmul (n : ℕ) (A : Mx g ℤ) (t : Tor g) : act A (n • t) = n • act A t := by
  funext i
  simp only [act, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem act_zero (A : Mx g ℤ) : act A 0 = 0 := by
  funext i
  simp [act]

theorem divisible {n : ℕ} (hn : 0 < n) (t : Tor g) : ∃ r : Tor g, n • r = t := by
  have h : ∀ x : AddCircle (1 : ℚ), ∃ y : AddCircle (1 : ℚ), n • y = x := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((a / n : ℚ) : AddCircle (1 : ℚ)), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  choose r hr using h
  exact ⟨fun i => r (t i), funext fun i => hr _⟩

theorem dvd_of_kills {N : ℕ} (hN : 0 < N) (A : Mx g ℤ) (h : ∀ t : Tor g, N • t = 0 → act A t = 0) : ∃ w : Mx g ℤ, A = N • w := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have key : ∀ i k, ∃ w : ℤ, A i k = N • w := by
    intro i k
    have h0 : N • ((((N : ℚ)⁻¹ : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hN', AddCircle.coe_period]
    have h1 := congrFun (h (Pi.single k ((((N : ℚ)⁻¹ : ℚ)) : AddCircle (1 : ℚ))) (by rw [← Pi.single_smul, h0, Pi.single_zero])) i
    have h2 : A i k • ((((N : ℚ)⁻¹ : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
      simpa [act, Pi.single_apply] using h1
    rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨w, hw⟩ := h2
    refine ⟨w, ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hw
    have : (A i k : ℚ) = N * w := by rw [hw]; field_simp
    rw [nsmul_eq_mul]
    exact_mod_cast this
  choose w hw using key
  exact ⟨Matrix.of w, Matrix.ext fun i k => hw i k⟩

theorem cancel_left {A X Y : Mx g ℤ} (hA : A.det ≠ 0) (h : A * X = A * Y) : X = Y :=
  (Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hA).left).left h

theorem cancel_right {A X Y : Mx g ℤ} (hA : A.det ≠ 0) (h : X * A = Y * A) : X = Y :=
  (Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hA).left).right h

theorem det_ne_zero {A B : Mx g ℤ} {c : ℕ} (hc : 0 < c) (h : A * B = c • 1) : A.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 hc.ne') this.symm

theorem mul_comm_of_smul_one {A B : Mx g ℤ} {c : ℕ} (hc : 0 < c) (h : A * B = c • 1) : B * A = c • 1 :=
  cancel_left (det_ne_zero hc h) (by rw [← mul_assoc, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])

theorem nsmul_cancel {X Y : Mx g ℤ} {c : ℕ} (hc : 0 < c) (h : c • X = c • Y) : X = Y := by
  ext i k
  have := congrFun (congrFun h i) k
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hc.ne') this

def Cop {R : Type} [Ring R] (z x y : R) : Prop := ∃ G H, Commute z G ∧ Commute z H ∧ x * G + y * H = 1

theorem Cop.symm {R : Type} [Ring R] {z x y : R} (h : Cop z x y) : Cop z y x := by
  obtain ⟨G, H, a, b, c⟩ := h
  exact ⟨H, G, b, a, by rw [add_comm, c]⟩

theorem Cop.pow_right {R : Type} [Ring R] {z x y : R} (h : Cop z x y) (c : Commute x y) (hy : Commute z y) (k : ℕ) : Cop z x (y ^ k) := by
  obtain ⟨G, H, hG, hH, e⟩ := h
  induction k with
  | zero => exact ⟨0, 1, Commute.zero_right _, Commute.one_right _, by simp⟩
  | succ k ih =>
    obtain ⟨G', H', hG', hH', e'⟩ := ih
    refine ⟨G' + y ^ k * G * H', H * H', hG'.add_right (((hy.pow_right k).mul_right hG).mul_right hH'), hH.mul_right hH', ?_⟩
    have : x * (y ^ k * G * H') + y ^ (k + 1) * (H * H') = y ^ k * H' := by
      calc _ = y ^ k * (x * G + y * H) * H' := by
            rw [← mul_assoc x, ← mul_assoc x, (c.pow_right k).eq, pow_succ]; noncomm_ring
        _ = _ := by rw [e, mul_one]
    rw [mul_add, add_assoc, this, e']

theorem Cop.pow {R : Type} [Ring R] {z x y : R} (h : Cop z x y) (c : Commute x y) (hx : Commute z x) (hy : Commute z y) (i k : ℕ) :
    Cop z (x ^ i) (y ^ k) :=
  ((h.pow_right c hy k).symm.pow_right (c.pow_right k).symm hx i).symm

theorem cop {p m : ℕ} {F V : Mx g ℤ} (hp : p.Prime) (hFV : F * V = p • 1) (hd : IsCoprime (F + V).det p) (hm : ¬ p ∣ m) :
    Cop V F (m • V) := by
  have c : Commute V F := (mul_comm_of_smul_one hp.pos hFV).trans hFV.symm
  have hd0 : (F + V).det ≠ 0 := by
    intro h
    rw [h, isCoprime_zero_left] at hd
    exact (Nat.prime_iff_prime_int.1 hp).not_unit hd
  have cs : Commute V (F + V) := c.add_right (Commute.refl V)
  have cB : Commute V (F + V).adjugate := cancel_left hd0 (by
    rw [← mul_assoc, ← cs.eq, mul_assoc, ← mul_assoc (F + V), Matrix.mul_adjugate, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have hm' : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨a, b, e⟩ := hd.mul_left hm'
  refine ⟨a • m • (F + V).adjugate + b • V, a • (F + V).adjugate,
    ((cB.smul_right m).smul_right a).add_right ((Commute.refl V).smul_right b), cB.smul_right a, ?_⟩
  calc _ = a • m • ((F + V) * (F + V).adjugate) + b • (F * V) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
    _ = (a * ((F + V).det * m) + b * p) • (1 : Mx g ℤ) := by
        rw [Matrix.mul_adjugate, hFV, ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1; ring
    _ = 1 := by rw [e, one_smul]

end Unimodular
open Unimodular

theorem aUnimodular : AUnimodular := by
  intro g p n F V F' V' ψ ψ' U κ hp hn hFV hd hψ uψ uψ' hadj hU hUF _ _ hκ
  have hVF := mul_comm_of_smul_one hp.pos hFV
  have c : Commute V F := hVF.trans hFV.symm
  have hnp : 0 < n * p := Nat.mul_pos hn hp.pos
  have hn2 : 0 < n ^ 2 * p := Nat.mul_pos (pow_pos hn 2) hp.pos
  obtain ⟨K, m₀, hm₀, hK⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos hn 2).ne' p hp.ne_one
  have hpow : ∀ k : ℕ, V ^ k * F ^ k = p ^ k • (1 : Mx g ℤ) := fun k => by rw [← c.mul_pow, hVF, smul_pow, one_pow]
  have hW : ∀ (r : Tor g) (m k : ℕ), ¬ p ∣ m → (m * p ^ k) • r = 0 → act U (act (F ^ k) r) = κ (act (F ^ k) (n • r)) := by
    intro r m k hm hr
    rw [act_nsmul, map_nsmul]
    refine hκ _ m k hm ?_
    rw [← act_mul, hpow, nsmul_act, act_one, smul_smul, hr]
  obtain ⟨w₁, h₁⟩ : ∃ w : Mx g ℤ, U * F ^ K = n • w := by
    refine dvd_of_kills hn _ fun t ht => ?_
    rw [act_mul, hW t m₀ K hm₀ (by rw [mul_comm, ← hK, pow_two, mul_smul, ht, smul_zero]), ht, act_zero, map_zero]
  obtain ⟨φ, hφ⟩ := uψ.exists_right_inv
  have hφ' : φ * ψ = 1 := mul_eq_one_comm.1 hφ
  obtain ⟨φ', hφ₂⟩ := uψ'.exists_right_inv
  have hA : (φ * Uᵀ * ψ') * U = (n ^ 2 * p) • 1 := by
    rw [mul_assoc φ, mul_assoc φ, hU, mul_smul_comm, hφ']
  have hA' := mul_comm_of_smul_one hn2 hA
  have hUk : ∀ k : ℕ, U * F ^ k = F' ^ k * U := fun k => (SemiconjBy.pow_right hUF k).eq
  obtain ⟨w₂, h₂⟩ : ∃ w : Mx g ℤ, F ^ (K + 1) * (φ * Uᵀ * ψ') = (n * p) • w := by
    refine dvd_of_kills hnp _ fun t ht => ?_
    obtain ⟨r, rfl⟩ := divisible hn t
    have hr : (n ^ 2 * p) • r = 0 := by rw [← ht, smul_smul]; congr 1; ring
    have h := hW (act (φ * Uᵀ * ψ') r) m₀ (K + 1) hm₀ (by
      rw [← act_nsmul, show m₀ * p ^ (K + 1) = n ^ 2 * p by rw [hK]; ring, hr, act_zero])
    rw [← act_mul U, hUk, act_mul, ← act_mul U, hA', nsmul_act, act_one, hr, act_zero, ← act_nsmul, ← act_mul] at h
    exact κ.map_eq_zero_iff.1 h.symm
  have hadj' : ψ * F = Vᵀ * ψ := by
    have := congrArg Matrix.transpose hadj
    rw [transpose_mul, transpose_mul, transpose_transpose, hψ, neg_mul, mul_neg] at this
    exact neg_injective this
  have h₃ : U * V ^ (K + 1) = (n * p) • (ψ * w₂ * φ')ᵀ := by
    rw [← transpose_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h₂, ← mul_assoc ψ, (SemiconjBy.pow_right hadj' (K + 1)).eq]
    apply transpose_injective
    rw [transpose_transpose, transpose_mul, transpose_pow]
    calc _ = Vᵀ ^ (K + 1) * (ψ * φ) * Uᵀ * (ψ' * φ') := by rw [hφ, hφ₂, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]
  obtain ⟨G, H, -, -, e⟩ := (cop (m := 1) hp hFV hd hp.not_dvd_one).pow (c.symm.smul_right 1) c ((Commute.refl V).smul_right 1) (K + 1) K
  rw [one_smul] at e
  obtain ⟨f, hf⟩ : ∃ f : Mx g ℤ, U * V = (n * p) • f := by
    refine ⟨w₁ * G + (ψ * w₂ * φ')ᵀ * H, ?_⟩
    calc U * V = U * V * (F ^ (K + 1) * G + V ^ K * H) := by rw [e, mul_one]
      _ = U * (V * F) * F ^ K * G + U * V ^ (K + 1) * H := by rw [pow_succ', pow_succ']; simp only [mul_add, mul_assoc]
      _ = _ := by
        rw [hVF, h₃, mul_smul_comm, mul_one, smul_mul_assoc, h₁, smul_smul, mul_comm p n, smul_mul_assoc, smul_mul_assoc, smul_add]
  have hUf : U = n • (f * F) := nsmul_cancel hp.pos (by
    rw [smul_smul, mul_comm p n, ← smul_mul_assoc, ← hf, mul_assoc, hVF, mul_smul_comm, mul_one])
  refine ⟨f, ?_, hUf, fun t m k hm ht => ?_⟩
  · have dF := det_ne_zero hp.pos hFV
    have h : fᵀ * ψ' * f = ψ := by
      refine cancel_right dF (cancel_left (A := Fᵀ) (by rwa [det_transpose]) (nsmul_cancel (pow_pos hn 2) ?_))
      rw [← mul_assoc Fᵀ ψ, hadj, mul_assoc ψ, hVF, mul_smul_comm, mul_one, smul_smul, ← hU, hUf]
      simp only [transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, pow_two]
    rw [← h] at uψ
    exact isUnit_of_mul_isUnit_right uψ
  · obtain ⟨G, H, -, hH, e⟩ := (cop hp hFV hd hm).pow (c.symm.smul_right m) c ((Commute.refl V).smul_right m) (K + k) (k + 1)
    obtain ⟨r, hr⟩ := divisible hn t
    have h0 : (m * p ^ k) • t = 0 := by
      rw [mul_smul, ← act_one t, ← nsmul_act (p ^ k), ← hpow, (c.pow_pow k k).eq, act_mul, ← act_nsmul, ht, act_zero]
    have h1 : act ((m • V) ^ (k + 1) * H) t = 0 := by
      rw [((hH.smul_left m).pow_left (k + 1)).eq, act_mul, smul_pow, pow_succ' V, nsmul_act, act_mul, pow_succ, mul_smul,
        ← act_nsmul m, ht, act_zero, smul_zero, act_zero]
    have h2 : act (F ^ (K + k)) (n • act G r) = t := by
      rw [← act_nsmul, hr, ← act_mul]
      conv_rhs => rw [← act_one t, ← e, add_act, h1, add_zero]
    have h := hW (act G r) (m₀ * m) (K + k) (hp.not_dvd_mul hm₀ hm) (by
      rw [← act_nsmul, show m₀ * m * p ^ (K + k) = n * (m * p ^ k) * n by
        calc _ = p ^ K * m₀ * (m * p ^ k) := by ring
          _ = _ := by rw [← hK]; ring, mul_smul, hr, mul_smul, h0, smul_zero, act_zero])
    rw [h2] at h
    rw [← h, hUf, nsmul_act, ← act_nsmul, ← act_nsmul, h2]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
