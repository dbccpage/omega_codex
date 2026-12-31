import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.IntrinsicLift
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.NearlyIntegral

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Topology Polynomial

structure Band.Thin (B : Band) (K M : ℕ) : Prop where
  big : 27 ≤ K
  L_eq : B.L = K ^ 2 * B.e
  γ_eq : B.γ = K * B.e
  two : 2 ≤ B.e
  le : K ^ 3 * B.e ≤ M
  ge : M ≤ K ^ 3 * B.e + B.e

namespace Band.Thin
variable {B : Band} {K M q r s v i : ℕ} (h : B.Thin K M)
include h

theorem mul_n : K * B.n + B.e = K ^ 3 * B.e + B.n := by rw [n_eq, h.L_eq, h.γ_eq]; ring
theorem e_le : 27 * B.e ≤ B.γ := h.γ_eq ▸ Nat.mul_le_mul_right _ h.big
theorem mul_γ : K * B.γ = B.L := by rw [h.L_eq, h.γ_eq]; ring
theorem γ_le : 27 * B.γ ≤ B.L := h.mul_γ ▸ Nat.mul_le_mul_right _ h.big
theorem small : 25 * B.n ≤ M := by linarith [h.mul_n, h.le, Nat.mul_le_mul_right B.n h.big, B.e.zero_le, B.n.zero_le]
theorem n_le : K * B.n ≤ 2 * M := by have := h.mul_n; have := h.le; have := h.small; omega

theorem poles (D : ℕ) : K * (B.n * B.n + D * B.loss) ≤ 2 * (M + D) * B.n := by
  have : K * B.loss ≤ 2 * B.n := by rw [loss, n_eq]; nlinarith [h.mul_γ, h.γ_eq, h.γ_le, h.two]
  nlinarith [h.n_le]

theorem cast_pos : (0 : ℝ) < K := mod_cast Nat.zero_lt_of_lt h.big
theorem gap : (2 * B.e : ℝ) ≤ 2 * (K : ℝ)⁻¹ * B.γ := by simp [h.γ_eq, mul_assoc, h.cast_pos.ne']
theorem cast_n_le : (B.n : ℝ) ≤ (K : ℝ)⁻¹ * (2 * M) := (le_inv_mul_iff₀ h.cast_pos).2 (mod_cast h.n_le)

theorem natDegree_le (j' j l' l) : ((B.res q i ((X - C (X ^ q)) ^ s * X ^ v) j' j l' l).natDegree : ℝ) ≤ q * (1 + 2 * (K : ℝ)⁻¹) * (s + v) := not_lt.1 fun a => by
  have := B.between (q := q) (by positivity) h.gap i s v j' j l' l _ (.inr (a.trans_le' (by gcongr; simp)))
  rw [leadingCoeff_eq_zero.1 this, natDegree_zero, Nat.cast_zero] at a
  exact a.not_ge (by positivity)

theorem dvd (le : r ≤ q * (1 - 2 * (K : ℝ)⁻¹) * (s - B.n)) (lt : i < B.n) (j' j l' l) : X ^ r ∣ B.res q i ((X - C (X ^ q)) ^ s * X ^ v) j' j l' l := by
  have : 0 ≤ 1 - 2 * (K : ℝ)⁻¹ := by grw [← h.big]; norm_num
  exact X_pow_dvd_iff.2 fun u a => B.between (by positivity) h.gap i s v j' j l' l _ (.inl ((Nat.cast_lt.2 a).trans_le (le.trans (by gcongr; simp))))

end Band.Thin

theorem Band.Thin.pieces {B : Band} {K M} (h : B.Thin (K + 1) M) : K * B.n ≤ M := by linarith [h.mul_n, h.le, B.e.zero_le]

variable {τ : Scale} (M : Width τ) (n : ℕ)

def thinBandParameters (i : τ) : Band := let e := max 1 (M i / (n + 27) ^ 3); ⟨e, (n + 27) ^ 2 * e, (n + 27) * e⟩

theorem band_e_pos (i) : 0 < (thinBandParameters M n i).e := le_max_left 1 _

theorem tendsto_quot : Tendsto (fun i => M i / (n + 27) ^ 3) τ.𝒰 atTop := (Nat.tendsto_div_const_atTop (by positivity)).comp M.tendsto

theorem thin : ∀ᶠ i in τ.𝒰, (thinBandParameters M n i).Thin (n + 27) (M i) := ((tendsto_quot M n).eventually_ge_atTop ((n + 27) ^ 3 + 2)).mono fun i l => by
  have e : (thinBandParameters M n i).e = M i / (n + 27) ^ 3 := max_eq_right (by omega)
  refine ⟨by simp, rfl, rfl, ?_, ?_, ?_⟩ <;> rw [e]
  exacts [le_add_self.trans l, Nat.mul_div_le .., by linarith [Nat.lt_mul_div_succ (M i) (b := (n + 27) ^ 3) (by positivity)]]

theorem ratio_copies : M.Ratio (fun i => (n + 27) ^ 3 * (thinBandParameters M n i).e) 1 := by
  obtain ⟨x, r⟩ := M.exists_ratio (C := 1) ((thin M n).mono fun _ h => h.le.trans (one_mul _).ge)
  convert r
  refine le_antisymm ?_ (M.ratio_le r M.ratio_self ((thin M n).mono fun _ h => h.le))
  simpa using M.ratio_le M.ratio_self (M.ratio_add r (M.ratio_const ((n + 27) ^ 3))) (.of_forall fun i =>
    (Nat.lt_mul_div_succ (M i) (by positivity)).le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right ..))))

abbrev bands : Bands M := ⟨thinBandParameters M n, (n + 27) ^ 3, (thin M n).mono fun _ h => h.small, (thin M n).mono fun _ h => h.le,
  ⟨_, (thin M n).mono fun _ h => h.ge.trans (add_one_mul ..).ge⟩, fun _ => Nat.le_mul_of_pos_left _ (by simp)⟩

def bandWidth : Width τ := ⟨_, band_e_pos M n, M.poly.mono ((thin M n).mono fun _ h => by have := h.small; rw [Band.n_eq] at this; omega),
  tendsto_atTop_mono (fun _ => le_max_right ..) (tendsto_quot M n)⟩

def bandDegree : Width τ := ⟨fun i => (thinBandParameters M n i).n, fun i => (band_e_pos M n i).trans_le le_add_self,
  M.poly.mono ((thin M n).mono fun _ h => by have := h.small; omega), tendsto_atTop_mono (fun _ => le_add_self) (bandWidth M n).tendsto⟩

instance : Small fun i => Fin (thinBandParameters M n i).e := ⟨by simpa using! (bandWidth M n).poly⟩
instance : Small fun i => Fin (thinBandParameters M n i).n := ⟨by simpa using! (bandDegree M n).poly⟩

end RankTwoForms.Integers.Frobenius
