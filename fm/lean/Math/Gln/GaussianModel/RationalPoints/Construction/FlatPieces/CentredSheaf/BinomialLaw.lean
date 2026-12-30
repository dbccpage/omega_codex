import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Positions
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Recording
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C : ℝ} {n N R : ℕ} {b : WeightedConfiguration.Bond c.spectrum}

def mate (π : Equiv.Perm (Fin R)) (v : Bool × Fin R) : Fin R := bif v.1 then π.symm v.2 else v.2

theorem mem_side {π : Equiv.Perm (Fin R)} {ρ : Rec N R} (m : π ∈ ρ.fits) (ℓ σ i) : (ℓ, i) ∈ side ρ σ ↔ (ℓ, mate π (σ, i)) ∈ ρ.left := by
  cases σ <;> simp [side, mate, ← Record.mem_fits.1 m]

theorem kept_right {π : Equiv.Perm (Fin R)} {ρ : Rec N R} (m : π ∈ ρ.fits) (i) : kept ρ (true, π i) = kept ρ (false, i) := by
  simp [kept, mem_side m, mate]

theorem lineSign_right {π : Equiv.Perm (Fin R)} {ρ : Rec N R} (m : π ∈ ρ.fits) (i) : lineSign ρ (true, π i) = lineSign ρ (false, i) := by
  simp [lineSign, mem_side m, mate]

@[simp] theorem lineSign_sq (ρ : Rec N R) (v) : lineSign ρ v ^ 2 = 1 := by unfold lineSign; split <;> simp

theorem chance_mem (b : WeightedConfiguration.Bond c.spectrum) : 1 - b.rank / 8 ∈ Set.Ioo 0 1 := ⟨by linarith [b.rank_le], by linarith [b.lt_rank]⟩

namespace Setup
variable {s : Setup b C n N} {l : Lines c s.h.R}

theorem sum_rk_top {f : Rec N s.h.R → ℝ} {x : ℝ} (h : ∀ π, ∑ ρ, (s.fibre l).weight π ρ * f ρ = Nat.card s.ι * rk (s.h.H π) * x) :
    ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * f ρ = Nat.card s.ι * x := by
  simp only [← ((s.fibre l).summands _).sum_rk, sum_mul]
  rw [sum_comm]
  simp only [Fibre.rk_summands, h, ← sum_mul, ← mul_sum, s.h.direct, mul_one]

namespace Binomial
variable (B : s.Binomial l) (π : Equiv.Perm (Fin s.h.R))
include B

theorem sum_prod (A : Finset (Option (Fin N) × Fin s.h.R)) (t : ℝ) {f : Rec N s.h.R → ℝ}
    (e : ∀ ρ, π ∈ ρ.fits → f ρ = ∏ a ∈ A, if a ∈ ρ.left then t else 1) :
    ∑ ρ, (s.fibre l).weight π ρ * f ρ = Nat.card s.ι * rk (s.h.H π) * ∏ a ∈ A, (chance b a.1 * t + (1 - chance b a.1)) := by
  simp only [Fibre.weight, ite_mul, zero_mul, Record.sum_fits, e _ (Record.fits_of ..), Record.of_left, B π]
  have := Fintype.prod_add (fun a => chance b a.1 * if a ∈ A then t else 1) fun a => 1 - chance b a.1
  rw [← Fintype.prod_ite_mem A, prod_congr rfl fun a _ => (by split <;> simp : (if a ∈ A then chance b a.1 * t + (1 - chance b a.1) else 1) =
    (chance b a.1 * if a ∈ A then t else 1) + (1 - chance b a.1)), this, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← Fintype.prod_ite_mem A, ← Fintype.prod_ite_mem r, ← Fintype.prod_ite_mem rᶜ, ← prod_mul_distrib, ← mul_assoc, mul_comm (rk _), mul_assoc, ← prod_mul_distrib]
  congr! 2 with a
  by_cases m : a ∈ r <;> simp [m]

theorem sum_sign (v) : ∑ ρ, (s.fibre l).weight π ρ * lineSign ρ v = 0 := by
  rw [B.sum_prod π {(none, mate π v)} (-1) fun ρ m => by rw [prod_singleton]; simp [lineSign, mem_side m]]
  norm_num [chance]

theorem sum_sign_mul (σ i j) : ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * (lineSign ρ (σ, i) * lineSign ρ (σ, j)) = Nat.card s.ι * if i = j then 1 else 0 := by
  refine sum_rk_top fun π => ?_
  split_ifs with e
  · rw [B.sum_prod π ∅ 1 (by simp [e, ← sq]), prod_empty]
  · have k : ((none, mate π (σ, i)) : Option (Fin N) × _) ≠ (none, mate π (σ, j)) := by cases σ <;> simpa [mate]
    rw [B.sum_prod π {(none, mate π (σ, i)), (none, mate π (σ, j))} (-1) fun ρ m => by simp only [prod_pair k, lineSign, mem_side m], prod_pair k]
    norm_num [chance]

theorem sum_one : ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) = Nat.card s.ι := by
  simpa only [mul_one, prod_empty] using sum_rk_top fun π => B.sum_prod π ∅ 1 (f := fun _ => 1) (by simp)

theorem sum_sign_sq : ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * (∑ v, lineSign ρ v) ^ 2 ≤ Nat.card s.ι * (4 * s.h.R) := by
  have k σ : ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * (∑ i, lineSign ρ (σ, i)) ^ 2 = Nat.card s.ι * s.h.R := by
    simp only [sq, sum_mul_sum]; simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun _ _ => sum_comm]
    simp only [B.sum_sign_mul, ← mul_sum]; simp
  calc _ ≤ ∑ ρ, 2 * ∑ σ, rk (⊤ : (s.fibre l).Member ρ) * (∑ i, lineSign ρ (σ, i)) ^ 2 := sum_le_sum fun ρ _ => by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        nlinarith [mul_nonneg (rk_nonneg (⊤ : (s.fibre l).Member ρ)) (sq_nonneg (∑ i, lineSign ρ (true, i) - ∑ i, lineSign ρ (false, i)))]
    _ = _ := by rw [← mul_sum, sum_comm]; simp only [k, Fintype.sum_bool]; ring

theorem sum_kept (v) : ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * 2⁻¹ ^ #(kept ρ v) = Nat.card s.ι * (1 - b.rank / 8) ^ N := by
  refine sum_rk_top fun π => ?_
  rw [B.sum_prod π (univ.map ⟨fun ℓ => (some ℓ, mate π v), fun _ _ => by simp⟩) 2⁻¹ fun ρ m => by
    rw [prod_map, ← prod_filter, prod_const]; simp only [kept, mem_side m]; rfl]
  refine congrArg _ ((prod_map ..).trans ((Fin.prod_const N (b.rank / 4 * 2⁻¹ + (1 - b.rank / 4))).trans (by congr 1; ring)))

theorem sum_le {f : ℕ → ℝ} {ε K : ℝ} (h : ∀ k, f k ≤ ε + K * 2⁻¹ ^ k) (v) :
    ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * f #(kept ρ v) ≤ Nat.card s.ι * (ε + K * (1 - b.rank / 8) ^ N) := by
  refine (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h _) (rk_nonneg _)).trans_eq ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm _ K, ← mul_sum, B.sum_kept, B.sum_one]

end Binomial

variable (b) in
theorem exists_many {ε : ℝ} (pos : 0 < ε) : ∃ N, ∀ {C n} {s : Setup b C n N} {l}, s.Binomial l → ∀ v,
    ∑ ρ, rk (⊤ : (s.fibre l).Member ρ) * (#(kept ρ v) + 1 : ℝ)⁻¹ ≤ Nat.card s.ι * ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos pos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (x := ε / 2 / 2 ^ m) (by positivity) (chance_mem b).2
  rw [lt_div_iff₀' (by positivity)] at hN
  refine ⟨N, fun B v => (B.sum_le (f := fun k => (k + 1 : ℝ)⁻¹) (ε := ε / 2) (K := 2 ^ m) (fun k => ?_) v).trans (by gcongr; linarith)⟩
  rcases le_total m k with l | l
  · exact le_add_of_le_of_nonneg (le_trans (by rw [one_div]; gcongr) hm.le) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((inv_le_one_of_one_le₀ (by simp)).trans ?_)
    rw [inv_pow, le_mul_inv_iff₀ (by positivity), one_mul]; gcongr; simp

end Setup
end GaussianFoundations.Points.Construction.GaussianMixingBounds
