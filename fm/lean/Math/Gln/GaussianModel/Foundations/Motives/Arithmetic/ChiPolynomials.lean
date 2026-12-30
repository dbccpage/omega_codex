import Gln.GaussianModel.Foundations.Motives.Arithmetic.LinearRecurrences
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Defs

noncomputable section
namespace GaussianFoundations.Motives.System
open Polynomial Arithmetic
open scoped Pointwise
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : System ℓ r) {p i : ℕ} {σ : GalQ}

def chi (p i : ℕ) : ℤ[X] := if i = 1 then S.χ p else if m : (S.χ p).Monic then (exists_nodal m i).choose ^ (r * i + 1) else 1

@[simp] theorem chi_one : S.chi p 1 = S.χ p := if_pos rfl

namespace Good
variable {S} (h : S.Good p) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
include h

variable (K) in
theorem map_chi (n : i ≠ 1) : (S.chi p i).map (algebraMap ℤ K) = nodal (products K (S.χ p) i) ^ (r * i + 1) := by
  rw [chi, if_neg n, dif_pos h.monic, Polynomial.map_pow, (exists_nodal h.monic i).choose_spec]

theorem monic_chi (i) : (S.chi p i).Monic := by
  obtain rfl | n := eq_or_ne i 1
  · simpa using h.monic
  exact monic_of_injective (algebraMap ℤ ℂ).injective_int (h.map_chi ℂ n ▸ (monic_prod_X_sub_C ..).pow _)

theorem natDegree_chi (i) : (S.chi p i).natDegree ≤ (i + 1) ^ (2 * r) := by
  obtain rfl | n := eq_or_ne i 1
  · rw [chi_one, h.natDegree_eq]; exact le_trans (by omega) (2 * r).lt_two_pow_self.le
  let _ := Classical.decEq ℂ
  rw [← (h.monic_chi i).natDegree_map (algebraMap ℤ ℂ), h.map_chi ℂ n, natDegree_pow, nodal, natDegree_finsetProd_X_sub_C_eq_card, two_mul, pow_add]
  refine Nat.mul_le_mul ?_ ((card_pow_le ..).trans (Nat.pow_le_pow_right i.succ_pos ((Multiset.toFinset_card_le _).trans (h.card_aroots ℂ).le)))
  zify; rw [add_comm, add_comm (i : ℤ)]; exact one_add_mul_le_pow (by omega) r

theorem root_chi {z : K} (m : z ∈ (S.chi p i).aroots K) : ∃ w : Fin i → K, (∀ a, w a ∈ (S.χ p).aroots K) ∧ ∏ a, w a = z := by
  classical
  obtain rfl | n := eq_or_ne i 1
  · exact ⟨fun _ => z, fun _ => S.chi_one ▸ m, by simp⟩
  rw [aroots, h.map_chi K n, roots_pow, nodal, roots_prod_X_sub_C] at m
  obtain ⟨w, e⟩ := Finset.mem_pow.1 (Multiset.mem_of_mem_nsmul m)
  exact ⟨(w ·), fun a => Multiset.mem_toFinset.1 (w a).2, List.prod_ofFn.symm.trans e⟩

theorem root_chi_angles {z : ℂ} (m : z ∈ (S.chi p i).aroots ℂ) :
    ∃ w : Fin i → ℂ, (∀ a, w a ∈ S.angles p) ∧ z = (((p : ℝ) ^ S.β : ℝ) : ℂ) ^ i * ∏ a, w a := by
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  exact ⟨_, fun a => Multiset.mem_map_of_mem _ (k a), by simp [mul_div_cancel₀, (h.rpow_pos _).ne']⟩

theorem norm_root_chi {z : ℂ} (m : z ∈ (S.chi p i).aroots ℂ) : ‖z‖ = ((p : ℝ) ^ S.β) ^ i := by
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  simp [fun a => h.norm_root _ (k a)]

theorem abs_coeff_chi (i k) :
    |((S.chi p i).coeff k : ℝ)| ≤ (((p : ℝ) ^ S.β) ^ i) ^ ((S.chi p i).natDegree - k) * (S.chi p i).natDegree.choose k := by
  simpa using coeff_le_of_roots_le (f := algebraMap ℤ ℂ) k (h.monic_chi i) (IsAlgClosed.splits _) fun _ m => (h.norm_root_chi m).le

theorem not_dvd_chi (i) : ¬(ℓ : ℤ) ∣ (S.chi p i).coeff 0 := by
  have := congrArg normHom ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic ((h.monic_chi i).map (algebraMap ℤ (PadicAlgCl ℓ))))
  rw [map_mul, map_multiset_prod, Multiset.map_congr (f := normHom) (g := fun _ => 1) rfl fun z m => ?_] at this
  · rw [← Padic.norm_intCast_lt_one_iff, ← norm_algebraMap' (PadicAlgCl ℓ), map_intCast]
    exact Eq.not_lt (by simpa using this)
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  simp [fun a => S.norm_padic_root (σ := (exists_isFrobenius h.prime).choose) (z := w a) (by
    rw [h.charpoly (exists_isFrobenius h.prime).choose_spec, ← algebraMap_int_eq, aroots_map]; exact k a)]

theorem sum_chi_f (m : IsFrobMod p σ) (i) (τ : GalQ) : ∑ k ∈ .range ((S.chi p i).natDegree + 1), (S.chi p i).coeff k * S.f i (τ * σ ^ k) = 0 := by
  have o (τ) : ∑ k ∈ .range ((S.χ p).natDegree + 1), (S.χ p).coeff k * S.f 1 (τ * σ ^ k) = 0 := by
    have := congrArg (fun A => (S.ρ τ * A).trace) (S.ρ σ).aeval_self_charpoly
    rw [h.charpoly_eq m, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_eq_sum_range] at this
    simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul] at this
    simpa [f] using this
  obtain rfl | n := eq_or_ne i 1
  · simpa using o τ
  have := pow_mem_sols (u := fun k => algebraMap _ (PadicAlgCl ℓ) (S.f 1 (τ * σ ^ k))) h.monic (mem_sols_map.2 fun n => by
    simpa only [map_sum, map_mul, map_intCast, map_zero, pow_add, mul_assoc] using congrArg (algebraMap _ (PadicAlgCl ℓ)) (o (τ * σ ^ n))) i
  rw [h.natDegree_eq, ← h.map_chi _ n, mem_sols_map] at this
  exact (algebraMap _ (PadicAlgCl ℓ)).injective (by simpa [f] using this 0)

theorem sum_chi_term (m : IsFrobMod p σ) (N i) (c : ℚ) : ∑ k ∈ .range ((S.chi p i).natDegree + 1), (S.chi p i).coeff k • σ ^ k • S.term N i c = 0 := by
  simp only [term_apply, smul_cls, ← map_zsmul (S.cls N), ← map_sum]
  convert map_zero (S.cls N)
  ext τ; simp [mul_left_comm _ (c : ℚ_[ℓ]), ← Finset.mul_sum, h.sum_chi_f m]

theorem aeval_chi_term (m : IsFrobMod p σ) (N i) (c : ℚ) : aeval (DistribMulAction.toModuleEnd ℤ (S.Coef N) σ) (S.chi p i) (S.term N i c) = 0 := by
  simp only [aeval_eq_sum_range, ← map_pow, LinearMap.sum_apply]; exact h.sum_chi_term m N i c

end Good

theorem exists_coeff_chi_le : ∃ C : ℕ, ∀ p, S.Good p → ∀ i k, |(S.chi p i).coeff k| ≤ p ^ (C * (i + 1) ^ (2 * r + 1)) := by
  obtain ⟨b, l⟩ := exists_nat_ge S.β
  refine ⟨b + 1, fun p h i k => ?_⟩
  have t : (2 : ℝ) ≤ p := mod_cast h.prime.two_le
  have o := one_le_two.trans t
  have d := h.natDegree_chi i
  rify
  calc _ ≤ (((p : ℝ) ^ b) ^ i) ^ ((S.chi p i).natDegree - k) * p ^ (S.chi p i).natDegree := (h.abs_coeff_chi i k).trans <| by
        gcongr
        · simpa using Real.rpow_le_rpow_of_exponent_le o l
        · exact le_trans (mod_cast Nat.choose_le_two_pow ..) (pow_le_pow_left₀ zero_le_two t _)
    _ ≤ _ := by
        simp only [← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ o ?_
        grw [Nat.sub_le, d, pow_succ]; generalize (i + 1) ^ (2 * r) = x; nlinarith

end GaussianFoundations.Motives.System
