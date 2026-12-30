import Gln.PadicHodgeTheory.DeRham.Invariants.AxSenTate
import Gln.PadicHodgeTheory.DeRham.Invariants.IntegralInvariants
import Gln.PadicHodgeTheory.DeRham.Invariants.IntegralBasis

noncomputable section

namespace DeRhamLocal

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def IntegralIntervalSubring : Subring (ExtendedRobbaInterval p) :=
  (Subring.closure (insert (Ring.inverse (ainfToRobbaInterval p (teichmuller p (pF p)))) (Set.range (ainfToRobbaInterval p)))).topologicalClosure

theorem toInterval_mem_integralIntervalSubring (a : Ainf p) : ainfToRobbaInterval p a ∈ IntegralIntervalSubring p := IntegralAux.toInterval_mem_integralIntervalSubring₂ a
theorem inverse_teichmuller_mem_integralIntervalSubring (x : Flat p) : Ring.inverse (ainfToRobbaInterval p (teichmuller p x)) ∈ IntegralIntervalSubring p :=
  IntegralAux.inverse_teichmuller_mem_integralIntervalSubring₂ x
theorem smul_mem_integralIntervalSubring (g : PadicAbsoluteGaloisGroup₃ p) {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : g • b ∈ IntegralIntervalSubring p := IntegralAux.smul_mem_integralIntervalSubring₂ g h
theorem norm_res_pow_le {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : ‖res p b‖ ^ p ≤ ‖frob p b‖ := IntegralAux.norm_res_pow_le h

variable (p) in
theorem exists_psi : ∃ ψ : ExtendedRobbaInterval p → ExtendedRobbaInterval p, ∀ b ∈ IntegralIntervalSubring p, ψ b ∈ IntegralIntervalSubring p ∧ frob p (ψ b) = res p b := by
  have : ∀ b : ExtendedRobbaInterval p, ∃ c, b ∈ IntegralIntervalSubring p → c ∈ IntegralIntervalSubring p ∧ frob p c = res p b := fun b => by
    by_cases h : b ∈ IntegralIntervalSubring p
    · obtain ⟨c, hc⟩ := IntegralAux.exists_frob_eq h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  exact ⟨fun b => (this b).choose, fun b => (this b).choose_spec⟩

def psi : ExtendedRobbaInterval p → ExtendedRobbaInterval p := (exists_psi p).choose
theorem psi_mem {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : psi b ∈ IntegralIntervalSubring p := ((exists_psi p).choose_spec b h).1
theorem frob_psi {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : frob p (psi b) = res p b := ((exists_psi p).choose_spec b h).2
theorem eq_of_frob_eq {a b : ExtendedRobbaInterval p} (ha : a ∈ IntegralIntervalSubring p) (hb : b ∈ IntegralIntervalSubring p) (h : frob p a = frob p b) : a = b := by
  have z : ‖frob p (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  have le := norm_res_pow_le (sub_mem ha hb)
  rw [z] at le
  have := pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 (le.antisymm (pow_nonneg (norm_nonneg _) _))
  rw [← sub_eq_zero, ← norm_eq_zero, norm_robbaInterval_eq_max, z, this, max_self]
theorem psi_smul (g : PadicAbsoluteGaloisGroup₃ p) {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : psi (g • b) = g • psi b := by
  refine eq_of_frob_eq (psi_mem (smul_mem_integralIntervalSubring g h)) (smul_mem_integralIntervalSubring g (psi_mem h)) ?_
  rw [frob_psi (smul_mem_integralIntervalSubring g h), smul_eq_robbaIntervalMap, smul_eq_robbaIntervalMap, res_robbaIntervalMap, frob_robbaIntervalMap, frob_psi h]
theorem norm_psi_le {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) : ‖psi b‖ ≤ max ‖b‖ (‖b‖ ^ (p : ℝ)⁻¹) := by
  have ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have le : ‖frob p (psi b)‖ ≤ ‖b‖ := by rw [frob_psi h]; exact IntegralAux.norm_res_le b
  rw [norm_robbaInterval_eq_max (psi b), max_comm]
  refine max_le_max le (le_of_pow_le_pow_left₀ ne (Real.rpow_nonneg (norm_nonneg _) _) ?_)
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) ne]
  exact (norm_res_pow_le (psi_mem h)).trans le
theorem mem_closure_of_mem_integralIntervalSubring {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) (h' : b ∈ LamInf p) :
    b ∈ (Subring.closure (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p)))).topologicalClosure :=
  IntegralAux.mem_closure_of_integral_of_invariant h h'

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

theorem psi_mul {Y Z : Matrix d d (ExtendedRobbaInterval p)} (hY : ∀ i j, Y i j ∈ IntegralIntervalSubring p) (hZ : ∀ i j, Z i j ∈ IntegralIntervalSubring p) :
    (Y * Z).map psi = Y.map psi * Z.map psi := by
  ext i j : 2
  have m : ∑ k, Y i k * Z k j ∈ IntegralIntervalSubring p := sum_mem fun k _ => mul_mem (hY i k) (hZ k j)
  simp only [Matrix.map_apply, Matrix.mul_apply]
  refine eq_of_frob_eq (psi_mem m) (sum_mem fun k _ => mul_mem (psi_mem (hY i k)) (psi_mem (hZ k j))) ?_
  rw [frob_psi m, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_mul, frob_psi (hY i k), frob_psi (hZ k j)]
theorem psi_sub_one {Y : Matrix d d (ExtendedRobbaInterval p)} (hY : ∀ i j, Y i j ∈ IntegralIntervalSubring p) : (Y - 1).map psi = Y.map psi - 1 := by
  ext i j : 2
  have o : (1 : Matrix d d (ExtendedRobbaInterval p)) i j ∈ IntegralIntervalSubring p := by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simp only [Matrix.map_apply, Matrix.sub_apply]
  refine eq_of_frob_eq (psi_mem (sub_mem (hY i j) o)) (sub_mem (psi_mem (hY i j)) o) ?_
  rw [frob_psi (sub_mem (hY i j) o), map_sub, map_sub, frob_psi (hY i j), Matrix.one_apply]
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]
theorem star_mem_integralIntervalSubring (g : PadicAbsoluteGaloisGroup₃ p) {Y : Matrix d d (ExtendedRobbaInterval p)} (hY : ∀ i j, Y i j ∈ IntegralIntervalSubring p) (i j : d) :
    star ρ g Y i j ∈ IntegralIntervalSubring p := IntegralAux.star_mem_integralIntervalSubring₂ g hY i j
theorem psi_star (g : PadicAbsoluteGaloisGroup₃ p) {Y : Matrix d d (ExtendedRobbaInterval p)} (hY : ∀ i j, Y i j ∈ IntegralIntervalSubring p) :
    (star ρ g Y).map psi = star ρ g (Y.map psi) := by
  have m : ∀ i j, repIn (ExtendedRobbaInterval p) ρ g⁻¹ i j ∈ IntegralIntervalSubring p := IntegralAux.repIn_mem g⁻¹
  rw [star, star, psi_mul (Y := Y.map (g • ·)) (fun i j => smul_mem_integralIntervalSubring g (hY i j)) m]
  congr 1
  · ext i j : 2
    exact psi_smul g (hY i j)
  · ext i j : 2
    refine eq_of_frob_eq (psi_mem (m i j)) (m i j) ((frob_psi (m i j)).trans ?_)
    exact ((res p).commutes _).trans ((frob p).commutes _).symm
theorem exists_invariant_basis_integralIntervalSubring (cont : Continuous ρ) : ∃ Y Q : Matrix d d (ExtendedRobbaInterval p), Q * Y = 1 ∧
    (∀ h ∈ (chi p).ker, star ρ h Y = Y) ∧ ∀ i j, Y i j ∈ IntegralIntervalSubring p ∧ Q i j ∈ IntegralIntervalSubring p :=
  IntegralAux.exists_invariant_basis_integralIntervalSubring₂ cont

end DeRhamLocal
