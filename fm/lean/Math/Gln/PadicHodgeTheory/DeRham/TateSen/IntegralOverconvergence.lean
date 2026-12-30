import Gln.PadicHodgeTheory.DeRham.Invariants.IntegralRing
import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.TateSen.IntegralConditions

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

open DaggerAux
open TraceIAux (Lam_le_LamInf Lam_mono frob_smul)

theorem psi_mem_Lam {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ IntegralIntervalSubring p) (h' : b ∈ Lam p (n + 1)) : psi b ∈ Lam p (n + 2) :=
  mem_Lam_of_frob ⟨psi_mem h, mem_LamInf_iff.2 fun g hg => by
    rw [← psi_smul g h, mem_LamInf_iff.1 (Lam_le_LamInf n h') g hg]⟩ (by rw [frob_psi h]; exact h'.1)
theorem Lam_le_succ (n : ℕ) : Lam p (n + 1) ≤ Lam p (n + 2) := Lam_mono (Nat.le_succ n)

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

namespace DaggerAux

variable {Y Q : Matrix d d (ExtendedRobbaInterval p)}

omit [DecidableEq d] in
theorem matrix_mul_mem_integralIntervalSubring (hY : ∀ i j, Y i j ∈ IntegralIntervalSubring p) (hQ : ∀ i j, Q i j ∈ IntegralIntervalSubring p) (i j : d) : (Y * Q) i j ∈ IntegralIntervalSubring p := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (hY i l) (hQ l j)

theorem cocycle_mem_integral_invariants (inv : Q * Y = 1) (fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y)
    (int : ∀ i j, Y i j ∈ IntegralIntervalSubring p ∧ Q i j ∈ IntegralIntervalSubring p) (g : PadicAbsoluteGaloisGroup₃ p) (i j : d) : (star ρ g Y * Q) i j ∈ LamInfA p :=
  ⟨matrix_mul_mem_integralIntervalSubring (star_mem_integralIntervalSubring g fun i j => (int i j).1) (fun i j => (int i j).2) i j, cocycle_mem inv fix g i j⟩

omit [DecidableEq d] in
theorem mul_psi_mem_Lam {n : ℕ} (int : ∀ i j, Y i j ∈ IntegralIntervalSubring p ∧ Q i j ∈ IntegralIntervalSubring p)
    (level : ∀ i j, (Y.map (frob p) * Q.map (res p)) i j ∈ CyclotomicLayerField₂ p (n + 1)) (i j : d) :
    (Y * Q.map psi) i j ∈ Lam p (n + 1) := by
  have m : (Y * Q.map psi) i j ∈ IntegralIntervalSubring p := matrix_mul_mem_integralIntervalSubring (fun i j => (int i j).1) (fun i j => psi_mem (int i j).2) i j
  have e : frob p ((Y * Q.map psi) i j) = (Y.map (frob p) * Q.map (res p)) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, frob_psi (int l j).2]
  refine mem_Lam_of_frob ⟨m, mem_LamInf_iff.2 fun h hh => eq_of_frob_eq (smul_mem_integralIntervalSubring h m) m ?_⟩ (e ▸ level i j)
  rw [frob_smul, e]
  exact smul_eq_of_mem_cyclotomicLimit hh (cyclotomicLevel_le_cyclotomicLimit n (level i j))

end DaggerAux

theorem exists_overconvergent_integral (cont : Continuous ρ) : ∃ (n : ℕ) (Y Q : Matrix d d (ExtendedRobbaInterval p)), Q * Y = 1 ∧
    (∀ h ∈ (chi p).ker, star ρ h Y = Y) ∧ (∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) ∧
    (∀ i j, Y i j ∈ IntegralIntervalSubring p ∧ Q i j ∈ IntegralIntervalSubring p) ∧ ∀ i j, (Y * Q.map psi) i j ∈ Lam p (n + 2) := by
  obtain ⟨Y₀, Q₀, inv₀, fix₀, int₀⟩ := exists_invariant_basis_integralIntervalSubring cont
  have c₀ : Continuous fun g => ((p : ℝ) ^ 3) ^ 4 * ‖star ρ g Y₀ * Q₀ - 1‖ :=
    continuous_const.mul (((continuous_star cont Y₀).mul continuous_const).sub continuous_const).norm
  have nb : {g | ((p : ℝ) ^ 3) ^ 4 * ‖star ρ g Y₀ * Q₀ - 1‖ < 1 / 2} ∈ nhds (1 : PadicAbsoluteGaloisGroup₃ p) :=
    (isOpen_lt c₀ continuous_const).mem_nhds (by
      simp [star_one', mul_eq_one_comm.1 inv₀])
  obtain ⟨γ, near, k, two, hγ⟩ := exists_norm_cyclotomicCharSubOne_eq_pow nb 2
  obtain ⟨R, ts, solve⟩ := exists_tateSen_integralIntervalSubring hγ two le_rfl
  have tm := ts.matrix (d := d)
  obtain ⟨M, mM, M', mM', -, e, mV, nV⟩ := @TateSen.exists_descent _ _ _ _ _ _ _ _ matComplete tm solve.matrix
    mat_norm_one_le (star ρ γ Y₀ * Q₀) (cocycle_mem_integral_invariants inv₀ fix₀ int₀ γ) (le_of_lt near)
  have inv : Q₀ * M' * (M * Y₀) = 1 := by rw [mul_assoc, ← mul_assoc M', e, one_mul, inv₀]
  have fix : ∀ h ∈ (chi p).ker, star ρ h (M * Y₀) = M * Y₀ := fun h hh => by
    rw [star_mul_left, fix₀ h hh]
    congr 1
    ext i j
    exact mem_LamInf_iff.1 (mM i j).2 h hh
  have eV : (MulSemiringAction.toRingHom _ _ γ).mapMatrix M * (star ρ γ Y₀ * Q₀) * M' =
      star ρ γ (M * Y₀) * (Q₀ * M') := by
    rw [star_mul_left]
    simp only [mul_assoc]
    rfl
  rw [eV] at mV nV
  have int : ∀ i j, (M * Y₀) i j ∈ IntegralIntervalSubring p ∧ (Q₀ * M') i j ∈ IntegralIntervalSubring p := fun i j =>
    ⟨matrix_mul_mem_integralIntervalSubring (fun i j => (mM i j).1) (fun i j => (int₀ i j).1) i j,
      matrix_mul_mem_integralIntervalSubring (fun i j => (int₀ i j).2) (fun i j => (mM' i j).1) i j⟩
  generalize M * Y₀ = Y at inv fix mV nV int
  generalize Q₀ * M' = Q at inv mV nV int
  have c0 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  refine ⟨k + 2, Y, Q, inv, fix, fun g i j => And.right (a := _ ∈ IntegralIntervalSubring p) (?_ : _ ∈ IntegralLevelSubring p (k + 2 + 1)), int,
    mul_psi_mem_Lam int ?_⟩
  · revert i j
    refine tm.mem_of_eq (cocycle_mem_integral_invariants inv fix int g) mV
      (V₂ := (MulSemiringAction.toRingHom _ _ g).mapMatrix (star ρ γ Y * Q))
      (fun i j => smul_mem_integralLevelSubring g (mV i j)) nV
      ((mul_le_mul_of_nonneg_left (norm_map_sub_one _ (fun b => (norm_robbaIntervalMap _ b).le) _) c0).trans_lt nV) ?_
    exact (cocycle inv γ g).symm.trans (by rw [star_comm fix]; exact cocycle inv g γ)
  · obtain ⟨R₁, h₁⟩ := exists_isTrace (p := p) (k + 3)
    refine ((h₁.tateSen hγ two (by omega)).matrix (d := d)).mem_of_eq ?_ ?_ ?_ ?_ ?_ (frob_comm (ρ := ρ) inv γ)
    · refine fun i j => mem_cyclotomicLimit_iff_fixed.2 fun h hh => ?_
      have e := frob_comm (ρ := ρ) inv h
      rw [fix h hh, mul_eq_one_comm.1 inv, map_one, map_one, mul_one, one_mul] at e
      exact congrFun (congrFun e i) j
    · exact fun i j => (mV i j).2.1
    · exact fun i j => cyclotomicLevel_le_succ _ (mV i j).2.2
    · exact (mul_le_mul_of_nonneg_left
        (norm_map_sub_one (res p).toRingHom (fun b => le_max_left _ _) _) c0).trans_lt nV
    · exact (mul_le_mul_of_nonneg_left
        (norm_map_sub_one (frob p).toRingHom (fun b => le_max_right _ _) _) c0).trans_lt nV

end DeRhamLocal
