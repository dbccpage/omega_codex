import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial

variable {k : Type} [Field k] {a a' : Power k →₀ ℕ} {v : Place k}

@[elab_as_elim] theorem monomial_induction {P : (Power k →₀ ℕ) → Prop} (a) (zero : P 0)
    (step : ∀ x a, P a → P (Finsupp.single x 1 + a)) : P a := by
  induction a using Finsupp.induction with
  | zero => exact zero
  | single_add x i a h1 h2 ih =>
    clear h1 h2
    induction i with
    | zero => simpa
    | succ i ih => rw [add_comm i, Finsupp.single_add, add_assoc]; exact step _ _ ih

theorem monomial_step (x : Power k) (a) : monomial (Finsupp.single x 1 + a) (1 : ℂ) = X x * monomial a 1 := by
  rw [monomial_single_add, pow_one]

open Classical in
def expo (v : Place k) : (Power k →₀ ℕ) →+ ℕ := Finsupp.weight fun x : Power k => if x.1 = v then (x.2 : ℕ) else 0

open Classical in
theorem exponent_single (v : Place k) (x : Power k) : expo v (Finsupp.single x 1) = if x.1 = v then (x.2 : ℕ) else 0 := by
  simp [expo, Finsupp.weight_single]

theorem exponent_mono₂ (h : a ≤ a') : expo v a ≤ expo v a' := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h; simp

theorem exponent_pos_iff : 0 < expo v a ↔ ∃ x ∈ a.support, x.1 = v := by
  simp [expo, Finsupp.weight_apply, Finsupp.sum, Nat.pos_iff_ne_zero]

theorem exists_step {x : Power k} (h : x ∈ a.support) : ∃ a', a = Finsupp.single x 1 + a' :=
  exists_add_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 h)))

theorem pderiv_step (x : Power k) (a) : pderiv x (monomial (Finsupp.single x 1 + a) (1 : ℂ)) = (1 + a x : ℂ) • monomial a 1 := by
  simp [pderiv_monomial, smul_monomial, -map_add]

variable [NumberField k]

theorem monomialDegree_eq_sum {S : Finset (Place k)} (h : ∀ x ∈ a.support, x.1 ∈ S) : monomialDegree a = ∑ v ∈ S, expo v a * Real.log (ResidueFieldSize v) := by
  classical
  simp only [monomialDegree, expo, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [h x hx, deg_eq, mul_assoc]

theorem exponent_mul_log_le_monomialDegree (v : Place k) (a) : expo v a * Real.log (ResidueFieldSize v) ≤ monomialDegree a := by
  classical
  rw [monomialDegree_eq_sum (S := insert v (a.support.image (·.1))) fun x hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)]
  exact Finset.single_le_sum (f := fun v => expo v a * Real.log (ResidueFieldSize v)) (fun _ _ => by positivity) (Finset.mem_insert_self _ _)

variable [IsImaginaryQuadratic k]

theorem exists_normal_eq (a : Power k →₀ ℕ) : ∃ b, normal b = monomial a 1 ∧ ∀ a' ∈ b.support, a' ≤ a := by
  classical
  induction a using monomial_induction with
  | zero => exact ⟨1, by simp, by simp⟩
  | step x a ih =>
    obtain ⟨b, e, le⟩ := ih
    refine ⟨X x * b + C (drift x) * b + C ((x.2 : ℕ) : ℂ) * pderiv (conjPower x) b, ?_, fun a' h => ?_⟩
    · rw [map_add, map_add, normal_X_mul, normal_C_mul, normal_C_mul, e, monomial_step]; ring
    rcases Finset.mem_union.1 (support_add h) with h | h
    · rcases Finset.mem_union.1 (support_add h) with h | h
      · rw [support_X_mul] at h
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 h
        simpa using le c hc
      · rw [C_mul'] at h; exact le_add_left (le _ (support_smul h))
    · rw [C_mul'] at h
      have := mem_support_iff.1 (support_smul h)
      rw [coeff_pderiv] at this
      exact le_add_left (le_self_add.trans (le _ (mem_support_iff.2 (left_ne_zero_of_mul this))))

theorem normal_monomial_add (h : ∀ x ∈ a.support, a' (conjPower x) = 0) :
    normal (monomial (a + a') 1) = normal (monomial a 1) * normal (monomial a' 1) := by
  induction a using monomial_induction with
  | zero => simp
  | step x a ih =>
    have z : pderiv (conjPower x) (normal (monomial a' (1 : ℂ))) = 0 := by
      simp [pderiv_normal, pderiv_monomial, h x (by simp)]
    rw [add_assoc, monomial_step, monomial_step, normal_X_mul, normal_X_mul, ← pderiv_normal, ← pderiv_normal,
      ih fun y hy => h y (by simp at hy; simp [hy]), Derivation.leibniz, z]
    simp only [smul_eq_mul]; ring

theorem gauss_normal_mul_eq_zero (h : expo (bar v) a' < expo v a) : gauss (normal (monomial a 1) * monomial a' 1) = 0 := by
  induction e : expo v a using Nat.strong_induction_on generalizing a a' with | _ m ih
  obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 (Nat.zero_lt_of_lt h)
  obtain ⟨a, rfl⟩ := exists_step hx
  rw [monomial_step, gauss_normal_X_mul]
  by_cases z : a' (conjPower x) = 0
  · simp [pderiv_monomial, z]
  obtain ⟨a', rfl⟩ := exists_step (Finsupp.mem_support_iff.2 z)
  simp only [map_add, exponent_single, conjPower_fst, conjPower_snd, ite_true] at h e
  have := x.2.pos
  rw [pderiv_step, mul_smul_comm, map_smul, ih _ (by omega) (by omega) rfl]; simp

end AutomorphicGLn.Family.Free
