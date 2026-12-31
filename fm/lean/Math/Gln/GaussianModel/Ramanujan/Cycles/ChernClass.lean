import Gln.GaussianModel.Ramanujan.Cycles.DimensionFiltration

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {j : ℕ} {t : C.Test ρ}

namespace Test
open Finset Polynomial

theorem exists_pow_polynomial {R : Type*} [Ring R] [Algebra ℂ R] {u : R} {d : ℕ} (h : u ^ d = 0) :
    ∃ P : R[X], (∀ n : ℕ, P.eval (n : R) = (1 - u) ^ n) ∧ P.coeff 1 = -((∑ i ∈ range d, (i + 1 : ℂ)⁻¹ • u ^ i) * u) := by
  have key (i : ℕ) : (descPochhammer R (i + 1)).coeff 1 = ((-1) ^ i * i.factorial : ℂ) • 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z : (descPochhammer R (i + 1)).coeff 0 = 0 := by simp [descPochhammer_succ_left]
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X, z, coeff_mul_natCast, ih, ← nsmul_eq_mul', Nat.factorial_succ]
      push_cast; module
  refine ⟨∑ i ∈ range (d + 1), Polynomial.C (((-1) ^ i / i.factorial : ℂ) • u ^ i) * descPochhammer R i, fun n => ?_, ?_⟩
  · have e (i : ℕ) : (((-1) ^ i / i.factorial : ℂ) • u ^ i) * (n.descFactorial i : R) = (-u) ^ i * n.choose i := by
      rw [← nsmul_eq_mul', ← nsmul_eq_mul', Nat.descFactorial_eq_factorial_mul_choose, ← neg_one_smul ℂ u, _root_.smul_pow]
      have : (i.factorial : ℂ) ≠ 0 := mod_cast i.factorial_ne_zero
      match_scalars; field_simp
    simp only [eval_finsetSum, eval_C_mul, descPochhammer_eval_eq_descFactorial, e]
    rw [sub_eq_neg_add, (Commute.one_right _).add_pow]; simp only [one_pow, mul_one]
    refine sum_congr_of_eq_on_inter (fun i _ m => ?_) (fun i _ m => ?_) fun _ _ _ => rfl <;> rw [Finset.mem_range] at m
    · simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]
    · simp [neg_pow u, pow_eq_zero_of_le (show d ≤ i by omega) h]
  · simp only [finsetSum_coeff, coeff_C_mul]
    rw [sum_range_succ', descPochhammer_zero, coeff_one, ite_eq_right one_ne_zero, mul_zero, add_zero, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [key, mul_smul_one, smul_mul_assoc, ← pow_succ, Nat.factorial_succ]
    have : (i.factorial : ℂ) ≠ 0 := mod_cast i.factorial_ne_zero
    have := Nat.cast_add_one_ne_zero (R := ℂ) i
    match_scalars; rcases neg_one_pow_eq_or ℂ i with e | e <;> rw [pow_succ, e] <;> field_simp

theorem polynomial_eq_zero {R : Type*} [Ring R] [Algebra ℂ R] {P : R[X]} (h : ∀ n : ℕ, P.eval (n : R) = 0) : P = 0 := by
  ext i
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have : ∑ j ∈ P.support, monomial j (φ (P.coeff j)) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n : ℕ => ?_)
    have := congrArg φ (h n)
    simp only [eval_eq_sum, sum_def, ← Nat.cast_pow, ← nsmul_eq_mul', map_sum, map_nsmul] at this
    simpa [eval_finsetSum, mul_comm] using this
  by_cases z : P.coeff i = 0
  · simp [z]
  · simpa [coeff_monomial, z] using congrArg (coeff · i) this

@[simp] theorem chern_zero : (chern 0 : Module.End ℂ (C.Test ρ)) = 0 := by simp [chern]

theorem chern_add (g h : X.G) : (chern (g + h) : Module.End ℂ (C.Test ρ)) = chern g + chern h := by
  have (g : X.G) : ∃ P : (Module.End ℂ (C.Test ρ))[X], (∀ n : ℕ, P.eval ↑n = twist (n • -g)) ∧ P.coeff 1 = -chern g := by
    simpa only [sub_sub_cancel, twist_nsmul, chern, todd] using exists_pow_polynomial (one_sub_twist_pow (C := C) (ρ := ρ) (-g) X.dim.lt_add_one)
  choose P e c using this
  have z g : (P g).coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using e g 0
  have : P (g + h) - P g * P h = 0 := polynomial_eq_zero fun n => by
    have : (P g * P h).eval ↑n = (P g).eval ↑n * (P h).eval ↑n := eval₂_mul_noncomm _ _ fun _ => Nat.commute_cast _ _
    rw [eval_sub, this, e, e, e, ← twist_add, neg_add, smul_add, sub_self]
  have := congrArg (coeff · 1) (sub_eq_zero.1 this)
  simp only [mul_coeff_one, c, z, one_mul, mul_one] at this
  rwa [← neg_add_rev, neg_inj] at this

variable (C ρ) in
@[simps!] def chernHom : X.G →+ Module.End ℂ (C.Test ρ) := .mk' chern chern_add

theorem chern_neg (g : X.G) : (chern (-g) : Module.End ℂ (C.Test ρ)) = -chern g := (chernHom C ρ).map_neg g
theorem chern_sub (g h : X.G) : (chern (g - h) : Module.End ℂ (C.Test ρ)) = chern g - chern h := (chernHom C ρ).map_sub g h

theorem chern_sum {ι : Type*} (s : Finset ι) (g : ι → X.G) : (chern (∑ i ∈ s, g i) : Module.End ℂ (C.Test ρ)) = ∑ i ∈ s, chern (g i) :=
  map_sum (chernHom C ρ) g s

theorem chern_nsmul (n : ℕ) (g : X.G) : (chern (n • g) : Module.End ℂ (C.Test ρ)) = (n : ℂ) • chern g :=
  (map_nsmul (chernHom C ρ) n g).trans (Nat.cast_smul_eq_nsmul ..).symm

theorem chern_zsmul (n : ℤ) (g : X.G) : (chern (n • g) : Module.End ℂ (C.Test ρ)) = (n : ℂ) • chern g :=
  (map_zsmul (chernHom C ρ) n g).trans (Int.cast_smul_eq_zsmul ..).symm

theorem todd_eq (g : X.G) {n : ℕ} (l : X.dim < n) :
    (todd g : Module.End ℂ (C.Test ρ)) = ∑ i ∈ range n, (i + 1 : ℂ)⁻¹ • (1 - twist (-g)) ^ i :=
  sum_subset (range_mono l) fun i _ m => by rw [one_sub_twist_pow _ (by simpa using m), smul_zero]

theorem todd_sub_mem (g : X.G) (h : t ∈ C.below ρ (j + 1)) : todd g t - t ∈ C.below ρ j := by
  rw [todd, sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, zero_add, inv_one, one_smul, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_right, LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ <|
    Module.End.pow_apply_mem_of_forall_mem (f' := 1 - twist (-g)) i (fun _ m => sub_mem m (twist_mem_below _ m)) _ (sub_mem_comm_iff.1 (twist_sub_mem _ h))

theorem todd_mem_below (g : X.G) (h : t ∈ C.below ρ j) : todd g t ∈ C.below ρ j :=
  (Submodule.sub_mem_iff_left _ h).1 (todd_sub_mem g (Covering.below_mono j.le_succ h))

theorem chern_mem_below (g : X.G) (h : t ∈ C.below ρ (j + 1)) : chern g t ∈ C.below ρ j := todd_mem_below g (sub_mem_comm_iff.1 (twist_sub_mem _ h))

theorem isUnit_todd (g : X.G) : IsUnit (todd g : Module.End ℂ (C.Test ρ)) := by
  rw [← sub_add_cancel (todd g : Module.End ℂ (C.Test ρ)) 1]
  exact IsNilpotent.isUnit_add_one ⟨_, pow_eq_zero_of_lowers (C := C) (ρ := ρ) (u := todd g - 1) (fun _ _ => todd_sub_mem g) X.dim.lt_add_one⟩

theorem chern_eq_zero_iff {g : X.G} : chern g t = 0 ↔ twist g t = t := by
  rw [chern, Module.End.mul_apply, map_eq_zero_iff _ ((Module.End.isUnit_iff _).1 (isUnit_todd g)).1, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => by simpa [twist_twist] using congrArg (twist g) h, fun h => by simpa [twist_twist] using congrArg (twist (-g)) h⟩

theorem chern_eq_zero (s : X.Form) (h : ∀ x ∈ C.Z, s.val ∉ x.ideal) : (chern s.deg : Module.End ℂ (C.Test ρ)) = 0 :=
  LinearMap.ext fun _ => chern_eq_zero_iff.2 (by simp [twist_eq_one s h])

variable {Γ' M' : Type} [Group Γ'] [AddCommGroup M'] [Module ℂ M'] {C' : Y.Covering Γ'} {ρ' : Representation ℂ Γ' M'}
  (φ : C.Test ρ →ₗ[ℂ] C'.Test ρ') {g : X.G} {g' : Y.G}

theorem map_twist_neg (φ : C.Test ρ → C'.Test ρ') (h : ∀ t, φ (twist g t) = twist g' (φ t)) (t) : φ (twist (-g) t) = twist (-g') (φ t) := by
  simpa [twist_twist] using congrArg (twist (-g')) (h (twist (-g) t)).symm

theorem map_todd' (φ : C.Test ρ →+ C'.Test ρ') (h : ∀ t, φ (twist g t) = twist g' (φ t)) (t) : φ (todd g t) = todd g' (φ t) := by
  have (i : ℕ) : φ (((1 - twist (-g) : Module.End ℂ (C.Test ρ)) ^ i) t) = ((1 - twist (-g') : Module.End ℂ (C'.Test ρ')) ^ i) (φ t) := by
    induction i with
    | zero => rfl
    | succ i ih => simp [pow_succ', map_twist_neg φ h, ih]
  have e (i : ℕ) t : φ ((i + 1 : ℂ)⁻¹ • t) = (i + 1 : ℂ)⁻¹ • φ t := by simpa using map_inv_natCast_smul φ ℂ ℂ (i + 1) t
  simp [todd_eq g (show _ < X.dim + Y.dim + 1 by omega), todd_eq g' (show _ < X.dim + Y.dim + 1 by omega), this, e]

theorem map_chern' (φ : C.Test ρ →+ C'.Test ρ') (h : ∀ t, φ (twist g t) = twist g' (φ t)) (t) : φ (chern g t) = chern g' (φ t) := by
  simp [chern, map_todd' φ h, map_twist_neg φ h]

theorem map_todd (h : ∀ t, φ (twist g t) = twist g' (φ t)) (t) : φ (todd g t) = todd g' (φ t) := map_todd' φ.toAddMonoidHom h t
theorem map_chern (h : ∀ t, φ (twist g t) = twist g' (φ t)) (t) : φ (chern g t) = chern g' (φ t) := map_chern' φ.toAddMonoidHom h t

theorem twist_comm (g h : X.G) (t : C.Test ρ) : twist g (twist h t) = twist h (twist g t) := LinearMap.congr_fun (commute_twist g h) t
theorem twist_todd (g h : X.G) (t : C.Test ρ) : twist g (todd h t) = todd h (twist g t) := map_todd _ (twist_comm g h) t
theorem twist_chern (g h : X.G) (t : C.Test ρ) : twist g (chern h t) = chern h (twist g t) := map_chern _ (twist_comm g h) t
theorem chern_todd (g h : X.G) (t : C.Test ρ) : chern g (todd h t) = todd h (chern g t) := map_todd _ (fun t => (twist_chern h g t).symm) t
theorem chern_comm (g h : X.G) (t : C.Test ρ) : chern g (chern h t) = chern h (chern g t) := map_chern _ (fun t => (twist_chern h g t).symm) t

theorem chern_pow_eq_zero (g : X.G) {n : ℕ} (l : X.dim < n) : (chern g : Module.End ℂ (C.Test ρ)) ^ n = 0 :=
  pow_eq_zero_of_lowers (fun _ _ => chern_mem_below g) l

end Test
end RamanujanBound.Variety
