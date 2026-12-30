import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.IntegralBases

noncomputable section
namespace SteinbergRankThree.Casimir
open scoped NNReal MatrixGroups
open Half Finset Function

variable [Datum] {ι : Type} [Fintype ι] {d : ι → ℕ} {γ : GL (Fin 3) ℚ_[ℓ]} {z : Hs}

def cube (z : Hs) (a : Fin 3 → ℚ_[ℓ]) : ℝ≥0 := ‖z.form a‖₊ ^ 3 * canon z

theorem cube_pos (z) (γ : GL (Fin 3) ℚ_[ℓ]) (a) : 0 < cube z (γ a) := mul_pos (pow_pos (z.row_pos γ a) 3) (canon_pos z)

theorem cube_le (z y a) : cube y a ≤ cube z a * spread z y ^ 3 := by
  obtain ⟨δ, e⟩ := exists_logForm_eq y
  have k := prod_le_prod (s := univ) fun i _ => spread_le_iff.1 (spread_comm y z).le a (δ i)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at k
  grw [cube, cube, ← e, ← logForm_le δ z, nnnorm_logForm, nnnorm_logForm]
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (y.prod_row_pos δ) (z.prod_row_pos δ), mul_right_comm]
  grw [k]; apply le_of_eq; ring

theorem prod_cube (o : (γ • z).Orth) : ∏ a, cube z (γ a) = ‖γ.1.det‖₊ ^ 3 := by
  simp only [cube, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  rw [← mul_pow, ← (Hs.orth_smul γ).1 o, nnnorm_logForm, mul_div_cancel₀ _ (z.prod_row_pos γ).ne']

theorem exists_basis (z : Hs) : ∃ γ : GL (Fin 3) ℚ_[ℓ], (γ • z).Orth ∧ (∀ i j, ‖γ i j‖₊ ≤ 1) ∧ (∀ i j, ‖γ⁻¹ i j‖₊ ≤ 1) ∧
    ∀ (w : Fin 3 → ℕ) (μ t : ℝ), 6 * ∑ a, |w a - μ| ≤ t → ∏ a, cube z (γ a) ^ w a ≤ height z ^ t ∧ 1 ≤ (∏ a, cube z (γ a) ^ w a) * height z ^ t := by
  obtain ⟨γ, o, det, p, q⟩ := exists_integral_orth z
  refine ⟨γ, o, p, q, fun w μ t le => ?_⟩
  have one : (1 : ℝ) ≤ height z := le_sup_left (α := ℝ≥0) (a := 1)
  have pos (a) : (0 : ℝ) < cube z (γ a) := cube_pos z γ a
  have abs (a) : |Real.log (cube z (γ a))| ≤ 6 * Real.log (height z) := by
    have n : ‖γ a‖₊ = 1 := (pi_nnnorm_le_iff.2 (p a)).antisymm (by
      have k : ‖(γ * γ⁻¹) a a‖₊ ≤ _ := (nnnorm_le_pi_nnnorm _ a).trans (Hs.nnnorm_vecMul_le q (γ a))
      simpa using k)
    have u : cube z (γ a) ≤ height z ^ 6 := by grw [cube, z.form_le_height, canon_le, n]; apply le_of_eq; ring
    have l : (cube z (γ a))⁻¹ ≤ height z ^ 6 := by
      grw [cube, mul_inv, ← inv_pow, inv_canon_le, (inv_le_iff_one_le_mul₀ (z.row_pos γ a)).2 (n ▸ z.le_height_mul_form _), ← pow_add]
    have u := Real.log_le_log (pos a) (NNReal.coe_le_coe.2 u)
    have l := Real.log_le_log (inv_pos.2 (pos a)) (NNReal.coe_le_coe.2 l)
    exact abs_le'.2 ⟨by simpa using u, by simpa using l⟩
  have zero : ∑ a, Real.log (cube z (γ a)) = 0 := by rw [← Real.log_prod fun a _ => (pos a).ne', ← NNReal.coe_prod, prod_cube o]; simp [det]
  have k : |Real.log (∏ a, (cube z (γ a) : ℝ) ^ w a)| ≤ t * Real.log (height z) := calc
    _ = |∑ a, (w a - μ) * Real.log (cube z (γ a))| := by rw [Real.log_prod fun a _ => (pow_pos (pos a) _).ne']; simp [sub_mul, ← mul_sum, zero]
    _ ≤ ∑ a, |w a - μ| * (6 * Real.log (height z)) := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => by grw [abs_mul, abs a])
    _ ≤ _ := by rw [← sum_mul]; nlinarith [Real.log_nonneg one]
  have all := prod_pos (s := univ) fun a _ => pow_pos (pos a) (w a)
  simp only [← NNReal.coe_le_coe]; push_cast
  rw [← Real.exp_log all, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp, Real.one_le_exp_iff]
  constructor <;> linarith [abs_le.1 k]

def monoIn (γ : GL (Fin 3) ℚ_[ℓ]) (e : Mono d) (y : ι → Hs) : Cl := ∏ j, ∏ a, (y j).form (γ a) ^ (e j).1 a

theorem size_monoIn (e : Mono d) (y) : ‖monoIn γ e y‖₊ ^ 3 * ∏ j, canon (y j) ^ d j = ∏ j, ∏ a, cube (y j) (γ a) ^ (e j).1 a := by
  simp only [monoIn, cube, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, fun j => (e j).2, nnnorm_prod, nnnorm_pow, ← prod_pow, pow_right_comm _ 3]

theorem exists_point (o : (γ • z).Orth) {n} (c : TernaryMonomialExponent n → Cl) (e : TernaryMonomialExponent n) :
    ∃ y, spread z y = 1 ∧ ‖c e‖₊ * ‖∏ a, y.form (γ a) ^ e.1 a‖₊ ≤ ‖∑ f, c f * ∏ a, y.form (γ a) ^ f.1 a‖₊ := by
  obtain ⟨x, o', p, q, k⟩ := Hs.exists_orth (∑ f, .monomial (f.1 1) (.monomial (f.1 0) (c f))) ((γ • z).vec_ne_zero 0) ((γ • z).vec_ne_zero 1)
  obtain ⟨y, rfl⟩ := MulAction.surjective γ x
  have eq (i) : ‖(γ • y).vec i‖₊ = ‖(γ • z).vec i‖₊ := by fin_cases i; exacts [p, q, by simp]
  refine ⟨y, le_antisymm (spread_smul γ z y ▸ o.spread_le o' (by simp [eq])) (one_le_spread ..), ?_⟩
  have m (f : TernaryMonomialExponent n) : ∏ a, y.form (γ a) ^ f.1 a = (γ • y).vec 0 ^ f.1 0 * (γ • y).vec 1 ^ f.1 1 * y.factor γ ^ n := by
    have this (a) : y.form (γ a) = y.factor γ * (γ • y).vec a := by simp [Hs.vec_smul]
    simp only [this, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, f.2]; simp [Fin.prod_univ_three, mul_comm]
  specialize k (e.1 0) (e.1 1)
  simp only [Polynomial.finsetSum_coeff] at k
  rw [Fintype.sum_eq_single e fun f ne => ?_] at k
  · simp only [m, ← mul_assoc, ← sum_mul, nnnorm_mul]; gcongr ?_ * _
    simpa [Polynomial.evalEval, Polynomial.eval_finsetSum, eq] using k
  · simp only [Polynomial.coeff_monomial, apply_ite (Polynomial.coeff · (e.1 0)), Polynomial.coeff_zero, ite_eq_right_iff]
    refine fun a b => (ne (Subtype.ext (funext fun i => ?_))).elim
    have := f.2.trans e.2.symm; simp only [Fin.sum_univ_three] at this
    fin_cases i <;> simp <;> omega

theorem exists_points [DecidableEq ι] (o : (γ • z).Orth) (Q : Mono d → Cl) (e) :
    ∃ y : ι → Hs, (∀ j, spread z (y j) = 1) ∧ ‖Q e‖₊ * ‖monoIn γ e y‖₊ ≤ ‖∑ f, Q f * monoIn γ f y‖₊ := by
  obtain ⟨F, ap⟩ : ∃ F : MultilinearMap Cl (fun j => TernaryMonomialExponent (d j) → Cl) Cl, ∀ u, F u = ∑ f, Q f * ∏ j, u j (f j) :=
    ⟨∑ f, Q f • (MultilinearMap.mkPiAlgebra Cl ι Cl).compLinearMap fun j => .proj (f j), by simp⟩
  let v (j) (y : Hs) (f : TernaryMonomialExponent (d j)) := ∏ a, y.form (γ a) ^ f.1 a
  suffices ∀ s : Finset ι, ∃ y : ι → Hs, (∀ j, spread z (y j) = 1) ∧
      ‖Q e‖₊ * ∏ j ∈ s, ‖v j (y j) (e j)‖₊ ≤ ‖F fun j => if j ∈ s then v j (y j) else Pi.single (e j) 1‖₊ by
    simpa [ap, v, monoIn] using this univ
  refine Finset.induction ⟨fun _ => z, by simp, by simp [ap, Pi.single_apply, prod_boole, ← funext_iff]⟩ fun i s n ⟨y, p, k⟩ => ?_
  set u := fun j => if j ∈ s then v j (y j) else Pi.single (e j) 1
  obtain ⟨x, q, l⟩ := exists_point o (fun f => F.toLinearMap u i (Pi.single f 1)) (e i)
  refine ⟨update y i x, (forall_update_iff y fun _ y => spread z y = 1).2 ⟨q, fun j _ => p j⟩, le_trans ?_ (l.trans_eq (congrArg _ ?_))⟩
  · rw [MultilinearMap.toLinearMap_apply, (update_eq_self_iff (f := u)).2 (ite_eq_right n).symm, prod_insert n, update_self, ← mul_assoc, mul_right_comm]
    gcongr ?_ * _
    rwa [prod_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)]]
  · trans F.toLinearMap u i (∑ f, v i x f • Pi.single f 1)
    · simp only [map_sum, map_smul, smul_eq_mul, mul_comm, v]
    refine congrArg F (funext fun j => ?_)
    obtain rfl | ne := eq_or_ne j i
    exacts [by ext; simp [Pi.single_apply], by simp [ne, u]]

end SteinbergRankThree.Casimir
