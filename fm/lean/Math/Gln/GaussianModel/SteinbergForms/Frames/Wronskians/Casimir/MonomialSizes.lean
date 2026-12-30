import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.IntegralBasis

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open scoped NNReal MatrixGroups
open SteinbergRankThree.Half Finset Function

variable [SteinbergRankThree.Datum] {ι : Type} [Fintype ι] {d : ι → ℕ} {γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ]} {z : Hs 𝔪}

def rowSize (z : Hs 𝔪) (a : Fin (𝔪 + 1) → ℚ_[ℓ]) : ℝ≥0 := ‖z.form a‖₊ ^ (𝔪 + 1) * canon z

theorem rowSize_pos (z) (γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ]) (a) : 0 < rowSize z (γ a) := mul_pos (pow_pos (z.row_pos γ a) _) (canon_pos z)

theorem rowSize_le (z y : Hs 𝔪) (a) : rowSize y a ≤ rowSize z a * spread z y ^ (𝔪 + 1) := by
  obtain ⟨δ, e⟩ := exists_logForm_eq y
  have k := prod_le_prod (s := univ) fun i _ => spread_le_iff.1 (spread_comm y z).le a (δ i)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at k
  grw [rowSize, rowSize, ← e, ← logForm_le δ z, nnnorm_logForm, nnnorm_logForm]
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (y.prod_row_pos δ) (z.prod_row_pos δ), mul_right_comm]
  grw [k]; apply le_of_eq; ring

theorem prod_rowSize (o : (γ • z).Orth) : ∏ a, rowSize z (γ a) = ‖γ.1.det‖₊ ^ (𝔪 + 1) := by
  simp only [rowSize, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
  rw [← mul_pow, ← (Hs.orth_smul γ).1 o, nnnorm_logForm, mul_div_cancel₀ _ (z.prod_row_pos γ).ne']

theorem exists_basis (z : Hs 𝔪) : ∃ γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ], (γ • z).Orth ∧ (∀ i j, ‖γ i j‖₊ ≤ 1) ∧ (∀ i j, ‖γ⁻¹ i j‖₊ ≤ 1) ∧
    ∀ (w : Fin (𝔪 + 1) → ℕ) (μ t : ℝ), 2 * (𝔪 + 1) * ∑ a, |w a - μ| ≤ t → ∏ a, rowSize z (γ a) ^ w a ≤ height z ^ t ∧ 1 ≤ (∏ a, rowSize z (γ a) ^ w a) * height z ^ t := by
  obtain ⟨γ, o, det, p, q⟩ := exists_integral_orth z
  refine ⟨γ, o, p, q, fun w μ t le => ?_⟩
  have one : (1 : ℝ) ≤ height z := le_sup_left (α := ℝ≥0) (a := 1)
  have pos (a) : (0 : ℝ) < rowSize z (γ a) := rowSize_pos z γ a
  have abs (a) : |Real.log (rowSize z (γ a))| ≤ 2 * (𝔪 + 1) * Real.log (height z) := by
    have n : ‖γ a‖₊ = 1 := (pi_nnnorm_le_iff.2 (p a)).antisymm (by
      have k : ‖(γ * γ⁻¹) a a‖₊ ≤ _ := (nnnorm_le_pi_nnnorm _ a).trans (Hs.nnnorm_vecMul_le q (γ a))
      simpa using k)
    have u : rowSize z (γ a) ≤ height z ^ (2 * (𝔪 + 1)) := by grw [rowSize, z.form_le_height, canon_le, n]; apply le_of_eq; ring
    have l : (rowSize z (γ a))⁻¹ ≤ height z ^ (2 * (𝔪 + 1)) := by
      grw [rowSize, mul_inv, ← inv_pow, inv_canon_le, (inv_le_iff_one_le_mul₀ (z.row_pos γ a)).2 (n ▸ z.le_height_mul_form _), ← pow_add, two_mul]
    have u := Real.log_le_log (pos a) (NNReal.coe_le_coe.2 u)
    have l := Real.log_le_log (inv_pos.2 (pos a)) (NNReal.coe_le_coe.2 l)
    exact abs_le'.2 ⟨by simpa using u, by simpa using l⟩
  have zero : ∑ a, Real.log (rowSize z (γ a)) = 0 := by rw [← Real.log_prod fun a _ => (pos a).ne', ← NNReal.coe_prod, prod_rowSize o]; simp [det]
  have k : |Real.log (∏ a, (rowSize z (γ a) : ℝ) ^ w a)| ≤ t * Real.log (height z) := calc
    _ = |∑ a, (w a - μ) * Real.log (rowSize z (γ a))| := by rw [Real.log_prod fun a _ => (pow_pos (pos a) _).ne']; simp [sub_mul, ← mul_sum, zero]
    _ ≤ ∑ a, |w a - μ| * (2 * (𝔪 + 1) * Real.log (height z)) := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => by grw [abs_mul, abs a])
    _ ≤ _ := by rw [← sum_mul]; linarith [mul_le_mul_of_nonneg_right le (Real.log_nonneg one)]
  have all := prod_pos (s := univ) fun a _ => pow_pos (pos a) (w a)
  simp only [← NNReal.coe_le_coe]; push_cast
  rw [← Real.exp_log all, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp, Real.one_le_exp_iff]
  constructor <;> linarith [abs_le.1 k]

def monoIn (γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ]) (e : Mono 𝔪 d) (y : ι → Hs 𝔪) : Cl := ∏ j, ∏ a, (y j).form (γ a) ^ (e j).1 a

theorem size_monoIn (e : Mono 𝔪 d) (y) : ‖monoIn γ e y‖₊ ^ (𝔪 + 1) * ∏ j, canon (y j) ^ d j = ∏ j, ∏ a, rowSize (y j) (γ a) ^ (e j).1 a := by
  simp only [monoIn, rowSize, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, fun j => (e j).2, nnnorm_prod, nnnorm_pow, ← prod_pow, pow_right_comm _ (𝔪 + 1)]

theorem exists_point (o : (γ • z).Orth) {n} (c : MonomialExponent₂ 𝔪 n → Cl) (e : MonomialExponent₂ 𝔪 n) :
    ∃ y, spread z y = 1 ∧ ‖c e‖₊ * ‖∏ a, y.form (γ a) ^ e.1 a‖₊ ≤ ‖∑ f, c f * ∏ a, y.form (γ a) ^ f.1 a‖₊ := by
  let D (f : MonomialExponent₂ 𝔪 n) := Finsupp.equivFunOnFinite.symm fun i : Fin 𝔪 => f.1 i.castSucc
  obtain ⟨x, o', p, k⟩ := Hs.exists_orth (∑ f, .monomial (D f) (c f)) (D e) fun i => (γ • z).vec_ne_zero i.castSucc
  obtain ⟨y, rfl⟩ := MulAction.surjective γ x
  have eq (i) : ‖(γ • y).vec i‖₊ = ‖(γ • z).vec i‖₊ := by induction i using Fin.lastCases; exacts [by simp, p _]
  refine ⟨y, le_antisymm (spread_smul γ z y ▸ o.spread_le o' (by simp [eq])) (one_le_spread ..), ?_⟩
  have m (f : MonomialExponent₂ 𝔪 n) : ∏ a, y.form (γ a) ^ f.1 a = (∏ i, (γ • y).vec (Fin.castSucc i) ^ D f i) * y.factor γ ^ n := by
    have this (a) : y.form (γ a) = y.factor γ * (γ • y).vec a := by simp [Hs.vec_smul]
    simp only [this, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, f.2]; simp [Fin.prod_univ_castSucc, mul_comm, D]
  simp only [MvPolynomial.coeff_sum] at k
  rw [Fintype.sum_eq_single e fun f ne => ?_] at k
  · simp only [m, ← mul_assoc, ← sum_mul, nnnorm_mul]; gcongr ?_ * _
    simpa [MvPolynomial.eval_monomial, eq] using k
  · rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right fun a => ne (Subtype.ext (funext ?_))
    have a (i : Fin 𝔪) : f.1 i.castSucc = e.1 i.castSucc := DFunLike.congr_fun a i
    exact Fin.lastCases (by simpa [Fin.sum_univ_castSucc, a] using f.2.trans e.2.symm) a

theorem exists_points [DecidableEq ι] (o : (γ • z).Orth) (Q : Mono 𝔪 d → Cl) (e) :
    ∃ y : ι → Hs 𝔪, (∀ j, spread z (y j) = 1) ∧ ‖Q e‖₊ * ‖monoIn γ e y‖₊ ≤ ‖∑ f, Q f * monoIn γ f y‖₊ := by
  obtain ⟨F, ap⟩ : ∃ F : MultilinearMap Cl (fun j => MonomialExponent₂ 𝔪 (d j) → Cl) Cl, ∀ u, F u = ∑ f, Q f * ∏ j, u j (f j) :=
    ⟨∑ f, Q f • (MultilinearMap.mkPiAlgebra Cl ι Cl).compLinearMap fun j => .proj (f j), by simp⟩
  let v (j) (y : Hs 𝔪) (f : MonomialExponent₂ 𝔪 (d j)) := ∏ a, y.form (γ a) ^ f.1 a
  suffices ∀ s : Finset ι, ∃ y : ι → Hs 𝔪, (∀ j, spread z (y j) = 1) ∧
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

end SteinbergForms.Lam.Casimir
