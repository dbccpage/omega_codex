import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs Function Set Filter
open scoped NNReal MatrixGroups Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} {𝕜 : Coef} {z : Hs m} {f : Hs m → Cl} {ρ σ : Hs m → ℝ≥0}

theorem IsVertex.smul (h : IsVertex z) (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : IsVertex (γ • z) := let ⟨δ, k⟩ := h; ⟨δ * γ⁻¹, by simpa [mul_smul]⟩

theorem _root_.SteinbergForms.Hs.Orth.isVertex (h : z.Orth) {r : Fin (m + 1) → ℚ_[ℓ]} (a : ∀ i, ‖z.vec i‖₊ = ‖r i‖₊) : IsVertex z := by
  have n (i) := nnnorm_pos.1 (a i ▸ z.vec_pos i)
  obtain ⟨δ, e, k⟩ := exists_rows 1 1 fun i => inv_ne_zero (n i)
  exact ⟨δ, mem_region_zero_iff_orth.2 ⟨by rwa [orth_smul, k, ← orth_iff], by simp [nnnorm_vec_smul, factor, e, nnnorm_smul, ← a]⟩⟩

def IsMonomial (ρ : Hs m → ℝ≥0) : Prop := ∃ (C : ℝ≥0) (a : Fin m → ℝ), ∀ z ∈ chamber, ρ z = C * ∏ i, ‖z.vec (Fin.castSucc i)‖₊ ^ a i

omit [SteinbergRankThree.Datum] in
theorem exists_prod_rpow_le (a : Fin m → ℝ) {x : Fin m → ℝ≥0} {T} (p : 0 < T) (s : Monotone x) (l : ∀ i, T ≤ x i) (u : ∀ i, x i ≤ 1) :
    ∃ k ≤ m, ∏ i, x i ^ a i ≤ T ^ ∑ i : Fin m, if i < k then a i else 0 := by
  induction m generalizing T with
  | zero => simp
  | succ m ih =>
    have q := p.trans_le (l 0)
    obtain ⟨k, b, h⟩ := @ih (a ·.succ) (x ·.succ) _ q (s.comp Fin.strictMono_succ.monotone) (fun i => s (Fin.zero_le _)) fun i => u _
    replace h : ∏ i, x i ^ a i ≤ x 0 ^ (a 0 + ∑ i : Fin m, if i < k then a i.succ else 0) := by grw [Fin.prod_univ_succ, h, NNReal.rpow_add q.ne']
    obtain n | n := le_total 0 (a 0 + ∑ i : Fin m, if i < k then a i.succ else 0)
    · exact ⟨0, by simp, by simpa using h.trans (NNReal.rpow_le_one (u 0) n)⟩
    · exact ⟨k + 1, by simpa, by simpa [Fin.sum_univ_succ] using h.trans (NNReal.rpow_le_rpow_of_nonpos p (l 0) n)⟩

namespace IsMonomial
theorem const (C) : IsMonomial fun _ : Hs m => C := ⟨C, 0, by simp⟩
protected theorem canon : IsMonomial (canon (m := m)) :=
  ⟨1, -1, fun z c => by simp [canon_of_mem_chamber c, NNReal.rpow_neg_one, Fin.prod_univ_castSucc]⟩

theorem form (a) : IsMonomial fun z : Hs m => ‖z.form a‖₊ := by
  obtain ⟨i, h⟩ := exists_form_eq_term a
  exact ⟨‖a i‖₊, fun j => if j.castSucc = i then 1 else 0, by induction i using Fin.lastCases <;> simpa using h⟩

theorem mul : IsMonomial ρ → IsMonomial σ → IsMonomial fun z => ρ z * σ z := fun ⟨C, a, h⟩ ⟨D, b, k⟩ =>
  ⟨C * D, a + b, fun z c => by simp only [h z c, k z c, Pi.add_apply, NNReal.rpow_add (z.vec_pos _).ne', Finset.prod_mul_distrib]; ring⟩
theorem rpow (n : ℝ) : IsMonomial ρ → IsMonomial fun z => ρ z ^ n := fun ⟨C, a, h⟩ =>
  ⟨C ^ n, (a · * n), fun z c => by simp only [h z c, NNReal.mul_rpow, NNReal.rpow_mul, NNReal.finsetProd_rpow]⟩

theorem exists_corner (h : IsMonomial ρ) (c : z ∈ chamber) : ∃ k ≤ m,
    ∀ y ∈ chamber, (∀ i, ‖y.vec i‖₊ = if i < k then (ℓ : ℝ≥0)⁻¹ else 1) → ρ z ≤ ρ y := by
  obtain ⟨C, a, h⟩ := h
  have p := inv_pos.2 ell_pos
  refine (exists_prod_rpow_le a (x := fun i => ‖z.vec i.castSucc‖₊) p ((vec_mono c).comp Fin.strictMono_castSucc.monotone) (fun _ => inv_le_vec c _)
    fun _ => vec_le_one c _).imp fun k => And.imp_right fun l y d e => ?_
  grw [h z c, h y d, l]; gcongr; refine le_of_eq (NNReal.eq ?_)
  rw [NNReal.coe_rpow, Real.rpow_sum_of_pos (NNReal.coe_pos.2 p), NNReal.coe_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [e, Fin.val_castSucc]; split_ifs <;> simp
end IsMonomial

open MvPolynomial in
theorem exists_eval_div (h : IsFn 𝕜 f) : ∃ p q : MvPolynomial (Fin m) Cl, (IsMonomial fun z : Hs m => ‖q.eval (z.vec ·.castSucc)‖₊) ∧
    ∀ z : Hs m, q.eval (z.vec ·.castSucc) ≠ 0 ∧ f z = p.eval (z.vec ·.castSucc) / q.eval (z.vec ·.castSucc) := by
  have o := IsMonomial.const (m := m) 1
  induction h using IsFn.induction with
  | const c => exact ⟨C c, 1, by simpa, by simp⟩
  | coord i => exact ⟨X i, 1, by simpa, by simp [coord_eq]⟩
  | wall a w =>
    obtain ⟨a, n, rfl⟩ := w
    obtain ⟨q, e⟩ : ∃ q : MvPolynomial (Fin m) Cl, ∀ z : Hs m, q.eval (z.vec ·.castSucc) = z.form a :=
      ⟨∑ i, C (algebraMap _ _ (a i.castSucc)) * X i + C (algebraMap _ _ (a (.last m))), by simp [form_apply, Fin.sum_univ_castSucc, Algebra.smul_def]⟩
    exact ⟨1, q, by simpa only [e] using .form a, by simp [e, show a ≠ 0 by rintro rfl; simp at n]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨p, q, k, a⟩, r, s, n, b⟩ := And.intro a b
    exact ⟨p * s + q * r, q * s, by simpa using k.mul n, fun z => by simp [a z, b z, div_add_div]⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨p, q, k, a⟩, r, s, n, b⟩ := And.intro a b
    exact ⟨p * r, q * s, by simpa using k.mul n, fun z => by simp [a z, b z, div_mul_div_comm]⟩

theorem exists_corner (h : IsFn 𝕜 f) (k : IsMonomial ρ) (c : z ∈ chamber) : ∃ y ∈ chamber, IsVertex y ∧ ‖f z‖₊ / ρ z ≤ ‖f y‖₊ / ρ y := by
  obtain ⟨p, q, n, e⟩ := exists_eval_div h
  obtain ⟨d, l⟩ : ∃ d, ‖p.eval (z.vec ·.castSucc)‖₊ ≤ ‖p.coeff d * ∏ i : Fin m, z.vec i.castSucc ^ d i‖₊ := by
    rw [MvPolynomial.eval_eq']; exact (IsUltrametricDist.exists_norm_finsetSum_le p.support _).imp fun _ h => h.2
  simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow] at l
  have t : IsMonomial fun z : Hs m => ‖p.coeff d‖₊ * ∏ i : Fin m, ‖z.vec i.castSucc‖₊ ^ d i := ⟨‖p.coeff d‖₊, (d ·), by simp⟩
  obtain ⟨j, b, w⟩ := (t.mul ((n.mul k).rpow (-1))).exists_corner c
  let r (i : Fin (m + 1)) : ℚ_[ℓ] := if i < j then ℓ else 1
  obtain ⟨y, o, a, g⟩ := exists_orth p d (r := fun i => algebraMap _ _ (r i.castSucc)) fun i => by unfold r; split_ifs <;> simp [NeZero.ne ℓ]
  simp only [← a] at g
  replace a (i) : ‖y.vec i‖₊ = ‖r i‖₊ := i.lastCases (by simp [r, b.not_gt]) (by simp [a])
  have v (i) : ‖y.vec i‖₊ = if i < j then (ℓ : ℝ≥0)⁻¹ else 1 := by simp only [a, r, apply_ite nnnorm, nnnorm_ell_padic, nnnorm_one]
  have u := inv_le_one_of_one_le₀ one_lt_ell.le
  have c : y ∈ chamber := ⟨o, by rw [v]; split_ifs <;> simp [u], fun i k l => by simp only [v]; split_ifs <;> first | omega | simp [u]⟩
  refine ⟨y, c, o.isVertex a, ?_⟩
  grw [(e z).2, (e y).2, nnnorm_div, nnnorm_div, div_div, div_div, l, ← g]
  simpa only [NNReal.rpow_neg_one, div_eq_mul_inv] using w y c v

theorem exists_isVertex (h : IsFn 𝕜 f) (n : ℝ) (z : Hs m) :
    ∃ y : Hs m, IsVertex y ∧ spread z y ≤ ℓ ∧ ‖f z‖₊ / canon z ^ n ≤ ‖f y‖₊ / canon y ^ n := by
  obtain ⟨γ, z, d, rfl⟩ : ∃ γ : GL (Fin (m + 1)) ℚ_[ℓ], ∃ y ∈ chamber (m := m), γ • y = z :=
    let ⟨γ, d⟩ := exists_smul_mem_chamber z; ⟨_, _, d, inv_smul_smul γ.toGL z⟩
  have k : IsMonomial fun z : Hs m => canon (γ • z) := by
    simpa only [canon_smul, div_eq_mul_inv, factor, NNReal.rpow_natCast] using
      (((IsMonomial.form (γ (.last m))).rpow (m + 1 : ℕ)).mul (.const ‖γ.1.det‖₊⁻¹)).mul .canon
  obtain ⟨y, c, v, l⟩ := exists_corner (h.comp (isFn_smul isFn_id γ)) (k.rpow n) d
  exact ⟨γ • y, v.smul γ, by simpa using spread_le_of_mem_chamber d c, l⟩

end SteinbergForms.Lam
