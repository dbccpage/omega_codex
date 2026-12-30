import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LemniscateOnLine
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Half
open Maass (Scale)

variable [Datum] {σ : Scale} {α : Type} {z v : Fin 3 → Cl} {Q : Cl[X]} {W : Row → Cl[X]} {m D : ℕ} {w B r : ℝ} {e : σ → ℕ} {a : Cl} {𝕜 : Coef}

def line (z v : Fin 3 → Cl) (l : Fin 3) : Cl[X] := C (v l) * X + C (z l)

def factor (Q : Cl[X]) (W : Row → Cl[X]) (m e : ℕ) (k : Fin 3 → ℕ) : Cl[X] :=
  (∏ j, ∏ t ∈ range (k j), W (node m (k j) - node m t)) * Q ^ (e - ∑ j, k j)

def onLine (z v : Fin 3 → Cl) (Q : Cl[X]) (W : Row → Cl[X]) (m : ℕ) (w : ℝ) (e : σ → ℕ) (A : α → Addr → ℝ) :=
  jetTestFamily (line z v) (fun _ => m) w (fun i k => factor Q W m (e i) fun j => k j) A

theorem node_sub_ne {k t : ℕ} (h : t ∈ range k) : node m k - node m t ≠ 0 := sub_ne_zero.2 ((node_injective m).ne (mem_range.1 h).ne')

theorem natDegree_coeff_prod {ι : Type} (s : Finset ι) {f : ι → Pol Cl[X]} {d : ι → ℕ} (h : ∀ i e, ((f i).coeff e).natDegree ≤ d i) (e) :
    ((∏ i ∈ s, f i).coeff e).natDegree ≤ ∑ i ∈ s, d i := by
  induction s using Finset.cons_induction generalizing e with
  | empty => rw [prod_empty, MvPolynomial.coeff_one]; split_ifs <;> simp
  | cons i s n k =>
    rw [prod_cons, sum_cons, MvPolynomial.coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le_of_le (h ..) (k _)

theorem natDegree_monic (a k e) : ((monic (line z v) m a k).coeff e).natDegree ≤ ∑ j, k j := by
  refine natDegree_coeff_prod _ (fun j e => (natDegree_coeff_prod _ (d := 1) (fun t e => ?_) e).trans (by simp)) e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  refine natDegree_add_le_of_degree_le (by split_ifs <;> simp) ?_
  split_ifs
  exacts [natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_smul_le ..).trans natDegree_linear_le, by simp]

theorem natDegree_onLine (h : IsLemniscate D Q) (d : ∀ x ≠ 0, W x ∣ Q) (le : ∀ i (k : Idx (fun _ => m) w i), ∑ j, (k j).1 ≤ e i)
    (A : α → Addr → ℝ) (a i r k) : (onLine z v Q W m w e A a i r k).natDegree ≤ e i * D := by
  simp only [onLine, jetTestFamily, Matrix.of_apply]; split_ifs; swap
  · simp
  have : (∏ j, ∏ t ∈ range (k j), W (node m (k j) - node m t)).natDegree ≤ (∑ j, (k j).1) * Q.natDegree := by
    grw [natDegree_prod_le, sum_mul]; gcongr with j
    exact (natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ _ fun t m =>
      natDegree_le_of_dvd (d _ (node_sub_ne m)) fun z => h.zero (by simp [z])).trans (by simp))
  grw [natDegree_mul_le, natDegree_monic, factor, natDegree_mul_le, this, natDegree_pow, ← add_mul, Nat.add_sub_cancel' (le i k), le i k]
  exact Nat.mul_le_mul_left _ h.degree

theorem Fits.isFrame (h : Fits B z v Q W a) (f : Flat a r Q) (p : 0 < r) (l : ‖v‖ * r ≤ 1) (d : ∀ x ≠ 0, W x ∣ Q)
    (le : ∀ i (k : Idx (fun _ => m) w i), ∑ j, (k j).1 ≤ e i) (mz : ∀ j, z j ∈ 𝕜) (mv : ∀ j, v j ∈ 𝕜) (mQ : Q ∈ polys 𝕜)
    (mW : ∀ x, W x ∈ polys 𝕜) (ma : a ∈ 𝕜) (n : σ → ℕ) (A : α → Addr → ℝ) : ∃ u, IsFrame 𝕜 B r (z + a • v) (fun _ : Unit => v) u ∧
      boxAt a n (fun s => Q.eval a ^ e s) (onLine z v Q W m w e A) = box n (jetTestFamily (moving (z + a • v) fun _ => v) _ w u A) := by
  refine ⟨fun i k => expand a ((factor Q W m (e i) fun j => k j) * C (Q.eval a ^ e i)⁻¹),
    ⟨h.distorts, fun j => add_mem (mz j) (mul_mem ma (mv j)), fun _ => mv, fun _ j => by grw [norm_le_pi_norm v j, l],
      fun i k c => ?_, fun i k ε b => ?_⟩, congrArg (box n) ?_⟩
  · rw [coeff_expand]
    exact taylor_mem (mul_mem (mul_mem (prod_mem fun _ _ => prod_mem fun _ _ => mW _) (pow_mem mQ _)) (C_mem (inv_mem (pow_mem (eval_mem mQ ma) _)))) ma _
  · have := norm_pos_iff.2 (f.ne_zero p)
    have E (k : ℕ) : ∏ t ∈ range k, ‖(W (node m k - node m t)).eval (ε () + a)‖ = _ :=
      prod_congr rfl fun t m => ((f.of_dvd (d _ (node_sub_ne m))).norm_eval (b ())).trans (h.norm_eq (node_sub_ne m))
    simp only [eval_expand, factor, denominatorInv, eval_mul, eval_prod, eval_pow, eval_C, norm_mul, norm_prod, norm_pow, E, f.norm_eval (b ()),
      prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
    rw [mul_assoc (∏ _, _), ← pow_add, Nat.add_sub_cancel' (le i k), norm_inv, norm_pow, mul_inv_cancel_right₀ (by positivity)]
  · funext b i r k
    have : (moving (z + a • v) fun _ => v) = fun l => (expand a).restrictScalars ℚ_[ℓ] (line z v l) := by
      funext l; simp [moving, line]; ring
    simp only [onLine, jetTestFamily, Matrix.map_apply, Matrix.of_apply, this, ← Thin.map_monic, MvPolynomial.coeff_map]
    split_ifs
    · simp; ring
    · simp

theorem exists_order (σ : Scale) (m : ℕ) {η : ℝ} (q : 0 < w) (p : 0 < η) : ∃ (n : σ → ℕ) (d : ℕ),
    (∀ i (k : Idx (fun _ => m) w i), ∑ j, (k j).1 ≤ d * n i) ∧ ∀ᶠ i in σ.𝒰, 0 < n i ∧ n i ≤ η * σ.N i := by
  refine ⟨fun i => ⌈η / 2 * σ.N i⌉₊, 3 * ⌈w * ℓ ^ (3 * m) / (η / 2)⌉₊, fun i k => ?_, ?_⟩
  · rw [mul_assoc]
    refine sum_le_card_nsmul univ _ _ fun j _ => (Nat.cast_le (α := ℝ)).1 ((Nat.lt_ceil.1 (k j).2).le.trans ?_)
    grw [Nat.cast_mul, ← Nat.le_ceil, ← Nat.le_ceil]
    apply le_of_eq; push_cast [unitDeg]; field_simp
  · filter_upwards [(σ.tendsto_cast.const_mul_atTop (half_pos p)).eventually_ge_atTop 1] with i h
    exact ⟨by positivity, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]⟩

end SteinbergRankThree.Coordinates.Many.Mean
