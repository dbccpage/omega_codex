import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {M Y Y' J : K.Mod Unit} {c D s t τ e : ℝ}

def Corank (M Y : K.Mod Unit) (D : ℝ) : Prop := Y ≤ M ∧ ∀ s > 0, len M (twist s M ⊔ Y) ≤ s * D

theorem Corank.refl (M : K.Mod Unit) : Corank M M 0 := ⟨le_rfl, fun _ _ => by simp [len_of_le]⟩

theorem Corank.nonneg (h : Corank M Y D) : 0 ≤ D := by simpa using (len_nonneg ..).trans (h.2 1 one_pos)

theorem Corank.trans (h : Corank M Y D) (k : Corank Y Y' c) : Corank M Y' (D + c) := ⟨k.1.trans h.1, fun s p => by
  have := h.1
  grw [mul_add, ← h.2 s p, ← k.2 s p, len_triangle M (twist s M ⊔ Y) (twist s M ⊔ Y'), sup_comm (twist s M) Y, len_sup_of_le le_sup_left]
  exact add_le_add le_rfl (len_mono_right _ (by gcongr))⟩

theorem Corank.hullAt_le (h : Corank M Y D) (w : Weight P) (A : P → K.Sub Unit) (p : 0 < s) (l : 0 ≤ t) :
    w.hullAt s t M A ≤ D + t * w.shareAt s M A Y := by
  grw [Weight.hullAt, w.lenHull_le t _ (sup_le (twist_le M p.le) h.1), h.2 s p, sup_comm, w.lenShare_sup_of_le (by simp), Weight.shareAt]
  apply le_of_eq; field_simp

theorem len_slice (Y J : K.Mod Unit) (t : ℝ) (p : 0 ≤ s) (v : Y ≲ J := by within) :
    len Y (twist s Y ⊔ twist (-t) J) = len (twist t Y) J - len (twist (t + s) Y) J := by
  rw [← twist_twist, len_twist_left t _ _, len_twist_left t _ _, len_eq_of_le_left (twist_le Y p) (twist (-t) J)]; ring

theorem convexOn_len (v : Y ≲ J) : ConvexOn ℝ .univ fun t => len (twist t Y) J := by
  simp only [len_twist_left _ _ _ v]; exact (convexOn_len_modulo Y J).comp_linearMap (-.id)

theorem corank_inf (v : Y ≲ J) (t : ℝ) (p : 0 < τ) :
    Corank Y (twist (-(t + τ)) J ⊓ Y) ((len (twist t Y) J - len (twist (t + τ) Y) J) / τ) := ⟨inf_le_right, fun s q => by
  have := (convexOn_len v).slope_mono_adjacent (x := t) (y := t + τ) (z := t + τ + s) trivial trivial (by linarith) (by linarith)
  rw [← sup_inf_assoc_of_le _ (twist_le Y q.le), len_inf', len_slice _ _ _ q.le, ← div_le_iff₀' q]
  simp only [add_sub_cancel_left] at this
  linear_combination this⟩

theorem slice_le (v : Y ≲ J) (t : ℝ) (p : 0 < e) (l : e ≤ τ) :
    (len (twist t Y) J - len (twist (t + τ) Y) J) / τ ≤ len Y (twist e Y ⊔ twist (-t) J) / e := by
  have := (convexOn_len v).secant_mono (a := t) (x := t + e) (y := t + τ) trivial trivial trivial (by linarith) (by linarith) (by linarith)
  rw [len_slice _ _ _ p.le]
  simp only [add_sub_cancel_left] at this
  linear_combination this

variable (w : Weight P) (A : P → K.Sub Unit)

def cutGain (θ τ e : ℝ) (M Y Y' : K.Mod Unit) : ℝ := w.lenShare (fun z => twist (θ - τ) M ⊔ twist (-τ) Y' ⊔ twist e Y ⊔ sub (A z)) Y / e

theorem exists_cut {m : ℕ} {x x' : ℝ} (y : Y ≤ M) (b : M ≲ ball 0) (p : 0 < e) (l : e ≤ τ) (m0 : 0 < m) (x0 : 0 ≤ x') (xx : x' ≤ x) :
    ∃ Y' c, Corank Y Y' c ∧ (x - x') * w.shareAt (m * τ) M A Y ≤ w.hullAt (m * τ) x M A - w.hullAt (m * τ) x' M A +
      2 * x * w.share A (span M) / m + (x * cutGain w A (m * τ) τ e M Y Y' - c) := by
  have τ0 := p.trans_le l
  have x1 := x0.trans xx
  set B := vanish M A fun _ => m * τ with hB
  have u : M ≲ᵤ B := by rw [hB]; within_all
  obtain ⟨J, j, -⟩ := w.exists_isLenMinimiser x M B
  have v := j.within
  have jm := j.le
  let f (t : ℝ) := len (twist t Y) J
  let F (t : ℝ) := w.lenShare (fun z => B z ⊔ J) (twist t Y)
  let G (k : ℕ) := x * F (k * τ + τ + τ) - f (k * τ)
  obtain ⟨k, -, h⟩ := exists_le_of_sum_le (f := fun _ => (G 0 - G m) / m) (g := fun k => G k - G (k + 1)) (nonempty_range_iff.2 m0.ne') (by
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul]; apply le_of_eq; field_simp)
  refine ⟨_, _, corank_inf (y.trans_within v) (k * τ) τ0, ?_⟩
  have gain : (F (k * τ + τ + τ) - F (k * τ + τ + τ + τ)) / τ ≤ cutGain w A (m * τ) τ e M Y (twist (-(k * τ + τ)) J ⊓ Y) := by
    simp only [F, cutGain, Weight.lenShare, ← w.map_sub, ← w.div_const]
    refine w.mono (fun z => (slice_le (by within) _ p l).trans ?_) (((bdd_len ..).sub (bdd_len ..)).div_const _) ((bdd_len ..).div_const _)
    have : 0 ≤ k * τ := by positivity
    refine div_le_div_of_nonneg_right (len_mono_right _ ?_) p.le
    simp only [B, vanish, Hom.map_sup, twist_twist, twist_sub]
    refine sup_le (sup_le (le_sup_of_le_right (sup_le_sup (le_sup_of_le_left (twist_le_twist (by linarith) le_rfl)) ?_)) le_sup_left) (by order)
    grw [inf_le_left, twist_twist]; exact twist_le_twist (by linarith) le_rfl
  have last : G m ≤ 0 := by
    have : F (m * τ + τ + τ) = 0 := w.lenShare_eq_zero fun z => le_sup_of_le_left (le_sup_of_le_left (twist_le_twist (by linarith) y))
    simpa [G, this] using len_nonneg ..
  have first : w.lenShare (fun z => B z ⊔ J) Y ≤ F (τ + τ) + (τ + τ) * w.share A (span M) := by
    simp only [F, Weight.share, Weight.lenShare, ← w.const_mul, ← w.map_add]
    refine w.mono (fun z => ?_) (bdd_len ..) ((bdd_len ..).add (by fun_prop))
    grw [len_eq_of_le_left (twist_le Y (t := τ + τ) (by positivity)) (B z ⊔ J), add_comm,
      len_le_of_sub_le (Y := Y) (t := τ + τ) (C := A z) (by positivity) le_sup_left (le_sup_of_le_right (le_sup_of_le_left sub_le_vanish))]
    gcongr
  have slope : (x - x') * w.lenShare B Y ≤ w.lenHull x M B - w.lenHull x' M B + (x * w.lenShare (fun z => B z ⊔ J) Y - len Y J) := by
    linear_combination w.lenHull_le x' B (sup_le y jm) + j.eq - len_eq_of_le_left y J + x * w.lenShare_sup B Y J +
      mul_le_mul_of_nonneg_left (w.lenShare_le_lenShare B (le_sup_left : Y ≤ Y ⊔ J)) (sub_nonneg.2 xx)
  replace h : G 0 / m ≤ G k - G (k + 1) := le_trans (by gcongr; linarith) h
  simp only [G, f, Nat.cast_zero, zero_mul, zero_add, twist_zero, Nat.cast_succ, add_one_mul] at h
  grw [first] at slope
  grw [← gain]
  simp only [Weight.shareAt, Weight.hullAt, ← hB]
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) slope / (m * τ) + h / τ

end RankTwoForms.Congruence.Count
