import Gln.GaussianModel.SteinbergForms.HalfSpace.Vertex.GaussLemma
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.Liouville

noncomputable section
namespace SteinbergForms.Lam.Vertex
open SteinbergRankThree.Half SteinbergRankThree.Half.Vertex
open scoped NNReal
open Polynomial IsUltrametricDist

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {𝕜 : Coef} {f : Hs 𝔪 → Cl} {p q : Cl[X]} {y z : Hs 𝔪}

def crossings (y z : Hs 𝔪) : Set Cl := (fun a => -y.form a / z.form a) '' {a | ‖a‖ = 1}

theorem neg_one_mem_crossings (y z : Hs 𝔪) : -1 ∈ crossings y z := ⟨Pi.single (.last 𝔪) 1, by simp [Pi.norm_single], by simp [Hs.form]⟩

theorem exists_on_line (h : IsFn 𝕜 f) (y z : Hs 𝔪) : ∃ p q : Cl[X], q.Monic ∧ (∀ b, q.eval b = 0 → b ∈ crossings y z) ∧ p.natDegree ≤ q.natDegree ∧
    p.coeff q.natDegree = f z ∧ ∀ (t) (w : Hs 𝔪), (∀ a, w.form a * (t + 1) = y.form a + t * z.form a) → p.eval t = f w * q.eval t := by
  induction h using IsFn.induction with
  | const c => exact ⟨C c, 1, by simp⟩
  | coord i =>
    refine ⟨C (coord z i) * X + C (coord y i), X - C (-1), monic_X_sub_C _, ?_, by rw [natDegree_X_sub_C]; exact natDegree_linear_le,
      by rw [natDegree_X_sub_C]; simp, fun t w h => ?_⟩
    · simpa [add_eq_zero_iff_eq_neg] using neg_one_mem_crossings y z
    · have := h (Pi.single i.castSucc 1)
      simp [Hs.form, Hs.coord_eq] at this ⊢; linear_combination -this
  | wall _ h =>
    obtain ⟨a, h, rfl⟩ := h
    have n (w : Hs 𝔪) : w.form a ≠ 0 := by rw [Ne, Hs.form_eq_zero]; rintro rfl; simp at h
    refine ⟨C (z.form a)⁻¹ * X + C (z.form a)⁻¹, X - C (-y.form a / z.form a), monic_X_sub_C _, fun b e => ⟨a, h, ?_⟩,
      by rw [natDegree_X_sub_C]; exact natDegree_linear_le, by simp, fun t w h => ?_⟩
    · exact Eq.symm (by simpa [sub_eq_zero] using e)
    · have := n z; have := n w
      simp; field_simp; linear_combination h a
  | add _ _ _ _ a b =>
    obtain ⟨⟨p, q, m, r, d, c, e⟩, p', q', m', r', d', c', e'⟩ := And.intro a b
    refine ⟨p * q' + q * p', q * q', m.mul m', fun b => by simpa [or_imp] using And.intro (r b) (r' b), ?_⟩
    rw [m.natDegree_mul m', coeff_add, coeff_mul_add_eq_of_natDegree_le d le_rfl, coeff_mul_add_eq_of_natDegree_le le_rfl d']
    exact ⟨natDegree_add_le_of_degree_le (natDegree_mul_le_of_le d le_rfl) (natDegree_mul_le_of_le le_rfl d'), by simp [c, c', m, m'],
      fun t w h => by simp [e t w h, e' t w h]; ring⟩
  | mul _ _ _ _ a b =>
    obtain ⟨⟨p, q, m, r, d, c, e⟩, p', q', m', r', d', c', e'⟩ := And.intro a b
    refine ⟨p * p', q * q', m.mul m', fun b => by simpa [or_imp] using And.intro (r b) (r' b), ?_⟩
    rw [m.natDegree_mul m', coeff_mul_add_eq_of_natDegree_le d d', c, c']
    exact ⟨natDegree_mul_le_of_le d d', rfl, fun t w h => by simp [e t w h, e' t w h]; ring⟩

theorem form_le (m : z ∈ region (Hs 𝔪) 0) (a) : ‖z.form a‖₊ ≤ ‖a‖₊ := by
  obtain rfl | n := eq_or_ne a 0
  · simp
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  exact Eq.le (by simpa [nnnorm_smul, n] using (nnnorm_form m e).trans (NNReal.eq e.symm : 1 = ‖c • a‖₊))

theorem nnnorm_ne_one (h : f ∈ Sec 𝕜 (region (Hs 𝔪) 1) 1) (my : y ∈ region (Hs 𝔪) 0) (mz : z ∈ region (Hs 𝔪) 0) (zero : f y = 0) : ‖f z‖₊ ≠ 1 := fun o => by
  classical
  obtain ⟨p, q, m, r, d, c, e⟩ := exists_on_line h.1 y z
  replace d := natDegree_eq_of_le_of_coeff_ne_zero d (c.trans_ne fun e => by simp [e] at o)
  have u : ∀ b ∈ crossings y z, ‖b‖₊ = 1 := Set.forall_mem_image.2 fun a h => by simp [nnnorm_form my h, nnnorm_form mz h]
  have v (t) {a} (h : ‖a‖ = 1) : ‖t - -y.form a / z.form a‖₊ = ‖y.form a + t * z.form a‖₊ := by
    have n := nnnorm_form mz h
    rw [sub_div' (nnnorm_ne_zero_iff.1 (n.trans_ne one_ne_zero)), nnnorm_div, n, div_one, sub_neg_eq_add, add_comm]
  have n : ∀ b ∈ crossings y z, ∃ a ∈ (lines 𝔪).image fun a => -y.form a / z.form a, ‖b - a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := fun t m => by
    have ⟨a, h, e⟩ := m
    obtain ⟨b, k, l⟩ := near_lines h
    have e : y.form a + t * z.form a = 0 := by rw [← nnnorm_eq_zero, ← v t h, ← e]; simp
    refine ⟨_, Finset.mem_image_of_mem _ k, l.trans' ?_⟩
    rw [v t (norm_lines k), ← nnnorm_neg, show -(y.form b + t * z.form b) = y.form (a - b) + t * z.form (a - b) by simp; linear_combination -e]
    exact (nnnorm_add_le_max ..).trans (max_le (form_le my _) (by rw [nnnorm_mul, u t m, one_mul]; exact form_le mz _))
  obtain ⟨t, k, l⟩ := exists_eval_lt u (by rw [Finset.coe_image]; exact Set.image_mono fun _ => norm_lines)
    ((n _ (neg_one_mem_crossings y z)).imp fun _ => And.left) n m r d (by rwa [leadingCoeff, d, c]) (by simpa [zero] using e 0 y)
  have a := k _ (neg_one_mem_crossings y z)
  rw [sub_neg_eq_add] at a
  replace k {a} (h : ‖a‖ = 1) := v t h ▸ k _ ⟨a, h, rfl⟩
  have nz : t + 1 ≠ 0 := nnnorm_pos.1 a.1.pos
  let x (i) := (coord y i + t * coord z i) / (t + 1)
  have w (a) : Hs.wall a x = (y.form a + t * z.form a) / (t + 1) := by
    have e (i) : (Fin.snoc x 1 : Fin (𝔪 + 1) → Cl) i = (y.vec i + t * z.vec i) / (t + 1) := by
      induction i using Fin.lastCases <;> simp [x, Hs.coord_eq, add_comm 1 t, nz]
    simp only [Hs.wall, Hs.form_apply, e, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Algebra.smul_def]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have b {a b : Cl} (h : ‖a‖₊ ≤ 1) (k : (ℓ : ℝ≥0)⁻¹ < ‖b‖₊) : ‖a / b‖₊ ≤ ℓ ^ 1 := by
    rw [nnnorm_div, pow_one]; exact mul_le_of_le_one_of_le h (inv_le_of_inv_le₀ ell_pos k.le)
  obtain ⟨s, i⟩ := (exists_coord (P := Hs 𝔪) x).2 (Set.forall_mem_image.2 fun a h => (w a).trans_ne (div_ne_zero (nnnorm_pos.1 (k h).1.pos) nz))
  rw [e t s fun a => by rw [← Hs.wall_coord', i, w, div_mul_cancel₀ _ nz], nnnorm_mul] at l
  refine l.not_ge (mul_le_of_le_one_left' (h.2 s ⟨fun j => ?_, Set.forall_mem_image.2 fun _ h => by rw [i, w, inv_div]; exact b a.2 (k h).1⟩))
  rw [i]; exact b (by simpa [Hs.form, Hs.coord_eq] using (k (a := Pi.single j.castSucc 1) (by simp [Pi.norm_single])).2) a.1

theorem liouville (𝕜 : Coef) : Red (Sec 𝕜 (region (Hs 𝔪) 1) 1) ≤ 1 := Red_le.2 fun f h => by
  have i : f ∈ Sec 𝕜 (region (Hs 𝔪) 0) 1 := Integral_anti (region_mono zero_le_one) h
  obtain ⟨y, -⟩ := not_forall.1 (mt (plane_ext (𝔪 := 𝔪)) zero_ne_one)
  refine Submodule.mem_one.2 ⟨res (f y), (red_eq i fun z => ?_).symm⟩
  obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_mem (f y)).and (Filter.eventually_ge_atTop 𝕜)).exists
  have k : (f - fun _ => f y) ∈ Sec 𝕜' (region (Hs 𝔪) 1) 1 := sub_mem ⟨h.1.mono l, h.2⟩ ⟨isFn_const m, fun _ _ => i.2 y y.2⟩
  have a : ‖f z - f y‖₊ < 1 := (k.2 z (region_mono zero_le_one z.2)).lt_of_ne (nnnorm_ne_one k y.2 z.2 (sub_self _))
  rw [← sub_add_cancel (f z) (f y), res_add a.le (i.2 y y.2), (res_eq_zero a.le).2 a]; simp

end SteinbergForms.Lam.Vertex
