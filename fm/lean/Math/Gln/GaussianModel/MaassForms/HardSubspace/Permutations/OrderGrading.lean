import Gln.GaussianModel.MaassForms.HardSubspace.Defs

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Finset
variable {K K' : Lin} [Tensor K] [Tensor K'] {α : Type*} [Fintype α] (Q : Partition K α) {c c' : α → ℝ} {X Y : K.Sub Unit} {a b : α}

def key (c : α → ℝ) (a : α) : ℝ ×ₗ Fin (Fintype.card α) := toLex (c a, Fintype.equivFin α a)

theorem key_injective (c : α → ℝ) : (key c).Injective := fun _ _ h => (Fintype.equivFin α).injective (Prod.ext_iff.1 (toLex.injective h)).2

theorem key_lt : key c b < key c a ↔ c b ≤ c a ∧ (c a ≤ c b → Fintype.equivFin α b < Fintype.equivFin α a) := by
  simp only [key, Prod.Lex.toLex_lt_toLex]; grind

def grade (c : α → ℝ) (X : K.Sub Unit) (a : α) : ℝ := rk (Q a ⊓ (X ⊔ ({b | key c b < key c a} : Finset α).sup Q))

theorem grade_nonneg : 0 ≤ grade Q c X a := rk_nonneg _
theorem grade_le : grade Q c X a ≤ rk (Q a) := rk_mono inf_le_left
theorem grade_mono (h : X ≤ Y) : grade Q c X a ≤ grade Q c Y a := by unfold grade; gcongr

theorem grade_image (φ : Emb K K') : grade (Q.image φ) c (φ X) a = grade Q c X a := by
  rw [grade, grade, ← φ.rk_eq, φ.map_inf, φ.map_sup, φ.map_finsetSup]; rfl

theorem grade_le_grade (h : ∀ b, c a - c b ≤ c' a - c' b) : grade Q c X a ≤ grade Q c' X a := by
  refine rk_mono (inf_le_inf_left _ (sup_le_sup_left (sup_mono (monotone_filter_right _ fun b _ m => ?_)) _))
  rw [key_lt] at m ⊢; exact ⟨by linarith [h b], fun _ => m.2 (by linarith [h b])⟩

theorem measurable_grade (X a) : Measurable fun c => grade Q c X a := by
  classical
  have : Measurable fun (c : α → ℝ) b => key c b < key c a := by simp only [key_lt]; fun_prop
  convert (measurable_of_finite fun p : α → Prop => rk (Q a ⊓ (X ⊔ (univ.filter p).sup Q))).comp this
  simp only [grade, Function.comp]

theorem rk_inf_sup (c : α → ℝ) (X) (s : Finset α) :
    rk (X ⊓ s.sup Q) = ∑ a ∈ s, rk (Q a ⊓ (X ⊔ {b ∈ s | key c b < key c a}.sup Q)) := by
  classical
  induction s using Finset.induction_on_max_value (key c) with
  | empty => simp
  | insert a s n l ih =>
    have d : Q a ⊓ s.sup Q = ⊥ := by simpa using (Q.disjoint_sup (disjoint_singleton_left.2 n)).eq_bot
    rw [sum_insert n, filter_insert, ite_eq_right (lt_irrefl _),
      filter_true_of_mem fun b m => (l b m).lt_of_ne ((key_injective c).ne (ne_of_mem_of_not_mem m n)),
      sum_congr rfl fun b m => by rw [filter_insert, ite_eq_right (l b m).not_gt], ← ih, sup_insert]
    have := rk_sup_add_inf (Q a) (s.sup Q)
    have e := rk_sup_add_inf X (Q a ⊔ s.sup Q)
    rw [d, rk_bot] at this; rw [sup_left_comm] at e
    linarith [rk_sup_add_inf X (s.sup Q), rk_sup_add_inf (Q a) (X ⊔ s.sup Q)]

theorem le_sum_grade (c X) (s : Finset α) : rk (X ⊓ s.sup Q) ≤ ∑ a ∈ s, grade Q c X a := by
  rw [rk_inf_sup Q c]; unfold grade; gcongr; exact subset_univ _

theorem sum_grade_lower {s : Finset α} (h : ∀ a ∈ s, ∀ b, key c b < key c a → b ∈ s) : ∑ a ∈ s, grade Q c X a = rk (X ⊓ s.sup Q) := by
  rw [rk_inf_sup Q c]; refine sum_congr rfl fun a m => ?_
  unfold grade; congr 4; ext b; simpa using h a m b

theorem sum_grade (c X) : ∑ a, grade Q c X a = rk X := by rw [sum_grade_lower Q (by simp), Q.sup_eq, inf_top_eq]

theorem sum_abs_grade_sub (c X Y) : ∑ a, |grade Q c X a - grade Q c Y a| ≤ dist X Y := by
  calc _ ≤ ∑ a, (2 * grade Q c (X ⊔ Y) a - grade Q c X a - grade Q c Y a) := sum_le_sum fun a _ => by
        have := grade_mono Q (c := c) (a := a) (le_sup_left : X ≤ X ⊔ Y)
        have := grade_mono Q (c := c) (a := a) (le_sup_right : Y ≤ X ⊔ Y)
        rw [abs_le]; constructor <;> linarith
    _ = _ := by simp only [sum_sub_distrib, ← mul_sum, sum_grade, dist_eq_rk]; linarith [rk_sup_add_inf X Y]

theorem sum_mul_grade_le (c c' X) : ∑ a, c a * grade Q c' X a ≤ ∑ a, c a * grade Q c X a := by
  classical
  have (s : Finset α) : (∀ a ∈ s, ∀ b, key c b < key c a → b ∈ s) → ∀ t, (∀ a ∈ s, c a ≤ t) →
      ∑ a ∈ s, c a * (grade Q c' X a - grade Q c X a) ≤ t * ∑ a ∈ s, (grade Q c' X a - grade Q c X a) := by
    induction s using Finset.induction_on_max_value (key c) with
    | empty => simp
    | insert a s n l ih =>
      intro h t k
      have := ih (fun b m d e => (mem_insert.1 (h b (mem_insert_of_mem m) d e)).resolve_left (by rintro rfl; exact (l b m).not_gt e))
        (c a) fun b m => Prod.Lex.monotone_fst _ _ (l b m)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (k a (by simp)) ?_)
      · rw [sum_insert n, sum_insert n]; linarith
      · rw [sum_sub_distrib, sum_grade_lower Q h, sub_nonneg]; exact le_sum_grade ..
  obtain ⟨t, h⟩ := Finite.exists_le c
  simpa [mul_sub, sum_grade] using this univ (by simp) t fun a _ => h a

theorem abs_sum_grade_sub (c X) (f : α → Bool) : |∑ a with f a, grade Q c X a - rk (X ⊓ Q.map f true)| ≤ width (Q.map f) X := by
  have a := le_sum_grade Q c X {a | f a}
  have b := le_sum_grade Q c X {a | f a = false}
  have e := (sum_fiberwise univ f _).trans (sum_grade Q c X)
  simp only [width, Fintype.sum_bool, Partition.map_apply] at e ⊢
  rw [abs_of_nonneg] <;> linarith

theorem exists_orders (X) (f : α → Bool) : ∃ c c', ∑ a with f a, grade Q c X a - ∑ a with f a, grade Q c' X a = width (Q.map f) X := by
  have h v : ∑ a with f a = v, grade Q (fun a => if f a = v then 0 else 1) X a = rk (X ⊓ Q.map f v) := by
    rw [sum_grade_lower, Partition.map_apply]; simp only [key_lt]; grind
  refine ⟨fun a => if f a = false then 0 else 1, fun a => if f a then 0 else 1, ?_⟩
  have e := (sum_fiberwise univ f _).trans (sum_grade Q (fun a => if f a = false then 0 else 1) X)
  simp only [width, Fintype.sum_bool] at e ⊢
  linarith [h true, h false]

end Maass.HardSubspace₂.Permutations
