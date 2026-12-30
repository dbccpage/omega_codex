import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.OrderGrading
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Finset MeasureTheory
variable {K K' : Lin} [Tensor K] [Tensor K'] {α ν κ : Type*} [Fintype α] [Fintype ν] [Fintype κ] (Q : Partition K α) (y : ν → α → ℝ)

def charge (x : ν → ℝ) (a : α) : ℝ := (y · a) ⬝ᵥ x

def tilt (X : K.Sub Unit) (k : ν) : ℝ := ∑ a, y k a * ∫ x, x k * grade Q (charge y x) X a ∂gauss ν

theorem charge_add (x v : ν → ℝ) (t : ℝ) (a) : charge y (x + t • v) a = charge y x a + t * charge y v a := by simp [charge]

@[fun_prop] theorem measurable_graded (X a) : Measurable fun x => grade Q (charge y x) X a :=
  (measurable_grade Q X a).comp (by unfold charge; fun_prop)

theorem abs_grade_le {c X a} : |grade Q c X a| ≤ rk (Q a) := (abs_of_nonneg (grade_nonneg Q)).trans_le (grade_le Q)

theorem integrable_graded (X k a) : Integrable (fun x => x k * grade Q (charge y x) X a) (gauss ν) :=
  integrable_eval_mul k (by fun_prop) fun _ => abs_grade_le Q

theorem tilt_eq (X k) : tilt Q y X k = ∫ x, x k * ∑ a, y k a * grade Q (charge y x) X a ∂gauss ν := by
  simp only [tilt, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrable_graded Q y X k a).const_mul _]; simp only [mul_sum, mul_left_comm]

theorem tilt_sub (X Y k) : tilt Q y X k - tilt Q y Y k =
    ∑ a, y k a * ∫ x, x k * (grade Q (charge y x) X a - grade Q (charge y x) Y a) ∂gauss ν := by
  simp only [tilt, mul_sub, integral_sub (integrable_graded Q y X _ _) (integrable_graded Q y Y _ _), sum_sub_distrib]

theorem abs_grade_sub_le {c X Y a} : |grade Q c X a - grade Q c Y a| ≤ rk (Q a) :=
  abs_sub_le_of_nonneg_of_le (grade_nonneg Q) (grade_le Q) (grade_nonneg Q) (grade_le Q)

theorem tilt_sub_le (X Y) {k} (h : ∀ a, |y k a| ≤ 1) : tilt Q y X k - tilt Q y Y k ≤ 2 * dist X Y := by
  simp only [tilt_sub, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrable_eval_mul k (by fun_prop) fun _ => abs_grade_sub_le Q).const_mul _]
  simp only [mul_left_comm (y k _), ← mul_sum]
  refine integral_eval_mul_le k (by fun_prop) fun x => (abs_sum_le_sum_abs ..).trans (le_trans ?_ (sum_abs_grade_sub Q (charge y x) X Y))
  exact sum_le_sum fun a _ => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h a)

theorem sum_tilt_sub_le (X Y) {s : Finset ν} (h : ∀ k ∈ s, ∀ a, |y k a| ≤ 1) {t : ℝ} (p : 0 < t) :
    ∑ k ∈ s, (tilt Q y X k - tilt Q y Y k) ≤ t * dist X Y + #s / t := by
  classical
  let φ a x := grade Q (charge y x) X a - grade Q (charge y x) Y a
  have m a : Measurable (φ a) := by fun_prop
  have b a x : |φ a x| ≤ rk (Q a) := abs_grade_sub_le Q
  have l a : ∑ k ∈ s, y k a * ∫ x, x k * φ a x ∂gauss ν ≤ t * ∫ x, |φ a x| ∂gauss ν + rk (Q a) / t * #s := by
    have := integral_dot_mul_le (fun k => if k ∈ s then y k a else 0) (m a) (b a) p
    simp only [integral_dot_mul _ (m a) (b a), ite_mul, zero_mul, ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter] at this
    refine this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (div_nonneg (rk_nonneg _) p.le)))
    simpa using sum_le_card_nsmul s _ _ fun k n => (sq_le_one_iff_abs_le_one _).2 (h k n a)
  simp only [tilt_sub]; rw [sum_comm]; refine (sum_le_sum fun a _ => l a).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div, Q.sum_rk, one_div_mul_eq_div,
    ← integral_finsetSum _ fun a _ => (Integrable.of_bound (m a).aestronglyMeasurable _ (.of_forall (b a))).abs]
  gcongr
  simpa using integral_mono_of_nonneg (μ := gauss ν) (.of_forall fun x => sum_nonneg fun a _ => abs_nonneg (φ a x))
    (integrable_const (dist X Y)) (.of_forall fun x => sum_abs_grade_sub Q _ X Y)

theorem tilt_le_width (X) {k} {f : α → Bool} (h : ∀ a, y k a = if f a then 1 else 0) : tilt Q y X k ≤ 2 * width (Q.map f) X := by
  have b x := abs_sum_grade_sub Q (charge y x) X f
  refine le_trans ?_ (integral_eval_mul_le k (by fun_prop) b)
  simp only [tilt_eq, h, ite_mul, one_mul, zero_mul, ← sum_filter, mul_sub]
  rw [integral_sub _ (integrable_eval_mul k measurable_const fun _ => le_rfl), integral_mul_const, integral_eval_gauss]; · simp
  simp only [mul_sum]; exact integrable_finsetSum _ fun a _ => integrable_graded ..

theorem exists_weights [DecidableEq α] (X) {z : α → ν} (h : ∀ b a, y (z b) a = if a = b then 1 else 0) :
    ∃ μ : α → α → ℝ, (∀ a b, a ≠ b → 0 ≤ μ a b) ∧ ∀ k, 2 * tilt Q y X k = ∑ a, ∑ b, μ a b * (y k a - y k b) ^ 2 := by
  classical
  let V a k := ∫ x, x k * grade Q (charge y x) X a ∂gauss ν
  have le a v (l : ∀ b, charge y v a ≤ charge y v b) : v ⬝ᵥ V a ≤ 0 := by
    rw [dotProduct, ← integral_dot_mul v (by fun_prop) fun _ => abs_grade_le Q]
    exact integral_dot_mul_nonpos fun x t p => grade_le_grade Q fun b => by simp only [charge_add]; nlinarith [l b]
  have eq a v t (e : ∀ b, charge y v b = t) : v ⬝ᵥ V a = 0 :=
    (le a v (by simp [e])).antisymm (by simpa using le a (-v) (by simp_all [charge]))
  have row a : ∑ b, V a (z b) = 0 := by
    simpa [sum_dotProduct] using eq a (∑ b, Pi.single (z b) 1) 1 (by simp [charge, dotProduct_sum, h])
  have col k : ∑ a, V a k = 0 := by
    rw [← integral_finsetSum _ fun a _ => integrable_graded ..]; simp [← mul_sum, sum_grade, integral_mul_const, integral_eval_gauss]
  have e a k : V a k = ∑ b, y k b * V a (z b) := by
    have := eq a (Pi.single k 1 - ∑ b, y k b • Pi.single (z b) 1) 0 (by simp [charge, dotProduct_sum, h])
    rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at this; simpa using this
  refine ⟨fun a b => -V a (z b), fun a b n => ?_, fun k => ?_⟩
  · simpa using le a (Pi.single (z b) 1) fun d => by simp only [charge, dotProduct_single, h, n, ite_false, zero_mul]; positivity
  have r a b : -V a (z b) * (y k a - y k b) ^ 2 = 2 * (y k a * (y k b * V a (z b))) - y k a ^ 2 * V a (z b) - y k b ^ 2 * V a (z b) := by ring
  simp only [r, sum_sub_distrib, ← mul_sum, row, ← e]; rw [sum_comm]; simp [← mul_sum, col]; rfl

theorem le_sum_tilt (X) {k} {f : α → Bool} {r : ℝ} (h : ∀ a, y k a = if f a then r else 0) :
    r * width (Q.map f) X * meanPos ≤ ∑ k, tilt Q y X k := by
  classical
  obtain ⟨c, c', w⟩ := exists_orders Q X f
  let φ a (x : ν → ℝ) := grade Q (if 0 < x k then c else c') X a
  have m a : Measurable (φ a) := (measurable_grade Q X a).comp (.ite (by measurability) measurable_const measurable_const)
  have s {φ : α → (ν → ℝ) → ℝ} (m : ∀ a, Measurable (φ a)) (b : ∀ a x, |φ a x| ≤ rk (Q a)) :
      ∑ k, ∑ a, y k a * ∫ x, x k * φ a x ∂gauss ν = ∫ x, ∑ a, charge y x a * φ a x ∂gauss ν ∧
        Integrable (fun x => ∑ a, charge y x a * φ a x) (gauss ν) := by
    have i a (_ : a ∈ univ) : Integrable (fun x => charge y x a * φ a x) (gauss ν) := integrable_dot_mul _ (m a) (b a)
    rw [sum_comm, integral_finsetSum _ i]
    exact ⟨sum_congr rfl fun a _ => (integral_dot_mul _ (m a) (b a)).symm, integrable_finsetSum _ i⟩
  have A := s m fun _ _ => abs_grade_le Q
  have B := s (measurable_graded Q y X) fun _ _ => abs_grade_le Q
  refine le_trans ?_ ((integral_mono A.2 B.2 fun x => sum_mul_grade_le ..).trans B.1.ge)
  have e a : ∫ x, x k * φ a x ∂gauss ν = meanPos * (grade Q c X a - grade Q c' X a) := by
    have := integral_sub (integrable_eval_mul k (m a) fun _ => abs_grade_le Q)
      (integrable_eval_mul k (measurable_const (a := grade Q c' X a)) fun _ => le_rfl)
    rw [integral_mul_const, integral_eval_gauss, zero_mul, sub_zero] at this
    rw [← this, ← integral_max_gauss k, ← integral_mul_const]; congr 1; ext x; simp only [φ]; grind
  rw [← A.1, sum_eq_single_of_mem k (mem_univ k)]
  · simp only [e, h, ite_mul, zero_mul, ← sum_filter, ← mul_sum, sum_sub_distrib, w]; linarith
  refine fun j _ n => sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  simpa using integral_dot_mul_eq_zero (v := Pi.single j 1) (φ := φ a) fun x t => by simp [φ, n.symm]

theorem exists_tilts [Nonempty κ] (w : α → κ → Bool) (h : Pairwise fun a b => Fintype.card κ ≤ 16 * hammingDist (w a) (w b))
    (f : α → Bool) (X : K.Sub Unit) : ∃ τ : K.Sub Unit → κ → ℝ, (∀ Y Z k, τ Y k - τ Z k ≤ 2 * dist Y Z) ∧ ∀ t > (0 : ℝ),
      (∀ Y, √(Fintype.card κ) * width (Q.map f) X * meanPos / 19 ≤ ∑ k, τ Y k + t * dist X Y + Fintype.card κ / t) ∧
      ∀ {Ω : Lin} [Tensor Ω] (e : Emb K Ω) Y Z (s : Finset κ),
        ∑ k ∈ s, τ Y k ≤ 2 * ∑ k ∈ s, width ((Q.image e).map (w · k)) Z + t * dist Z (e Y) + Fintype.card κ / t := by
  classical
  let y : Option (κ ⊕ α) → α → ℝ
    | none, a => if f a then √(Fintype.card κ) else 0
    | some (.inl k), a => if w a k then 1 else 0
    | some (.inr b), a => if a = b then 1 else 0
  let j : κ ↪ Option (κ ⊕ α) := ⟨fun k => some (.inl k), fun _ => by simp⟩
  have b k a : |y (j k) a| ≤ 1 := by show |ite _ _ _| ≤ _; split_ifs <;> simp
  refine ⟨fun Y k => tilt Q y Y (j k), fun Y Z k => tilt_sub_le Q y Y Z (b k), fun t p => ⟨fun Y => ?_, fun e Y Z s => ?_⟩⟩
  · obtain ⟨μ, m, e⟩ := exists_weights Q y X (z := fun b => some (.inr b)) fun _ _ => rfl
    have c : ∑ k, 2 * tilt Q y X k ≤ 19 * ∑ k, 2 * tilt Q y X (j k) := by
      simp only [e]; rw [sum_comm, sum_comm (γ := κ), mul_sum]; refine sum_le_sum fun a _ => ?_
      rw [sum_comm, sum_comm (γ := κ), mul_sum]; refine sum_le_sum fun b _ => ?_
      obtain rfl | n := eq_or_ne a b; · simp
      rw [← mul_sum, ← mul_sum, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (m a b n)
      have H : ∑ k, (y (j k) a - y (j k) b) ^ 2 = hammingDist (w a) (w b) := by
        rw [hammingDist, ← sum_boole]; refine sum_congr rfl fun k _ => ?_
        show (ite _ _ _ - ite _ _ _) ^ 2 = _; cases w a k <;> cases w b k <;> simp
      have u : (y none a - y none b) ^ 2 ≤ Fintype.card κ := by simp only [y]; split_ifs <;> simp
      have z : ∑ d, (y (some (.inr d)) a - y (some (.inr d)) b) ^ 2 = 1 + 1 := by simp [y, sub_sq, sum_add_distrib, n]
      have l : (Fintype.card κ : ℝ) + 2 ≤ 18 * hammingDist (w a) (w b) := by
        have := h n; have := Fintype.card_pos (α := κ); norm_cast; grind
      rw [Fintype.sum_option, Fintype.sum_sum_type, z]; erw [H]; linarith
    have d := sum_tilt_sub_le Q y X Y (s := univ.map j) (by simp [b]) p
    simp only [sum_map, card_map, card_univ, sum_sub_distrib, ← mul_sum] at c d
    linarith [le_sum_tilt Q y X (k := none) fun _ => rfl]
  · have d := sum_tilt_sub_le (Q.image e) y (e Y) Z (s := s.map j) (by simp [b]) p
    have c := sum_le_sum fun k (_ : k ∈ s) => tilt_le_width (Q.image e) y Z (k := j k) (f := (w · k)) fun _ => rfl
    have i k : tilt (Q.image e) y (e Y) k = tilt Q y Y k := by simp only [tilt, grade_image]
    have : (#s : ℝ) / t ≤ Fintype.card κ / t := by gcongr; exact card_le_univ s
    simp only [sum_map, card_map, sum_sub_distrib, ← mul_sum, i, dist_comm _ Z] at c d
    linarith

end Maass.HardSubspace₂.Permutations
