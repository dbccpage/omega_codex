import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.OperatorMatrices

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Finset
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {a b u : Bop K} {θ Θ d : ℝ}
  {M N : Matrix α β (Bop K)}

omit [SteinbergRankThree.Datum] in
theorem add_le {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {r} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
theorem mul_le (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ d) : ‖a * b‖ ≤ d := by simpa using norm_mul_le_of_le h k
theorem mul_le' (k : ‖b‖ ≤ d) (h : ‖a‖ ≤ 1) : ‖b * a‖ ≤ d := by simpa using norm_mul_le_of_le k h

theorem len_eq_matLen (a : Bop K) (θ) : a.len θ = matLen (.of fun _ _ : Unit => a) θ := by simp [matLen, Bop.len, lattice]
omit [SteinbergRankThree.Datum] in
@[simp] theorem len_zero (θ) : (0 : Bop K).len θ = 0 := by simp [Bop.len]
omit [SteinbergRankThree.Datum] in
theorem matLen_nonneg (M : Matrix α β (Bop K)) (θ) : 0 ≤ matLen M θ := len_nonneg ..

theorem matLen_eq_zero (h : ∀ u v, ‖M u v‖ ≤ (ℓ : ℝ) ^ (-θ)) : matLen M θ = 0 := len_of_le (act_toMap_le h)

theorem matLen_add_le (M N : Matrix α β (Bop K)) (θ) : matLen (M + N) θ ≤ matLen M θ + matLen N θ := by
  have := act_toMap_within M
  have := act_toMap_within N
  rw [matLen, toMap_add]
  exact (len_mono_left (act_add_le (toMap M) (toMap N) (ball 0)) (ball θ)).trans (len_sup_le _ _ (ball θ))

theorem matLen_div_mono (h : ∀ u v, ‖M u v‖ ≤ 1) (p : 0 < θ) (l : θ ≤ Θ) : matLen M θ / θ ≤ matLen M Θ / Θ :=
  len_div_mono (act_toMap_le (t := 0) (by simpa)) p l

theorem tendsto_matLen (M : Matrix α β (Bop K)) : Tendsto (fun θ => matLen M θ / θ) atTop (𝓝 (rk (toMap M).range)) := by
  simpa [matLen] using tendsto_len_div_atTop _ (act_toMap_within M)

theorem matLen_div_le (h : ∀ u v, ‖M u v‖ ≤ 1) (p : 0 < θ) : matLen M θ / θ ≤ rk (toMap M).range :=
  ge_of_tendsto (tendsto_matLen M) ((eventually_ge_atTop θ).mono fun _ => matLen_div_mono h p)

theorem matLen_mul_le_right {U : Matrix γ α (Bop K)} (h : ∀ u v, ‖U u v‖ ≤ (ℓ : ℝ) ^ d) (M : Matrix α β (Bop K)) (θ) :
    matLen (U * M) (θ - d) ≤ matLen M θ := by
  have a := act_toMap_le (a := U) (t := -d) (by simpa)
  have w := (act_toMap_within M).trans (ball_within_ball 0 θ)
  rw [matLen, toMap_mul, act_comp]
  refine (len_mono le_rfl ?_ (w.act _)).trans (len_act_le (toMap U) _ _ w)
  rw [act_ball]; simpa [sub_eq_add_neg] using (twist θ).mono a

theorem len_mul_le (h : ‖u‖ ≤ (ℓ : ℝ) ^ d) (a : Bop K) (θ) : (u * a).len (θ - d) ≤ a.len θ := by
  simp only [len_eq_matLen]
  convert matLen_mul_le_right (U := .of fun _ _ : Unit => u) (fun _ _ => h) (.of fun _ _ : Unit => a) θ using 2
  ext : 1; simp [Matrix.mul_apply]

theorem matLen_le_sum (M : Matrix α β (Bop K)) (θ) : matLen M θ ≤ ∑ p : α × β, (M p.1 p.2).len θ := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single M, ← Fintype.sum_prod_type']
  refine (le_sum_of_subadditive (matLen · θ) (matLen_eq_zero fun _ _ => by simp; positivity).le (matLen_add_le · · θ) _ _).trans
    (sum_le_sum fun p _ => ?_)
  rw [len_eq_matLen]
  refine matLen_mul_le (.single p.1 () 1) (.single () p.2 1) (fun _ _ => ?_) (fun _ _ => ?_) (by simp) θ <;>
    rw [Matrix.single_apply] <;> split <;> simp

theorem matLen_le_add_rank (h : ∀ u v, ‖M u v - N u v‖ ≤ 1) (k : ∀ u v, (M u v - N u v).rank ≤ d) (p : 0 ≤ θ) :
    matLen M θ ≤ matLen N θ + Fintype.card (α × β) * θ * d := by
  nth_rw 1 [← add_sub_cancel N M]
  grw [matLen_add_le, matLen_le_sum (M - N), sum_le_card_nsmul _ _ (θ * d), nsmul_eq_mul, mul_assoc, card_univ]
  intro x _
  grw [len_le_rank (t := 0) (by simpa using h ..) p, sub_zero, Matrix.sub_apply, k]

theorem len_unit_mul [DecidableEq α] {E : α → α → Bop K} (n : ∀ x y, ‖E x y‖ ≤ 1) (m : ∀ x y u v, E x y * E u v = if y = u then E x v else 0)
    (s : ∑ x, E x x = 1) (c : ∀ x y, a * E x y = E x y * a) (x θ) : Fintype.card α * (E x x * a).len θ = a.len θ := by
  have l (x y) : (E x x * a).len θ ≤ (E y y * a).len θ := by
    rw [show E x x * a = E x y * (E y y * a) * E y x by simp only [mul_assoc, c]; simp [← mul_assoc, m]]
    exact (len_mul_le_left (n ..) ..).trans (len_mul_le_right (n ..) ..)
  rw [← card_univ, ← nsmul_eq_mul, ← sum_eq_card_nsmul fun y _ => (l y x).antisymm (l x y)]
  apply le_antisymm
  · have e (x y) : E x x * a * E y y = if x = y then E x x * a else 0 := by rw [mul_assoc, c, ← mul_assoc, m]; split <;> simp [*]
    simpa [e] using sum_len_le (a := a) univ 0 (fun x => n x x) (fun x => n x x) (by simp +contextual [e]) θ
  · simpa [← sum_mul, s] using le_sum_of_subadditive (Bop.len · θ) (by simp) (len_add_le · · θ) univ fun x => E x x * a

end SteinbergForms.Sheets.Zeros
