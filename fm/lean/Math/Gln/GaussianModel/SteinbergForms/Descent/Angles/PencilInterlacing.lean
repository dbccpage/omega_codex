import Gln.GaussianModel.SteinbergForms.Descent.Angles.GoodForms

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form ComplexConjugate

section
variable {τ κ : ℂ} {a : ℝ} (p : 0 < τ.im ∧ 0 ≤ a) (q : 0 < κ.im)

theorem ne_of_im (p : 0 < τ.im) : τ ≠ 0 ∧ τ - 1 ≠ 0 ∧ 1 - τ ≠ 0 := by simp [Complex.ext_iff, p.ne']

include p

theorem im_div_nonpos : (a / τ).im ≤ 0 ∧ (a / (τ - 1)).im ≤ 0 := by
  obtain ⟨_, _⟩ := p
  simp [Complex.div_im, ← Complex.sq_norm]; constructor <;> positivity

include q

theorem im_face_pos : 0 < (κ - a / τ).im ∧ 0 < (κ - a / (τ - 1)).im :=
  (im_div_nonpos p).imp (fun l => sub_pos.2 (l.trans_lt q)) fun l => sub_pos.2 (l.trans_lt q)

theorem turns_faces : ∃ β ∈ Set.Ico 0 π, Turns (κ - a / τ) (κ - a / (τ - 1)) (τ.arg - (1 - τ).arg + -β) (τ.arg - (1 - τ).arg + 0) := by
  have m : τ ∈ weights := .inl p.1
  have := exists_turns (im_face_pos p q).1 (im_face_pos p q).2 (c := τ.log - (1 - τ).log)
  simp only [Complex.sub_im, Complex.log_im] at this
  rw [add_zero]
  refine this ⟨by linarith [Angles.arg_nonneg m, arg_one_sub_nonpos m], (arg_sub_lt m).le⟩ ?_
  obtain ⟨x, y, z⟩ := ne_of_im p.1
  have u : conj τ - 1 ≠ 0 := by simp [Complex.ext_iff, p.1.ne']
  have n := Complex.normSq_pos.2 y
  have e : (τ.log - (1 - τ).log).exp * (conj (κ - a / (τ - 1)) - (κ - a / τ)) =
      (τ * (1 - conj τ) * (conj κ - κ) + a * (τ + 1 - conj τ)) / Complex.normSq (τ - 1) := by
    simp [Complex.exp_sub, Complex.exp_log, x, z, ← Complex.mul_conj]; field
  rw [e, Complex.div_ofReal_re, show (τ.log - (1 - τ).log).exp * (κ - a / (τ - 1) - (κ - a / τ)) = a / (τ - 1) ^ 2 by
    simp [Complex.exp_sub, Complex.exp_log, x, z]; field, norm_div, norm_pow, Complex.sq_norm, Complex.norm_of_nonneg p.2]
  gcongr; simp; linarith [mul_pos p.1 q]

theorem turns_lead : ∃ β ∈ Set.Ico 0 π, Turns (κ - a / τ) κ (τ.log.im - β) τ.log.im := by
  refine exists_turns (im_face_pos p q).1 q (by simp [Complex.log_im, p.1.le, τ.arg_le_pi]) ?_
  have x := (ne_of_im p.1).1
  rw [Complex.exp_log x, sub_sub_cancel, ← sub_add, mul_add, mul_div_cancel₀ _ x, Complex.norm_of_nonneg p.2]
  simp; linarith [mul_pos p.1 q]

end

universe u
variable {I : Type} [DecidableEq I] {C : Type u} [Triangles C] {G V : Form I} {J : Finset I} {τ : I → ℂ} {a : I → ℝ} {κ : ℂ} {k : I}

theorem faces_heavy_insert (n : k ∉ G.coins ∪ J) : Faces k (G + heavy (insert k J) τ a κ) (G + heavy J τ a (κ - a k / (τ k - 1)) + const (1 - τ k).log)
    (G + heavy J τ a (κ - a k / τ k) + const (τ k).log) := by
  refine ⟨by simpa using n, rfl, by simp, fun S => ?_⟩
  simp only [add_log, heavy_log, plain_log, const_log, sum_insert (notMem_union.1 n).2, sub_sub]
  split <;> ring

theorem exp_plain (p : ∀ k ∈ J, 0 < (τ k).im) (S) : ((plain J τ).log S).exp = ∏ k ∈ J, if k ∈ S then τ k else 1 - τ k := by
  rw [plain_log, Complex.exp_sum]
  exact prod_congr rfl fun k m => Complex.exp_log (by split <;> simp [ne_of_im (p k m)])

section
variable (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (q : 0 < κ.im)
include p q

theorem re_neg_I_mul_sub_sum_pos (S : Finset I) : 0 < (-Complex.I * (κ - ∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1)).re := by
  have : (∑ k ∈ J, (a k / if k ∈ S then τ k else τ k - 1).im) ≤ 0 := sum_nonpos fun k m => by split <;> simp only [im_div_nonpos (p k m)]
  simp; linarith

theorem exp_log_heavy_eq_mul (S) :
    ((heavy J τ a κ).log S).exp = ((plain J τ).log S).exp * (-Complex.I * (κ - ∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1)) := by
  rw [heavy_log, Complex.exp_add, Complex.exp_log (Complex.ne_zero_of_re_pos (re_neg_I_mul_sub_sum_pos p q S))]

theorem isStable_weight_heavy : (heavy J τ a κ).weight.IsStable := by
  have n := (ne_of_im q).1
  refine Same.stable (fun S => ?_) (.turn (-Complex.I * κ).arg (.block (J := J) (τ := τ) (ζ := -κ⁻¹) (a := a)
    (fun k m => ⟨(p k m).1.le, (ne_of_im (p k m).1).1, sub_ne_zero.1 (ne_of_im (p k m).1).2.1, (p k m).2⟩) (by simp [neg_div, q, n])) (norm_nonneg κ))
  have r := re_neg_I_mul_sub_sum_pos p q S
  simp only [weight, ← Complex.norm_exp, exp_log_heavy_eq_mul p q, exp_plain fun k m => (p k m).1, Weight.turn, Weight.block]
  simp only [heavy_log, heavy_coins, plain_log, Complex.add_im, Complex.im_sum, Complex.log_im]
  generalize (∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1) = s at *
  have e : -Complex.I * (κ - s) = (1 + -κ⁻¹ * s) * (-Complex.I * κ) := by field
  refine ⟨?_, fun _ => ?_⟩
  · simp [e, apply_ite norm, norm_sub_rev, mul_comm, mul_left_comm, mul_assoc, -neg_mul]
  have x := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl r))
  have y := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff (z := -Complex.I * κ).2 (.inl (by simpa)))
  have i : (-Complex.I * κ)⁻¹.arg = -(-Complex.I * κ).arg := by rw [Complex.arg_inv]; exact ite_eq_right_iff.2 fun _ => by linarith [y.1, y.2]
  rw [show 1 + -κ⁻¹ * s = -Complex.I * (κ - s) * (-Complex.I * κ)⁻¹ by field,
    Complex.arg_mul (Complex.ne_zero_of_re_pos r) (by simpa) (by rw [i]; constructor <;> linarith [x.1, x.2, y.1, y.2]), i,
    sum_congr rfl (g := fun k => (if k ∈ S then τ k else 1 - τ k).arg) fun k m => ?_]
  · ring
  · split; simp; rw [← Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using (p k m).1), neg_sub]

end

theorem Form.IsBlockProduct.stable (H : V.IsBlockProduct) : V.weight.IsStable := by
  induction H with
  | const c => simpa using stable_add_const (F := (0 : Form I)) (by rw [← on_empty, on_zero]; exact .single _) c
  | heavy p q => exact isStable_weight_heavy p q
  | add _ _ d s t => exact stable_add s t d

variable [Fintype I] {K : Conditions I C} {x y : ℝ}

theorem pencil_of_good (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (g : ∀ κ, 0 < κ.im → Good K (G + heavy J τ a κ)) (S) :
    ∃ α β, Pencil (fun κ => K.at (G + heavy J τ a κ) S) α β := by
  refine exists_pencil g (fun _ => rfl) (fun T κ q => ?_) (fun T => ?_) S
  · exact continuousAt_const.add (continuousAt_const.add (ContinuousAt.clog (by fun_prop) (.inl (re_neg_I_mul_sub_sum_pos p q T))))
  · let c := (G.log T).exp * ((plain J τ).log T).exp * Complex.I
    exact ⟨c * ∑ k ∈ J, a k / if k ∈ T then τ k else τ k - 1, -c, fun κ q => by rw [add_log, Complex.exp_add, exp_log_heavy_eq_mul p q]; ring⟩

theorem mass_le_mass_heavy_insert (p : ∀ j ∈ insert k J, 0 < (τ j).im ∧ 0 ≤ a j) (q : 0 < κ.im) (H : Good K G) (d : Disjoint G.coins (insert k J)) (n : k ∉ J)
    (g : ∀ κ, 0 < κ.im → Good K (G + heavy J τ a κ))
    (T : Turns (κ - a k / τ k) (κ - a k / (τ k - 1)) ((τ k).arg - (1 - τ k).arg + x) ((τ k).arg - (1 - τ k).arg + y))
    (px : x ≤ 0) (py : 0 ≤ y) (u : y - x < π) (S) : IsConservativeStable K ((G + heavy (insert k J) τ a κ).on S) ∧
      Moves (K.at (G + heavy (insert k J) τ a κ) S) (rot (τ k).log (K.at (G + heavy J τ a (κ - a k / τ k)) S)) (-y) (-x) ∧
      ∀ E, cos ((y - x) / 2) / 2 * (min ‖τ k‖ ‖1 - τ k‖ * (K.at (G + heavy J τ a (κ - a k / if k ∈ S then τ k else τ k - 1)) S).mass E) ≤
        (K.at (G + heavy (insert k J) τ a κ) S).mass E := by
  obtain ⟨pk, pJ⟩ := forall_mem_insert .. |>.1 p
  have g₁ := g _ (im_face_pos pk q).1
  have g₀ := g _ (im_face_pos pk q).2
  have := (faces_heavy_insert (by simp_all)).good (a := x) (b := y) (stable_add H.stable (isStable_weight_heavy p q) d) (g₀.add_const _) (g₁.add_const _)
  simp only [at_add_const K g₀.stable, at_add_const K g₁.stable] at this
  obtain ⟨f, m, l⟩ := this (fun S => by
    obtain ⟨_, _, P⟩ := pencil_of_good pJ g S
    exact (moves_rot_rot (P.moves T) _ _).mono (by simp [Complex.log_im]; linarith) (by simp [Complex.log_im]; linarith)) px py u S
  refine ⟨f, ?_, fun E => le_trans (mul_le_mul_of_nonneg_left ?_ (half_pos (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)).le) (l E)⟩
  · by_cases h : k ∈ S
    exacts [by simpa [h] using m.right, by simpa [h] using m.left]
  simp only [add_mass, rot_mass, ← Complex.norm_exp, Complex.exp_log (ne_of_im pk.1).1, Complex.exp_log (ne_of_im pk.1).2.2]
  split <;> rename_i h
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) (mass_nonneg ..)) (mul_le_mul_of_nonneg_right (min_le_left ..) (mass_nonneg ..))
  · rw [erase_eq_of_notMem h]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (min_le_right ..) (mass_nonneg ..)) (mul_nonneg (norm_nonneg _) (mass_nonneg ..))

theorem Good.add (g : Good K G) (H : V.IsBlockProduct) (d : Disjoint G.coins V.coins) : Good K (G + V) := by
  induction H generalizing G with
  | const c => exact g.add_const c
  | add _ _ e s t => exact add_assoc G .. ▸ t (s g (by simp_all)) (by simp_all)
  | @heavy J τ a κ p q =>
    induction J using Finset.induction generalizing κ with
    | empty => convert g.add_const (-Complex.I * κ).log; ext <;> simp
    | insert k J n ih =>
      obtain ⟨β, i, T⟩ := turns_faces (p k (by simp)) q
      exact fun S => (mass_le_mass_heavy_insert p q g d n (fun _ q => ih (by grind) q (d.mono_right (subset_insert ..))) T (by simpa using i.1) le_rfl
        (by simpa using i.2) S).1

variable (K) in
theorem Form.IsBlockProduct.good (H : V.IsBlockProduct) : Good K V := by simpa using (good_zero K).add H (by simp)

theorem Good.pencil (g : Good K G) (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (d : Disjoint G.coins J) (S) :
    ∃ α β, Pencil (fun κ => K.at (G + heavy J τ a κ) S) α β := pencil_of_good p (fun _ q => g.add (.heavy p q) d) S

theorem exists_mass_le_mul_mass_insert {t : ℂ} {b : ℝ} (p : 0 < t.im ∧ 0 ≤ b) (q : 0 < κ.im) : ∃ M > 0, ∀ {I : Type} [DecidableEq I] [Fintype I] {C : Type u} [Triangles C]
    {K : Conditions I C} {G : Form I} {J k} {τ : I → ℂ} {a : I → ℝ}, τ k = t → a k = b → (∀ j ∈ J, 0 < (τ j).im ∧ 0 ≤ a j) → Good K G →
      Disjoint G.coins (insert k J) → k ∉ J → ∀ S E,
        (K.at (G + heavy J τ a (κ - b / if k ∈ S then t else t - 1)) S).mass E ≤ M * (K.at (G + heavy (insert k J) τ a κ) S).mass E := by
  obtain ⟨β, ⟨_, _⟩, T⟩ := turns_faces p q
  obtain ⟨_, _, _⟩ := ne_of_im p.1
  have : 0 < cos ((0 - -β) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨(cos ((0 - -β) / 2) / 2 * min ‖t‖ ‖1 - t‖)⁻¹, by positivity, ?_⟩
  rintro I _ _ C _ K G J k τ a rfl rfl pJ g d n S E
  rw [le_inv_mul_iff₀ (by positivity), mul_assoc]
  exact (mass_le_mass_heavy_insert (by grind) q g d n (fun _ q => g.add (.heavy pJ q) (d.mono_right (subset_insert ..))) T (by linarith) le_rfl (by linarith) S).2.2 E

theorem Form.IsBlockProduct.mass_le_of_good (H : V.IsBlockProduct) : ∃ M > 0, ∀ {C : Type u} [Triangles C] {K : Conditions I C} {G}, Good K G →
    Disjoint G.coins V.coins → ∀ S E, (K.at G S).mass E ≤ M * (K.at (G + V) S).mass E := by
  have base (c : ℂ) : ∃ M > 0, ∀ {C : Type u} [Triangles C] {K : Conditions I C} {G}, Good K G →
      Disjoint G.coins (Form.const c).coins → ∀ S E, (K.at G S).mass E ≤ M * (K.at (G + Form.const c) S).mass E :=
    ⟨(exp c.re)⁻¹, by positivity, fun g => by simp [at_add_const _ g.stable]⟩
  induction H with
  | const c => exact base c
  | add H _ e s t =>
    obtain ⟨M, _, s⟩ := s
    obtain ⟨N, _, t⟩ := t
    refine ⟨M * N, by positivity, fun g d S E => ?_⟩
    obtain ⟨d, d'⟩ := disjoint_union_right.1 d
    grw [s g d, t (g.add H d) (disjoint_union_left.2 ⟨d', e⟩), mul_assoc, add_assoc]
  | @heavy J τ a κ p q =>
    induction J using Finset.induction generalizing κ with
    | empty => rw [show Form.heavy ∅ τ a κ = .const (-Complex.I * κ).log by ext <;> simp]; exact base _
    | insert k J n ih =>
      obtain ⟨pk, pJ⟩ := forall_mem_insert .. |>.1 p
      obtain ⟨M, _, l⟩ := exists_mass_le_mul_mass_insert.{u} pk q
      obtain ⟨x, _, hx⟩ := ih pJ (im_face_pos pk q).1
      obtain ⟨y, _, hy⟩ := ih pJ (im_face_pos pk q).2
      refine ⟨max x y * M, by positivity, fun g d S E => ?_⟩
      grw [mul_assoc, ← l rfl rfl pJ g d n]
      have d := d.mono_right (subset_insert k J)
      split
      · exact (hx g d S E).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (mass_nonneg ..))
      · exact (hy g d S E).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (mass_nonneg ..))

end SteinbergForms.Descent.Angle
