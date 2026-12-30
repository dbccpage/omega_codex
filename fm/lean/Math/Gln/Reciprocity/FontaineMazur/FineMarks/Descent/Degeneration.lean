import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.Defs

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Descent

variable {P : Points} {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

section General

variable (β : P.Pairing) (m x y z : P.Point Ω) {N δ : ℝ}

theorem dist_coneAdd_le : dist (y ∔ m) y ≤ ‖m‖ := by
  simpa [← norm_def] using dist_coneAdd_coneAdd_le y m y 0

theorem norm_sub_le_dist : ‖x‖ - ‖y‖ ≤ dist x y := by
  simpa [norm_def] using dist_triangle x y 0

theorem sq_sub_sq_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (a_le : a ≤ N) (b_le : b ≤ N) (hd : 0 ≤ d)
    (h : a - b ≤ d) : a ^ 2 - b ^ 2 ≤ 2 * N * d := by
  nlinarith [mul_le_mul_of_nonneg_left h (add_nonneg ha hb)]

variable {x y z} in
theorem disagreement_sq_le_of_dist_le (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) (hz : ‖z‖ ≤ N) (h : dist x y ≤ δ) :
    β.dis x z ^ 2 ≤ β.dis y z ^ 2 + 4 * N * δ := by
  have h1 := sq_sub_sq_le (norm_nonneg x) (norm_nonneg y) hx hy (dist_nonneg.trans h) ((norm_sub_le_dist x y).trans h)
  have h2 := (abs_le.1 (β.abs_pair_sub_le_left x y z)).1
  have := mul_le_mul hz h dist_nonneg ((norm_nonneg z).trans hz)
  rw [β.dis_sq_eq_norm_sq_add_sub_pair, β.dis_sq_eq_norm_sq_add_sub_pair]; linarith

variable {x y z} in
theorem abs_disagreement_sq_sub_le (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) (hz : ‖z‖ ≤ N) (h : β.dis x y ≤ δ) :
    |β.dis z x ^ 2 - β.dis z y ^ 2| ≤ 4 * N * δ := by
  have hδ := (β.inducedDist_nonneg x y).trans h
  have h0 := abs_sub_le_iff.1 ((β.abs_norm_sub_le_pairingDist x y).trans h)
  have h1 := sq_sub_sq_le (norm_nonneg x) (norm_nonneg y) hx hy hδ h0.1
  have h1' := sq_sub_sq_le (norm_nonneg y) (norm_nonneg x) hy hx hδ h0.2
  have h2 := abs_le.1 (β.abs_pair_sub_le_norm_mul_pairingDist z x y)
  have := mul_le_mul hz h (β.inducedDist_nonneg x y) ((norm_nonneg z).trans hz)
  rw [β.dis_sq_eq_norm_sq_add_sub_pair, β.dis_sq_eq_norm_sq_add_sub_pair, abs_le]; constructor <;> linarith [h2.1, h2.2]

theorem pair_add_pair_le (R : ℝ≥0) : 2 * R * (β.pair y z + β.pair m z - β.pair (y ∔ m) z) ≤
    2 * R * (β.pair y (R • m) - R * ⟪y, m⟫) + ‖z‖ ^ 2 := by
  have h := (β.four_points (y ∔ m) y (R • m) z).trans
    (mul_le_mul_of_nonneg_right (dist_coneAdd_le m y) (β.inducedDist_nonneg _ _))
  have h1 := β.inner_le_pair (y ∔ m) (R • m)
  have e : ⟪y ∔ m, m⟫ = ‖m‖ ^ 2 + ⟪y, m⟫ := by
    rw [EuclideanCone.inner_comm, coneAdd_comm, inner_self_coneAdd, EuclideanCone.inner_comm]
  rw [EuclideanCone.inner_smul_right, e] at h1
  have h2 := β.dis_sq_eq_norm_sq_add_sub_pair (R • m) z
  rw [EuclideanCone.norm_smul, β.smul_pair] at h2
  nlinarith [sq_nonneg (R * ‖m‖ - β.dis (R • m) z), mul_le_mul_of_nonneg_left h R.2,
    mul_le_mul_of_nonneg_left h1 R.coe_nonneg, mul_le_mul_of_nonneg_left h R.coe_nonneg]

variable {m y} in
theorem le_coneAdd_pair (h : ∀ R : ℝ≥0, β.pair y (R • m) = R * ⟪y, m⟫) :
    β.pair y z + β.pair m z ≤ β.pair (y ∔ m) z := by
  have := Real.le_mul_of_forall_two_mul_le_sq_add_sq (c := β.pair y z + β.pair m z - β.pair (y ∔ m) z)
    le_rfl (norm_nonneg z) fun R => by
      have := pair_add_pair_le β m y z R
      rw [h] at this; linarith
  linarith

theorem contact_swap (R : ℝ≥0) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    θ * (β.pair y (R • m) - R * ⟪y, m⟫) ≤ R * (β.pair m y - ⟪m, y⟫) + θ ^ 2 * ‖y‖ ^ 2 / 2 := by
  have h := β.pair_le_pair_add (x := θ • y) (y := R • m)
  rw [β.smul_pair, β.smul_pair, EuclideanCone.norm_smul] at h
  have h1 := β.le_pair_coneAdd (u := (1 - θ) • y) (x := θ • y) ((β.pair_le _ _).trans_eq (by
    rw [inner_smul_smul, EuclideanCone.inner_self, EuclideanCone.norm_smul, EuclideanCone.norm_smul]; ring)) m
  rw [smul_coneAdd_smul, add_tsub_cancel_of_le hθ, one_smul, EuclideanCone.inner_smul_right, NNReal.coe_sub hθ,
    NNReal.coe_one] at h1
  rw [EuclideanCone.inner_comm y m]
  nlinarith [mul_le_mul_of_nonneg_left h1 R.coe_nonneg]

structure Follows (w : P.Point Ω) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  excess : dist x w ^ 2 + ‖m‖ ^ 2 + 2 * (β.pair m x - ⟪m, w⟫) ≤ δ ^ 2

namespace Follows

variable {β m x} {w x' w' : P.Point Ω} (h : Follows β m x w δ)
include h

theorem pair_le : β.pair y x + ⟪y, m⟫ ≤ β.pair y w + δ * ‖y‖ := by
  suffices β.pair y x + ⟪y, m⟫ - β.pair y w ≤ δ * ‖y‖ by linarith
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq h.nonneg (norm_nonneg y) fun R => ?_
  have h1 := β.four_points_dist (R • m) y w x
  rw [β.smul_pair, β.smul_pair, dist_comm w] at h1
  have h2 := dist_sq_eq (R • m) y
  rw [EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_comm] at h2
  nlinarith [sq_nonneg (R * dist x w - dist (R • m) y), mul_le_mul_of_nonneg_left h1 R.coe_nonneg,
    mul_le_mul_of_nonneg_left h.excess (sq_nonneg (R : ℝ)),
    mul_le_mul_of_nonneg_left (β.inner_le_pair m w) (sq_nonneg (R : ℝ))]

theorem dist_coneAdd : dist w (x ∔ m) ≤ δ := by
  refine le_of_sq_le_sq ?_ h.nonneg
  have h1 := h.excess
  rw [dist_sq_eq] at h1 ⊢
  linarith [norm_coneAdd_sq x m, inner_add_inner_le w x m, h.excess, β.inner_le_pair m x,
    EuclideanCone.inner_comm x m, EuclideanCone.inner_comm w m, EuclideanCone.inner_comm w x]

theorem contact : 2 * (β.pair m x - ⟪m, x⟫) ≤ δ ^ 2 := by
  have := inner_sub_inner_le m w x
  rw [dist_comm] at this
  linarith [h.excess, sq_nonneg (‖m‖ - dist x w)]

theorem norm_le (hδ : δ ≤ N) (hm : ‖m‖ ≤ N) (hx : ‖x‖ ≤ N) : ‖w‖ ≤ 3 * N := by
  linarith [norm_sub_le_dist w (x ∔ m), h.dist_coneAdd, norm_coneAdd_le x m]

theorem norm_sq_le (hδ : δ ≤ N) (hm : ‖m‖ ≤ N) (hx : ‖x‖ ≤ N) :
    ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖m‖ ^ 2 + 2 * ⟪x, m⟫ + 6 * N * δ := by
  have := sq_sub_sq_le (norm_nonneg w) (norm_nonneg (x ∔ m)) (h.norm_le hδ hm hx)
    (by linarith [norm_coneAdd_le x m, h.nonneg]) h.nonneg ((norm_sub_le_dist _ _).trans h.dist_coneAdd)
  linarith [norm_coneAdd_sq x m]

theorem le_inner (hm : ‖m‖ ≤ N) : ‖m‖ ^ 2 + ⟪x, m⟫ ≤ ⟪m, w⟫ + N * δ := by
  have := inner_le_inner_add_of_dist_le h.dist_coneAdd m
  rw [EuclideanCone.inner_comm, coneAdd_comm, inner_self_coneAdd, EuclideanCone.inner_comm w,
    EuclideanCone.inner_comm m x] at this
  linarith [mul_le_mul_of_nonneg_left hm h.nonneg]

omit h in
theorem disagreement_sq_le_add {θ : ℝ} (h : Follows β m x w (θ ^ 2)) (h' : Follows β m x' w' (θ ^ 2)) (pos : 0 < θ) (le : θ ≤ 1)
    (one : 1 ≤ N) (hm : ‖m‖ ≤ N) (hx : ‖x‖ ≤ N) (hx' : ‖x'‖ ≤ N) :
    β.dis w w' ^ 2 ≤ β.dis x x' ^ 2 + 33 * N ^ 2 * θ := by
  lift θ to ℝ≥0 using pos.le
  have hδ : (θ : ℝ) ^ 2 ≤ N := (pow_le_one₀ pos.le le).trans one
  have hw' := h'.norm_le hδ hm hx'
  have a1 := (abs_le.1 (β.abs_pair_sub_le_left w (x ∔ m) w')).1
  have a2 := mul_le_mul hw' h.dist_coneAdd dist_nonneg (by positivity)
  have a3 := h'.pair_le x
  have a4 := mul_le_mul_of_nonneg_left hx (sq_nonneg (θ : ℝ))
  have b1 := pair_add_pair_le β m x w' θ⁻¹
  have b2 := contact_swap β m x θ⁻¹ (θ := θ) (mod_cast le)
  have b3 := h.contact
  generalize β.pair x (θ⁻¹ • m) - (θ⁻¹ : ℝ≥0) * ⟪x, m⟫ = c at b1 b2
  push_cast at b1 b2
  have c1 : c ≤ θ ^ 2 / 2 + θ * N ^ 2 / 2 := by
    refine le_of_mul_le_mul_left (b2.trans ?_) pos
    calc _ ≤ (θ : ℝ)⁻¹ * (θ ^ 4 / 2) + θ ^ 2 * N ^ 2 / 2 := by
          gcongr
          · linarith
          · exact norm_nonneg x
      _ = _ := by field_simp
  have c2 : β.pair x w' + β.pair m w' - β.pair (x ∔ m) w' ≤ c + 9 / 2 * N ^ 2 * θ := by
    refine le_of_mul_le_mul_left (b1.trans ?_) (by positivity)
    calc _ ≤ 2 * (θ : ℝ)⁻¹ * c + (3 * N) ^ 2 := by gcongr; exact norm_nonneg w'
      _ = _ := by field_simp; ring
  have d1 : N * θ ^ 2 ≤ N ^ 2 * θ := by nlinarith [mul_pos (one_pos.trans_le one) pos]
  have d2 : (θ : ℝ) ^ 2 ≤ N * θ ^ 2 := le_mul_of_one_le_left (by positivity) one
  rw [β.dis_sq_eq_norm_sq_add_sub_pair, β.dis_sq_eq_norm_sq_add_sub_pair]
  linarith [h.norm_sq_le hδ hm hx, h'.norm_sq_le hδ hm hx', h'.le_inner hm, β.inner_le_pair m w']

end Follows

theorem coneAdd_smul_neg_assoc (s : ℝ≥0) (x y : P.Point Ω) : x ∔ y ∔ s • P.neg Ω = x ∔ (y ∔ s • P.neg Ω) :=
  Splits.coneAdd_assoc ((P.isOpposite Ω).symm.smul s) ((P.splits x).symm.smul_pair s) ((P.splits y).symm.smul_pair s)

theorem norm_coneAdd_smul_neg_sq (s : ℝ≥0) (x : P.Point Ω) :
    ‖x ∔ s • P.neg Ω‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 * Real.log (Nat.card Ω) - 2 * s * P.mass x := by
  rw [norm_coneAdd_sq, EuclideanCone.norm_smul, mul_pow, P.norm_neg_sq, EuclideanCone.inner_smul_right, P.inner_neg]
  ring

variable [β.IsLocal]

theorem coneAdd_smul_neg_pair (s : ℝ≥0) (y x : P.Point Ω) :
    β.pair (y ∔ s • P.neg Ω) x = β.pair y x - s * P.mass x := by
  have h1 := le_coneAdd_pair β (m := s • P.neg Ω) (y := y) x fun R => by
    simpa [smul_smul, EuclideanCone.inner_smul_right, mul_assoc, -Points.Pairing.pair_coneAdd_smul_neg] using
      β.pair_coneAdd_smul_neg y 0 (R * s)
  have h2 := le_coneAdd_pair β (m := s • P.whole Ω) (y := y ∔ s • P.neg Ω) x fun R => by
    simpa [smul_smul, EuclideanCone.inner_smul_right, mul_assoc, -Points.Pairing.pair_coneAdd_smul_whole] using
      β.pair_coneAdd_smul_whole (y ∔ s • P.neg Ω) 0 (R * s)
  rw [Splits.coneAdd_coneAdd_eq_self ((P.isOpposite Ω).symm.smul s) ((P.splits y).symm.smul_pair s)] at h2
  simp only [β.smul_pair, β.neg_pair, β.whole_pair] at h1 h2
  linarith

theorem disagreement_coneAdd_smul_neg_sq (s : ℝ≥0) (x y : P.Point Ω) :
    β.dis (x ∔ s • P.neg Ω) (y ∔ s • P.neg Ω) ^ 2 = β.dis x y ^ 2 := by
  simp [β.dis_sq_eq_norm_sq_add_sub_pair, norm_coneAdd_smul_neg_sq, coneAdd_smul_neg_pair]; ring

end General

structure Margin (Λ : ℝ≥0) (ε : ℝ) : Prop where
  one_le : (1 : ℝ) ≤ Λ
  pos : 0 < ε
  le : 100 * Λ ^ 4 * ε ≤ 1

namespace Margin

variable {Λ : ℝ≥0} {ε : ℝ} (h : Margin Λ ε)
include h

theorem mul_pow_le (j l k : ℕ) (hj : j ≤ 4 := by norm_num) (hl : l = k + 1 := by norm_num) :
    100 * Λ ^ j * ε ^ l ≤ ε ^ k := by
  have := h.pos
  calc _ ≤ 100 * (Λ : ℝ) ^ 4 * ε ^ l := by gcongr; exact h.one_le
    _ = 100 * (Λ : ℝ) ^ 4 * ε * ε ^ k := by rw [hl]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h.le

theorem le_one : ε ≤ 1 := by linarith [h.mul_pow_le 0 1 0, h.pos]

theorem pow_le (j k : ℕ) (le : k ≤ j := by norm_num) : ε ^ j ≤ ε ^ k := pow_le_pow_of_le_one h.pos.le h.le_one le

theorem pow (k : ℕ) (hk : 1 ≤ k := by norm_num) : Margin Λ (ε ^ k) :=
  ⟨h.one_le, pow_pos h.pos k, le_trans (by gcongr; simpa using h.pow_le k 1 hk) h.le⟩

end Margin

theorem norm_neg_le {Λ : ℝ≥0} (h : Real.log (Nat.card A) ≤ Λ ^ 2) : ‖P.neg A‖ ≤ Λ :=
  le_of_sq_le_sq (by rwa [P.norm_neg_sq]) Λ.2

theorem over_sum (a : P.Point A) (b : P.Point B) : Over 0 0 (P.sum a b) a b := by
  simp [Over, EuclideanCone.zero_smul]

namespace Over

variable {s s' : ℝ≥0} {x x' : P.Point (A × B)} {a a' : P.Point A} {b b' : P.Point B} {β : P.Pairing} {δ ε η η' : ℝ}
  (h : Over s η x a b)
include h

theorem mono (le : s ≤ s') (le' : η ≤ η') : Over s' η' x a b := by
  obtain ⟨r, rfl⟩ := exists_add_of_le le
  refine (dist_triangle _ _ _).trans ((add_le_add h (?_ : _ ≤ r * ‖P.neg A‖)).trans (by push_cast; linarith))
  rw [P.dist_sum_left, ← smul_coneAdd_smul, ← coneAdd_smul_neg_assoc, dist_comm, ← EuclideanCone.norm_smul]
  exact dist_coneAdd_le _ _

theorem coneAdd (h' : Over s' η' x' a' b') : Over (s + s') (η + η') (x ∔ x') (a ∔ a') (b ∔ b') := by
  have e : a ∔ a' ∔ (s + s') • P.neg A = (a ∔ s • P.neg A) ∔ (a' ∔ s' • P.neg A) := by
    rw [← smul_coneAdd_smul, ← coneAdd_smul_neg_assoc, ← coneAdd_smul_neg_assoc, coneAdd_comm a a',
      coneAdd_smul_neg_assoc s, coneAdd_comm a']
  rw [Over, e, ← P.sum_coneAdd_sum]
  exact (dist_coneAdd_coneAdd_le ..).trans ((add_le_add h h').trans_eq (by push_cast; ring))

theorem follows (hδ : 0 ≤ δ)
    (le : η * (2 * s * ‖P.neg A‖ + η) + 2 * s * (β.pair (P.sum (P.neg A) 0) x + P.mass a) ≤ δ ^ 2) :
    Follows β (s • P.sum (P.neg A) 0) x (P.sum (a ∔ s • P.neg A) b) δ := by
  refine ⟨hδ, ?_⟩
  have := pow_le_pow_left₀ dist_nonneg h 2
  simp [EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, ← P.norm_neg_sq]
  linarith

theorem follows_of_le (margin : Margin s η) (card : Real.log (Nat.card A) ≤ s ^ 2)
    (le : β.pair (P.sum (P.neg A) 0) x + P.mass a ≤ η) (hδ : 0 ≤ δ) (small : 100 * s ^ 2 * η ≤ δ ^ 2) :
    Follows β (s • P.sum (P.neg A) 0) x (P.sum (a ∔ s • P.neg A) b) δ := by
  have pos := margin.pos
  have sq : (s : ℝ) ≤ s ^ 2 := le_self_pow₀ margin.one_le two_ne_zero
  have := norm_neg_le (P := P) card
  refine h.follows hδ ?_
  calc _ ≤ η * (2 * s * s + s ^ 2) + 2 * s * η := by gcongr; linarith [margin.le_one, margin.one_le]
    _ ≤ _ := by nlinarith

variable [β.IsLocal]

omit h in
theorem _root_.FontaineMazurTheory.Fine.Descent.Follows.pair_sum_le
    (h : Follows β (s • P.sum (P.neg A) 0) x (P.sum (a ∔ s • P.neg A) b) δ) (y z) :
    β.pair (P.sum y z) x ≤ β.pair y a + β.pair z b + δ * ‖P.sum y z‖ := by
  have := h.pair_le (P.sum y z)
  simp [EuclideanCone.inner_smul_right] at this
  linarith

variable (β) in
theorem le_pair (y : P.Point A) : β.pair y a - s * P.mass a ≤
    β.pair (P.sum (y ∔ s • P.neg A) 0) x + (‖y‖ ^ 2 + η * (2 * s * ‖P.neg A‖ + η)) / 2 := by
  have h1 := (abs_le.1 ((β.abs_pair_sub_le_right (P.sum (y ∔ s • P.neg A) 0) _ _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))).1
  simp only [β.pair_sum, β.zero_pair, P.norm_sum_zero, coneAdd_smul_neg_pair, β.pair_coneAdd_smul_neg,
    P.mass_coneAdd, P.mass_smul, P.mass_neg] at h1
  have h2 := norm_coneAdd_smul_neg_sq s y
  rw [← P.norm_neg_sq] at h1 h2
  linarith [sq_nonneg (‖y ∔ s • P.neg A‖ - (s * ‖P.neg A‖ + η))]

omit h in
theorem sum_disagreement_sq_le (h : Over s (ε ^ 9) x a b) (h' : Over s (ε ^ 9) x' a' b') (margin : Margin s ε)
    (card : Real.log (Nat.card A) ≤ s ^ 2) (hx : ‖x‖ ≤ s) (hx' : ‖x'‖ ≤ s)
    (le : β.pair (P.sum (P.neg A) 0) x + P.mass a ≤ ε ^ 9)
    (le' : β.pair (P.sum (P.neg A) 0) x' + P.mass a' ≤ ε ^ 9) :
    β.dis a a' ^ 2 + β.dis b b' ^ 2 ≤ β.dis x x' ^ 2 + ε := by
  have pos := margin.pos
  have key : 100 * s ^ 2 * ε ^ 9 ≤ ((ε ^ 2) ^ 2) ^ 2 := (margin.mul_pow_le 2 9 8).trans_eq (by ring)
  have sq : (s : ℝ) ≤ s ^ 2 := le_self_pow₀ margin.one_le two_ne_zero
  have := (h.follows_of_le (margin.pow 9) card le (by positivity) key).disagreement_sq_le_add
    (h'.follows_of_le (margin.pow 9) card le' (by positivity) key) (by positivity)
    (margin.pow 2).le_one (margin.one_le.trans sq)
    (by rw [EuclideanCone.norm_smul, P.norm_sum_zero, pow_two]; gcongr; exact norm_neg_le card)
    (hx.trans sq) (hx'.trans sq)
  rw [β.dis_sum_sum_sq, disagreement_coneAdd_smul_neg_sq] at this
  linarith [margin.mul_pow_le 4 2 1]

end Over

end FontaineMazurTheory.Fine.Descent
