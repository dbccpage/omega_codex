import Gln.Reciprocity.FontaineMazur.Traces.Information

noncomputable section

open Finset Filter Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

variable {Ω A B α α' : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

namespace Points

variable {P : Points}

@[simp] theorem innerPairing_pair (y x : P.Point Ω) : P.innerPairing.pair y x = ⟪y, x⟫ := by
  simp [innerPairing, Pairing.pair, BusemannPairing.ofPoint]

@[simp] theorem innerPairing_dis_eq_dist (x x' : P.Point Ω) : P.innerPairing.dis x x' = dist x x' := by
  rw [Pairing.dis, innerPairing_pair, ← dist_sq_eq, sqrt_sq dist_nonneg]

namespace Pairing

variable (β : P.Pairing) (y y' x x' : P.Point Ω)

theorem inner_le_pair : ⟪y, x⟫ ≤ β.pair y x := by simpa [pair] using (β.onSample Ω).inner_le y x

theorem abs_pair_le : |β.pair y x| ≤ ‖y‖ * ‖x‖ :=
  ((β.onSample Ω).abs_pair_le y x).trans_eq (by ring)

theorem pair_le : β.pair y x ≤ ‖y‖ * ‖x‖ := (le_abs_self _).trans (β.abs_pair_le y x)

theorem neg_le_pair : -(‖y‖ * ‖x‖) ≤ β.pair y x := (abs_le.1 (β.abs_pair_le y x)).1

@[simp] theorem pair_self : β.pair x x = ‖x‖ ^ 2 :=
  le_antisymm (sq ‖x‖ ▸ β.pair_le x x) (EuclideanCone.inner_self x ▸ β.inner_le_pair x x)

@[simp] theorem pair_zero : β.pair y 0 = 0 := (β.onSample Ω).zero_right y

@[simp] theorem zero_pair : β.pair 0 x = 0 := (β.onSample Ω).zero_left x

@[simp] theorem smul_pair (a : ℝ≥0) (y x : P.Point Ω) : β.pair (a • y) x = a * β.pair y x :=
  (β.onSample Ω).smul_left a y x

@[simp] theorem pair_relabel (e : A ≃ B) (y x) :
    β.pair (P.relabel e y) (P.relabel e x) = β.pair y x := β.relabel' e y x

@[simp] theorem pair_sum (y x : P.Point A) (y' x' : P.Point B) :
    β.pair (P.sum y y') (P.sum x x') = β.pair y x + β.pair y' x' := β.sum' y x y' x'

theorem inducedDist_nonneg : 0 ≤ β.dis x x' := sqrt_nonneg _

theorem dis_sq_eq_norm_sq_add_sub_pair : β.dis x x' ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 - 2 * β.pair x x' :=
  sq_sqrt (by nlinarith [β.pair_le x x', sq_nonneg (‖x‖ - ‖x'‖)])

theorem pairingDist_le_dist : β.dis x x' ≤ dist x x' :=
  sqrt_le_iff.2 ⟨dist_nonneg, by linarith [dist_sq_eq x x', β.inner_le_pair x x']⟩

@[simp] theorem dis_self_eq_zero : β.dis x x = 0 :=
  le_antisymm (by simpa using β.pairingDist_le_dist x x) (β.inducedDist_nonneg x x)

theorem abs_norm_sub_le_pairingDist : |‖x‖ - ‖x'‖| ≤ β.dis x x' := abs_le_sqrt (by linarith [β.pair_le x x'])

@[simp] theorem dis_relabel_relabel (e : A ≃ B) (x x') :
    β.dis (P.relabel e x) (P.relabel e x') = β.dis x x' := by simp [dis]

theorem dis_sum_sum_sq (x x' : P.Point A) (y y' : P.Point B) :
    β.dis (P.sum x y) (P.sum x' y') ^ 2 = β.dis x x' ^ 2 + β.dis y y' ^ 2 := by
  simp only [dis_sq_eq_norm_sq_add_sub_pair, norm_sum_sq, pair_sum]
  ring

@[simp] theorem dis_sum_sum_left (x x' : P.Point A) (y : P.Point B) :
    β.dis (P.sum x y) (P.sum x' y) = β.dis x x' :=
  (sq_eq_sq₀ (β.inducedDist_nonneg ..) (β.inducedDist_nonneg ..)).1 (by simp [dis_sum_sum_sq])

@[simp] theorem dis_sum_sum_right (x : P.Point A) (y y' : P.Point B) :
    β.dis (P.sum x y) (P.sum x y') = β.dis y y' :=
  (sq_eq_sq₀ (β.inducedDist_nonneg ..) (β.inducedDist_nonneg ..)).1 (by simp [dis_sum_sum_sq])

theorem four_points :
    β.pair y x - β.pair y' x - (β.pair y x' - β.pair y' x') ≤ dist y y' * β.dis x x' := by
  refine ((β.onSample Ω).sub_sub_le_sqrt y y' x x').trans_eq ?_
  rw [dis, BusemannPairing.defect, pair]
  congr 2
  ring

theorem four_points_dist :
    β.pair y x - β.pair y' x - (β.pair y x' - β.pair y' x') ≤ dist y y' * dist x x' := by
  grw [four_points, pairingDist_le_dist]

theorem abs_pair_sub_le_norm_mul_pairingDist : |β.pair y x - β.pair y x'| ≤ ‖y‖ * β.dis x x' := by
  have a := β.four_points y 0 x x'
  have b := β.four_points 0 y x x'
  simp only [zero_pair, dist_comm 0 y, ← EuclideanCone.norm_def] at a b
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem abs_pair_sub_le_right : |β.pair y x - β.pair y x'| ≤ ‖y‖ * dist x x' :=
  (β.abs_pair_sub_le_norm_mul_pairingDist y x x').trans
    (mul_le_mul_of_nonneg_left (β.pairingDist_le_dist x x') (EuclideanCone.norm_nonneg y))

theorem abs_pair_sub_le_left : |β.pair y x - β.pair y' x| ≤ ‖x‖ * dist y y' := by
  simpa [pair] using (β.onSample Ω).abs_pair_sub_le y y' x x

theorem pair_le_pair_add : β.pair x y ≤ β.pair y x + ‖x‖ ^ 2 / 2 := by
  have := (abs_sub_le_iff.1 (β.abs_pair_sub_le_norm_mul_pairingDist y x y)).2
  rw [pair_self] at this
  linarith [β.dis_sq_eq_norm_sq_add_sub_pair x y, sq_nonneg (‖y‖ - β.dis x y)]

theorem le_pair_coneAdd {u x : P.Point Ω} (h : β.pair u x ≤ ⟪u, x⟫) (y : P.Point Ω) :
    β.pair y x + ⟪y, u⟫ ≤ β.pair y (x ∔ u) := by
  simpa [pair, EuclideanCone.inner_comm u y] using
    (β.onSample Ω).pair_add_inner_le_pair_coneAdd_of_pair_le y (w := u) (x := x) (by rwa [one_mul])

class IsLocal : Prop where
  nonpos : ∀ {Ω α α' : Type} [Finite Ω] [Nonempty Ω] {Z : Ω → α} {W : Ω → α'}, IsFrame Z W →
    ∀ x, β.pair (P.info Z) x + β.pair (P.noise W) x ≤ 0

instance : P.innerPairing.IsLocal := ⟨fun h x => by
  simpa [EuclideanCone.inner_comm x] using (P.isOpposite_info_infoSubWhole_for_noise h).inner_add_inner_nonpos x⟩

variable [β.IsLocal]

theorem pair_info_add_pair_noise {Z : Ω → α} {W : Ω → α'} (h : IsFrame Z W) (x) :
    β.pair (P.info Z) x + β.pair (P.noise W) x ≤ 0 := IsLocal.nonpos h x

private theorem whole_add_neg : β.pair (P.whole Ω) x + β.pair (P.neg Ω) x ≤ 0 := by
  simpa [noise] using β.pair_info_add_pair_noise (Z := fun x : Ω => x) (W := fun _ => ())
    ⟨fun x _ => ⟨x, rfl, rfl⟩, fun _ _ e _ => e⟩ x

@[simp] theorem whole_pair : β.pair (P.whole Ω) x = P.mass x := by
  linarith [β.whole_add_neg x, β.inner_le_pair (P.whole Ω) x, β.inner_le_pair (P.neg Ω) x,
    P.whole_inner x, P.neg_inner x]

@[simp] theorem neg_pair : β.pair (P.neg Ω) x = -P.mass x := by
  linarith [β.whole_add_neg x, β.whole_pair x, β.inner_le_pair (P.neg Ω) x, P.neg_inner x]

@[simp] theorem pair_coneAdd_smul_whole (a : ℝ≥0) :
    β.pair y (x ∔ a • P.whole Ω) = β.pair y x + a * P.mass y := by
  have h := β.le_pair_coneAdd (u := a • P.whole Ω) (x := x) (by simp [CatZeroCone.inner_smul_left]) y
  have h' := β.le_pair_coneAdd (u := a • P.neg Ω) (x := x ∔ a • P.whole Ω)
    (by rw [smul_pair, neg_pair, CatZeroCone.inner_smul_left, neg_inner]) y
  rw [Splits.coneAdd_coneAdd_eq_self ((P.isOpposite Ω).smul a) ((P.splits x).smul_pair a)] at h'
  simp only [EuclideanCone.inner_smul_right, inner_whole, inner_neg] at h h'
  linarith

@[simp] theorem pair_coneAdd_smul_neg (a : ℝ≥0) :
    β.pair y (x ∔ a • P.neg Ω) = β.pair y x - a * P.mass y := by
  have := β.pair_coneAdd_smul_whole y (x ∔ a • P.neg Ω) a
  rw [Splits.coneAdd_coneAdd_eq_self ((P.isOpposite Ω).symm.smul a)
    ((P.splits x).symm.smul_pair a)] at this
  linarith

@[simp] theorem pair_coneAdd_whole : β.pair y (x ∔ P.whole Ω) = β.pair y x + P.mass y := by
  simpa using β.pair_coneAdd_smul_whole y x 1

@[simp] theorem pair_coneAdd_neg : β.pair y (x ∔ P.neg Ω) = β.pair y x - P.mass y := by
  simpa using β.pair_coneAdd_smul_neg y x 1

@[simp] theorem pair_whole : β.pair y (P.whole Ω) = P.mass y := by
  simpa using β.pair_coneAdd_whole y 0

@[simp] theorem pair_neg : β.pair y (P.neg Ω) = -P.mass y := by
  simpa using β.pair_coneAdd_neg y 0

theorem pair_noise (Z : Ω → α) : β.pair y (P.noise Z) = β.pair y (P.info Z) - P.mass y :=
  β.pair_coneAdd_neg ..

end Pairing

end Points

namespace Model

variable (M : Model) {p : ℕ} {δ δ' c c' : ℝ} {s : Finset ℕ}

theorem atDepth_of_not (v : M.Place p) (h : ¬(p.Prime ∧ 0 < δ)) : M.atDepth v δ = M.innerPairing :=
  dif_neg h

theorem pairing_pair_smul (hp : p.Prime) (v : M.Place p) (h : 0 < δ) (y x : M.Point Ω) :
    (M.pairing v).pair y (δ.toNNReal • x) = δ * (M.atDepth v δ).pair y x := by
  rw [M.atDepth_pair hp v h, mul_div_cancel₀ _ h.ne']

theorem pair_smul (v : M.Place p) (δ : ℝ) (a : ℝ≥0) (y x : M.Point Ω) :
    (M.atDepth v δ).pair y (a • x) = a * (M.atDepth v (a * δ)).pair y x := by
  obtain rfl | pos := eq_zero_or_pos a
  · simp [EuclideanCone.zero_smul]
  have pos' : (0 : ℝ) < a := pos
  by_cases h : p.Prime ∧ 0 < δ
  · rw [M.atDepth_pair h.1 v h.2, M.atDepth_pair h.1 v (mul_pos pos' h.2), smul_smul,
      toNNReal_mul pos'.le, toNNReal_coe, mul_comm _ a]
    field_simp
  · rw [M.atDepth_of_not v h, M.atDepth_of_not v (by rwa [mul_pos_iff_of_pos_left pos'])]
    simp [EuclideanCone.inner_smul_right]

theorem atDepth_dis_smul (v : M.Place p) (δ : ℝ) (a : ℝ≥0) (x x' : M.Point Ω) :
    (M.atDepth v δ).dis (a • x) (a • x') = a * (M.atDepth v (a * δ)).dis x x' := by
  refine (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg a.2 (sqrt_nonneg _))).1 ?_
  change (M.atDepth v δ).dis _ _ ^ 2 = (a * (M.atDepth v _).dis _ _) ^ 2
  simp only [mul_pow, Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, pair_smul, Points.Pairing.smul_pair,
    EuclideanCone.norm_smul]
  ring

theorem pair_anti (v : M.Place p) (pos : 0 < δ) (le : δ ≤ δ') (y x : M.Point Ω) :
    (M.atDepth v δ').pair y x ≤ (M.atDepth v δ).pair y x := by
  have pos' := pos.trans_le le
  by_cases hp : p.Prime
  · have := M.pair_smul_le hp v y (δ.toNNReal • x) (a := (δ' / δ).toNNReal)
      (by simpa using (one_le_div pos).2 le)
    rw [smul_smul, ← toNNReal_mul (by positivity), div_mul_cancel₀ _ pos.ne',
      M.pairing_pair_smul hp v pos, M.pairing_pair_smul hp v pos', coe_toNNReal _ (by positivity),
      ← mul_assoc, div_mul_cancel₀ _ pos.ne'] at this
    exact le_of_mul_le_mul_left this pos'
  · rw [M.atDepth_of_not v fun h => hp h.1, M.atDepth_of_not v fun h => hp h.1]

theorem atDepth_dis_mono (v : M.Place p) (pos : 0 < δ) (le : δ ≤ δ') (x x' : M.Point Ω) :
    (M.atDepth v δ).dis x x' ≤ (M.atDepth v δ').dis x x' :=
  sqrt_le_sqrt (by linarith [M.pair_anti v pos le x x'])

theorem swap (v : M.Place p) {θ : ℝ} (hθ : 0 < θ) (pos : 0 < δ') (le : δ' ≤ θ * δ) (x y : M.Point Ω) :
    (M.atDepth v δ).pair x y ≤ (M.atDepth v δ').pair y x + θ * ‖x‖ ^ 2 / 2 := by
  lift θ to ℝ≥0 using hθ.le
  have := (M.atDepth v δ).pair_le_pair_add y (θ • x)
  rw [Points.Pairing.smul_pair, pair_smul, EuclideanCone.norm_smul] at this
  grw [← M.pair_anti v pos le]
  exact le_of_mul_le_mul_left (by linarith) hθ

private theorem exists_of_gradient {f : M.Point Ω → ℝ} {x η : M.Point Ω} {A : ℝ} (pos : 0 < A)
    (bound : f η ≤ A * (‖η‖ * ‖x‖)) (self : f x = A * ‖x‖ ^ 2) (top : ‖η‖ ^ 2 ≤ f η)
    (test : ∀ {y c}, M.HeightLE y c → f y ≤ ⟪y, η⟫ + c) :
    ∃ r : M.Point Ω, (∀ {c}, M.HeightLE x c → A * dist r x ^ 2 ≤ 2 * c) ∧
      ∀ {y c}, M.HeightLE y c → f y ≤ A * ⟪y, r⟫ + c := by
  lift A to ℝ≥0 using pos.le
  obtain ⟨r, rfl⟩ : ∃ r, η = A • r := ⟨A⁻¹ • η, (smul_inv_smul₀ (mod_cast pos.ne') η).symm⟩
  simp only [EuclideanCone.inner_smul_right, EuclideanCone.norm_smul] at bound top test
  refine ⟨r, fun h => ?_, test⟩
  have : ‖r‖ ^ 2 ≤ ‖r‖ * ‖x‖ := le_of_mul_le_mul_left (by linarith) (pow_pos pos 2)
  have : ‖r‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖r‖ - ‖x‖)]
  rw [dist_comm, dist_sq_eq]
  nlinarith [test h]

private theorem exists_inner (v : M.Place p) (δ : ℝ) (x : M.Point Ω) : ∃ r : M.Point Ω,
    (M.HeightLE x 0 → r = x) ∧ ∀ {u}, M.HeightLE u 0 → (M.atDepth v δ).pair u x ≤ ⟪u, r⟫ := by
  classical
  by_cases h : p.Prime ∧ 0 < δ
  swap
  · exact ⟨x, fun _ => rfl, fun _ => by simp [M.atDepth_of_not v h]⟩
  let z (q) (w : M.Place q) : M.Point Ω :=
    if (⟨q, w⟩ : Σ q, M.Place q) = ⟨p, v⟩ then δ.toNNReal • x else 0
  have hs : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by simpa using h.1
  have pos : 0 < log p * δ / Fintype.card (M.Place p) := by
    have : 0 < log p := log_pos (mod_cast h.1.one_lt)
    have := h.2
    positivity
  have eq (y) : ∑ q ∈ ({p} : Finset ℕ), log q * 𝔼 w, (M.pairing w).pair y (z q w) =
      log p * δ / Fintype.card (M.Place p) * (M.atDepth v δ).pair y x := by
    rw [sum_singleton, Fintype.expect_eq_sum_div_card, Fintype.sum_eq_single v fun w ne => by simp [z, ne]]
    simp only [z, if_true, M.pairing_pair_smul h.1 v h.2]
    ring
  obtain ⟨r, near, test⟩ := exists_of_gradient M (x := x) (η := M.gradient {p} z)
    (f := fun y => log p * δ / Fintype.card (M.Place p) * (M.atDepth v δ).pair y x) pos
    (by grw [Points.Pairing.pair_le]) (by simp)
    (by simpa only [eq, sub_nonneg] using M.height_nonneg (M.height_gradient hs z))
    fun hy => by simpa only [eq] using M.le_inner_gradient hs z hy
  refine ⟨r, fun hx => ?_, fun hu => le_of_mul_le_mul_left (by simpa using test hu) pos⟩
  simpa using nonpos_of_mul_nonpos_right ((near hx).trans_eq (mul_zero 2)) pos

theorem pair_eq_inner (v : M.Place p) (δ : ℝ) {y x : M.Point Ω} (hy : M.HeightLE y 0)
    (hx : M.HeightLE x 0) : (M.atDepth v δ).pair y x = ⟪y, x⟫ := by
  obtain ⟨r, eq, le⟩ := exists_inner M v δ x
  exact le_antisymm ((le hy).trans (by rw [eq hx])) (Points.Pairing.inner_le_pair ..)

theorem pair_add_pair_nonpos (v : M.Place p) (δ : ℝ) {u u' : M.Point Ω} (hu : M.HeightLE u 0)
    (hu' : M.HeightLE u' 0) (h : IsOpposite u u') (x : M.Point Ω) :
    (M.atDepth v δ).pair u x + (M.atDepth v δ).pair u' x ≤ 0 := by
  obtain ⟨r, -, le⟩ := exists_inner M v δ x
  grw [le hu, le hu', EuclideanCone.inner_comm u, EuclideanCone.inner_comm u', h.inner_add_inner_nonpos]

instance (v : M.Place p) (δ : ℝ) : (M.atDepth v δ).IsLocal :=
  ⟨fun h => M.pair_add_pair_nonpos v δ (M.height_info _) (M.noise_heightLE_infoSubWhole _) (M.isOpposite_info_infoSubWhole_for_noise h)⟩

theorem le_pair_coneAdd (v : M.Place p) (δ : ℝ) {x u : M.Point Ω} (hx : M.HeightLE x 0)
    (hu : M.HeightLE u 0) (y : M.Point Ω) :
    (M.atDepth v δ).pair y x + ⟪y, u⟫ ≤ (M.atDepth v δ).pair y (x ∔ u) :=
  Points.Pairing.le_pair_coneAdd _ (M.pair_eq_inner v δ hu hx).le y

theorem liouville (hs : ∀ p ∈ s, p.Prime) (pos : 0 < δ) {y x : M.Point Ω} (hy : M.HeightLE y c)
    (hx : M.HeightLE x c') :
    δ * ∑ p ∈ s, log p * (𝔼 v : M.Place p, (M.atDepth v δ).pair y x - ⟪y, x⟫) ≤
      c + ‖y‖ * √(2 * (δ * ∑ p ∈ s, log p) * c') := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa using M.height_nonneg hy
  have hA : 0 < δ * ∑ p ∈ s, log p :=
    mul_pos pos (sum_pos (fun p hp => log_pos (mod_cast (hs p hp).one_lt)) ne)
  have eq (y) : ∑ p ∈ s, log p * 𝔼 v : M.Place p, (M.pairing v).pair y (δ.toNNReal • x) =
      δ * ∑ p ∈ s, log p * 𝔼 v : M.Place p, (M.atDepth v δ).pair y x := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [M.pairing_pair_smul (hs p hp) _ pos, ← mul_expect]
    ring
  obtain ⟨r, near, test⟩ := exists_of_gradient M (x := x) (η := M.gradient s fun _ _ => δ.toNNReal • x)
    (f := fun y => δ * ∑ p ∈ s, log p * 𝔼 v : M.Place p, (M.atDepth v δ).pair y x) hA
    (by
      rw [mul_assoc, sum_mul]
      gcongr
      exact expect_le univ_nonempty fun _ _ => Points.Pairing.pair_le ..)
    (by simp [mul_assoc, sum_mul])
    (by simpa only [eq, sub_nonneg] using M.height_nonneg (M.height_gradient hs fun _ _ => δ.toNNReal • x))
    fun hy => by simpa only [eq] using M.le_inner_gradient hs (fun _ _ => δ.toNNReal • x) hy
  have : (δ * ∑ p ∈ s, log p) * dist r x ≤ √(2 * (δ * ∑ p ∈ s, log p) * c') :=
    le_sqrt_of_sq_le (by nlinarith [near hx])
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith [test hy, mul_le_mul_of_nonneg_left (inner_sub_inner_le y r x) hA.le,
    mul_le_mul_of_nonneg_left this (EuclideanCone.norm_nonneg y)]

theorem sum_log_le_of_le_pair (hs : ∀ p ∈ s, p.Prime) (pos : 0 < δ) {y x : M.Point Ω}
    (hy : M.HeightLE y c) (hx : M.HeightLE x c') {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p ∈ s, ⟪y, x⟫ + ε ≤ 𝔼 v : M.Place p, (M.atDepth v δ).pair y x) :
    δ * ∑ p ∈ s, log p ≤ 2 * c / ε + 2 * c' * ‖y‖ ^ 2 / ε ^ 2 := by
  have := M.height_nonneg hx
  have le : (δ * ∑ p ∈ s, log p) * ε ≤ c + ‖y‖ * √(2 * (δ * ∑ p ∈ s, log p) * c') := by
    refine le_trans ?_ (M.liouville hs pos hy hx)
    rw [mul_assoc, sum_mul]
    gcongr with p hp
    linarith [h p hp]
  have hA : 0 ≤ δ * ∑ p ∈ s, log p := by positivity
  generalize δ * ∑ p ∈ s, log p = A at *
  rw [mul_right_comm, sqrt_mul' _ hA] at le
  have key := sq_nonneg (ε * √A - ‖y‖ * √(2 * c'))
  rw [sub_sq, mul_pow, mul_pow, sq_sqrt hA, sq_sqrt (by positivity)] at key
  field_simp
  linarith [mul_le_mul_of_nonneg_left le hε.le]

theorem eventually_pair_le (pos : 0 < δ) {y x : M.Point Ω} (hy : M.HeightLE y c)
    (hx : M.HeightLE x c') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, 𝔼 v : M.Place p, (M.atDepth v δ).pair y x ≤ ⟪y, x⟫ + ε := by
  filter_upwards [((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually_gt_atTop
    (2 * c / ε + 2 * c' * ‖y‖ ^ 2 / ε ^ 2)] with p large
  by_cases hp : p.Prime
  · by_contra! h
    refine large.not_ge ?_
    simpa using M.sum_log_le_of_le_pair (s := {p}) (by simpa) pos hy hx hε (by simpa using h.le)
  · simp [M.atDepth_of_not _ fun h => hp h.1, hε.le]

end Model

end FontaineMazurTheory.Traces
