import Gln.Reciprocity.FontaineMazur.Traces.Growth.EveryPrime
import Gln.Reciprocity.FontaineMazur.Traces.Growth.RankModuloPrimes
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Local

noncomputable section

open Real Filter NumberField PadicInt Finset CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators NNReal

namespace FontaineMazurTheory.Traces.Growth.FrobeniusIntegralMatrices

variable {R : Rep} {E : Type} [Field E] [NumberField E] {ι : 𝓞 E →+* ℤ_[R.ℓ]} {ex : Set ℕ}
  (G : FrobeniusIntegralMatrices ι) {L s n u v x i j : ℝ} (S : System ι ex R.r L s)

theorem left_eq_sum {q : ℕ} (good : R.Good q) {g : R.Γ} (conj : IsConj (R.frob q) g) {n : ℕ}
    (w : R.Sample n) : R.left n (g ^ (Fintype.card R.Copy * R.r)) w =
      ∑ h ∈ range R.r, toZModPow n (ι (-(G.M q ^ Fintype.card R.Copy).charpoly.coeff h)) •
        R.left n (g ^ (Fintype.card R.Copy * h)) w := by
  have eq (j : ℕ) : (R.ρ (g ^ j)).charpoly = (G.M q ^ j).charpoly.map ι := by
    obtain ⟨c, rfl⟩ := isConj_iff.1 conj
    rw [conj_pow, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, G.charpoly good]
  have zero := (R.ρ (g ^ Fintype.card R.Copy)).aeval_self_charpoly
  have top := (R.ρ (g ^ Fintype.card R.Copy)).charpoly_monic.coeff_natDegree
  simp only [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← map_pow R.ρ, ← pow_mul] at zero top
  have := R.sum_smul_leftAut (fun _ _ => by simp [pow_mul]) zero w
  rw [sum_range_succ, top, map_one, one_smul] at this
  simpa only [eq, Polynomial.coeff_map, map_neg, neg_smul, sum_neg_distrib, R.left_apply,
    R.leftAut_apply] using eq_neg_of_add_eq_zero_right this

def chain (x v i : ℝ) : S.M.Point (R.Sample S.n) := S.B (x + i) (G.κ * i + v)

section

variable (size : G.κ * n + u ≤ L)
include size

theorem mem_Icc (h : 0 ≤ v ∧ v ≤ u ∧ 0 ≤ i ∧ i ≤ n) : G.κ * i + v ∈ Set.Icc 0 L :=
  ⟨add_nonneg (mul_nonneg G.κ_nonneg h.2.2.1) h.1,
    (add_le_add (mul_le_mul_of_nonneg_left h.2.2.2 G.κ_nonneg) h.2.1).trans size⟩

theorem isBox_chain (x v i : ℝ) (h : 0 ≤ x ∧ 0 ≤ v ∧ v ≤ u ∧ 0 ≤ i ∧ i ≤ n := by and_intros <;> linarith) :
    S.M.IsBox S.θ (G.chain S x v i) := S.isBox (add_nonneg h.1 h.2.2.2.1) (G.mem_Icc size h.2)

theorem below_chain (x v v' i j : ℝ)
    (h : 0 ≤ x ∧ 0 ≤ v ∧ v ≤ v' ∧ v' ≤ u ∧ 0 ≤ i ∧ i ≤ j ∧ j ≤ n := by and_intros <;> linarith) :
    S.M.Below S.θ id (G.chain S x v i) (G.chain S x v' j) := by
  obtain ⟨hx, hv, le, hv', hi, le', hj⟩ := h
  have := G.κ_nonneg
  exact S.below (by positivity) (by linarith) (by positivity) (by gcongr)
    (G.mem_Icc size ⟨hv.trans le, hv', hi.trans le', hj⟩).2 ((G.bounded ex _).mono le_rfl (by linarith))

theorem areRanks (hu : 0 ≤ u) (l : ℕ) :
    AreRanks R.Good n (42 * s) (fun (x : ℝ≥0) i j => S.M.rel (G.chain S x u i) (G.chain S x 0 j))
      fun x q i j => 𝔼 v : S.M.Place q, (S.M.atDepth v (exp (x + n))).rel
        (G.chain S (x + l * log q) u i) (G.chain S (x + l * log q) 0 j) where
  nonneg := by linarith [S.s_nonneg]
  anti x i i' j j' _ _ _ _ _ := by
    have := x.coe_nonneg
    linarith [S.small, Points.rel_mono_left (G.isBox_chain S size x u i) (G.isBox_chain S size x u i')
      (G.isBox_chain S size x 0 j) (G.below_chain S size x u u i i'),
      Points.rel_anti_right (G.isBox_chain S size x u i) (G.isBox_chain S size x 0 j)
        (G.isBox_chain S size x 0 j') (G.below_chain S size x 0 0 j j')]
  rankMod_le x q i j :=
    ⟨⟨x + l * log q, by positivity⟩, expect_le univ_nonempty fun _ _ => Points.Pairing.rel_le_rel ..⟩
  exchange x q i i' j j' _ _ _ _ _ := by
    have : 0 ≤ x + l * log q := by positivity
    generalize x + l * log q = y at this
    rw [← Fintype.expect_const (ι := S.M.Place q) (42 * s)]
    simp only [← expect_add_distrib]
    refine expect_le_expect fun v _ => (Points.Pairing.exchange _ (G.isBox_chain S size y u i)
      (G.isBox_chain S size y u i') (G.isBox_chain S size y 0 j) (G.isBox_chain S size y 0 j')
      (G.below_chain S size y u u i i') ((G.below_chain S size y 0 0 j j').atPlace _)).trans ?_
    linarith [S.small, S.s_nonneg]
  general x i j _ _ _ := by
    have := S.s_nonneg
    obtain ⟨e, card, he⟩ := S.general (x := x + i) (x' := x + j) (G.κ * i + u) (G.κ * j + 0)
      (by positivity) (by linarith)
    refine ⟨e, card.trans (exp_le_exp.2 (by linarith)), fun q good out => ?_⟩
    simp only [chain, add_right_comm _ (l * log q)]
    linarith [he (d := x + n) l good out (by linarith)]

theorem rel_self_le (hu : 0 ≤ u) (hx : 0 ≤ x) (hi : 0 ≤ i) (le : i ≤ n) :
    S.M.rel (G.chain S x u i) (G.chain S x 0 i) ≤ R.dim * degree E * u + 23 * s := by
  have := Points.rel_le_of_below (G.isBox_chain S size x 0 i) (G.isBox_chain S size x u i)
    (G.below_chain S size x 0 u i i)
  have mass := S.mass (add_nonneg hx hi) (G.mem_Icc size ⟨hu, le_rfl, hi, le⟩)
    (G.mem_Icc size ⟨le_rfl, hu, hi, le⟩)
  rw [← chain, ← chain] at mass
  rw [Points.rel] at this ⊢
  linarith [S.small, EuclideanCone.inner_comm (G.chain S x u i) (G.chain S x 0 i)]

theorem expect_rel_le {q : ℕ} {d : ℝ} (good : R.Good q)
    (deficient : RootsLE (G.M q).charpoly (exp (G.κ * log q - u))) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hd : d ≤ x) (hi : 0 ≤ i) (long : i + (Fintype.card R.Copy * R.r : ℕ) * log q ≤ j) (hj : j ≤ n) :
    𝔼 v : S.M.Place q, (S.M.atDepth v (exp d)).rel (G.chain S x u i) (G.chain S x 0 j) ≤
      (132 * (R.r + 1) + 21) * s := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ h, (Fintype.card R.Copy * h : ℕ) * log q = t h := ⟨_, fun _ => rfl⟩
  have t_nonneg (h) : 0 ≤ t h := by rw [← ht]; positivity
  have := t_nonneg R.r
  rw [ht] at long
  have le : S.θ ≤ 2 * S.θ + 2 * S.θ := by linarith [S.nonneg]
  have each (v : S.M.Place q) := (S.M.atDepth v (exp d)).rel_le_of_relation (r := R.r)
    (F := fun h => R.left S.n (S.M.φ q v ^ (Fintype.card R.Copy * h)))
    (c := fun h w => toZModPow S.n (ι (-(G.M q ^ Fintype.card R.Copy).charpoly.coeff h)) • w)
    (y := fun h => S.B (x + (i + t h)) (G.κ * (i + t R.r) + 0))
    (y₀ := S.B (x + i) (G.κ * (i + t R.r) + 0)) S.pos (G.left_eq_sum good (S.M.isConj good v))
    ((G.isBox_chain S size x u i).mono le) ((G.isBox_chain S size x 0 (i + t R.r)).mono le) fun h lt => by
      have := t_nonneg h
      have : t h ≤ t R.r := by rw [← ht, ← ht]; gcongr
      refine (G.below_chain S size x u u i (i + t h)).trans (S.below_smul (by positivity)
        (G.mem_Icc size (by and_intros <;> linarith)) (G.mem_Icc size (by and_intros <;> linarith))
        ((houseLE_coeff (rootsLE_pow deficient _) h).neg.mono ?_))
      have : u ≤ ((R.r - h) * Fintype.card R.Copy : ℕ) * u :=
        le_mul_of_one_le_left hu (Nat.one_le_cast.2 (Nat.mul_pos (by omega) Fintype.card_pos))
      simp only [← ht, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub lt.le] at this ⊢
      linarith
  refine (expect_le_expect fun v _ => ((S.M.atDepth v (exp d)).rel_anti_right
    (G.isBox_chain S size x u i) (G.isBox_chain S size x 0 (i + t R.r)) (G.isBox_chain S size x 0 j)
    ((G.below_chain S size x 0 0 (i + t R.r) j).atPlace _)).trans (add_le_add (each v) le_rfl)).trans ?_
  have sum := sum_le_sum (s := range (R.r + 1)) fun h _ => S.congruent (d := d) (G.κ * (i + t R.r) + 0)
    (Fintype.card R.Copy * h) (add_nonneg hx hi) good (by linarith)
  simp only [ht, add_assoc x] at sum
  have := S.pos
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sum_comm]
  grw [sum, ← S.small, sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith

end

theorem exists_range (h : IsModerate ι ex) : ∃ c > (0 : ℝ), ∀ ϑ ∈ Set.Ioc 0 G.κ, ∃ᶠ n : ℝ in atTop,
    ∃ (m : ℝ) (exceptions : Finset ℕ), c * n ≤ m ∧ #exceptions ≤ exp (3 * m) ∧ ∀ q, R.Good q →
      log q ≤ 16 * m → RootsLE (G.M q).charpoly (exp (G.κ * log q - ϑ * n)) → q ∈ exceptions := by
  obtain ⟨c, hc, system⟩ := h.exists_system R.r
  have k_pos := degree_pos E
  obtain ⟨M, one, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) = 16 * (Fintype.card R.Copy * R.r : ℕ) :=
    ⟨16 * _, Nat.mul_pos (by simp) (Nat.mul_pos Fintype.card_pos R.r_pos), Nat.cast_mul ..⟩
  obtain ⟨T, hT⟩ := exists_nat_ge (R.dim * degree E * (4 * (degree E + 2)) * (2 * M))
  have cell : 0 < ((M : ℝ) ^ T)⁻¹ := by positivity
  refine ⟨_, cell, fun ϑ ⟨pos, le⟩ => ?_⟩
  have κ_pos := pos.trans_le le
  have size : Tendsto (fun n => 2 * G.κ * n) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  have small (C) {ε} (hε : 0 < ε) : ∀ᶠ n in atTop, C * (2 * G.κ * n) ^ c ≤ ε * n :=
    (size.eventually (eventually_rpow_le (ε := ε / (2 * G.κ)) hc.2 C (by positivity))).mono
      fun n hn => hn.trans_eq (by field_simp)
  refine (G.frequently_large (κ := G.κ - ϑ / 2) (by linarith) (by linarith)).mp ?_
  filter_upwards [size.eventually system, size.eventually_ge_atTop 1, size.eventually_ge_atTop (R.r : ℝ),
    eventually_gt_atTop 0, small 84 cell, (tendsto_id.const_mul_atTop cell).eventually_ge_atTop (2 * log M),
    small (4 * (126 * M + (132 * (R.r + 1) + 21))) (ε := ϑ / (4 * (degree E + 2))) (by positivity)]
    with n ⟨S⟩ one_le r_le n_pos s_le log_le s_le' ⟨q₀, j, good₀, eq, large⟩
  generalize (2 * G.κ * n) ^ c = s at S s_le s_le'
  obtain ⟨w, w_pos, hw, s_le'⟩ : ∃ w, 0 < w ∧ ϑ * n = 4 * (degree E + 2) * w ∧
    4 * (126 * M + (132 * (R.r + 1) + 21)) * s ≤ w := ⟨_, by positivity, by field_simp, s_le'⟩
  have s_nonneg := S.s_nonneg
  have s_small : 100 * s ≤ w := by linarith [show 0 ≤ (126 * M + 132 * R.r : ℝ) * s by positivity]
  have hu : 0 ≤ ϑ * n := by positivity
  have fits : G.κ * n + ϑ * n ≤ 2 * G.κ * n := by linarith [mul_le_mul_of_nonneg_right le n_pos.le]
  have start : w ≤ S.M.rel (G.chain S 0 (ϑ * n) 0) (G.chain S 0 0 n) := le_of_not_ge fun low => by
    have := mul_pos k_pos w_pos
    have near := S.nearFraction (u := w) j good₀ (G.mem_Icc fits ⟨hu, le_rfl, le_rfl, n_pos.le⟩)
      (G.mem_Icc fits ⟨le_rfl, hu, n_pos.le, le_rfl⟩) ⟨w_pos.le, by linarith⟩
      (by simpa only [chain, zero_add, eq] using low)
    rw [← G.trace good₀] at near
    exact large ((near.houseLE ((G.houseLE good₀ j).mono (by rw [eq]; linarith)) one_le (by linarith)
      (by linarith)).mono (by linarith [mul_le_mul_of_nonneg_left s_small k_pos.le]))
  obtain ⟨l, hl⟩ := exists_nat_ge (2 * n)
  obtain ⟨x, i, m, e, le_m, hi, hj, card, he⟩ := (G.areRanks S fits hu l).exists_persists (T := T)
    (x₀ := 0) (η := w / (2 * M)) n_pos.le (by positivity) one start fun x i hi le => by
      grw [G.rel_self_le S fits hu x.coe_nonneg hi le, ← hT, hw, mul_assoc _ (2 * M : ℝ),
        mul_div_cancel₀ _ (by positivity)]
      linarith
  rw [div_eq_inv_mul] at le_m
  refine ⟨m, e, le_m, card.trans ?_, fun q good range deficient => by_contra fun out => ?_⟩
  · rw [← exp_log (x := M) (by positivity), ← exp_add, exp_le_exp]
    dsimp only [id] at log_le
    linarith
  have := (he q good out).trans (G.expect_rel_le S fits good deficient hu (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left (half_le_log good) l.cast_nonneg]) hi
    (by grw [hM, range]; linarith) hj)
  linarith [show M * (w / (2 * M)) = w / 2 by field_simp]

theorem frequently_ncard_good_rootsLE_le_exp (h : IsModerate ι ex) (κ_pos : 0 < G.κ) {ϑ : ℝ} (pos : 0 < ϑ) :
    ∃ᶠ n : ℝ in atTop, ({p : ℕ | R.Good p ∧ p ≤ exp n ∧
      RootsLE (G.M p).charpoly ((p : ℝ) ^ (G.κ - ϑ))}.ncard : ℝ) ≤ exp (n / 4) := by
  obtain ⟨c, c_pos, range⟩ := G.exists_range h
  refine frequently_atTop.2 fun n₀ => ?_
  obtain ⟨n, ⟨m, e, le_m, card, he⟩, large⟩ :=
    ((range (min (ϑ * c) G.κ) ⟨by positivity, min_le_right ..⟩).and_eventually
      ((tendsto_id.const_mul_atTop c_pos).eventually_ge_atTop (max n₀ 1))).exists
  obtain ⟨ge, one⟩ : n₀ ≤ c * n ∧ 1 ≤ c * n := max_le_iff.1 large
  have : 0 ≤ n := nonneg_of_mul_nonneg_right (by linarith) c_pos
  refine ⟨16 * m, by linarith, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard
    (t := ↑(e ∪ Ioc 0 ⌊exp m⌋₊)) ?_ (finite_toSet _))) ?_⟩
  · rintro q ⟨good, le, deficient⟩
    have q_pos : (0 : ℝ) < q := mod_cast good.1.pos
    obtain low | high := le_total (log q) m
    · exact mem_union_right _ (mem_Ioc.2 ⟨good.1.pos, Nat.le_floor ((log_le_iff_le_exp q_pos).1 low)⟩)
    refine mem_union_left _ (he q good ((log_le_iff_le_exp q_pos).2 le)
      fun σ α root => (deficient σ α root).trans ?_)
    grw [rpow_def_of_pos q_pos, exp_le_exp, min_le_left]
    linarith [mul_le_mul_of_nonneg_left (le_m.trans high) pos.le]
  · grw [Set.ncard_coe_finset, card_union_le, Nat.cast_add, card, Nat.card_Ioc, Nat.sub_zero,
      Nat.floor_le (exp_nonneg m), show 16 * m / 4 = 3 * m + m by ring, exp_add]
    exact add_le_mul (by linarith [add_one_le_exp (3 * m)]) (by linarith [add_one_le_exp m])

end FontaineMazurTheory.Traces.Growth.FrobeniusIntegralMatrices
