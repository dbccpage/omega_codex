import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.DescentAtPlaces

noncomputable section

open Real Finset Filter Topology NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes FontaineMazurTheory.Fine.Descent
open scoped BigOperators

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ}

theorem eventually_exists_top {g : ℕ} (two : 2 ≤ g) {Q : ℕ → Prop} (hQ : ∀ᶠ H in atTop, Q H) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ K H, 0 < K ∧ Q H ∧ H * H ≤ sizes g (K + 1) ∧ X ≤ 2 ^ H ∧
      a * (((2 * sizes g (K + 1) : ℕ) : ℝ) + 2) ^ m ≤ X := by
  obtain ⟨e, eq⟩ : ∃ e : ℕ, ∀ k, sizes g (k + 1) = sizes g k ^ e := ⟨_, fun _ => sizes_succ⟩
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (2 * e * m) one_lt_two).const_mul (a * 4 ^ m)
  rw [mul_zero] at lim
  obtain ⟨H₀, h⟩ := eventually_atTop.1 (hQ.and ((eventually_gt_atTop (sizes g 1)).and (lim.eventually_le_const one_half_pos)))
  filter_upwards [eventually_ge_atTop (2 ^ H₀), eventually_ge_atTop 1] with X large one
  obtain ⟨n, low, high⟩ := exists_nat_pow_near one one_lt_two
  obtain ⟨q, gt, small⟩ := h (n + 1) ((pow_le_pow_iff_right₀ one_lt_two).1 (large.trans high.le))
  obtain ⟨K, lt, le⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => (n + 1) ^ 2 ≤ sizes g (k + 1))
    (by simp only [zero_add]; nlinarith) ⟨(n + 1) ^ 2, (Nat.le_succ _).trans <|
      Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans (mul_le_sizes two))⟩
  refine ⟨K + 1, n + 1, K.succ_pos, q, by rwa [← sq], high.le, ?_⟩
  have : 2 * sizes g (K + 1 + 1) + 2 ≤ 4 * (n + 1) ^ (2 * e) := by
    have := Nat.pow_le_pow_left (not_le.1 lt).le e
    rw [← eq, ← pow_mul] at this
    linarith [le_sizes (k := K + 1 + 1) two]
  have : ((2 * sizes g (K + 1 + 1) : ℕ) : ℝ) + 2 ≤ 4 * (n + 1 : ℕ) ^ (2 * e) := mod_cast this
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ (2 : ℝ)] at small
  grw [this, mul_pow, ← pow_mul]; linarith

namespace Member

variable (T : Member B W) (ι : InfinitePlace B.E) (t : ℕ)

theorem eventually_lengthUnit_le (r D : ℕ) {ϱ η : ℝ} (hϱ : 0 < ϱ) (pos : 0 < η) : ∀ᶠ H : ℕ in atTop, ∀ {L X}, H * H ≤ L →
    X ≤ 2 ^ H → r * H + D ≤ L ∧ ‖T.lengthUnit L X‖ * 2 ^ r * ϱ ^ (r * H + D) ≤ η := by
  have top := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  filter_upwards [eventually_gt_atTop (r + D), top.eventually_ge_atTop (2 ^ T.w * ϱ ^ r * 2),
    top.eventually_ge_atTop (2 ^ r * ϱ ^ D / η)] with H large a b L X le hX
  refine ⟨by nlinarith, ?_⟩
  have root : √X ≤ 2 ^ H := (sqrt_le_left (by positivity)).2 (hX.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero))
  have : (2 ^ H) ^ T.w * ϱ ^ (r * H) * (2 ^ r * ϱ ^ D / η) ≤ 2 ^ L := by
    grw [b, pow_right_comm, pow_mul, ← mul_pow, ← mul_pow, a, ← pow_mul]; exact pow_le_pow_right₀ one_le_two le
  rw [lengthUnit, norm_smul, norm_of_nonneg (by positivity)]
  grw [B.norm_div_radix_pow_le, norm_one, root, ← this, pow_add]
  apply le_of_eq; field_simp

theorem most_places_boxes_congruent : ∀ᶠ C in atTop, ∀ {S q L δ X} {H D : ℕ}, T.Roomy C S q L δ X → X ≤ 2 ^ H → D ≤ L → 0 < L →
    Mostly (L : ℝ)⁻¹ fun v : S.Place q => ∀ t ∈ Iic L, ∑ j ∈ Icc H D, 2 * (S.atDepth v δ).dis
      (T.reader.box S t (2 * L) 1 (q ^ H * X) (S.frob v ^ H)) (T.reader.box S t (2 * L) 1 (q ^ j * X) (S.frob v ^ j)) ≤ tiny (L ^ 3) := by
  obtain ⟨e, -, eq⟩ := tiny_eq
  obtain ⟨C, congruent⟩ := T.reader.box_congruent W
  filter_upwards [eventually_ge_atTop ((3 * e + 3 + 1) * C)] with C' le S q L δ X H D h hX hD L0
  have h := h.mono le
  have big := h.pow_le le_rfl
  obtain ⟨N, hN⟩ : ∃ N : ℝ, 2 * L + 2 = N := ⟨_, rfl⟩
  have L1 : (1 : ℝ) ≤ L := mod_cast L0
  have N2 : 2 ≤ N := by linarith
  have NΛ : N ≤ N ^ (3 * e + 3) := le_self_pow₀ (by linarith) (by omega)
  push_cast [hN, pow_mul] at big
  have X0 := h.pos'
  have far : X ≤ q ^ H := hX.trans (by gcongr; exact mod_cast h.prime.two_le)
  refine (mostly_forall (ε := fun _ => (N * N)⁻¹) fun t ht => mostly_le (by rw [eq]; positivity)
    (fun v => sum_nonneg fun _ _ => mul_nonneg zero_le_two (Points.Pairing.inducedDist_nonneg ..)) ?_).mono ?_
  · rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ (2 * (N ^ (3 * e + 3))⁻¹) fun j hj => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hj).1
      simp only [← mul_expect, pow_add _ j H, mul_assoc]
      refine mul_le_mul_of_nonneg_left (congruent S (by linarith [mem_Iic.1 ht]) h.level (by push_cast; linarith) one_pos
        ((pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) C).trans
          (big.trans (le_mul_of_one_le_left X0.le (one_le_pow₀ h.one_le)))) h.pos ?_ h.prime h.good j _) zero_le_two
      have := log_nonneg (x := N ^ (3 * e + 3)) (by linarith)
      push_cast [hN, one_mul]
      refine mul_le_mul (h.le.trans far) (big.trans' ?_) (by positivity) (by positivity)
      gcongr
      rw [pow_succ _ (3 * e + 3)]; nlinarith [log_le_self (x := N ^ (3 * e + 3)) (by positivity)]
    · have card : (#(Icc H D) : ℝ) * 2 ≤ N := by rw [← hN, Nat.card_Icc]; norm_cast; omega
      have : (N ^ (3 * e))⁻¹ ≤ tiny (L ^ 3) := by rw [eq, Nat.cast_pow, ← pow_mul]; gcongr; linarith
      grw [nsmul_eq_mul, ← mul_assoc, card, ← this, pow_add]
      apply le_of_eq; field_simp
  · rw [sum_const, Nat.card_Iic, nsmul_eq_mul]; push_cast; field_simp; nlinarith

def markBound : ℝ := T.slopeBound * B.modulus (‖B.radix ^ t‖ * B.radius)

theorem markBound_nonneg : 0 ≤ T.markBound t := mul_nonneg T.slopeBound_pos.le (B.modulus_nonneg _)

variable {t} in
theorem dist_fineMark_le {S : W.Stage} {L n X γ} {Y : Box S.toPoints (T.Reg (2 * L))} (h : Y.IsBoxAtFrequencyAndSheet T.reader t X γ) (hX : Beyond W X)
    (le : t ≤ n) (le' : n ≤ 2 * L) (hL : t ≤ L) (ω : 𝓞 B.E) : dist (fineMark T.reader ι T.w T.trace S t n X γ)
      (Y.pt (displace (B.levelChange₃ T.M n (2 * L)).toAddMonoidHom (T.seedShift L t (algebraMap _ B.Adic ω • T.ρ γ⁻¹ T.vec)))) ≤
      ‖T.lengthUnit L X * B.emb ω - Pi.single ι 1‖ ^ (1 / 4 : ℝ) * T.markBound t := by
  rw [markBound, mul_left_comm, ← modulus_mul _ _ (norm_nonneg _), dist_comm]
  refine (T.isSloped_displace h hX le (fun _ => B.read_levelChange₃ le') _ ω).dist_le (T.isSloped_fineMark ι hX.pos) hX le fun z => ?_
  grw [emb_seed_div hL, ← mul_sub, ← mul_assoc, norm_mul₃_le, norm_neg, B.norm_seed_le]

theorem mostly_gap (r : ℕ) : ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ ∀ ε > (0 : ℝ), ε ≤ 1 → ∃ η > (0 : ℝ), ∀ᶠ g in atTop, ∃ θ > (0 : ℝ),
    ∀ {q : ℕ} {P}, q.Prime → q ∉ W.bad → (∀ φ, W.IsFrob q φ → IsWeil r (√q ^ T.w) P ∧ applyPoly (T.ρ φ⁻¹) T.vec P = 0 ∧
      ‖(rootsAt (B.embedding ι) P).sum / (√q ^ T.w : ℝ) - r‖ ≤ η) →
    ∀ᶠ X in atTop, ∃ N, ∀ S : W.Stage, S.level ≤ T.kernel N → Mostly (15 * ε) fun v : S.Place q => (S.atDepth v (θ * X)).gap
      (fineMark T.reader ι T.w T.trace S t (2 * sizes g 1) X 1)
      (fineMark T.reader ι T.w T.trace S t (2 * sizes g 1) (q * X) (S.frob v)) ≤ f ε := by
  obtain ⟨c, hc, vectors⟩ := exists_areVectors (p := 1 / 4) ι (by norm_num) (by norm_num) T.vec r
  obtain ⟨C, descent, late⟩ := ((T.mostly_descent t (c := c + 2) (by positivity)).and T.most_places_boxes_congruent).exists
  obtain ⟨C₁, bounds⟩ := T.reader.box_bounds W
  have M0 := T.markBound_nonneg t
  refine ⟨fun ε => 2 * (ε * T.markBound t + √(2 * ε)) + √(4 * √(C₁ * t) * (c * ε * T.markBound t + ε) + ε), by fun_prop, by simp,
    fun ε hε ε1 => ?_⟩
  obtain ⟨η, hη, D, vectors⟩ := vectors ε hε ε1
  refine ⟨η, hη, ?_⟩
  filter_upwards [descent, eventually_forall_ge_atTop.2 (T.eventually_card t), eventually_ge_atTop (t + 100),
    eventually_forall_ge_atTop.2 ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε)] with g ⟨θ₀, hθ₀, descent⟩ card large small
  obtain ⟨θ, hθ, θ1, low⟩ : ∃ θ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ θ₀ := ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨θ, hθ, fun {q P} hq good weil => ?_⟩
  have two : 2 ≤ g := by omega
  have q1 : (1 : ℝ) ≤ q := mod_cast hq.one_le
  filter_upwards [eventually_beyond (W := W), eventually_exists_top two ((eventually_gt_atTop 0).and
    (T.eventually_lengthUnit_le r D (ϱ := √q ^ T.w) (by positivity) hη)) (a := θ⁻¹ * q ^ 2) (by positivity) C]
    with X hX ⟨K, H, K0, ⟨H0, unit⟩, HL, XH, deep⟩
  obtain ⟨DL, unit⟩ := unit HL XH
  have X0 := hX.pos
  have g1 := le_sizes (k := 1) two
  have gL := sizes_mono two (Nat.le_add_left 1 K)
  refine ⟨2 * sizes g (K + 1), fun S level => ?_⟩
  replace descent := @descent S q K
  generalize sizes g (K + 1) = L at *
  have h : T.Roomy C S q L (θ * X) X :=
    ⟨hq, good, level, by rwa [mul_assoc, inv_mul_le_iff₀ hθ] at deep, mul_le_of_le_one_left X0.le θ1⟩
  have up (j : ℕ) : X ≤ q ^ j * X := le_mul_of_one_le_left X0.le (one_le_pow₀ q1)
  choose Y hY using fun (v : S.Place q) (j t : ℕ) => exists_isBoxAtFrequencyAndSheet t (2 * L) (S.frob v ^ j) S T.reader (h.up j).pos'
  obtain ⟨tiny0, tinyε⟩ : 0 ≤ tiny (L ^ 3) ∧ tiny (L ^ 3) ≤ ε := by
    obtain ⟨e, he, eq⟩ := tiny_eq
    rw [eq, ← Nat.cast_pow, ← pow_mul]
    exact ⟨by positivity, small _ ((g1.trans gL).trans (Nat.le_self_pow (by omega) _))⟩
  have half (i) (le : i ≤ H) : Mostly (7 * ε) fun v => ∀ ω x, x = algebraMap _ B.Adic ω • T.ρ (S.frob v ^ i)⁻¹ T.vec →
      ‖T.lengthUnit L (q ^ i * X) * B.emb ω - Pi.single ι 1‖ ^ (1 / 4 : ℝ) ≤ ε →
      T.HasLength (S.atDepth v (θ * X)) (Y v H) x c (tiny (L ^ 3)) →
      (Y v H t).Tame (S.atDepth v (θ * X)) (B.levelChange₃ T.M (2 * sizes g 1) _).toAddMonoidHom (sizes g 1) ∧
      (S.atDepth v (θ * X)).gap (fineMark T.reader ι T.w T.trace S t (2 * sizes g 1) (q ^ i * X) (S.frob v ^ i))
        ((Y v H t).pt (displace (B.levelChange₃ T.M (2 * sizes g 1) _).toAddMonoidHom (T.seedShift L t x))) ≤
        ε * T.markBound t + √(2 * ε) := by
    refine ((descent (H - i) (Y' := (Y · H)) (h.up i) (mul_le_mul low (up i) X0.le hθ₀.le) K0 (hY · i)
      fun v t => by simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel le] using hY v H t).mono
      (by grw [small g le_rfl])).imp fun v k ω x eq near length => ?_
    subst eq
    have := norm_add_rpow_le (p := 1 / 4) (by norm_num) (by norm_num) (T.lengthUnit L (q ^ i * X) * B.emb ω - Pi.single ι 1) (Pi.single ι 1)
    rw [sub_add_cancel, Pi.norm_single, norm_one, one_rpow] at this
    refine (k _ ((T.hasLength_vec _ (hY v i) (hX.mono (up i)) ω).mono (by linarith) tiny0) (length.mono (by linarith) le_rfl)).imp_right fun k => ?_
    grw [small g le_rfl] at k
    refine (Points.Pairing.gap_triangle _ _ _ _).trans (add_le_add ?_ ((Points.Pairing.gap_le_localDistance _ _ _).trans (le_sqrt_of_sq_le k)))
    grw [Points.Pairing.gap_le_dist, T.dist_fineMark_le ι (hY v i t) (hX.mono (up i)) (by omega) (by omega) (by omega), near]
  refine ((((half 0 H.zero_le).and (half 1 H0)).and (late h XH DL (by omega))).mono (by linarith [small L (by omega)])).imp
    fun v ⟨⟨first, second⟩, late⟩ => ?_
  obtain ⟨a, b, near⟩ := weil _ (S.isFrob hq good v)
  obtain ⟨ω, ω', V⟩ := vectors (one_le_pow₀ (one_le_sqrt.2 q1)) H0 a b near
    (Pi.isUnit_iff.2 fun w => by simp [lengthUnit, (sqrt_pos.2 X0).ne']) unit
  have length {c x} := T.hasLength_of_isHighIterateCombination (c := c) (x := x) (H := H) (D := r * H + D) (η := tiny (L ^ 3)) (S.atDepth v (θ * X)) (hY v)
    (fun j => hX.mono (up j)) fun t ht => by
      simpa only [fun j => (hY v j t).pt_id (h.up j).pos' (by omega)] using late t (mem_Iic.2 ht)
  obtain ⟨tame, first⟩ := first ω _ (by simp) (by simpa using V.near) (length V.late)
  obtain ⟨-, second⟩ := second ω' _ (by simp) (by rw [lengthUnit_mul, pow_one]; exact V.near') (length V.highIterateCombination_smul)
  have moved := length V.short t (by omega) (fun z : B.Digits t => B.ϖ ^ (L - t) * -B.integer z) (‖B.radix ^ t‖ * B.radius)
    fun z => by grw [emb_seed_div (by omega), norm_mul_le, norm_neg, B.norm_seed_le]
  generalize algebraMap _ B.Adic ω • T.vec = x at first moved
  generalize algebraMap _ B.Adic ω' • T.ρ (S.frob v)⁻¹ T.vec = x' at second moved
  simp only [map_sub, pow_zero, one_mul, pow_one] at moved first second
  have middle := (disagreement_sq_le_highest_level (by omega) (card _ g1).1 (card _ g1).2 tame tame (T.seedShift L t x') (T.seedShift L t x)).trans <|
    add_le_add ((Y v H t).disagreement_sq_le_of_moved_le _ _ _ (c := √(C₁ * t)) (ε := c * ε * T.markBound t + ε)
      (by rw [(hY v H t).pt_id (h.up H).pos' (by omega)]; exact le_sqrt_of_sq_le (bounds S (by omega) one_pos (h.up H).pos' _).1)
      (moved.trans (add_le_add le_rfl tinyε))) ((one_div _).trans_le (small _ g1))
  have := (Points.Pairing.gap_triangle _ _ _ _).trans (add_le_add second ((Points.Pairing.gap_le_localDistance _ _ _).trans (le_sqrt_of_sq_le middle)))
  rw [Points.Pairing.gap_comm] at this
  exact ((Points.Pairing.gap_triangle _ _ _ _).trans (add_le_add first this)).trans_eq (by ring)

theorem exists_norm_fineMark_le : ∃ C ≥ (0 : ℝ), ∀ (S : W.Stage) {n X} γ, t ≤ n → 0 < X →
    ‖fineMark T.reader ι T.w T.trace S t n X γ‖ ≤ C := by
  obtain ⟨C, le⟩ := T.reader.exists_weight_le
  refine ⟨4 * (C * √(t * B.unit)), by positivity, fun S n X γ ht pos => ?_⟩
  grw [← Window.weight_le_four le_rfl pos]
  exact (isBarycentre_fineMark _ _ _ _ _ _ _ pos _).norm_le fun p _ v =>
    (T.reader.norm_displaced_le _ ht _ _).trans (by gcongr; exact mod_cast le _)

variable {t} in
theorem relabel_fineMark (S : W.Stage) {n X φ} (le : t ≤ n) (pos : 0 < X) (mem : φ ∈ T.coarse) :
    S.relabel (markAct T.toAdicRep t n φ⁻¹) (fineMark T.reader ι T.w T.trace S t n X 1) = fineMark T.reader ι T.w T.trace S t n X φ :=
  ((isBarycentre_fineMark _ _ _ _ _ _ _ pos _).relabel _).unique <| (isBarycentre_fineMark _ _ _ _ _ _ _ pos _).congr fun p _ v => by
    rw [inv_one, one_mul]; exact T.reader.displaced_mul _ le (inv_mem mem) _ _

end Member

end FontaineMazurTheory.Fine
