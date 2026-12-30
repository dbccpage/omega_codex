import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints
import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre

noncomputable section

open Finset Real FontaineMazurTheory.Registers FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (window mem_window)
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Boxes

theorem natCast_le_pow {L : ℝ} (two : 2 ≤ L) (n : ℕ) : (n : ℝ) ≤ L ^ n :=
  le_trans (mod_cast n.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two n)

theorem mem_window_iff_log {X : ℝ} (hX : 0 < X) {p : ℕ} :
    p ∈ window 1 X ↔ p.Prime ∧ log p - log X ∈ Set.Ico 0 1 := by
  refine mem_window.trans (and_congr_right fun hp => ?_)
  have pos : (0 : ℝ) < p := mod_cast hp.pos
  rw [← log_le_log_iff hX pos, ← log_lt_log_iff pos (by positivity), log_mul (by positivity) hX.ne', log_exp,
    Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add]

theorem exists_rounding (J : Finset ℝ) {m : ℕ} (pos : 0 < m) : ∃ (J' : Finset ℝ) (r : ℝ → ℝ),
    #J' ≤ #J + (m + 1) ∧ 0 ∈ J' ∧ 1 ∈ J' ∧ (∀ u v, u ≤ v → (∀ t ∈ J', t ∉ Set.Icc u v) → r u = r v) ∧
    ∀ u ∈ Set.Ico 0 1, r u ∈ Set.Ico 0 1 ∧ |r u - u| ≤ (m : ℝ)⁻¹ ∧
      ∀ t ∈ J, (t ≤ r u ↔ t ≤ u) ∧ (t < r u ↔ t < u) := by
  let J' := J ∪ (range (m + 1)).image fun i : ℕ => (i / m : ℝ)
  have grid {i : ℕ} (h : i ≤ m) : (i / m : ℝ) ∈ J' := mem_union_right _ (mem_image_of_mem _ (by simp; omega))
  have pos' : (0 : ℝ) < m := mod_cast pos
  have zero : (0 : ℝ) ∈ J' := by simpa only [Nat.cast_zero, zero_div] using grid m.zero_le
  have one : (1 : ℝ) ∈ J' := by simpa only [div_self pos'.ne'] using grid le_rfl
  let E (u w : ℝ) := ∀ t ∈ J', (t ≤ w ↔ t ≤ u) ∧ (t < w ↔ t < u)
  refine ⟨J', fun u => Classical.epsilon (E u), ?_, zero, one, fun u v le h => ?_, fun u hu => ?_⟩
  · exact (card_union_le _ _).trans (by grw [card_image_le, card_range])
  · refine congrArg _ (funext fun w => propext (forall₂_congr fun t ht => ?_))
    have := h t ht
    clear * - this le
    grind
  have spec : E u (Classical.epsilon (E u)) := Classical.epsilon_spec (p := E u) ⟨u, fun _ _ => ⟨.rfl, .rfl⟩⟩
  refine ⟨⟨(spec 0 zero).1.2 hu.1, not_le.1 (mt (spec 1 one).1.1 hu.2.not_ge)⟩, ?_,
    fun t ht => spec t (mem_union_left _ ht)⟩
  have nonneg := mul_nonneg hu.1 pos'.le
  have lt : ⌊u * m⌋₊ < m := (Nat.floor_lt nonneg).2 (by nlinarith [hu.2])
  have low : (⌊u * m⌋₊ / m : ℝ) ≤ u := (div_le_iff₀ pos').2 (Nat.floor_le nonneg)
  have high : u < ((⌊u * m⌋₊ + 1 : ℕ) / m : ℝ) := (lt_div_iff₀ pos').2 (Nat.lt_succ_floor _)
  have low' := (spec _ (grid lt.le)).1.2 low
  have high' := not_le.1 (mt (spec _ (grid (i := ⌊u * m⌋₊ + 1) lt)).1.1 high.not_ge)
  rw [Nat.cast_succ, add_div, one_div] at high high'
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {Λ : DepthSpace} {K : Type} [Group K] {G : Ground Λ} {b X ε : ℝ} {z z' : ℝ → K → RealFiltration G.Sub}

def windowMarking (z : ℝ → K → RealFiltration G.Sub) : Marking K G.toBundle :=
  fun u κ => if -u ∈ Set.Ico 0 1 then z (-u) κ⁻¹ else 0

theorem carries_windowMarking (hX : 0 < X) : Carries (window 1 X) (windowMarking z) (log X) :=
  ⟨fun _ h => (mem_window.1 h).1, fun _ hp ne => (mem_window_iff_log hX).2
    ⟨hp, by_contra fun not => ne (funext fun _ => if_neg (by rwa [neg_sub]))⟩⟩

theorem windowMarking_of_mem (hX : 0 < X) {p : ℕ} (h : p ∈ window 1 X) (g κ : K) :
    windowMarking z (log X - log p) (g⁻¹ * κ) = z (log p - log X) (κ⁻¹ * g) := by
  rw [windowMarking, neg_sub, if_pos ((mem_window_iff_log hX).1 h).2, mul_inv_rev, inv_inv]

section

variable [Fintype K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} (V : PlaceDepths P bad law)

theorem eta_windowMarking (hb : 0 < b) (hX : 0 < X) (κ : K) :
    eta V b (windowMarking z) (log X) κ = (b * X)⁻¹.toNNReal • barycentre (window 1 X ×ˢ univ)
      (fun v => (b * X / v.1) • V v.1 v.2) fun v => z (log v.1 - log X) (κ⁻¹ * v.2) := by
  have h := carries_windowMarking (z := z) hX
  rw [eta_eq V hb.le h.mem h.prime, exp_log hX]
  exact congrArg _ (barycentre_congr fun v hv y => by rw [windowMarking_of_mem hX (mem_product.1 hv).1])

omit [Group K] in
theorem placeSum_window_le (hX : 0 < X) (hε : 0 ≤ ε) {F : ℕ → K → ℝ} (h : ∀ p ∈ window 1 X, ∀ g, F p g ≤ ε) :
    placeSum V (window 1 X) F ≤ 4 * ε := by
  grw [placeSum_le V h fun _ _ => hε, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (Traces.Window.weight_le_four le_rfl hX) hε

theorem norm_eta_windowMarking_le (hb : 0 < b) (hX : 0 < X) (h : ∀ u ∈ Set.Ico 0 1, ∀ g, ‖z u g‖ ≤ ε) (κ : K) :
    ‖eta V b (windowMarking z) (log X) κ‖ ≤ 4 * ε :=
  (norm_eta_le V hb (carries_windowMarking hX) κ).trans <|
    placeSum_window_le V hX ((EuclideanCone.norm_nonneg _).trans (h 0 (by simp) 1)) fun p mem g => by
      rw [windowMarking_of_mem hX mem]; exact h _ ((mem_window_iff_log hX).1 mem).2 _

theorem dist_eta_windowMarking_le (hb : 0 < b) (hX : 0 < X)
    (h : ∀ u ∈ Set.Ico 0 1, ∀ g, dist (z u g) (z' u g) ≤ ε) (κ : K) :
    dist (eta V b (windowMarking z) (log X) κ) (eta V b (windowMarking z') (log X) κ) ≤ 4 * ε :=
  (dist_eta_le V hb (carries_windowMarking hX) (carries_windowMarking hX) κ).trans <|
    placeSum_window_le V hX (dist_nonneg.trans (h 0 (by simp) 1)) fun p mem g => by
      simp only [windowMarking_of_mem hX mem]; exact h _ ((mem_window_iff_log hX).1 mem).2 _

end

structure IsTameMarking [Registers G] {A : Type} [Finite A] [Nonempty A] (L : ℝ) (z : ℝ → K → Point G A) :
    Prop where
  two_le : 2 ≤ L
  tame : ∀ u g, G.points.IsTame L (z u g)
  continuous : ∃ J : Finset ℝ, (#J : ℝ) ≤ L ∧ ∀ u u', 0 ≤ u → u ≤ u' → u' < 1 →
    (∀ t ∈ J, t ∉ Set.Icc u u') → ∀ g, dist (z u g) (z u' g) ^ 4 ≤ L * (u' - u)

structure IsStepNear (M B ε : ℝ) (z z' : ℝ → K → RealFiltration G.Sub) : Prop where
  hasSize : ∀ {b M'}, 0 < b → M ≤ M' → HasSize b M' (windowMarking z')
  isBounded : ∀ u g, (z' u g).IsBounded M
  htLE : ∀ u g, HtLE (z' u g) 0
  dist_le : ∀ u ∈ Set.Ico 0 1, ∀ g, dist (z' u g) (z u g) ≤ ε
  norm_le : ∀ u ∈ Set.Ico 0 1, ∀ g, ‖z u g‖ ≤ B
  norm_le' : ∀ u ∈ Set.Ico 0 1, ∀ g, ‖z' u g‖ ≤ B

theorem exists_isStepNear (k : ℕ) : ∃ m ≥ k, ∀ {Λ : DepthSpace} {K : Type} [Group K] {G : Ground Λ} [Registers G]
    {A : Type} [Finite A] [Nonempty A] {L : ℝ} {z : ℝ → K → Point G A}, IsTameMarking L z →
    ∃ z', IsStepNear (L ^ m) (2 * L) (L ^ k)⁻¹ (fun u g => (z u g).filt) z' := by
  obtain ⟨T, hT⟩ := exists_dist_truncate_le_of_isTame
  refine ⟨T + 4 * k + 7, by omega, fun {Λ K} _ G _ A _ _ L z ⟨two, tame, J, card, holder⟩ => ?_⟩
  have one : 1 ≤ L := by linarith
  have pos : 0 < L := by linarith
  have pow {i j : ℕ} (h : i ≤ j) : L ^ i ≤ L ^ j := pow_le_pow_right₀ one h
  obtain ⟨J', r, card', zero, last, step, near⟩ := exists_rounding J (Nat.ceil_pos.2 (pow_pos pos (4 * k + 5)))
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, L ^ (T + 4 * k + 7) = R := ⟨⟨_, by positivity⟩, rfl⟩
  have close (u) (hu : u ∈ Set.Ico (0 : ℝ) 1) (g) : dist ((z (r u) g).filt.truncate R) (z u g).filt ≤ (L ^ k)⁻¹ := by
    obtain ⟨mem, abs, cross⟩ := near u hu
    have first := hT (ε := (L ^ (k + 1))⁻¹) (R := R) (tame (r u) g) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ one)) (by
        grw [← hR, natCast_le_pow two T, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact pow (by omega))
    have fourth : dist (z (r u) g) (z u g) ^ 4 ≤ L * |r u - u| := by
      obtain lt | eq | lt := lt_trichotomy (r u) u
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 lt)]
        exact holder _ _ mem.1 lt.le hu.2 (fun t ht m =>
          ((cross t ht).2.2 (((cross t ht).1.2 m.2).trans_lt lt)).not_ge m.1) g
      · simp [eq]
      · rw [dist_comm, abs_of_pos (sub_pos.2 lt)]
        exact holder _ _ hu.1 lt.le mem.2 (fun t ht m =>
          ((cross t ht).2.1 (((cross t ht).1.1 m.2).trans_lt lt)).not_ge m.1) g
    have second : dist (z (r u) g) (z u g) ≤ (L ^ (k + 1))⁻¹ :=
      le_of_pow_le_pow_left₀ (n := 4) (by simp) (by positivity) (by
        grw [fourth, abs, ← Nat.le_ceil]
        exact le_of_eq (by field_simp; ring))
    grw [dist_triangle_left, first, Point.dist_filt, second, ← two_mul, two]
    exact le_of_eq (by field_simp; ring)
  have norm (u g) : ‖(z u g).filt‖ ≤ L + 1 := norm_le_of_isTame (tame u g)
  have bounded (u g) := hR ▸ RealFiltration.isBounded_truncate (z (r u) g).filt R
  have ht (u g) := (heightLE_zero_of_isTame (tame (r u) g)).truncate R
  refine ⟨fun u g => (z (r u) g).filt.truncate R, fun {b M} hb le => ?_, bounded, ht, close,
    fun u _ g => by linarith [norm u g], fun u hu g => ?_⟩
  · have big : 4 * L ^ (4 * k + 5) ≤ M := by
      grw [← le, ← pow (show 2 + (4 * k + 5) ≤ T + 4 * k + 7 by omega), pow_add L 2]
      gcongr; nlinarith
    have self : L ≤ L ^ (4 * k + 5) := le_self_pow₀ one (by simp)
    have hM : 0 < M := by linarith
    have log : 1 ≤ log M := (le_log_iff_exp_le hM).2 (by linarith [exp_one_lt_d9])
    refine ⟨fun u hu => funext fun _ => if_neg fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩, fun u κ => ?_,
      fun u κ => ?_, J'.image (-·), ?_, fun u v le h => funext fun κ => ?_⟩
    · unfold windowMarking; split_ifs
      · exact (bounded _ _).mono le
      · simpa [EuclideanCone.zero_smul] using ((bounded 0 1).smul 0).mono (by simpa using hM.le)
    · unfold windowMarking; split_ifs
      · exact (ht _ _).mono (by positivity)
      · simpa [EuclideanCone.zero_smul] using ((ht 0 1).smul 0).mono (k := b * M) (by simp; positivity)
    · grw [card_image_le, card']
      push_cast
      linarith [Nat.ceil_lt_add_one (pow_pos pos (4 * k + 5)).le]
    · have free (t) (ht : t ∈ J') : t ∉ Set.Icc (-v) (-u) := fun m =>
        h _ (mem_image_of_mem _ ht) ⟨by linarith [m.2], by linarith [m.1]⟩
      have iff : -u ∈ Set.Ico 0 1 ↔ -v ∈ Set.Ico 0 1 := by
        have a := free 0 zero
        have b := free 1 last
        clear * - a b le
        grind
      simp only [windowMarking, iff, step _ _ (neg_le_neg le) free]
  · grw [EuclideanCone.norm_def, dist_triangle, close u hu, ← EuclideanCone.norm_def, norm,
      inv_le_one_of_one_le₀ (one_le_pow₀ one)]
    linarith

theorem exists_expect_defect_le (C k : ℕ) : ∃ e : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Group K] [Fintype K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {G : Ground Λ} [Registers G]
    {A : Type} [Finite A] [Nonempty A] {L c b X δ : ℝ} {z : ℝ → K → Point G A} {a p j : ℕ},
    HasFibres V G.toBundle C (a * c) → a ≤ k → IsTameMarking L z → 2 ≤ c → c ≤ L → log L ≤ c → 0 < b → L ^ e ≤ X →
    0 ≤ δ → δ * c ^ e ≤ b * X → p.Prime → p ∉ bad → 1 ≤ j →
    𝔼 κ, ∑ g, defect (δ • V p g) (eta V b (windowMarking fun u g => (z u g).filt) (log X) κ)
      (eta V b (windowMarking fun u g => (z u g).filt) (log (p ^ j * X)) (g ^ j * κ)) ≤ δ * log p / L ^ k := by
  obtain ⟨m, hm, step⟩ := exists_isStepNear (k + 9)
  refine ⟨C * (k + m) + 1, fun {Λ K} _ _ P bad law V G _ A _ _ L c b X δ z a p j fibres ha tame two le log_le hb
    large hδ depth hp good hj => ?_⟩
  obtain ⟨z', near⟩ := step tame
  have one : 1 ≤ L := by linarith
  have pos : 0 < L := by linarith
  have pow {i j : ℕ} (h : i ≤ j) : L ^ i ≤ L ^ j := pow_le_pow_right₀ one h
  have hX : 0 < X := large.trans_lt' (by positivity)
  have p0 := hp.pos
  have hX' : 0 < (p : ℝ) ^ j * X := by positivity
  have far := fibres.far hb (M := L ^ m) (by grw [natCast_le_pow tame.two_le a, le, ← pow_succ]; exact pow (by omega))
    (near.hasSize hb le_rfl) (x := log X) (by rw [exp_log hX, ← pow_mul]; exact (pow (by nlinarith [C.zero_le])).trans large)
    hp good hj hδ (by
      grw [exp_log hX, ← depth, log_pow, log_le, ha, pow_succ, ← natCast_le_pow two]
      exact le_of_eq (by push_cast; ring))
  rw [show log X + j * log p = log (p ^ j * X) by rw [log_mul (by positivity) hX.ne', log_pow, add_comm]] at far
  have nonneg (g) := smul_nonneg hδ (V.nonneg p g)
  calc _ ≤ 𝔼 κ, (mismatch V p δ (eta V b (windowMarking z') (log X) κ)
        (fun g => eta V b (windowMarking z') (log (p ^ j * X)) (g ^ j * κ)) +
        δ * log p * (128 * L * (L ^ (k + 9))⁻¹)) := expect_le_expect fun κ _ => by
          rw [mismatch, ← sum_size_smul V hp good, sum_mul, ← sum_add_distrib]
          refine sum_le_sum fun g _ => (defect_le_defect_add (nonneg g)
            (norm_eta_windowMarking_le V hb hX near.norm_le' κ) (norm_eta_windowMarking_le V hb hX near.norm_le κ)
            (norm_eta_windowMarking_le V hb hX' near.norm_le' (g ^ j * κ))
            (norm_eta_windowMarking_le V hb hX' near.norm_le _)).trans (add_le_add
              (le_add_of_nonneg_right (defect_nonneg (nonneg g) _ _))
              (mul_le_mul_of_nonneg_left ?_ (size_nonneg (nonneg g))))
          grw [dist_eta_windowMarking_le V hb hX near.dist_le, dist_eta_windowMarking_le V hb hX' near.dist_le]
          exact le_of_eq (by ring)
    _ ≤ δ * log p / L ^ (k + 9) * (1 + 128 * L) := by
          grw [expect_add_distrib, far, Fintype.expect_const, ← pow hm]
          exact le_of_eq (by ring)
    _ ≤ δ * log p / L ^ (k + 9) * L ^ 9 := by
          gcongr; nlinarith [pow_le_pow_left₀ zero_le_two tame.two_le 8]
    _ = _ := by field_simp; ring

end FontaineMazurTheory.Boxes
