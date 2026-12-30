import Gln.Reciprocity.FontaineMazur.Gaussian.StairsLevelIntegrals

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {G B G' B' θ : ℝ → ℝ} {V : Vec}
  {z n a b r : ℝ} {p : ℕ}

structure Complementary (p : ℕ) (z : ℝ) (G B : ℝ → ℝ) : Prop where
  prime : p.Prime
  left : IsStep G
  right : IsStep B
  inf_eq : G ⊓ B = 0
  fold_eq : ∀ u, fold p G u + fold p B u = z / Real.log p

namespace Complementary

variable (h : Complementary p z G B)
include h

theorem symm : Complementary p z B G :=
  ⟨h.prime, h.right, h.left, inf_comm G B ▸ h.inf_eq, fun u => (add_comm ..).trans (h.fold_eq u)⟩

theorem nonneg : 0 ≤ G := h.inf_eq.ge.trans inf_le_left

theorem fold_le (u : ℝ) : fold p G u ≤ z / Real.log p := by
  linarith [h.fold_eq u, fold_nonneg h.symm.nonneg p u]

theorem fits : Fits z G := ⟨h.left, h.nonneg, p, h.prime, h.fold_le⟩

theorem fold_add_eq (u : ℝ) : fold p (G + B) u = z / Real.log p :=
  (fold_add h.left.regular h.right.regular h.prime.two_le u).trans (h.fold_eq u)

theorem deg_eq : deg G + deg B = z := by
  rw [← deg_add h.left.regular h.right.regular,
    deg_eq_of_fold_eq (h.left.add h.right).regular h.prime.two_le h.fold_add_eq,
    div_mul_cancel₀ _ (Real.log_pos (mod_cast h.prime.one_lt)).ne']

theorem coneAdd_eq (hV : HasSize z V) : zeta X V (count G) ∔ zeta X V (count B) = information X V := by
  have both : Fits z (G + B) := ⟨h.left.add h.right, add_nonneg h.nonneg h.symm.nonneg, p, h.prime,
    fun u => (h.fold_add_eq u).le⟩
  refine (eq_coneAdd_of_norm_sq_add_le_inner ?_).symm
  rw [hV.inner_zeta both ((under_count h.left).mono both.isStep (le_add_of_nonneg_right h.symm.nonneg))
    ((under_count h.right).mono both.isStep (le_add_of_nonneg_left h.nonneg)), count_mul_count, h.inf_eq,
    mass_count .zero le_rfl, deg_zero, hV.norm_information_sq, hV.norm_count_sq h.fits,
    hV.norm_count_sq h.symm.fits, inner_comm, hV.inner_count_information h.fits, inner_comm,
    hV.inner_count_information h.symm.fits]
  linarith [h.deg_eq]

theorem inner_le (hV : HasSize z V) (h' : Complementary p z G' B') (chain : G' ≤ G ∨ G ≤ G') :
    ⟪zeta X V (count G'), information X V⟫ ≤
      ⟪zeta X V (count G'), zeta X V (count G)⟫ + ⟪zeta X V (count G'), zeta X V (count B)⟫ := by
  rw [hV.inner_count_information h'.fits]
  obtain le | le := chain
  · rw [hV.inner_count_of_le h.fits h'.fits le]
    exact le_add_of_nonneg_right (hV.inner_zeta_nonneg h.symm.fits (under_count h.right) (under_count h'.left))
  · rw [inner_comm, hV.inner_count_of_le h'.fits h.fits le]
    linarith [hV.le_inner_count (X := X) h.prime h'.fits h.symm.fits h'.fold_le h.symm.fold_le, h.deg_eq]

end Complementary

theorem HasSize.splits_sum (hV : HasSize z V) (hG : Fits z G) {x y : Cone X} (opposite : IsOpposite x y)
    {ι : Type*} {S : Finset ι} {a : ι → ℝ → ℝ → ℝ}
    (ha : ∀ k ∈ S, Under G (a k) ∧ Splits x y (zeta X V (a k))) : Splits x y (zeta X V (∑ k ∈ S, a k)) :=
  (Finset.sum_induction _ (fun a => Under G a ∧ Splits x y (zeta X V a))
    (fun _ _ h h' => ⟨h.1.add h'.1, hV.zeta_add (X := X) hG h.1 h'.1 ▸ h.2.coneAdd opposite h'.2⟩)
    ⟨.zero hG.isStep, by simp [Splits]⟩ ha).2

theorem HasSize.isOpposite_sum (hV : HasSize z V) {o : Cone X} (opposite : IsOpposite (information X V) o)
    (splits : ∀ {D a}, Under D a → Splits (information X V) o (zeta X V a)) (hG : Fits z G') (hB : Fits z B')
    {ι : Type*} {S : Finset ι} {G B : ι → ℝ → ℝ} (h : ∀ k ∈ S, Complementary p z (G k) (B k))
    (uG : ∀ k ∈ S, Under G' (count (G k))) (uB : ∀ k ∈ S, Under B' (count (B k)))
    (cG : ∀ k l, G k ≤ G l ∨ G l ≤ G k) (cB : ∀ k l, B k ≤ B l ∨ B l ≤ B k) :
    IsOpposite (zeta X V (∑ k ∈ S, count (G k))) (zeta X V (∑ k ∈ S, count (B k)) ∔ (S.card : ℝ≥0) • o) := by
  induction S using Finset.cons_induction with
  | empty => simp [IsOpposite, EuclideanCone.zero_smul]
  | cons k S new ih =>
    rw [Finset.forall_mem_cons] at h uG uB
    have sG := Under.sum hG.isStep uG.2
    have sB := Under.sum hB.isStep uB.2
    have pair := (splits uG.1).isOpposite_coneAdd opposite (splits uB.1) (h.1.coneAdd_eq hV)
    have first := hV.splits_sum hG pair fun l mem => ⟨uG.2 l mem,
      (splits (uG.2 l mem)).of_inner_le pair (h.1.inner_le hV (h.2 l mem) (cG l k))⟩
    have second := hV.splits_sum hB pair fun l mem => ⟨uB.2 l mem, (splits (uB.2 l mem)).of_inner_le pair
      ((h.1.symm.inner_le hV (h.2 l mem).symm (cB l k)).trans_eq (add_comm ..))⟩
    have third := opposite.splits_right.of_inner_le pair (by
      rw [← h.1.coneAdd_eq hV, (splits uG.1).symm.inner_left_coneAdd opposite.symm (splits uB.1).symm])
    replace second := second.coneAdd pair (third.smul S.card)
    rw [Finset.sum_cons, Finset.sum_cons, add_comm (count _), add_comm (count _), hV.zeta_add hG sG uG.1,
      hV.zeta_add hB sB uB.1, Finset.card_cons, Nat.cast_succ, ← coneAdd_smul_coneAdd_coneAdd_smul
        ((splits sB).symm.inner_left_coneAdd opposite.symm (splits uB.1).symm).le, one_smul, IsOpposite,
      ← (first.coneAdd pair pair.splits_left).symm.coneAdd_assoc pair.symm second.symm,
      coneAdd_comm (_ ∔ zeta X V (count (G k))), ← second.coneAdd_assoc pair first,
      (ih h.2 uG.2 uB.2).symm, zero_coneAdd, pair]

theorem isOpposite_of_tendsto {Y : Type*} [CatZeroCone Y] {x y : ℕ → Y} {ξ η o : Y}
    (hx : Tendsto x atTop (𝓝 ξ)) (hy : Tendsto y atTop (𝓝 η))
    (h : ∀ᶠ K in atTop, IsOpposite (x K) (y K ∔ o)) : IsOpposite ξ (η ∔ o) :=
  have closed : IsClosed {x : Y × Y | x.1 ∔ (x.2 ∔ o) = 0} := isClosed_eq (by fun_prop) continuous_const
  closed.mem_of_tendsto (hx.prodMk_nhds hy) h

theorem complementary_levels (hp : p.Prime) (step : IsStep θ) (nonneg : 0 ≤ θ)
    (eq : ∀ u, fold p θ u = z / Real.log p - n) (le : a ≤ b) (short : b ≤ a + Real.log p)
    (off : ∀ u ≤ b, θ u = 0) (hr : r ∈ Set.Icc 0 n) : Complementary p z (0 + r • block a b)
      (θ + n • block b (a + Real.log p) + (n - r) • block (a + Real.log p) (b + Real.log p)) := by
  have s (r a b : ℝ) := (IsStep.block a b).smul r
  rw [zero_add]
  refine ⟨hp, s .., (step.add (s ..)).add (s ..), funext fun u => ?_, fun u => ?_⟩
  · have : 0 ≤ θ u := nonneg u
    simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, block_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Pi.zero_apply]
    grind
  · have period := fold_block_period hp.two_le a u
    rw [← block_add_block le short, fold_add (.block ..) (.block ..) hp.two_le] at period
    rw [fold_add (step.add (s ..)).regular (s ..).regular hp.two_le,
      fold_add step.regular (s ..).regular hp.two_le, ← translate_block]
    simp only [fold_smul, fold_translate, (periodic_fold p (block a b)).sub_eq, eq]
    linear_combination n * period

theorem SharpHeights.exists_opposite_at (sharp : SharpHeights X) (hV : HasSize 1 V) (hp : p.Prime)
    (step : IsStep θ) (nonneg : 0 ≤ θ) (eq : ∀ u, fold p θ u = 1 / Real.log p - n) (hn : 0 ≤ n)
    (le : a ≤ b) (short : b ≤ a + Real.log p) (off : ∀ u ≤ b + Real.log p, θ u = 0) {w q : ℝ}
    (hw : wt θ + n * wt (block b (a + Real.log p)) + n * wt (block (a + Real.log p) (b + Real.log p)) ≤ w)
    (hq : 2 * Q θ + 4 * n ^ 2 *
      (Q (block b (a + Real.log p)) + Q (block (a + Real.log p) (b + Real.log p))) ≤ q) :
    ∃ o, IsOpposite (zeta X V (stairs n a b)) o ∧ HeightAtMost o (n ^ 2 / 2 * (b - a) * w + n * q) ∧
      ∀ c, Under θ c → 0 ≤ ⟪o, zeta X V c⟫ := by
  have s (r a b : ℝ) := (IsStep.block a b).smul r
  have up (a b : ℝ) : 0 ≤ n • block a b := smul_nonneg hn (block_nonneg a b)
  have compl {r} := complementary_levels (r := r) hp step nonneg eq le short fun u h => off u (by linarith)
  have low : Levels 1 0 n a b := Fits.levels (by simpa using (compl ⟨hn, le_rfl⟩).fits) hn
  have high : Levels 1 (θ + n • block b (a + Real.log p)) n (a + Real.log p) (b + Real.log p) :=
    ⟨by simpa using (compl ⟨le_rfl, hn⟩).symm.fits, step.add (s ..), add_nonneg nonneg (up _ _), hn,
      fun u h => by simp [off u h.2, block_apply, h.1.not_ge]⟩
  obtain ⟨o, free, opposite, splits⟩ := hV.exists_opposite_information X
  have chain (D : ℝ → ℝ) (a b r r' : ℝ) :
      D + r • block a b ≤ D + r' • block a b ∨ D + r' • block a b ≤ D + r • block a b := by
    refine (le_total r r').imp ?_ ?_ <;>
      exact fun h => add_le_add le_rfl (smul_le_smul_of_nonneg_right h (block_nonneg a b))
  have flip {r} (hr : r ∈ Set.Icc 0 n) : n - r ∈ Set.Icc 0 n := ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  refine ⟨zeta X V (n • count (θ + n • block b (a + Real.log p)) +
    stairs n (a + Real.log p) (b + Real.log p)) ∔ n.toNNReal • o, ?_, ?_, fun c hc => ?_⟩
  · rw [← zeta_count_zero_add_stairs]
    refine isOpposite_of_tendsto (low.tendsto hV) (high.tendsto hV)
      ((eventually_ne_atTop 0).mono fun K ne => ?_)
    have mem {k} := level_mem (K := K) (k := k) hn
    have key := (hV.isOpposite_sum opposite splits low.fits high.fits (fun k hk => compl (mem hk))
      (fun k hk => low.under_level (mem hk)) (fun k hk => high.under_level (flip (mem hk)))
      (fun _ _ => chain ..) fun _ _ => chain ..).smul (n / K).toNNReal
    have total : (n / K).toNNReal * K = n.toNNReal := by simp [Real.toNNReal_div hn, ne]
    rw [smul_coneAdd, smul_smul, Finset.card_range, total] at key
    have reflect (D E : ℝ → ℝ) : ∑ k ∈ Finset.range K, count (D + (n - level n K k) • E) =
        ∑ k ∈ Finset.range K, count (D + level n K k • E) := by
      rw [← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun k hk => by rw [level_reflect hk, sub_sub_cancel]
    rw [reflect] at key
    exact key
  · refine ((sharp.heightAtMost_levels hV high (α := n * (b - a) * w + q) (β := -((b - a) * w)) le_rfl
      fun r hr => ?_).coneAdd (free.smul _)).mono (le_of_eq (by ring))
    have degree := (compl (flip hr)).deg_eq
    rw [sub_sub_cancel, zero_add, deg_smul, deg_block le] at degree
    rw [← eq_sub_of_add_eq degree, wt_add high.isStep.regular (s ..).regular,
      wt_add step.regular (s ..).regular, wt_smul, wt_smul, add_assoc θ]
    grw [Q_add_le step.regular ((s ..).add (s ..)).regular, Q_add_le (s ..).regular (s ..).regular]
    rw [Q_smul, Q_smul]
    have h₁ := mul_le_mul_of_nonneg_right hr.2 (wt_nonneg (block_nonneg (a + Real.log p) (b + Real.log p)))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 2)
      (Q_nonneg (block (a + Real.log p) (b + Real.log p)))
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add hw h₁) (mul_nonneg (flip hr).1 (sub_nonneg.2 le))
    linear_combination hq + 4 * h₂ + h₃
  · have hc' := hc.mono high.isStep (le_add_of_nonneg_right (up _ _))
    have hc'' := hc'.mono high.fits.isStep (le_add_of_nonneg_right (up _ _))
    have flat := ((under_count high.isStep).smul hn).mono high.fits.isStep (le_add_of_nonneg_right (up _ _))
    have ramp := (under_stairs ..).mono high.fits.isStep (le_add_of_nonneg_left high.nonneg)
    rw [inner_comm, hV.zeta_add high.fits flat ramp]
    grw [← inner_add_inner_le, ← inner_add_inner_le, ← hV.inner_zeta_nonneg high.fits ramp hc]
    rw [hV.inner_zeta high.fits hc'' flat, mul_smul_comm, mass_smul, hc'.mass_mul_count,
      EuclideanCone.inner_smul_right, (splits hc).inner_eq_neg, hV.inner_zeta_information high.fits hc'',
      Real.coe_toNNReal _ hn]
    linarith

theorem SharpHeights.exists_opposite (sharp : SharpHeights X) (hV : HasSize 1 V) {ι H : ℝ} (pos : 0 < ι)
    (small : ι ≤ 1 / 2) (step : IsStep θ) (nonneg : 0 ≤ θ) (eq : ∀ u, fold 2 θ u = 1 / Real.log 2 - ι)
    (lt : ι ^ 3 / 2 * wt θ + Q θ < H) :
    ∀ᶠ u₀ in atBot, ∃ o, IsOpposite (zeta X V (stairs ι u₀ (u₀ + ι))) o ∧ HeightAtMost o H ∧
      ∀ n a b, n • block a b ≤ θ → 0 ≤ ⟪o, zeta X V (stairs n a b)⟫ := by
  obtain ⟨_, R, -, support⟩ := exists_step_bounds step
  let C := ι ^ 4 / 2 * (wt (block ι (Real.log 2)) + wt (block (Real.log 2) (ι + Real.log 2))) +
    4 * ι ^ 3 * (Q (block ι (Real.log 2)) + Q (block (Real.log 2) (ι + Real.log 2)))
  have lim := Real.tendsto_exp_atBot.mul_const C
  rw [zero_mul] at lim
  filter_upwards [lim.eventually_le_const (sub_pos.2 lt), eventually_le_atBot (-R - ι - Real.log 2)]
    with u₀ rest low
  obtain ⟨o, opposite, height, inner⟩ := sharp.exists_opposite_at hV Nat.prime_two step nonneg
    (a := u₀) (b := u₀ + ι) eq pos.le (by linarith) (by push_cast; linarith [Real.log_two_gt_d9])
    (fun u le => by_contra fun ne => by push_cast at le; linarith [support u ne]) le_rfl le_rfl
  refine ⟨o, opposite, height.mono ?_, fun n a b le => inner _ ((under_stairs n a b).mono step le)⟩
  have shift (a b) : block (u₀ + a) (u₀ + b) = translate u₀ (block a b) := by
    rw [translate_block, add_comm a, add_comm b]
  simp only [add_assoc u₀, shift, wt_translate, Q_translate, Nat.cast_ofNat]
  simp only [C] at rest
  linear_combination rest + 2 * mul_le_mul_of_nonneg_right small (Q_nonneg θ)

end FontaineMazurTheory.Gaussian
