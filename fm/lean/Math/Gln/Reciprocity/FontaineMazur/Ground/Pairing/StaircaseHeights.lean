import Gln.Reciprocity.FontaineMazur.Ground.Pairing.ProductLemmas
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Fubini

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Pairing.Stairs

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} (t : Tensor E F P)

theorem supermodular {S T : E.Sub} (hS : S.FinDeg) (hT : T.FinDeg) : S.deg + T.deg ≤ (S ⊔ T).deg + (S ⊓ T).deg := by
  simpa using E.o.deg_supermodular hS hT

theorem finDeg_of_height {S : E.Sub} (h : S.height ≠ ⊤) : S.FinDeg := by
  by_contra k; simp [Sub.height, k] at h

theorem height_eq {S : E.Sub} (h : S.FinDeg) : S.height = .ofReal (-S.deg) := if_pos h

theorem height_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {S : E.Sub} {b : ι → ℝ≥0∞} {c : ℝ≥0∞} {r : ι → ℝ}
    (hb : Tendsto b l (𝓝 c)) (hr : Tendsto r l (𝓝 0)) (h : ∀ᶠ i in l, ∃ V : E.Sub, dist V S ≤ r i ∧ V.height ≤ b i) :
    S.height ≤ c := by
  refine le_of_forall_lt_imp_le_of_dense fun w lt => ge_of_tendsto hb ?_
  obtain ⟨ε, pos, near⟩ := Metric.eventually_nhds_iff.1 (Sub.lowerSemicontinuous_height S w lt)
  filter_upwards [h, hr.eventually_lt_const pos] with i ⟨V, d, le⟩ small
  exact (near (d.trans_lt small)).le.trans le

section

variable {X : ℤ → E.Sub} {Y : ℤ → F.Sub} (anti : Antitone X) (mono : Monotone Y)
include anti mono

theorem degGE_finite (hX : ∀ j, (X j).FinDeg) (hY : ∀ j, (Y j).FinDeg) {m n : ℤ} (le : m ≤ n) :
    Sub.DegGE ((Finset.Icc m n).sup fun j => t.left (X j) ⊓ t.right (Y j))
      (∑ j ∈ .Icc m n, ((X j).deg * (val (Y j) - val (Y (j - 1))) + (Y j).deg * (val (X j) - val (X (j + 1)))) +
        ((X m).deg * val (Y (m - 1)) + (Y n).deg * val (X (n + 1)))) := by
  have fin (j) := (t.finDeg_left (hX j)).inf (t.finDeg_right (hY j))
  induction n, le using Int.leInduction with
  | base =>
    simp only [Finset.Icc_self, Finset.sup_singleton, Finset.sum_singleton]
    exact ⟨fin m, by rw [t.deg_inf (hX m) (hY m)]; linarith⟩
  | succ n le ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sup_insert, Finset.sum_insert (by simp)]
    refine ⟨(fin _).sup ih.1, ?_⟩
    have key := supermodular (fin (n + 1)) ih.1
    have e : t.left (X (n + 1)) ⊓ t.right (Y (n + 1)) ⊓ (Finset.Icc m n).sup (fun j => t.left (X j) ⊓ t.right (Y j)) =
        t.left (X (n + 1)) ⊓ t.right (Y n) := le_antisymm
      (inf_le_inf inf_le_left (Finset.sup_le fun j h => inf_le_right.trans (t.right_mono (mono (Finset.mem_Icc.1 h).2))))
      (le_inf (inf_le_inf_left _ (t.right_mono (mono (by omega))))
        (Finset.le_sup_of_le (Finset.right_mem_Icc.2 le) (inf_le_inf_right _ (t.left_mono (anti (by omega))))))
    rw [e, t.deg_inf (hX _) (hY _), t.deg_inf (hX _) (hY _)] at key
    rw [add_sub_cancel_right]
    linarith [ih.2]

theorem height_iSup_le (sX : ∑' j, (X j).height ≠ ⊤) (sY : ∑' j, (Y j).height ≠ ⊤) :
    (⨆ j, t.left (X j) ⊓ t.right (Y j)).height ≤ ∑' j, ((X j).height * .ofReal (val (Y j) - val (Y (j - 1))) +
      (Y j).height * .ofReal (val (X j) - val (X (j + 1)))) := by
  have hX (j) := finDeg_of_height (ENNReal.ne_top_of_tsum_ne_top sX j)
  have hY (j) := finDeg_of_height (ENNReal.ne_top_of_tsum_ne_top sY j)
  have lim : Tendsto (fun n : ℤ => (Finset.Icc (-n) n).sup fun j => t.left (X j) ⊓ t.right (Y j)) atTop
      (𝓝 (⨆ j, t.left (X j) ⊓ t.right (Y j))) := by
    rw [iSup_eq_iSup_finset]
    simp only [← Finset.sup_eq_iSup]
    exact (tendsto_atTop_iSup (f := fun s : Finset ℤ => s.sup _) fun _ _ h => Finset.sup_mono h).comp
      Finset.tendsto_Icc_neg_atTop_atTop
  have lX := ((ENNReal.tendsto_cofinite_zero_of_tsum_ne_top sX).mono_left atBot_le_cofinite).comp tendsto_neg_atTop_atBot
  have lY := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top sY).mono_left atTop_le_cofinite
  have ends := (ENNReal.Tendsto.mul_const lX (b := .ofReal F.dim) (by simp)).add
    (ENNReal.Tendsto.mul_const lY (b := .ofReal E.dim) (by simp))
  simp only [zero_mul, add_zero] at ends
  refine (height_le_of_tendsto (tendsto_const_nhds.add ends) (tendsto_iff_dist_tendsto_zero.1 lim) ?_).trans (add_zero _).le
  filter_upwards [eventually_ge_atTop 0] with n hn
  have key := degGE_finite t anti mono hX hY (neg_le_self hn)
  have two (i j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal (-((X i).deg * a + (Y j).deg * b)) ≤ (X i).height * .ofReal a + (Y j).height * .ofReal b := by
    grw [neg_add, ENNReal.ofReal_add_le, ← neg_mul, ← neg_mul, ENNReal.ofReal_mul' ha, ENNReal.ofReal_mul' hb,
      height_eq (hX i), height_eq (hY j)]
  refine ⟨_, le_rfl, ?_⟩
  grw [height_eq key.1, ← key.2, neg_add, ENNReal.ofReal_add_le, ← Finset.sum_neg_distrib]
  refine add_le_add ((Finset.le_sum_of_subadditive ENNReal.ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le) _ _).trans
    ((Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum _))) ?_
  · exact two j j (sub_nonneg.2 (val_mono (mono (by omega)))) (sub_nonneg.2 (val_mono (anti (by omega))))
  · refine (two _ _ (CompleteMetricLattice.val_nonneg _) (CompleteMetricLattice.val_nonneg _)).trans ?_
    dsimp only [Function.comp]
    gcongr <;> exact CompleteMetricLattice.val_le_mass _

end

theorem lintegral_fold {f : ℝ → ℝ≥0∞} (hf : Measurable f) {η : ℝ} (pos : 0 < η) :
    ∫⁻ θ in Ioc 0 η, ∑' j : ℤ, f (θ + j * η) = ∫⁻ a, f a := by
  rw [lintegral_tsum fun _ => by fun_prop, ← setLIntegral_univ f, ← iUnion_Ioc_add_zsmul pos 0,
    lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul 0 η)]
  congr 1 with j
  rw [← (measurePreserving_add_right volume (j * η)).setLIntegral_comp_preimage measurableSet_Ioc hf]
  simp [add_mul]

theorem exists_offset {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (fin : ∫⁻ a, g a ≠ ⊤) {η : ℝ}
    (pos : 0 < η) : ∃ θ : ℝ, ∑' j : ℤ, g (θ + j * η) ≠ ⊤ ∧ ∑' j : ℤ, f (θ + j * η) ≤ (∫⁻ a, f a) / .ofReal η := by
  rw [← lintegral_fold hg pos] at fin
  obtain ⟨θ, h, le⟩ := exists_notMem_null_le_laverage (μ := volume.restrict (Ioc 0 η))
    (f := fun θ => ∑' j : ℤ, f (θ + j * η)) (by simpa) (by fun_prop) (ae_iff.1 (ae_lt_top (by fun_prop) fin))
  rw [setLAverage_eq, lintegral_fold hf pos, Real.volume_Ioc, sub_zero] at le
  exact ⟨θ, (not_not.1 h).ne, le⟩

def share (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) (c' c a : ℝ) : ℝ≥0∞ :=
  (x.step a).height * .ofReal (val (y.step (c' - a)) - val (y.step (c - a)))

@[fun_prop] theorem measurable_share (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) (c' c : ℝ) :
    Measurable (share x y c' c) :=
  have h (c : ℝ) := (val_mono.comp_antitone y.antitone_step).measurable.comp (measurable_const_sub c)
  (measurable_height_step x).mul ((h c').sub (h c)).ennreal_ofReal

theorem exists_between_steps {x : RealFiltration E.Sub} {y : RealFiltration F.Sub} (hx : height x ≠ ⊤)
    (hy : height y ≠ ⊤) {c' c : ℝ} (lt : c' < c) : ∃ V, (t.sum x y).step c ≤ V ∧ V ≤ (t.sum x y).step c' ∧
      V.height ≤ ((∫⁻ a, share x y c' c a) + ∫⁻ a, share y x c' c a) / .ofReal (c - c') := by
  have pos := sub_pos.2 lt
  obtain ⟨θ, fin, le⟩ := exists_offset (f := fun a => share x y c' c a + share y x c' c (c' - a))
    (g := fun a => (x.step a).height + (y.step (c' - a)).height) (by fun_prop)
    ((measurable_height_step x).add ((measurable_height_step y).comp (measurable_const_sub c'))) (by
      rw [lintegral_add_left (measurable_height_step x), lintegral_sub_left_eq_self fun a => (y.step a).height]
      exact ENNReal.add_ne_top.2 ⟨hx, hy⟩) pos
  rw [ENNReal.tsum_add, ENNReal.add_ne_top] at fin
  rw [lintegral_add_left (by fun_prop), lintegral_sub_left_eq_self (share y x c' c)] at le
  refine ⟨_, ?_, iSup_le fun j => ?_, (height_iSup_le t (X := fun j => x.step (θ + j * (c - c')))
    (Y := fun j => y.step (c' - (θ + j * (c - c')))) (fun _ _ _ => x.antitone_step (by gcongr))
    (fun _ _ _ => y.antitone_step (by gcongr)) fin.1 fin.2).trans (le_trans (tsum_congr fun j => ?_).le le)⟩
  · rw [t.step_sum_eq_along]
    refine iSup_le fun b => le_iSup_of_le ⌊(c - b - θ) / (c - c')⌋
      (inf_le_inf (t.left_mono (x.antitone_step ?_)) (t.right_mono (y.antitone_step ?_)))
    · linarith [Int.sub_floor_div_mul_nonneg (c - b - θ) pos]
    · linarith [Int.sub_floor_div_mul_lt (c - b - θ) pos]
  · exact (t.inf_le_step_sum x y _ _).trans (by rw [add_sub_cancel])
  · simp only [share]; push_cast; ring_nf

open Classical in
def jump (T : E.Sub) (U : Set ℝ) (b : ℝ) : E.Sub := if b ∈ U then T else ⊥

variable {y : RealFiltration F.Sub} {U U' : Set ℝ}

theorem monotone_jump (T : E.Sub) (hU : IsUpperSet U) : Monotone (jump T U) := fun a b le => by
  by_cases h : a ∈ U
  · simp [jump, h, hU le h]
  · simp [jump, h]

theorem val_along_jump (T : E.Sub) (hU : IsUpperSet U) : val (t.along y (jump T U)) = y.law.real U * val T := by
  rw [t.val_along _ (monotone_jump T hU), ← smul_eq_mul, ← integral_indicator_const _ hU.ordConnected.measurableSet]
  congr 1 with b
  by_cases h : b ∈ U <;> simp [jump, h]

variable [F.IsNeutral]

theorem deg_along_jump (hy : HtLE y 0) {T : E.Sub} (hT : T.FinDeg) (hU : IsUpperSet U) :
    (t.along y (jump T U)).FinDeg ∧ (t.along y (jump T U)).deg = y.law.real U * T.deg := by
  have e : t.along y (jump T U) = t.left T ⊓ t.right (⨆ b : U, y.step b) := by
    rw [t.left_inf_right_iSup, iSup_subtype]
    exact iSup_congr fun b => by by_cases h : b ∈ U <;> simp [jump, h]
  have zero : (⨆ b : U, y.step b).DegGE 0 := SupClosed.iSup_mem_of_isClosed (K := {S : F.Sub | S.DegGE 0})
    (fun _ h _ k => ⟨h.1.sup k.1, by linarith [h.2, k.2, supermodular h.1 k.1, IsNeutral.deg_nonpos (h.1.inf k.1)]⟩)
    (F.isClosed_degGE 0) ⟨.bot, by simp⟩ fun _ => htLE_zero_iff_step.1 hy _
  have v := val_along_jump t (y := y) T hU
  rw [e] at v ⊢
  rw [t.val_inf, mul_comm, mul_eq_mul_right_iff] at v
  refine ⟨(t.finDeg_left hT).inf (t.finDeg_right zero.1), ?_⟩
  rw [t.deg_inf hT zero.1, (IsNeutral.deg_nonpos zero.1).antisymm zero.2]
  rcases v with v | v
  · simp [v]
  · simp [CompleteMetricLattice.eq_bot_of_val_nonpos v.le]

theorem height_sup_jump_le (hy : HtLE y 0) {T : E.Sub} (hU : IsUpperSet U) (hU' : IsUpperSet U') (le : U' ⊆ U)
    {A : P.Sub} (meet : A ⊓ t.along y (jump T U) = t.along y (jump T U')) :
    (A ⊔ t.along y (jump T U)).height ≤ A.height + T.height * y.law (U \ U') := by
  have diff := measureReal_sdiff (μ := y.law) le hU'.ordConnected.measurableSet
  by_cases null : y.law (U \ U') = 0
  · rw [measureReal_def, null, ENNReal.toReal_zero, eq_comm, sub_eq_zero] at diff
    rw [sup_eq_left.2 (inf_eq_right.1 (eq_of_le_of_val_le inf_le_right (by
      rw [meet, val_along_jump t T hU, val_along_jump t T hU', diff])))]
    exact le_self_add
  by_cases hA : A.height = ⊤; · simp [hA]
  by_cases hT : T.height = ⊤; · simp [hT, null]
  replace hA := finDeg_of_height hA
  replace hT := finDeg_of_height hT
  obtain ⟨fin, deg⟩ := deg_along_jump t hy hT hU
  have key := supermodular hA fin
  rw [meet, deg, (deg_along_jump t hy hT hU').2] at key
  rw [height_eq hA, height_eq hT, height_eq (hA.sup fin), ← ofReal_measureReal, ← ENNReal.ofReal_mul' measureReal_nonneg, diff]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

theorem exists_near_along (hy : HtLE y 0) {S : ℝ → E.Sub} (hS : Monotone S) {ε : ℝ} (pos : 0 < ε) :
    ∃ S', Monotone S' ∧ (∀ b, dist (S' b) (S b) ≤ ε) ∧ (t.along y S').height ≤ ∫⁻ b, (S b).height ∂y.law := by
  have meas : Measurable fun b => (S b).height := by
    borelize E.Sub
    simpa [Function.comp_def] using Sub.lowerSemicontinuous_height.measurable.comp
      ((hS.comp_antitone fun _ _ => neg_le_neg).stronglyMeasurable_of_val.measurable.comp measurable_neg)
  let U (k : ℕ) : Set ℝ := {b | E.dim - k * ε < val (S b)}
  have upper (k) : IsUpperSet (U k) := fun _ _ le h => lt_of_lt_of_le h (val_mono (hS le))
  have below {k a b} (ha : a ∉ U k) (hb : b ∈ U k) : S a ≤ S b := hS (le_of_not_ge fun h => ha (upper k h hb))
  have main (k) : ∃ S', Monotone S' ∧ (∀ b ∉ U k, S' b = ⊥) ∧
      (∀ b ∈ U k, ∃ a ∈ U k, S' b = S a ∧ dist (S a) (S b) ≤ ε) ∧
      (t.along y S').height ≤ ∫⁻ b in U k, (S b).height ∂y.law := by
    induction k with
    | zero =>
      refine ⟨fun _ => ⊥, monotone_const, fun _ _ => rfl, fun b h => ?_, by simp [t.along_const, Sub.height]⟩
      exact ((val_mono (le_top (a := S b))).not_gt (by simpa [U] using h)).elim
    | succ k ih =>
      have sub : U k ⊆ U (k + 1) := fun b h => by simp only [U, mem_setOf_eq] at h ⊢; push_cast; linarith
      rcases (U (k + 1) \ U k).eq_empty_or_nonempty with empty | ne
      · rwa [← sub.antisymm (sdiff_eq_empty.1 empty)]
      obtain ⟨a, ha, low⟩ : ∃ a ∈ U (k + 1) \ U k,
          (S a).height * y.law (U (k + 1) \ U k) ≤ ∫⁻ b in U (k + 1) \ U k, (S b).height ∂y.law := by
        by_cases null : y.law (U (k + 1) \ U k) = 0
        · exact ne.imp fun a h => ⟨h, by simp [null]⟩
        obtain ⟨a, h, le⟩ := exists_le_setLAverage null (measure_ne_top _ _) meas.aemeasurable
        exact ⟨a, h, ENNReal.mul_le_of_le_div (by rwa [setLAverage_eq] at le)⟩
      obtain ⟨S', mono, off, on, le⟩ := ih
      have ge {b} (h : b ∈ U k) : S a ≤ S' b := by obtain ⟨c, hc, e, -⟩ := on b h; exact e ▸ below ha.2 hc
      refine ⟨fun b => S' b ⊔ jump (S a) (U (k + 1)) b, mono.sup (monotone_jump _ (upper _)),
        fun b h => by simp [jump, h, off b fun k => h (sub k)], fun b h => ?_, ?_⟩
      · by_cases hb : b ∈ U k
        · obtain ⟨c, hc, e, d⟩ := on b hb
          exact ⟨c, sub hc, by simp [jump, h, ← e, ge hb], d⟩
        refine ⟨a, ha.1, by simp [jump, h, off b hb], ?_⟩
        obtain ⟨h₁, h₂⟩ := ha
        simp only [U, mem_setOf_eq, not_lt, Nat.cast_succ] at h₁ h₂ h hb
        rw [dist_eq_dist_val ((le_total a b).imp (hS ·) (hS ·)), Real.dist_eq, abs_le]
        constructor <;> linarith
      · rw [t.along_sup, ← lintegral_inter_add_sdiff _ _ (upper k).ordConnected.measurableSet, inter_eq_right.2 sub]
        refine (height_sup_jump_le t hy (upper _) (upper k) sub ?_).trans (add_le_add le low)
        rw [← t.along_inf _ mono (monotone_jump _ (upper _))]
        congr 1 with b
        by_cases hb : b ∈ U k
        · simp [jump, hb, sub hb, ge hb]
        · simp [jump, hb, off b hb]
  obtain ⟨k, big⟩ := exists_nat_gt (E.dim / ε)
  obtain ⟨S', mono, -, on, le⟩ := main k
  refine ⟨S', mono, fun b => ?_, le.trans (setLIntegral_le_lintegral _ _)⟩
  obtain ⟨a, -, e, d⟩ := on b ((sub_neg.2 ((div_lt_iff₀ pos).1 big)).trans_le (CompleteMetricLattice.val_nonneg _))
  rwa [e]

end FontaineMazurTheory.Pairing.Stairs
