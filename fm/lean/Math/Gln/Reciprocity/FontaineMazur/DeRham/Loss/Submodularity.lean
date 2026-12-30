import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Mean
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.ConvexFamilies
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding

noncomputable section

open Filter Topology MeasureTheory MetricLattice RealFiltration Discrete CatZeroCone Finset
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

variable {Λ : DepthSpace} {G : Ground Λ} {ϖ : Λ}

theorem Loss.exists_htLE_inf_sup {x y : RealFiltration G.Sub} {h k : ℝ} (hx : HtLE x h) (hy : HtLE y k) (pos : 0 ≤ ϖ) :
    ∃ h' k', HtLE (x ⊓ y) h' ∧ HtLE (x ⊔ y) k' ∧ h' + k' + ∫ s, contact ϖ (x.step s) (y.step s) ≤ h + k := by
  obtain ⟨f₁, i₁, l₁⟩ := htLE_iff_integral.1 hx
  obtain ⟨f₂, i₂, l₂⟩ := htLE_iff_integral.1 hy
  obtain ⟨f₃, i₃, -⟩ := htLE_iff_integral.1 (hx.inf hy)
  obtain ⟨f₄, i₄, -⟩ := htLE_iff_integral.1 (hx.sup hy)
  refine ⟨_, _, htLE_iff_integral.2 ⟨f₃, i₃, (neg_neg _).le⟩, htLE_iff_integral.2 ⟨f₄, i₄, (neg_neg _).le⟩, ?_⟩
  have i := integrable_contact pos x y
  have := integral_mono_ae ((i₁.add i₂).add i) (i₄.add i₃) (by filter_upwards [f₁, f₂] with s a b using liouville a b pos)
  rw [integral_add' (i₁.add i₂) i, integral_add' i₁ i₂, integral_add' i₄ i₃] at this
  linarith

theorem Loss.smul_inf_sup (t : ℝ≥0) (x y : RealFiltration G.Sub) : t • (x ⊓ y) = t • x ⊓ t • y ∧ t • (x ⊔ y) = t • x ⊔ t • y := by
  obtain rfl | ne := eq_or_ne t 0
  · simp [RealFiltration.zero_smul]
  · constructor <;> ext s <;> simp [step_smul ne, step_inf, step_sup]

namespace Energy

open Loss

variable [G.Perms] {K : Type} [Fintype K] [Nonempty K] {Δ : ℝ}
  (L : Energy G K ϖ Δ) {y y' : K → RealFiltration G.Sub} {u : RealFiltration G.Sub} {a c c' h ε μ μ' : ℝ}

attribute [fun_prop] Energy.continuous

theorem fixed (u : RealFiltration G.Sub) : L (fun _ => u) = 0 :=
  (isClosed_eq L.continuous continuous_const).mem_of_tendsto (tendsto_marks fun _ => u)
    (.of_forall fun R => L.isEnergy.fixed (u.isBounded_truncate R))

@[simp] theorem zero : L 0 = 0 := L.fixed 0

theorem translate (y : K → RealFiltration G.Sub) (c : ℝ) : L (fun κ => (y κ).translate c) = L y :=
  of_bounded y (isClosed_eq (by simp only [← coneAdd_const]; fun_prop) L.continuous) fun _ _ p => L.isEnergy.translate p c

theorem perm (g : LocalPerm) (y : K → RealFiltration G.Sub) : L (g • y) = L y :=
  of_bounded y (isClosed_eq (by fun_prop) L.continuous) fun _ _ p => L.isEnergy.perm p g

theorem rename (f : ℕ ↪ ℕ) (y : K → RealFiltration G.Sub) : L (fun κ => (G.rename f).filt (y κ)) = L y :=
  of_bounded y (isClosed_eq (by fun_prop) L.continuous) fun _ _ p => L.isEnergy.rename p f

theorem abs_sub_le (ha : 0 ≤ a) (bounded : ∀ κ, (y κ).IsBounded a) (near : ∀ κ, dist (y' κ) (y κ) ≤ ε) :
    |L y' - L y| ≤ Δ * (a + ε) * ε := by
  simpa only [extend_of_continuous L.continuous] using L.isEnergy.abs_extend_sub_le ha bounded near

theorem abs_le (le : ∀ κ, ‖y κ‖ ≤ ε) : |L y| ≤ Δ * ε ^ 2 := by
  simpa [sq, mul_assoc] using L.abs_sub_le (y := 0) le_rfl (fun _ => isInterleaved_self 0 le_rfl) le

theorem inf_add_sup_le (y : K → RealFiltration G.Sub) (b : ℝ) :
    L (fun κ => y κ ⊓ const b) + L (fun κ => y κ ⊔ const b) ≤ L y := by
  refine of_bounded y (isClosed_le (by fun_prop) L.continuous) fun R y p => ?_
  obtain ⟨δ, hδ, le⟩ := L.isEnergy.submodular (y := y) (y' := fun _ => const b) (fun κ => (p κ).mono (le_max_left _ |b|))
    fun _ => bounded_const (le_max_right _ _)
  have zero (S : G.Sub) (s : ℝ) : contact (δ • ϖ) S ((const b : RealFiltration G.Sub).step s) = 0 := by
    rw [step_const]; split_ifs
    exacts [contact_of_le le_top _, (contact_comm (smul_nonneg hδ L.isEnergy.pos.le) _ _).trans (contact_of_le bot_le _)]
  simp only [zero, integral_zero, expect_const_zero, fixed, sub_zero] at le
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right le (size_pos L.isEnergy.pos))

theorem nonneg (y : K → RealFiltration G.Sub) : 0 ≤ L y := by
  refine of_bounded y (isClosed_le continuous_const L.continuous) fun R y p => ?_
  have key (n : ℕ) : ∀ (a b : ℝ) (y : K → RealFiltration G.Sub), a ≤ b → (∀ κ, y κ ∈ Set.Icc (const a) (const b)) →
      -(Δ * (b - a) ^ 2) * 2⁻¹ ^ n ≤ L y := by
    induction n with
    | zero =>
      intro a b y le mem
      rw [← L.translate y (-a), pow_zero, mul_one]
      refine neg_le_of_abs_le (L.abs_le fun κ => ?_)
      have : ((y κ).translate (-a)).IsBounded (b - a) :=
        ⟨le_trans (by rw [const, RealFiltration.translate_translate]; exact translate_le_translate le_rfl (by linarith)) (translate_le_translate (mem κ).1 le_rfl),
          (translate_le_translate (mem κ).2 le_rfl).trans_eq (translate_translate ..)⟩
      simpa [show CompleteMetricLattice.mass G.Sub = 1 from G.dim_eq] using IsBounded.norm_le this (sub_nonneg.2 le)
    | succ n ih =>
      intro a b y le mem
      have := ih a ((a + b) / 2) (fun κ => y κ ⊓ const ((a + b) / 2)) (by linarith) fun κ =>
        ⟨le_inf (mem κ).1 (translate_le_translate le_rfl (by linarith)), inf_le_right⟩
      have := ih ((a + b) / 2) b (fun κ => y κ ⊔ const ((a + b) / 2)) (by linarith) fun κ =>
        ⟨le_sup_right, sup_le (mem κ).2 (translate_le_translate le_rfl (by linarith))⟩
      rw [pow_succ _ n]
      linarith [L.inf_add_sup_le y ((a + b) / 2)]
  simpa using le_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).const_mul _) fun n => key n (-R) R y (by simp) p

variable (μ) in
theorem isClosed_epigraph : IsClosed {p : (K → RealFiltration G.Sub) × ℝ | L.FiltrationFunctionalLECost μ p.1 p.2} := by
  have card : (0 : ℝ) < Fintype.card K := mod_cast Fintype.card_pos
  let r (p : (K → RealFiltration G.Sub) × ℝ) := (p.2 - size ϖ / μ * L (μ.toNNReal • p.1)) * Fintype.card K
  have cont : Continuous r := by fun_prop
  have semi : LowerSemicontinuous fun y : K → RealFiltration G.Sub => ∑ κ, height (y κ) :=
    lowerSemicontinuous_sum fun κ _ => (lowerSemicontinuous_height (E := G.toBundle)).comp (continuous_apply κ)
  convert (isClosed_le (continuous_const (y := 0)) cont).inter
    (semi.isClosed_epigraph.preimage (continuous_fst.prodMk (ENNReal.continuous_ofReal.comp cont))) using 1
  ext p
  change L.FiltrationFunctionalLECost μ p.1 p.2 ↔ 0 ≤ r p ∧ ∑ κ, height (p.1 κ) ≤ .ofReal (r p)
  simp only [FiltrationFunctionalLECost, ← le_sub_iff_add_le, Fintype.expect_eq_sum_div_card, div_le_iff₀ card]
  constructor
  · rintro ⟨h, ht, le⟩
    refine ⟨(sum_nonneg fun κ _ => (ht κ).nonneg).trans le, le_trans ?_ (ENNReal.ofReal_le_ofReal le)⟩
    rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => (ht κ).nonneg]
    exact sum_le_sum fun κ _ => (ht κ).le
  · rintro ⟨pos, le⟩
    have fin := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le)
    exact ⟨_, fun κ => htLE_toReal (fin κ (mem_univ _)), (ENNReal.toReal_sum fin).ge.trans (ENNReal.toReal_le_of_le_ofReal pos le)⟩

variable (μ c) in
theorem isClosed_filtrationFunctionalLECost : IsClosed {y | L.FiltrationFunctionalLECost μ y c} := (L.isClosed_epigraph μ).preimage (Continuous.prodMk_left c)

theorem filtrationFunctionalLECost_of_htLE (μ : ℝ) (ht : ∀ κ, HtLE (y κ) h) : L.FiltrationFunctionalLECost μ y (h + size ϖ / μ * L (μ.toNNReal • y)) :=
  ⟨fun _ => h, ht, by simp⟩

theorem filtrationFunctionalLECost_fixed (μ : ℝ) (hu : HtLE u h) : L.FiltrationFunctionalLECost μ (fun _ => u) h := by
  simpa [Pi.smul_def, fixed] using L.filtrationFunctionalLECost_of_htLE μ fun _ => hu

variable {L}

theorem FiltrationFunctionalLECost.le (H : L.FiltrationFunctionalLECost μ y c) (le : c ≤ c') : L.FiltrationFunctionalLECost μ y c' := H.imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem FiltrationFunctionalLECost.nonneg (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) : 0 ≤ c := H.elim fun _ h =>
  (add_nonneg (expect_nonneg fun κ _ => (h.1 κ).nonneg) (mul_nonneg (div_pos (size_pos L.isEnergy.pos) pos).le (L.nonneg _))).trans h.2

theorem FiltrationFunctionalLECost.height_add_le (H : L.FiltrationFunctionalLECost μ y c) : 𝔼 κ, (height (y κ)).toReal + size ϖ / μ * L (μ.toNNReal • y) ≤ c :=
  H.elim fun _ h => (add_le_add (expect_le_expect fun κ _ => (htLE_iff.1 (h.1 κ)).2) le_rfl).trans h.2

theorem FiltrationFunctionalLECost.smul {t : ℝ≥0} (H : L.FiltrationFunctionalLECost (t * μ) y c) (ht : 0 < t) (pos : 0 < μ) : L.FiltrationFunctionalLECost μ (t • y) (t * c) := by
  obtain ⟨h, hh, le⟩ := H
  refine ⟨_, fun κ => (hh κ).smul t, le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left le t.coe_nonneg)⟩
  rw [← mul_expect, smul_smul, Real.toNNReal_mul t.coe_nonneg, Real.toNNReal_coe, mul_comm t]
  field_simp

theorem FiltrationFunctionalLECost.translate (H : L.FiltrationFunctionalLECost μ y c) (b : ℝ) : L.FiltrationFunctionalLECost μ (fun κ => (y κ).translate b) c :=
  H.imp fun _ h => ⟨fun κ => (h.1 κ).translate b, by simpa only [Pi.smul_def, smul_translate, L.translate] using h.2⟩

theorem FiltrationFunctionalLECost.perm (H : L.FiltrationFunctionalLECost μ y c) (g : LocalPerm) : L.FiltrationFunctionalLECost μ (g • y) c :=
  H.imp fun _ h => ⟨fun κ => (h.1 κ).filt (G.perm g), by rw [← smul_comm g, L.perm]; exact h.2⟩

theorem FiltrationFunctionalLECost.rename (H : L.FiltrationFunctionalLECost μ y c) (f : ℕ ↪ ℕ) : L.FiltrationFunctionalLECost μ (fun κ => (G.rename f).filt (y κ)) c :=
  H.imp fun _ h => ⟨fun κ => (h.1 κ).filt _, by simpa only [Pi.smul_def, ← Embedding.filt_smul, L.rename] using h.2⟩

theorem FiltrationFunctionalLECost.exists_inf_sup (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (b : ℝ) : ∃ c₁ c₂, c₁ + c₂ ≤ c ∧
    L.FiltrationFunctionalLECost μ (fun κ => y κ ⊓ const b) c₁ ∧ L.FiltrationFunctionalLECost μ (fun κ => y κ ⊔ const b) c₂ := by
  obtain ⟨h, ht, le⟩ := H
  choose h₁ h₂ p q sum using fun κ => exists_htLE_inf_sup (ht κ) (htLE_const b) le_rfl
  refine ⟨_, _, ?_, ⟨h₁, p, le_rfl⟩, h₂, q, le_rfl⟩
  have sum := expect_le_expect (s := univ) fun κ _ => sum κ
  have := mul_le_mul_of_nonneg_left (L.inf_add_sup_le (μ.toNNReal • y) (μ.toNNReal * b)) (div_pos (size_pos L.isEnergy.pos) pos).le
  simp only [contact_zero, integral_zero, add_zero, expect_add_distrib, Pi.smul_def, smul_inf_sup, smul_const] at sum this le ⊢
  linarith

theorem FiltrationFunctionalLECost.inf_const (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (b : ℝ) : L.FiltrationFunctionalLECost μ (fun κ => y κ ⊓ const b) c := by
  obtain ⟨_, _, le, p, q⟩ := H.exists_inf_sup pos b
  exact p.le (by linarith [q.nonneg pos])

theorem FiltrationFunctionalLECost.sup_const (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (b : ℝ) : L.FiltrationFunctionalLECost μ (fun κ => y κ ⊔ const b) c := by
  obtain ⟨_, _, le, p, q⟩ := H.exists_inf_sup pos b
  exact q.le (by linarith [p.nonneg pos])

theorem FiltrationFunctionalLECost.truncate (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (R : ℝ≥0) : L.FiltrationFunctionalLECost μ (fun κ => (y κ).truncate R) c :=
  (H.inf_const pos _).sup_const pos _

theorem FiltrationFunctionalLECost.sort (H : L.FiltrationFunctionalLECost 1 y c) (H' : L.FiltrationFunctionalLECost 1 y' c') (p : ∀ κ, (y κ).IsBounded a) (p' : ∀ κ, (y' κ).IsBounded a) :
    ∃ c₁ c₂, c₁ + c₂ ≤ c + c' ∧ L.FiltrationFunctionalLECost 1 (y ⊓ y') c₁ ∧ L.FiltrationFunctionalLECost 1 (y ⊔ y') c₂ := by
  obtain ⟨h, ht, le⟩ := H
  obtain ⟨h', ht', le'⟩ := H'
  obtain ⟨δ, hδ, sub⟩ := L.isEnergy.submodular p p'
  choose h₁ h₂ p q sum using fun κ => exists_htLE_inf_sup (ht κ) (ht' κ) (smul_nonneg hδ L.isEnergy.pos.le)
  refine ⟨_, _, ?_, ⟨h₁, p, le_rfl⟩, h₂, q, le_rfl⟩
  have sum := expect_le_expect (s := univ) fun κ _ => sum κ
  simp only [expect_add_distrib, Real.toNNReal_one, one_smul, div_one] at sum le le' ⊢
  linarith

theorem FiltrationFunctionalLECost.midpoint_of_bounded (H : L.FiltrationFunctionalLECost 1 y c) (H' : L.FiltrationFunctionalLECost 1 y' c') (ha : 0 ≤ a) (p : ∀ κ, (y κ).IsBounded a)
    (p' : ∀ κ, (y' κ).IsBounded a) : L.FiltrationFunctionalLECost 1 (fun κ => (2⁻¹ : ℝ≥0) • (y κ ∔ y' κ)) ((c + c') / 2) := by
  have moves (n : ℕ) : ∃ u v c₁ c₂ b, c₁ + c₂ ≤ c + c' ∧ L.FiltrationFunctionalLECost 1 u c₁ ∧ L.FiltrationFunctionalLECost 1 v c₂ ∧ (∀ κ, (u κ).IsBounded b) ∧
      (∀ κ, (v κ).IsBounded b) ∧ (∀ κ, u κ ∔ v κ = y κ ∔ y' κ) ∧ ∀ κ, IsInterleaved (u κ) (v κ) ((a + a) / 2 ^ n) := by
    induction n with
    | zero => exact ⟨y, y', c, c', a, le_rfl, H, H', p, p', fun _ => rfl, fun κ => by simpa using (p κ).trans (p' κ).symm⟩
    | succ n ih =>
      obtain ⟨u, v, _, _, b, le, hu, hv, p, q, sum, close⟩ := ih
      obtain ⟨c₁, c₂, le', hu, hv⟩ := hu.sort hv p q
      rw [pow_succ 2, ← div_div]
      exact ⟨_, _, c₁, c₂, _, le'.trans le, hu.translate ((a + a) / 2 ^ n / 4), hv.translate (-((a + a) / 2 ^ n / 4)),
        fun κ => bounded_translate (bounded_inf (p κ) (q κ)) _, fun κ => (bounded_translate (bounded_sup (p κ) (q κ)) _).mono (by rw [abs_neg]),
        fun κ => (sort_shift_coneAdd _).trans (sum κ), fun κ => (close κ).sort_shift (by positivity)⟩
  refine (Metric.mem_of_closed' (L.isClosed_filtrationFunctionalLECost _ _)).2 fun ε pos => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (a + a) / 2 ^ n ≤ ε :=
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop _).eventually_le_const pos).exists
  obtain ⟨u, v, c₁, c₂, b, le, hu, hv, -, -, sum, close⟩ := moves n
  have near {u v : RealFiltration G.Sub} (h : IsInterleaved u v ((a + a) / 2 ^ n)) : dist ((2⁻¹ : ℝ≥0) • (u ∔ v)) v < ε := by
    have e : (2⁻¹ : ℝ≥0) • (v ∔ v) = v := by rw [EuclideanCone.smul_coneAdd, EuclideanCone.smul_coneAdd_smul]; norm_num
    have d := EuclideanCone.dist_smul_smul 2⁻¹ (u ∔ v) (v ∔ v)
    have := (EuclideanCone.dist_coneAdd_right_le u v v).trans ((h.mono hn).dist_le pos.le)
    rw [show CompleteMetricLattice.mass G.Sub = 1 from G.dim_eq, Real.sqrt_one] at this
    rw [e] at d; push_cast at d; linarith
  rcases le_total c₁ c₂ with best | best
  · exact ⟨u, hu.le (by linarith), (dist_pi_lt_iff pos).2 fun κ => by rw [← sum, EuclideanCone.coneAdd_comm]; exact near (close κ).symm⟩
  · exact ⟨v, hv.le (by linarith), (dist_pi_lt_iff pos).2 fun κ => by rw [← sum]; exact near (close κ)⟩

theorem FiltrationFunctionalLECost.midpoint (H : L.FiltrationFunctionalLECost μ y c) (H' : L.FiltrationFunctionalLECost μ y' c') (pos : 0 < μ) :
    L.FiltrationFunctionalLECost μ (fun κ => (2⁻¹ : ℝ≥0) • (y κ ∔ y' κ)) ((c + c') / 2) := by
  have one {y y' c c'} (H : L.FiltrationFunctionalLECost 1 y c) (H' : L.FiltrationFunctionalLECost 1 y' c') : L.FiltrationFunctionalLECost 1 (fun κ => (2⁻¹ : ℝ≥0) • (y κ ∔ y' κ)) ((c + c') / 2) := by
    have cont : Continuous fun (p : (K → RealFiltration G.Sub) × (K → RealFiltration G.Sub)) κ => (2⁻¹ : ℝ≥0) • (p.1 κ ∔ p.2 κ) := by fun_prop
    exact ((L.isClosed_filtrationFunctionalLECost ((c + c') / 2) 1).preimage cont).mem_of_tendsto ((tendsto_marks y).prodMk_nhds (tendsto_marks y')) <|
      .of_forall fun R => (H.truncate one_pos R).midpoint_of_bounded (H'.truncate one_pos R) R.2 (fun _ => isBounded_truncate _ _) fun _ => isBounded_truncate _ _
  lift μ to ℝ≥0 using pos.le
  have ne : μ ≠ 0 := ne_of_gt pos
  rw [← mul_one (μ : ℝ)] at H H'
  have := one (H.smul pos one_pos) (H'.smul pos one_pos)
  rw [show (1 : ℝ) = (μ⁻¹ : ℝ≥0) * μ by simp [ne]] at this
  convert this.smul (inv_pos.2 pos) pos using 1
  · funext κ; simp only [Pi.smul_apply, ← EuclideanCone.smul_coneAdd, smul_smul]; congr 1; field_simp
  · push_cast; field_simp

theorem FiltrationFunctionalLECost.convex (H : L.FiltrationFunctionalLECost μ y c) (H' : L.FiltrationFunctionalLECost μ y' c') (pos : 0 < μ) {s t : ℝ≥0} (sum : s + t = 1) :
    L.FiltrationFunctionalLECost μ (fun κ => s • y κ ∔ t • y' κ) (s * c + t * c') := by
  have cont : Continuous fun p : ℝ≥0 × ℝ≥0 => (fun κ => p.1 • y κ ∔ p.2 • y' κ, p.1 * c + p.2 * c') := by fun_prop
  refine of_halves (p := fun s t => L.FiltrationFunctionalLECost μ (fun κ => s • y κ ∔ t • y' κ) (s * c + t * c')) ((L.isClosed_epigraph μ).preimage cont)
    (by simpa [RealFiltration.zero_smul] using H) (fun s t h => ?_) (fun s t h => ?_) sum
  · convert H.midpoint h pos using 1
    · funext κ; rw [coneAdd_left, EuclideanCone.smul_coneAdd, smul_smul, smul_smul]
    · push_cast; ring
  · convert H'.midpoint h pos using 1
    · funext κ; rw [EuclideanCone.coneAdd_comm (s • _), coneAdd_left, EuclideanCone.smul_coneAdd, smul_smul, smul_smul, EuclideanCone.coneAdd_comm]
    · push_cast; ring

theorem FiltrationFunctionalLECost.coneAdd (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (hu : HtLE u h) : L.FiltrationFunctionalLECost μ (fun κ => y κ ∔ u) (c + h) := by
  have cont : Continuous fun t : ℝ≥0 => (fun κ => (1 - t) • y κ ∔ u, (1 - t : ℝ≥0) * c + h) := by fun_prop
  have := ((L.isClosed_epigraph μ).preimage cont).mem_of_tendsto (b := 𝓝[>] 0) (f := id) nhdsWithin_le_nhds <| by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    simpa [ht.1.ne'] using H.convex (L.filtrationFunctionalLECost_fixed μ (hu.smul t⁻¹)) pos (tsub_add_cancel_of_le ht.2.le)
  simpa using this

variable (L) in
theorem smul_le {t : ℝ≥0} (le : t ≤ 1) (y : K → RealFiltration G.Sub) : L (t • y) ≤ t * L y := by
  refine (Metric.mem_of_closed' (s := {y | L (t • y) ≤ t * L y}) (isClosed_le (by fun_prop) (by fun_prop))).2 fun ε pos => ?_
  choose z h near _ _ _ _ ht using fun κ => exists_htLE_near (y κ) (half_pos pos)
  refine ⟨z, ?_, (dist_pi_lt_iff pos).2 fun κ => by rw [dist_comm]; linarith [near κ]⟩
  have H : L.FiltrationFunctionalLECost 1 z _ := ⟨_, fun κ => htLE_toReal (ht κ).ne_top, le_rfl⟩
  have := (H.convex (L.filtrationFunctionalLECost_fixed 1 htLE_zero) one_pos (add_tsub_cancel_of_le le)).height_add_le
  simp only [EuclideanCone.smul_zero, EuclideanCone.coneAdd_zero, height_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_expect,
    Real.toNNReal_one, one_smul, div_one] at this
  exact le_of_mul_le_mul_left (a := size ϖ) (by rw [Pi.smul_def]; linarith) (size_pos L.isEnergy.pos)

theorem FiltrationFunctionalLECost.mono (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ') (le : μ' ≤ μ) (le' : c ≤ c') : L.FiltrationFunctionalLECost μ' y c' := by
  refine H.imp fun h p => ⟨p.1, le_trans (add_le_add le_rfl ?_) (p.2.trans le')⟩
  have hμ := pos.trans_le le
  have := L.smul_le (t := (μ' / μ).toNNReal) (Real.toNNReal_le_one.2 ((div_le_one hμ).2 le)) (μ.toNNReal • y)
  rw [smul_smul, ← Real.toNNReal_mul (by positivity), div_mul_cancel₀ _ hμ.ne', Real.coe_toNNReal _ (by positivity)] at this
  exact (mul_le_mul_of_nonneg_left this (div_pos (size_pos L.isEnergy.pos) pos).le).trans_eq (by field_simp)

theorem FiltrationFunctionalLECost.convex' (H : L.FiltrationFunctionalLECost μ y c) (H' : L.FiltrationFunctionalLECost μ y' c) (pos : 0 < μ) {s t : ℝ≥0} (sum : s + t = 1) :
    L.FiltrationFunctionalLECost μ (fun κ => s • y κ ∔ t • y' κ) c :=
  (H.convex H' pos sum).le (by rw [← add_mul, ← NNReal.coe_add, sum]; simp)

theorem FiltrationFunctionalLECost.proj {ι : Type*} [Countable ι] (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (s : Set ι) :
    L.FiltrationFunctionalLECost μ (fun κ => G.proj s (y κ)) c :=
  Loss.proj_mem (L.isClosed_filtrationFunctionalLECost c μ) (fun _ p _ q _ _ => FiltrationFunctionalLECost.convex' p q pos) (fun f : {f // IndexRelabelling.Fixes s f} => (G.rename f.1).filt)
    (fun _ => Embedding.inner_filt _) (fun f _ p => FiltrationFunctionalLECost.rename p f.1) H (fun f _ => Ground.filtOn_iff.1 (G.filtOn_proj _ _) _ f.2)
    (fun _ => ge_of_eq (Ground.inner_proj ..)) fun _ _ h => (Ground.filtOn_iff.2 fun f hf => h ⟨f, hf⟩).inner_le_proj _

theorem FiltrationFunctionalLECost.condProj {α : Type} (H : L.FiltrationFunctionalLECost μ y c) (pos : 0 < μ) (Z : SampleSpace → α) :
    L.FiltrationFunctionalLECost μ (fun κ => ModP.condProj Z (y κ)) c := by
  refine Loss.proj_mem (L.isClosed_filtrationFunctionalLECost c μ) (fun _ p _ q _ _ => FiltrationFunctionalLECost.convex' p q pos) (fun g : {g : LocalPerm // g • Z = Z} => (g.1 • ·))
    (fun g => EuclideanCone.inner_group_smul g.1) (fun g _ p => FiltrationFunctionalLECost.perm p g.1) H (fun g _ => ModP.dependsOnVar_condProj Z _ _ g.2)
    (fun _ => ?_) fun κ w h => ?_
  · rw [EuclideanCone.inner_comm, ModP.inner_condProj_self]
  · simp only [EuclideanCone.inner_comm w]
    exact ModP.DependsOnVar.inner_le_inner_condProj (fun g hg => h ⟨g, hg⟩) _

end Energy

end FontaineMazurTheory.DeRham
