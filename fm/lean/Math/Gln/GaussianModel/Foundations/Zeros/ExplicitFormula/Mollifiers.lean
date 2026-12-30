import Gln.GaussianModel.Foundations.Zeros.TameProfiles
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.FourierTransform

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function Metric
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B β : Z → ℝ} {c : ℝ}

def half (z : Z) : ℝ := Real.exp (Z.pos z / 2)

theorem half_pos' (z : Z) : 0 < half z := Real.exp_pos _
@[simp] theorem half_ne (z : Z) : half z ≠ 0 := (half_pos' z).ne'
@[simp] theorem half_one : half (1 : Z) = 1 := by simp [half]
@[simp] theorem half_mul (y z : Z) : half (y * z) = half y * half z := by simp [half, add_div, Real.exp_add]
@[simp] theorem half_inv (z : Z) : half z⁻¹ = (half z)⁻¹ := by simp [half, neg_div, Real.exp_neg]
theorem half_sq (z : Z) : half z ^ 2 = Z.exp z := by simp [half, Flow.exp, sq, ← Real.exp_add]
@[fun_prop] theorem continuous_half : Continuous (half (Z := Z)) := by unfold half; fun_prop
theorem continuous_half_inv : Continuous fun z : Z => (half z)⁻¹ := continuous_half.inv₀ half_ne

theorem halfMass_eq (p : 0 ≤ A) : halfMass A = ∫ z, half z * A z := by simp only [halfMass, half, fun z => abs_of_nonneg (p z)]

def move (p : Z × Z) (A : Z → ℝ) (z : Z) : ℝ := (half (p.1 * p.2))⁻¹ * A (p.1⁻¹ * z * p.2⁻¹)

theorem sqrt_smul (a : 𝓔.Fin A) (p : 0 ≤ c) : √(𝓔.E (c • A)) = c * √(𝓔.E A) := by
  rw [(𝓔.smul a p).2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq p]

theorem fin_sum {ι : Type*} (s : Finset ι) {A : ι → Z → ℝ} (h : ∀ i, 𝓔.Fin (A i)) :
    𝓔.Fin (∑ i ∈ s, A i) ∧ √(𝓔.E (∑ i ∈ s, A i)) ≤ ∑ i ∈ s, √(𝓔.E (A i)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Energy.Tame.zero.1, by simp⟩
  | cons i s _ k => simp only [Finset.sum_cons]; exact (𝓔.add (h i) k.1).imp_right fun l => by linarith

theorem fin_move (a : 𝓔.Fin A) (p) : 𝓔.Fin (move p A) ∧ 𝓔.E (move p A) = 𝓔.E A := by
  have h1 := 𝓔.transpose a
  have h2 := 𝓔.shift p.1⁻¹ h1.1
  have h3 := 𝓔.transpose h2.1
  have h4 := 𝓔.shift p.2 h3.1
  have h := 𝓔.smul h4.1 (div_pos (half_pos' p.1) (half_pos' p.2)).le
  have e : move p A = (half p.1 / half p.2) • shift p.2 (transpose (shift p.1⁻¹ (transpose A))) := by
    ext z; have := half_pos' z; have := half_pos' p.1
    simp [move, shift, transpose, ← half_sq, mul_assoc]; field_simp
  rw [← e, h4.2, h3.2, h2.2, h1.2] at h
  have := half_pos' p.1; have := half_pos' p.2
  exact ⟨h.1, h.2.trans (by simp only [← half_sq, half_inv]; field_simp)⟩

theorem continuous_move (a : Integrable A) : Continuous fun p : (Z × Z) × Z × Z => ∫ z, |move p.1 A z - move p.2 A z| := by
  have m (p : Z × Z) : MeasurePreserving fun z => p.1⁻¹ * z * p.2⁻¹ := (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _)
  let F (p : Z × Z) := (half (p.1 * p.2))⁻¹ • Lp.compMeasurePreserving _ (m p) (a.toL1 A)
  have c : Continuous F := (continuous_half_inv.comp continuous_mul).smul <| Continuous.compMeasurePreservingLp (f := fun _ => a.toL1 A)
    (g := ContinuousMap.curry ⟨fun p : (Z × Z) × Z => p.1.1⁻¹ * p.2 * p.1.2⁻¹, by fun_prop⟩) continuous_const (map_continuous _) m ENNReal.one_ne_top
  have e (p) : F p =ᵐ[volume] move p A := (Lp.coeFn_smul _ _).trans
    (((Lp.coeFn_compMeasurePreserving _ (m p)).trans ((m p).quasiMeasurePreserving.ae_eq_comp a.coeFn_toL1)).const_smul (half (p.1 * p.2))⁻¹)
  refine (c.fst'.dist c.snd').congr fun p => ?_
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae ((e p.1).comp₂ dist (e p.2))

theorem closed (b : IsOpenProfile B) {K : Set Z} (k : IsCompact K) (r : ℝ)
    (h : ∀ ε > 0, ∃ A, 𝓔.Fin A ∧ 𝓔.E A ≤ c ∧ (∀ z, A z ≤ K.indicator 1 z * r) ∧ ∫ z, |A z - B z| ≤ ε) : 𝓔.Fin B ∧ 𝓔.E B ≤ c := by
  choose A f e l n using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨M, t, -, one⟩ := 𝓔.exists_one_le k isOpen_univ (subset_univ _)
  refine 𝓔.lsc b (𝓔.profile (t.smul (abs_nonneg r)).1) (fun n => ⟨f n, e n, fun z => (l n z).trans ?_⟩)
    (squeeze_zero (fun _ => by positivity) n tendsto_one_div_add_atTop_nhds_zero_nat)
  by_cases m : z ∈ K
  · simpa [m] using (le_abs_self r).trans (le_mul_of_one_le_right (abs_nonneg r) (one z m))
  · simpa [m] using mul_nonneg (abs_nonneg r) (t.nonneg z)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {u : X → ℝ} {p q : X → Z × Z} {K : Set (Z × Z)}

theorem move_le (a : IsBdd A) (k : IsCompact K) : ∃ L r, IsCompact L ∧ ∀ p ∈ K, ∀ z, |move p A z| ≤ L.indicator 1 z * r := by
  obtain ⟨r, h⟩ := a.bdd
  obtain ⟨s, l⟩ := k.exists_bound_of_continuousOn (continuous_half_inv.comp continuous_mul).continuousOn
  refine ⟨(fun x : (Z × Z) × Z => x.1.1 * x.2 * x.1.2) '' K ×ˢ tsupport A, s * r, (k.prod a.compact).image (by fun_prop), fun p m z => ?_⟩
  classical
  rw [indicator_apply]
  split_ifs with n
  · exact (norm_mul_le_of_le (l p m) (h _)).trans_eq (one_mul _).symm
  · rw [move, image_eq_zero_of_notMem_tsupport (f := A) fun h => n ⟨(p, _), ⟨m, h⟩, by group⟩]; simp

theorem average_dist (a : IsBdd A) (k : IsCompact K) (i : Integrable u μ) (n : ∀ x, 0 ≤ u x) (mp : Measurable p) (mq : Measurable q)
    (hp : ∀ x, u x ≠ 0 → p x ∈ K) (hq : ∀ x, u x ≠ 0 → q x ∈ K) :
    ∫ z, |∫ x, u x * move (p x) A z ∂μ - ∫ x, u x * move (q x) A z ∂μ| ≤ ∫ x, u x * (∫ z, |move (p x) A z - move (q x) A z|) ∂μ := by
  obtain ⟨L, r, l, b⟩ := move_le a k
  have j {p : X → Z × Z} (m : Measurable p) (h : ∀ x, u x ≠ 0 → p x ∈ K) : Integrable (fun y : Z × X => u y.2 * move (p y.2) A y.1) (volume.prod μ) := by
    have := a.measurable
    refine ((((integrable_indicator_iff l.measurableSet).2 (integrableOn_const (C := (1 : ℝ)) l.measure_ne_top)).mul_const r).mul_prod i).mono'
      (i.1.comp_snd.mul (Measurable.aestronglyMeasurable (by unfold move; fun_prop))) (.of_forall fun y => ?_)
    by_cases e : u y.2 = 0
    · simp [e]
    rw [mul_comm]; exact norm_mul_le_of_le (b _ (h _ e) _) (abs_of_nonneg (n _)).le
  have d := (j mp hp).sub (j mq hq)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) d.integral_norm_prod_left ?_).trans_eq ?_
  · filter_upwards [(j mp hp).prod_right_ae, (j mq hq).prod_right_ae] with z f g
    rw [← integral_sub f g]; exact abs_integral_le_integral_abs
  · rw [integral_integral_swap (by exact d.norm)]; simp [← mul_sub, abs_of_nonneg (n _), integral_const_mul]

theorem average (a : 𝓔.Fin A) (k : IsCompact K) (i : Integrable u μ) (n : ∀ x, 0 ≤ u x) (m : Measurable p) (h : ∀ x, u x ≠ 0 → p x ∈ K)
    (c : Continuous B) (e : ∀ z, B z = ∫ x, u x * move (p x) A z ∂μ) : 𝓔.Tame B ∧ √(𝓔.E B) ≤ (∫ x, u x ∂μ) * √(𝓔.E A) := by
  wlog o : 1 ∈ K generalizing K
  · exact this (k.insert 1) (fun x n => .inr (h x n)) (.inl rfl)
  have bdd := (𝓔.profile a).isBdd
  obtain ⟨L, r, l, b⟩ := move_le bdd k
  have le {p : X → Z × Z} (h : ∀ x, u x ≠ 0 → p x ∈ K) (z) : ‖∫ x, u x * move (p x) A z ∂μ‖ ≤ L.indicator 1 z * (r * ∫ x, u x ∂μ) := by
    rw [← mul_assoc, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i.const_mul _) (.of_forall fun x => ?_)
    by_cases e : u x = 0
    · simp [e]
    rw [mul_comm]; exact norm_mul_le_of_le (b _ (h _ e) _) (abs_of_nonneg (n _)).le
  rw [Real.sqrt_le_left (mul_nonneg (integral_nonneg n) (Real.sqrt_nonneg _))]
  refine (closed (.of_continuous c (.intro l fun z n => by simpa [e, n] using le h z)
    fun z => e z ▸ integral_nonneg fun x => mul_nonneg (n x) ((𝓔.profile (fin_move a _).1).nonneg z)) l (r * ∫ x, u x ∂μ) fun ε q => ?_).imp_left (⟨·, c⟩)
  let s := SimpleFunc.approxOn p m K 1 o
  have mem (j x) : s j x ∈ K := SimpleFunc.approxOn_mem m o j x
  have d := continuous_move bdd.integrable
  obtain ⟨C, hC⟩ := (k.prod k).exists_bound_of_continuousOn d.continuousOn
  have t : Tendsto (fun j => ∫ x, u x * (∫ z, |move (s j x) A z - move (p x) A z|) ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j => i.1.mul (d.measurable.comp ((s j).measurable.prodMk m)).aestronglyMeasurable)
      (i.norm.mul_const C) (fun j => .of_forall fun x => ?_) (.of_forall fun x => ?_) <;> by_cases e : u x = 0
    · simp [e]
    · exact norm_mul_le_of_le le_rfl (hC (s j x, p x) ⟨mem j x, h x e⟩)
    · simp [e]
    · simpa using ((d.tendsto _).comp ((SimpleFunc.tendsto_approxOn m o (subset_closure (h x e))).prodMk_nhds
        (tendsto_const_nhds (x := p x)))).const_mul (u x)
  obtain ⟨j, t⟩ := (t.eventually_le_const (u := ε) (by simpa)).exists
  have pos (y) : 0 ≤ ∫ x, (s j ⁻¹' {y}).indicator u x ∂μ := integral_nonneg (indicator_nonneg fun x _ => n x)
  have f := fin_sum (s j).range fun y => (𝓔.smul (fin_move a y).1 (pos y)).1
  have sum (g : Z × Z → ℝ) : ∑ y ∈ (s j).range, (∫ x, (s j ⁻¹' {y}).indicator u x ∂μ) * g y = ∫ x, u x * g (s j x) ∂μ := by
    classical
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (i.indicator ((s j).measurableSet_fiber y)).mul_const _]
    simp [indicator_apply]
  simp only [sqrt_smul (fin_move a _).1 (pos _), (fin_move a _).2] at f
  rw [sum fun _ => _, integral_mul_const] at f
  refine ⟨_, f.1, (Real.sqrt_le_iff.1 f.2).2, ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum, e]
  exact ⟨fun z => (le_abs_self _).trans (le (fun x _ => mem j x) z), (average_dist bdd k i n (s j).measurable m (fun x _ => mem j x) h).trans t⟩

end

theorem conv_eq_move (A B : Z → ℝ) (z) : conv A B z = ∫ y, half y * B y * move (1, y) A z := by
  rw [conv]; congr 1; ext y; have := half_pos' y; simp [move]; field_simp

theorem smooth (a : 𝓔.Fin A) (b : IsBdd B) (p : 0 ≤ B) : 𝓔.Tame (conv A B) ∧ √(𝓔.E (conv A B)) ≤ halfMass B * √(𝓔.E A) :=
  halfMass_eq p ▸ average a (isCompact_singleton.prod b.compact) (b.continuous_mul continuous_half).integrable
    (fun y => mul_nonneg (half_pos' y).le (p y)) measurable_prodMk_left (fun _ n => ⟨rfl, subset_tsupport _ (right_ne_zero_of_mul n)⟩)
    (continuous_conv (𝓔.profile a).isBdd b) (conv_eq_move A B)

theorem halfMass_pos (c : Continuous A) (k : HasCompactSupport A) {z} (n : A z ≠ 0) : 0 < halfMass A :=
  (continuous_half.mul c.abs).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) k.abs.mul_left
    (fun y => mul_nonneg (half_pos' y).le (abs_nonneg _)) (by simpa)

def Central {E : Type*} (f : Z → E) : Prop := ∀ x y, f (x * y) = f (y * x)

structure IsMollifier (𝓔 : Energy Z) (β : Z → ℝ) : Prop where
  tame : 𝓔.Tame β
  central : Central β
  one : halfMass β = 1

theorem bdd (a : 𝓔.Tame A) : IsBdd A := (𝓔.profile a.1).isBdd

theorem exists_mollifierFilter (𝓔 : Energy Z) {δ : ℝ} (p : 0 < δ) : ∃ β, IsMollifier 𝓔 β ∧ support β ⊆ ball 1 δ := by
  obtain ⟨A, a, c, pos, s⟩ := 𝓔.bump (ball_mem_nhds 1 p)
  let B (z : Z) := ∫ g : Z.ker, A ((g : Z)⁻¹ * z * g) ∂haar Z
  have k : Continuous fun g : Z.ker => ((g : Z), (g : Z)⁻¹) := by fun_prop
  have t : 𝓔.Tame B := (average (μ := haar Z) a (isCompact_range k) (integrable_const 1) (fun _ => zero_le_one) k.measurable (fun g _ => ⟨g, rfl⟩)
    (continuous_mean (by fun_prop)) (by simp [move])).1
  have q := halfMass_pos t.2 t.compact (z := 1) (by simp [B, pos.ne'])
  refine ⟨(halfMass B)⁻¹ • B, ⟨t.smul (by positivity), fun x y => congrArg ((halfMass B)⁻¹ * ·) (?_ : B _ = B _), ?_⟩, fun z n => ?_⟩
  · refine (integral_mul_left_eq_self _ (toKer Z x)).symm.trans (congrArg _ (funext fun g => congrArg A ?_))
    rw [Subgroup.coe_mul, coe_toKer, Z.phase_apply, mul_assoc (Z.real _), mul_assoc _ (x * y), ← mul_assoc (x * y), ← Z.real_comm]; group
  · rw [halfMass]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 q), mul_left_comm (Real.exp _), integral_const_mul]
    exact inv_mul_cancel₀ q.ne'
  · obtain ⟨g, n⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul n)
    rw [mem_ball, ← dist_mul_left (g : Z)⁻¹, ← dist_mul_right _ _ (g : Z), mul_one, inv_mul_cancel]
    exact s (subset_tsupport _ n)

def mollifierFilter (𝓔 : Energy Z) : Filter (Z → ℝ) := comap support (𝓝 1).smallSets ⊓ 𝓟 {β | IsMollifier 𝓔 β}

instance : (mollifierFilter 𝓔).NeBot := ((nhds_basis_ball.smallSets.comap _).inf_principal _).neBot_iff.2 fun p => (exists_mollifierFilter 𝓔 p).imp fun _ => And.symm

theorem eventually_mollifierFilter (𝓔 : Energy Z) {U} (h : U ∈ 𝓝 1) : ∀ᶠ β in mollifierFilter 𝓔, support β ⊆ U ∧ IsMollifier 𝓔 β :=
  inter_mem_inf (preimage_mem_comap (eventually_smallSets_subset.2 h)) (mem_principal_self _)

theorem tendsto_mollifierFilter (𝓔 : Energy Z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Z → E} (c : Continuous f) :
    Tendsto (fun β : Z → ℝ => ∫ z, (half z * β z) • f z) (mollifierFilter 𝓔) (𝓝 (f 1)) := by
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (eventually_mollifierFilter 𝓔 (c.tendsto 1 (closedBall_mem_nhds _ p))).mono fun β ⟨s, h⟩ => ?_
  have b := (bdd h.tame).continuous_mul continuous_half
  have o := halfMass_eq h.tame.nonneg ▸ h.one
  rw [mem_closedBall_iff_norm, ← one_smul ℝ (f 1), ← one_mul ε, ← o, ← integral_smul_const, ← integral_mul_const,
    ← integral_sub (b.integrable_smul c) (b.integrable_smul continuous_const)]
  refine norm_integral_le_of_norm_le (b.integrable.mul_const ε) (.of_forall fun z => ?_)
  by_cases e : β z = 0
  · simp [e]
  have n := mul_nonneg (half_pos' z).le (h.tame.nonneg z)
  grw [← smul_sub, norm_smul, Real.norm_of_nonneg n, mem_closedBall_iff_norm.1 (s e)]

theorem of_mollifierFilter (a : IsOpenProfile A) (h : ∀ β, IsMollifier 𝓔 β → 𝓔.Fin (conv A β) ∧ 𝓔.E (conv A β) ≤ c) : 𝓔.Fin A ∧ 𝓔.E A ≤ c := by
  have k := (isCompact_singleton (x := (1 : Z))).prod (isCompact_closedBall (1 : Z) 1)
  obtain ⟨L, r, l, b⟩ := move_le a.isBdd k
  refine closed a l r fun ε p => ?_
  have t := tendsto_mollifierFilter 𝓔 ((continuous_move a.isBdd.integrable).comp (f := fun y => ((1, y), 1)) (by fun_prop))
  obtain ⟨β, ⟨s, m⟩, t⟩ := ((eventually_mollifierFilter 𝓔 (closedBall_mem_nhds 1 one_pos)).and (t.eventually_le_const (u := ε) (by simpa [move]))).exists
  have i := ((bdd m.tame).continuous_mul continuous_half).integrable (μ := volume)
  have o := halfMass_eq m.tame.nonneg ▸ m.one
  have n (z) := mul_nonneg (half_pos' z).le (m.tame.nonneg z)
  refine ⟨_, (h β m).1, (h β m).2, fun z => ?_, le_trans ?_ t⟩
  · rw [conv_eq_move, ← one_mul (_ * r), ← o, ← integral_mul_const]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (i.mul_const _) (.of_forall fun y => ?_))
    by_cases e : β y = 0
    · simp [e]
    exact norm_mul_le_of_le (abs_of_nonneg (n y)).le (b (1, y) ⟨rfl, s e⟩ z)
  refine le_of_eq_of_le ?_ (average_dist (q := 1) a.isBdd k i n measurable_prodMk_left measurable_const
    (fun y e => ⟨rfl, s (right_ne_zero_of_mul e)⟩) (by simp))
  simp only [← conv_eq_move, Pi.one_apply, integral_mul_const, o]; simp [move]

end GaussianFoundations.Zeros.Formula
