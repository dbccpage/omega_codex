import Gln.GaussianModel.Foundations.Zeros.Riesz

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function Metric
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B C C' F : Z → ℝ} {U V : Set Z}

def corr (B C : Z → ℝ) (z : Z) : ℝ := ∫ σ, Z.exp σ * B σ * C (σ * z)

theorem Within.mono (h : Within U F) (s : tsupport F ⊆ V) : Within V F := ⟨h.1, h.2, h.3, s⟩

theorem Within.corr (b : Within U B) (c : Within V C) : Within ((tsupport B)⁻¹ * tsupport C) (corr B C) := by
  have k : IsCompact ((tsupport B)⁻¹ * tsupport C) := (IsCompact.inv b.2).mul c.2
  have s : support (Zeros.corr B C) ⊆ (tsupport B)⁻¹ * tsupport C := fun z h => by
    obtain ⟨σ, h⟩ := exists_ne_zero_of_integral_ne_zero h
    simp only [mul_ne_zero_iff] at h
    exact ⟨σ⁻¹, by simpa using subset_tsupport B h.1.2, _, subset_tsupport C h.2, by simp⟩
  have := b.1; have := c.1
  exact ⟨continuousOn_univ.1 (continuousOn_integral_of_compact_support b.2 (Continuous.continuousOn (by fun_prop))
    fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m]), .of_support_subset_isCompact k s,
    fun z => integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (b.3 _)) (c.3 _), closure_minimal s k.isClosed⟩

theorem Within.within_compl_one_corr_of_disjoint (b : Within U B) (c : Within V C) (d : Disjoint (tsupport B) (tsupport C)) : Within {1}ᶜ (Zeros.corr B C) :=
  (b.corr c).mono ((b.corr c).4.trans (subset_compl_singleton_iff.2 (one_notMem_inv_mul_iff.2 d.symm)))

theorem Energy.Tame.self (h : 𝓔.Tame A) : Within (tsupport A) A := h.within subset_rfl

theorem Within.mean (w : Within U A) {f : Z → ℝ} (c : Continuous f) {a ε : ℝ} (h : ∀ z ∈ U, |f z - a| ≤ ε) :
    |(∫ z, A z * f z) - mass A * a| ≤ mass A * ε := by
  have i {f : Z → ℝ} (c : Continuous f) : Integrable fun z => A z * f z := (w.1.mul c).integrable_of_hasCompactSupport w.2.mul_right
  rw [mass, ← integral_mul_const, ← integral_mul_const, ← integral_sub (i c) (i continuous_const)]
  refine norm_integral_le_of_norm_le (G := ℝ) (i continuous_const) (.of_forall fun z => ?_)
  by_cases e : A z = 0
  · simp [e]
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (w.3 z)]
    exact mul_le_mul_of_nonneg_left (h z (w.4 (subset_tsupport A e))) (w.3 z)

theorem Within.exp (w : Within U A) : Within U fun σ => Z.exp σ * A σ :=
  ⟨Z.continuous_exp.mul w.1, w.2.mul_left, fun σ => mul_nonneg (Z.exp_pos σ).le (w.3 σ), tsupport_mul_subset_right.trans w.4⟩

theorem Within.abs_crossCorrelation_sub_le (w : Within U F) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ α, Within (ball 1 δ) α → ∀ z, |Zeros.corr α F z - comass α * F z| ≤ comass α * ε := by
  obtain ⟨δ, q, h⟩ := Metric.uniformContinuous_iff.1 (w.2.uniformContinuous_of_continuous w.1) ε p
  exact ⟨δ, q, fun α a z => a.exp.mean (w.1.comp (continuous_mul_const z)) fun σ m =>
    (h (a := σ * z) (b := z) (by simpa using (dist_mul_right σ 1 z).trans_lt m)).le⟩

theorem RadonOn.abs_integral_crossCorrelation_sub_le {μ} (o : IsOpen U) (r : RadonOn U μ) (w : Within U F) {ε : ℝ} (p : 0 < ε) :
    ∃ δ > 0, ∀ α, Within (ball 1 δ) α → |∫ z, corr α F z ∂μ - comass α * ∫ z, F z ∂μ| ≤ comass α * ε := by
  obtain ⟨δ, q, s⟩ := IsCompact.exists_cthickening_subset_open w.2 o w.4
  obtain ⟨η, q', l⟩ := exists_pos_mul_lt p (μ.real (cthickening δ (tsupport F)))
  obtain ⟨δ', q'', h⟩ := w.abs_crossCorrelation_sub_le q'
  refine ⟨min δ δ', lt_min q q'', fun α a => ?_⟩
  have t : tsupport (corr α F) ⊆ cthickening δ (tsupport F) := (a.corr w).4.trans <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine mem_cthickening_of_dist_le _ y _ _ hy ?_
    have := (mem_ball.1 (a.4 hx)).le.trans (min_le_left _ _)
    rwa [← dist_inv_inv, inv_inv, inv_one, ← dist_mul_right x 1 y, one_mul] at this
  rw [← integral_const_mul, ← integral_sub (r.integrable ((a.corr w).mono (t.trans s))) ((r.integrable w).const_mul _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cthickening δ (tsupport F)) fun z m => by
      simp [image_eq_zero_of_notMem_tsupport fun a => m (t a), image_eq_zero_of_notMem_tsupport (f := F) fun a => m (self_subset_cthickening _ a)]]
  refine (norm_setIntegral_le_of_norm_le_const (E := ℝ) (r.finite (IsCompact.cthickening w.2) s)
    fun z _ => h α (a.mono (a.4.trans (ball_subset_ball (min_le_right _ _)))) z).trans ?_
  have : 0 ≤ comass α := integral_nonneg a.exp.3
  nlinarith

namespace Energy

theorem Tame.mass_add (a : 𝓔.Tame A) (b : 𝓔.Tame B) : mass (A + B) = mass A + mass B := integral_add a.integrable b.integrable
theorem Tame.comass_add (a : 𝓔.Tame A) (b : 𝓔.Tame B) : comass (A + B) = comass A + comass B := by
  simpa only [comass, Pi.add_apply, mul_add] using integral_add a.integrable_exp b.integrable_exp

theorem len_comm (A B C) : 𝓔.len A B C = 𝓔.len A C B := by simp only [len, add_right_comm A B C]; ring

theorem len_add (c : 𝓔.Tame C) (c' : 𝓔.Tame C') : 𝓔.len 0 B (C + C') = 𝓔.len 0 B C + 𝓔.len C B C' := by
  simp only [len, zero_add, c.mass_add c', c.comass_add c', add_comm C B, add_assoc]; ring

theorem _root_.GaussianFoundations.Zeros.eq_zero_or_of_disjoint (d : Disjoint (tsupport B) (tsupport C)) (z) : B z = 0 ∨ C z = 0 := by
  by_contra! h; exact d.notMem_of_mem_left (subset_tsupport B h.1) (subset_tsupport C h.2)

theorem len_mono (b : 𝓔.Tame B) (c : 𝓔.Tame C) (c' : 𝓔.Tame C') (d : Disjoint (tsupport B) (tsupport C')) (l : C ≤ C') :
    𝓔.len 0 B C ≤ 𝓔.len 0 B C' := by
  have h := (𝓔.lattice (b.add c).1 c'.1).2.2
  have e z : max (B z + C z) (C' z) = B z + C' z ∧ min (B z + C z) (C' z) = C z := by
    have := eq_zero_or_of_disjoint d z; have := l z; have : 0 ≤ B z := b.nonneg z; have : 0 ≤ C z := c.nonneg z
    grind
  rw [show (B + C) ⊔ C' = B + C' from funext fun z => (e z).1, show (B + C) ⊓ C' = C from funext fun z => (e z).2,
    b.mass_add c, b.mass_add c', b.comass_add c, b.comass_add c'] at h
  simp only [len, zero_add]; linarith

theorem len_leftShift₂ (b : 𝓔.Tame B) (c : 𝓔.Tame C) (z) : 𝓔.len 0 (leftShift₂ z B) (leftShift₂ z C) = Z.exp z * 𝓔.len 0 B C := by
  have m (A : Z → ℝ) : mass (leftShift₂ z A) = mass A := integral_mul_left_eq_self ..
  have n (A : Z → ℝ) : comass (leftShift₂ z A) = Z.exp z * comass A := by
    rw [comass, ← integral_mul_left_eq_self _ z]; simp [leftShift₂, mul_assoc, integral_const_mul, comass]
  have : 𝓔.E (leftShift₂ z B + leftShift₂ z C) = _ := ((b.add c).leftShift₂_energy z).2
  simp only [len, zero_add, m, n, this, (b.leftShift₂_energy z).2, (c.leftShift₂_energy z).2, energy_zero]; ring

theorem len_shift (b : 𝓔.Tame B) (c : 𝓔.Tame C) (z) : 𝓔.len 0 (Zeros.shift z B) (Zeros.shift z C) = Z.exp z * 𝓔.len 0 B C := by
  have m (A : Z → ℝ) : mass (Zeros.shift z A) = mass A := integral_mul_right_eq_self ..
  have n (A : Z → ℝ) : comass (Zeros.shift z A) = Z.exp z * comass A := by
    rw [comass, ← integral_mul_right_eq_self _ z, comass, ← integral_const_mul]; congr 1; ext; simp [Zeros.shift]; ring
  have : 𝓔.E (Zeros.shift z B + Zeros.shift z C) = _ := (𝓔.shift z (b.add c).1).2
  simp only [len, zero_add, m, n, this, (𝓔.shift z b.1).2, (𝓔.shift z c.1).2, energy_zero]; ring

theorem Crosses.radon {κ} (k : 𝓔.Crosses κ) : RadonOn {1}ᶜ κ := by
  refine ⟨by simpa using k.one, fun c s => k.finite c fun m => s m rfl, ?_⟩
  have : SigmaFinite κ := ⟨⟨⟨fun n => {1} ∪ (closedBall 1 n \ ball 1 (1 / (n + 1))), fun _ => trivial, fun n => measure_union_lt_top (by simp [k.one])
    (k.finite ((isCompact_closedBall ..).diff isOpen_ball) fun m => m.2 (mem_ball_self (by positivity))), iUnion_eq_univ_iff.2 fun z => by
      by_cases e : z = 1; exact ⟨0, .inl e⟩
      exact ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist z 1)).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (dist_pos.2 e)))).exists.imp fun n h => .inr ⟨h.1, not_lt.2 h.2⟩⟩⟩⟩
  infer_instance

variable (𝓔)

theorem measure_ext {μ ν : Measure Z} (r : RadonOn {1}ᶜ μ) (r' : RadonOn {1}ᶜ ν)
    (h : ∀ B C, 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → ∫ z, corr B C z ∂μ = ∫ z, corr B C z ∂ν) : μ = ν := by
  have tame {C} (c : 𝓔.Tame C) (s : tsupport C ⊆ {1}ᶜ) : ∫ z, C z ∂μ = ∫ z, C z ∂ν := eq_of_forall_dist_le fun ε p => by
    obtain ⟨δ, q, e⟩ := r.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (c.within s) (half_pos p)
    obtain ⟨δ', q', e'⟩ := r'.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (c.within s) (half_pos p)
    obtain ⟨α, f, k, pos, t⟩ := 𝓔.bump (inter_mem (inter_mem (ball_mem_nhds 1 q) (ball_mem_nhds 1 q'))
      ((isClosed_tsupport C).compl_mem_nhds fun m => s m rfl))
    have a : 𝓔.Tame α := ⟨f, k⟩
    simp only [subset_inter_iff] at t
    have p : 0 < comass α := a.self.exp.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) a.self.exp.2 a.self.exp.3 (by simpa using pos.ne')
    have e := e α (a.within t.1.1); have e' := e' α (a.within t.1.2)
    rw [h α C a c (subset_compl_iff_disjoint_right.1 t.2)] at e
    rw [Real.dist_eq]; rw [abs_le] at *; constructor <;> nlinarith
  have le {μ ν : Measure Z} (r : RadonOn {1}ᶜ μ) (r' : RadonOn {1}ᶜ ν)
      (h : ∀ C, 𝓔.Tame C → tsupport C ⊆ {1}ᶜ → ∫ z, C z ∂μ = ∫ z, C z ∂ν) {F} (w : Within {1}ᶜ F) : ∫ z, F z ∂μ ≤ ∫ z, F z ∂ν := by
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (μ.real (tsupport F))
    obtain ⟨A, a, le, ge⟩ := 𝓔.exists_tame_le w.1 w.2 w.3 q
    have s := tsupport_subset_of_le a.nonneg le
    have wa := a.within (s.trans w.4)
    have := norm_setIntegral_le_of_norm_le_const (f := fun z => F z - A z) (C := η) (r.finite w.2 w.4) fun z _ => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (le z))]; linarith [ge z]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z m => by
      simp [image_eq_zero_of_notMem_tsupport m, image_eq_zero_of_notMem_tsupport fun a => m (s a)],
      integral_sub (r.integrable w) (r.integrable wa), h A a wa.4] at this
    linarith [(abs_le.1 this).2, integral_mono (r'.integrable wa) (r'.integrable w) le]
  exact r.ext isOpen_compl_singleton r' fun F w => (le r r' (fun _ => tame) w).antisymm (le r' r (fun _ c s => (tame c s).symm) w)

theorem exists_measure (twist : ∀ A B C, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → 𝓔.len A B C = 𝓔.len 0 B C) :
    ∃ κ, RadonOn {1}ᶜ κ ∧ ∀ B C, 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → ∫ z, corr B C z ∂κ = 𝓔.len 0 B C := by
  have ex B (b : 𝓔.Tame B) := 𝓔.riesz (isClosed_tsupport B).isOpen_compl (φ := 𝓔.len 0 B)
    (fun C C' c c' _ s => by rw [len_add c c', twist _ _ _ c b c' (subset_compl_iff_disjoint_left.1 s)])
    fun C C' c c' s => len_mono b c c' (subset_compl_iff_disjoint_left.1 s)
  choose! μ r hμ using ex
  choose α a sα one using fun n : ℕ => 𝓔.exists_mass_one (ball_mem_nhds 1 (Nat.one_div_pos_of_nat (n := n)))
  have small {W} (h : W ∈ 𝓝 (1 : Z)) : ∀ᶠ n in atTop, tsupport (α n) ⊆ W :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset h)).mono fun n => (sα n).trans
  have int {F} (w : Within {1}ᶜ F) : ∀ᶠ n in atTop, Integrable F (μ (α n)) :=
    (small ((isClosed_tsupport F).compl_mem_nhds fun m => w.4 m rfl)).mono fun n s => (r _ (a n)).integrable (w.mono (subset_compl_comm.1 s))
  have lim {B C} (b : 𝓔.Tame B) (c : 𝓔.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
      Tendsto (fun n => ∫ z, corr B C z ∂μ (α n)) atTop (𝓝 (𝓔.len 0 B C)) := by
    have := b.2; have := c.2; have := (r C c).sfinite
    obtain ⟨δ, q, s⟩ := IsCompact.exists_cthickening_subset_open b.compact (isClosed_tsupport C).isOpen_compl d.subset_compl_right
    have fin := (r C c).finite (IsCompact.cthickening b.compact) s
    refine Metric.tendsto_nhds.2 fun ε p => ?_
    obtain ⟨η, q', l⟩ := exists_pos_mul_lt p ((μ C).real (cthickening δ (tsupport B)))
    obtain ⟨δ', q'', u⟩ := Metric.uniformContinuous_iff.1 (b.compact.uniformContinuous_of_continuous b.2) η q'
    filter_upwards [small (ball_mem_nhds 1 q), small (ball_mem_nhds 1 q'')] with n t t'
    have := (a n).2; have := (r _ (a n)).sfinite
    have mem {x y} (hx : x ∈ tsupport B) (hy : y ∈ tsupport (α n)) : x * y ∈ cthickening δ (tsupport B) :=
      mem_cthickening_of_dist_le _ x _ _ hx (by simpa using ((dist_mul_left x y 1).trans_lt (t hy)).le)
    have swap (ν : Measure Z) [SFinite ν] (f : Z → Z → ℝ) (k : Continuous (uncurry f)) {K} (c : IsCompact K) (fin : ν K < ⊤)
        (s : ∀ z x, f z x ≠ 0 → z ∈ K ∧ x ∈ tsupport B) : ∫ z, (∫ x, f z x) ∂ν = ∫ x, ∫ z, f z x ∂ν :=
      integral_integral_swap <| (integrableOn_iff_integrable_of_support_subset (s := K ×ˢ tsupport B) fun p => s p.1 p.2).1 <|
        k.continuousOn.integrableOn_of_subset_isCompact (c.prod b.compact) (c.prod b.compact).measurableSet subset_rfl
          (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top fin (IsCompact.measure_lt_top b.compact)).ne)
    have e : ∫ z, corr B C z ∂μ (α n) = ∫ z, (∫ x, B x * α n (x⁻¹ * z)) ∂μ C := by
      have k := (IsCompact.inv b.compact).mul c.compact
      unfold corr
      rw [swap _ _ (by fun_prop) k ((r _ (a n)).finite k ?_), swap _ _ (by fun_prop) (IsCompact.cthickening b.compact) fin]
      · congr 1; ext x; simp only [integral_const_mul]
        by_cases m : x ∈ tsupport B
        swap; simp [image_eq_zero_of_notMem_tsupport m]
        have h1 := hμ _ (a n) _ (c.tame_leftShift x⁻¹) (by rw [tsupport_leftShift₂, inv_inv]; exact fun y h h' => s (mem m h') h)
        have h2 := hμ _ c _ ((a n).tame_leftShift x) (by rw [tsupport_leftShift₂]; exact fun y h => s (by simpa using mem m h))
        have h3 := len_leftShift₂ (a n) (c.tame_leftShift x⁻¹) x
        rw [show leftShift₂ x (leftShift₂ x⁻¹ C) = C by ext; simp [leftShift₂], len_comm, ← h1, ← h2] at h3
        simp only [leftShift₂, inv_inv] at h3; rw [h3]; ring
      · intro z x h; rw [mul_ne_zero_iff] at h
        exact ⟨by simpa using mem (subset_tsupport B h.1) (subset_tsupport (α n) h.2), subset_tsupport B h.1⟩
      · intro z x h; simp only [mul_ne_zero_iff] at h
        exact ⟨⟨x⁻¹, by simpa using subset_tsupport B h.1.2, _, subset_tsupport C h.2, by simp⟩, subset_tsupport B h.1.2⟩
      · rintro _ ⟨x, hx, y, hy, rfl⟩ h; exact s (by simpa using mem hx h) hy
    have e' z : ∫ x, B x * α n (x⁻¹ * z) = ∫ y, α n y * B (z * y⁻¹) := by
      rw [← integral_div_left_eq_self _ volume z]; simp [div_eq_mul_inv, mul_comm]
    have off z (m : z ∉ cthickening δ (tsupport B)) : ∫ y, α n y * B (z * y⁻¹) = 0 := by
      by_contra h; obtain ⟨y, h⟩ := exists_ne_zero_of_integral_ne_zero h; rw [mul_ne_zero_iff] at h
      exact m (by simpa using mem (subset_tsupport B h.2) (subset_tsupport (α n) h.1))
    have i : Integrable (fun z => ∫ y, α n y * B (z * y⁻¹)) (μ C) := integrable_of_finite
      (continuousOn_univ.1 (continuousOn_integral_of_compact_support (a n).compact (Continuous.continuousOn (by fun_prop))
        fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m])) (.intro (IsCompact.cthickening b.compact) off)
      ((measure_mono (closure_minimal (support_subset_iff'.2 off) isClosed_cthickening)).trans_lt fin)
    simp only [e, e']
    rw [len_comm, ← hμ C c B b d.subset_compl_right, dist_eq_norm, ← integral_sub i ((r C c).integrable (b.within d.subset_compl_right)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cthickening δ (tsupport B)) fun z m => by
        simp [off z m, image_eq_zero_of_notMem_tsupport (f := B) fun a => m (self_subset_cthickening _ a)]]
    refine (norm_setIntegral_le_of_norm_le_const (C := η) fin fun z _ => ?_).trans_lt (by linarith)
    simpa [one] using ((a n).within t').mean (f := fun y => B (z * y⁻¹)) (by fun_prop) (a := B z) (ε := η) fun y m =>
      (u (by rw [← dist_mul_right _ _ y, dist_comm]; simpa using (dist_mul_left z y 1).trans_lt m)).le
  have ex F (w : Within {1}ᶜ F) : ∃ x, 0 ≤ x ∧ Tendsto (fun n => ∫ z, F z ∂μ (α n)) (hyperfilter ℕ) (𝓝 x) := by
    obtain ⟨C, c, s, ge⟩ := 𝓔.exists_one_le w.2 isOpen_compl_singleton w.4
    obtain ⟨δ, q, e⟩ := c.self.abs_crossCorrelation_sub_le one_half_pos
    obtain ⟨B, f, k, pos, t⟩ := 𝓔.bump (inter_mem (ball_mem_nhds 1 q) ((isClosed_tsupport C).compl_mem_nhds fun m => s m rfl))
    have b : 𝓔.Tame B := ⟨f, k⟩
    rw [subset_inter_iff, subset_compl_iff_disjoint_right] at t
    have p : 0 < comass B := b.self.exp.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) b.self.exp.2 b.self.exp.3 (by simpa using pos.ne')
    obtain ⟨y, hy⟩ := w.1.exists_forall_ge_of_hasCompactSupport w.2
    have v := b.self.within_compl_one_corr_of_disjoint c.self t.2
    have n : 0 ≤ F y := w.3 y
    have le z : F z ≤ 2 * F y / comass B * corr B C z := by
      by_cases m : z ∈ tsupport F
      · have : comass B / 2 ≤ corr B C z := by nlinarith [(abs_le.1 (e B (b.within t.1) z)).1, ge z m]
        grw [← this, hy z]; field_simp; rfl
      · rw [image_eq_zero_of_notMem_tsupport m]; exact mul_nonneg (by positivity) (v.3 z)
    obtain ⟨x, m, h⟩ := (isCompact_Icc (a := 0) (b := 2 * F y / comass B * 𝓔.len 0 B C + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun n => ∫ z, F z ∂μ (α n)) <| Nat.hyperfilter_le_atTop <| by
        filter_upwards [int w, int v, ((lim b c t.2).const_mul (2 * F y / comass B)).eventually (ge_mem_nhds (lt_add_one _))] with n i j h
        exact ⟨integral_nonneg w.3, (integral_mono i (j.const_mul _) le).trans (by rwa [integral_const_mul])⟩
    exact ⟨x, m.1, h⟩
  choose! φ n hφ using ex
  obtain ⟨κ, r, h⟩ := Zeros.riesz isOpen_compl_singleton (fun F G w w' => tendsto_nhds_unique_of_eventuallyEq (hφ _ (w.add w'))
    ((hφ F w).add (hφ G w')) (Nat.hyperfilter_le_atTop (((int w).and (int w')).mono fun n h => integral_add h.1 h.2))) n
  refine ⟨κ, r, fun B C b c d => ?_⟩
  have v := b.self.within_compl_one_corr_of_disjoint c.self d
  exact (h _ v).trans (tendsto_nhds_unique (hφ _ v) ((lim b c d).mono_left Nat.hyperfilter_le_atTop))

theorem exists_crosses (twist : ∀ A B C, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame C → Disjoint (tsupport B) (tsupport C) → 𝓔.len A B C = 𝓔.len 0 B C) :
    ∃ κ, 𝓔.Crosses κ := by
  obtain ⟨κ, r, h⟩ := 𝓔.exists_measure twist
  have := r.sfinite
  have map {κ : Measure Z} (r : RadonOn {1}ᶜ κ) (e : Z ≃ₜ Z) (o : e 1 = 1) : RadonOn {1}ᶜ (κ.map e) := by
    have := r.sfinite
    refine ⟨?_, fun k s => ?_, inferInstance⟩ <;> rw [e.measurableEmbedding.map_apply]
    · exact measure_mono_null (fun z m => by simpa using e.injective (by simpa [o] using m : e z = e 1)) r.null
    · exact r.finite (e.isCompact_preimage.2 k) fun z m h => s m (by rw [h]; exact o)
  refine ⟨κ, by simpa using r.null, fun k m => r.finite k (by simpa), fun g => ?_, ?_, fun a b c d => (twist _ _ _ a b c d).trans (h _ _ b c d).symm⟩
  · let e := (Homeomorph.mulLeft g).trans (.mulRight g⁻¹)
    refine 𝓔.measure_ext (map r e (by simp [e])) r fun B C b c d => (e.measurableEmbedding.integral_map _).trans ?_
    have s (A : Z → ℝ) : tsupport (Zeros.shift g A) = _ := tsupport_comp_eq_preimage A (Homeomorph.mulRight g⁻¹)
    refine mul_left_cancel₀ (Z.exp_pos g).ne' ?_
    rw [h B C b c d, ← len_shift b c, ← h _ _ (b.shift g) (c.shift g) (by rw [s, s]; exact d.preimage _), ← integral_const_mul]
    congr 1; ext z; symm
    rw [corr, corr, ← integral_mul_right_eq_self _ g, ← integral_const_mul]; congr 1; ext σ
    simp [Zeros.shift, e, mul_assoc]; ring
  · have k : Continuous fun z => (Z.exp z)⁻¹ := Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne'
    suffices (κ.withDensity fun z => .ofReal (Z.exp z)⁻¹).inv = κ from (congrArg Measure.inv this.symm).trans (Measure.inv_inv _)
    refine 𝓔.measure_ext (map ⟨withDensity_absolutelyContinuous _ _ r.null, fun c s => ?_, inferInstance⟩ (.inv Z) inv_one) r
      fun B C b c d => ((Homeomorph.inv Z).measurableEmbedding.integral_map _).trans ?_
    · rw [withDensity_apply']; exact setLIntegral_lt_top_of_isCompact (r.finite c s).ne c (continuous_real_toNNReal.comp k)
    have e z : corr B C z⁻¹ = Z.exp z * corr C B z := by
      rw [corr, corr, ← integral_mul_right_eq_self _ z, ← integral_const_mul]; congr 1; ext σ; simp; ring
    rw [h B C b c d, len_comm, ← h C B c b d.symm, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    simp [e, (Z.exp_pos _).le, (Z.exp_pos _).ne']

end GaussianFoundations.Zeros.Energy
