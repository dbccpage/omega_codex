import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.VaryingDepth
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Smoothing
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SmoothMarkingFibres

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

namespace Step

section

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {𝒞 : T.Curves G g} {bad : Finset ℕ} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {z' : Marking G g} {x X : Pt K}
  {Z : Set (Pt K)} {h h' y : RealFiltration G.Sub} {u₀ u M M' N L r X₀ δ ε κ ω : ℝ}

theorem boundedBy_mono (b : 𝒞.BoundedBy M) (le : M ≤ M') : 𝒞.BoundedBy M' :=
  ⟨b.two_le.trans le, fun p h => (b.bad_le p h).trans le, fun r h k => (b.doubling r h k).trans (by gcongr),
    fun h k l x => le_trans (by gcongr) (b.conductor h k l x)⟩

theorem norm_add_le (hz : IsStepMarking g u₀ M z) (hM : 1000 ≤ M) (X : Pt K) : ‖T.stepEta z X‖ + 3 ≤ 11 * M ^ 2 := by
  linarith [hz.norm_stepEta_le T X (by linarith), big hM 1 2]

theorem Close.move {d : Λ} (c : Close d ε h y) (hd : 0 ≤ d) (hz : IsStepMarking g u₀ M z) (hM : 1000 ≤ M) (ε1 : ε ≤ 1)
    (dh : dist h h' ≤ 3 * M⁻¹ ^ 6) (dy : dist y (T.stepEta z X) ≤ 3 * M⁻¹ ^ 6) : Close d (ε + M⁻¹ ^ 3 / 2) h' (T.stepEta z X) :=
  (c.perturb hd ε1 (by linarith [small hM 0 6]) dh dy (norm_add_le hz hM X)).mono hd <| by
    linarith [cancel hM 2 4, small hM 3 4, show 0 < M⁻¹ ^ 4 by positivity]

theorem isSteady (sm : IsSmoothing T z z' Z u₀ M) (hM : 1000 ≤ M) (hL : M ^ 420 ≤ L) :
    IsSteady g (T.stepEta z) Z L⁻¹ (3 * M⁻¹ ^ 6) := fun X m X' m' near => by
  replace near : g.dist X X' ≤ M⁻¹ ^ 420 := by rw [inv_pow]; exact near.trans (inv_anti₀ (by positivity) hL)
  have pos : 0 < M⁻¹ ^ 6 := by positivity
  have key {X X'} (near : g.dist X X' ≤ M⁻¹ ^ 420) a : (z'.eta T X').step a ≤ (z'.eta T X).step (a - M⁻¹ ^ 6) := by
    refine (sm.hasSize.toHasOrder.eta_le T near (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hM]))) a).trans
      ((z'.eta T X).antitone_step (sub_le_sub_left ?_ a))
    grw [sm.hasSize.span_le, show 5 * (M ^ 200 + M ^ 200) * M ^ 200 * M⁻¹ ^ 420 = 10 * (M ^ 200 * (M ^ 200 * M⁻¹ ^ 420)) by
      generalize M⁻¹ ^ 420 = a, M ^ 200 = b; ring, cancel hM 200 220, cancel hM 200 20]
    linarith only [small hM 6 20, pos]
  have : IsInterleaved (z'.eta T X') (z'.eta T X) (M⁻¹ ^ 6) :=
    ⟨fun a => (key (g.dist_comm X X' ▸ near) (a - -M⁻¹ ^ 6)).trans_eq (by simp), key near⟩
  replace := this.dist_le pos.le
  rw [mass_eq, sqrt_one, dist_comm, ← dist_translate_translate _ _ (-z'.mean)] at this
  linarith only [(dist_triangle4 ..).trans (add_le_add_three ((dist_comm ..).trans_le (sm.dist_le X m)) this (sm.dist_le X' m'))]

theorem isFibreOn (sm : IsSmoothing T z z' Z u₀ M) (hz : IsStepMarking g u₀ M z) (hM : 1000 ≤ M)
    (f : z'.IsFibre T bad x h r X₀ δ (M ^ 200)⁻¹ κ) (hδ : 0 < δ) (bh : h.IsBounded N) (mean : z'.mean - M⁻¹ ^ 19 ≤ h.mean)
    (near : dist ((h.truncate (M ^ 12).toNNReal).translate (-z'.mean)) h' ≤ M⁻¹ ^ 6) :
    IsFibreOn g T bad (T.stepEta z) Z x h' r X₀ δ (M⁻¹ ^ 3) (M ^ 20 * κ) := fun ι s B X disj spec => by
  choose mem far takes apart using spec
  have pos n : 0 < M⁻¹ ^ n := by positivity
  have coe : ((M ^ 12).toNNReal : ℝ) = M ^ 12 := Real.coe_toNNReal _ (by positivity)
  have sum : ∑ i ∈ s, M⁻¹ ^ 19 * (δ * volume.real (B i)) ≤ _ := le_trans (Finset.sum_le_sum fun i m => le_of_not_ge fun le => by
    have hd := (takes i m).nonneg hδ.le
    rw [← (takes i m).size_eq] at le
    have c := (close_truncate (R := (M ^ 12).toNNReal) hd bh (by rw [coe]; exact sm.isBounded (X i))
      (by linarith [le_of_abs_le (sm.mean_le _ (mem i m))]) le).translate hd (-z'.mean)
    rw [coe, cancel hM 12 7] at c
    exact apart i m ((c.move hd hz hM (by linarith [small hM 0 7]) (by linarith [pos 6])
      (by linarith [pos 6, sm.dist_le _ (mem i m)])).mono hd (by linarith [small hM 3 7, pos 7])))
    (f s B X disj fun i m => ⟨(takes i m).1, (takes i m).2, far i m, (takes i m).3⟩)
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm, mul_le_mul_iff_right₀ hδ, ← inv_pow] at sum
  rw [← inv_mul_le_iff₀ (by positivity), ← inv_pow]
  linarith [mul_le_mul_of_nonneg_right (show M⁻¹ ^ 20 + M⁻¹ ^ 200 ≤ M⁻¹ ^ 19 by
    linarith [small hM 19 20, small hM 19 200, pos 19]) (show 0 ≤ ∑ i ∈ s, volume.real (B i) by positivity)]

variable (𝒞 z) in
def IsShell (u M L X₀ κ : ℝ) (h : Pt K → RealFiltration G.Sub) : Prop :=
  ∃ Z, IsAmple Z X₀ (M⁻¹ ^ 3) ∧ IsSteady g (T.stepEta z) Z L⁻¹ (3 * M⁻¹ ^ 6) ∧
    volume {x ∈ strip u (u + 1) | ¬IsFibreOn g T 𝒞.bad (T.stepEta z) Z x (h x) L⁻¹ X₀ (exp u / L) (M⁻¹ ^ 3) κ} ≤
      .ofReal (M⁻¹ ^ 3)

theorem IsShell.norm {h} (S : IsShell 𝒞 z u M L X₀ κ h) (hM : 1000 ≤ M) (hL : 0 < L) (hε : M⁻¹ ≤ ε) :
    volume {x ∈ strip u (u + 1) | ¬∀ᶠ X in comap Pt.u atTop, |‖h x‖ - ‖T.stepEta z X‖| ≤ ε} ≤ .ofReal ε := by
  obtain ⟨Z, ample, -, vol⟩ := S
  have pos : 0 < M⁻¹ ^ 3 := by positivity
  refine le_trans (measure_mono ?_) (vol.trans (ENNReal.ofReal_le_ofReal (by linarith [small hM 1 3])))
  refine fun x ⟨m, k⟩ => ⟨m, fun f => k ?_⟩
  filter_upwards [f.eventually_close ample (by positivity) (by positivity) 1] with X ⟨d, d0, one, c⟩
  exact (abs_le_of_sq_le_sq (by linarith [c.norm_sub_sq_le d0 (by linarith), small hM 2 3]) (by positivity)).trans hε

theorem IsShell.agrees {h δ j} {δ₀ : ℝ} (S : IsShell 𝒞 z u M L X₀ κ h) (hM : 1000 ≤ M) (hL : 0 < L) (hε : M⁻¹ ≤ ε)
    (sys : IsSystem T 𝒞.bad δ j δ₀ u X₀) (large : 0 ≤ δ₀ → 2 * δ₀ ≤ exp u / L ∧ 2 * M * (δ₀ * κ) ≤ ∫ v, δ v) :
    volume {x ∈ strip u (u + 1) | ¬T.AgreesOn δ (h x) (fun v => T.stepEta z (T.frob v ^ j v * x)) ε} ≤ .ofReal ε := by
  obtain zero | total := (integral_nonneg (μ := volume) (f := δ) fun v => (sys.mem v).1).eq_or_lt
  · have (h : RealFiltration G.Sub) y : T.AgreesOn δ h y ε := ⟨∅, fun _ => ∅, by simp [← zero]⟩
    simp [this]
  obtain ⟨v, -⟩ := exists_ne_zero_of_integral_ne_zero total.ne'
  have h₀ := (sys.mem v).1.trans (sys.mem v).2
  obtain ⟨le, large⟩ := large h₀
  rw [← le_inv_mul_iff₀ (by positivity), mul_inv] at large
  obtain ⟨Z, ample, steady, vol⟩ := S
  have pos : 0 < M⁻¹ := by positivity
  have few := sys.volume_le (e := M⁻¹ / 2) (ω := 2 * M⁻¹ ^ 2) (ample.weaken le_rfl (by linarith)) (by positivity) (by positivity) total
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans ((add_le_add vol few).trans ?_))
  · refine fun x ⟨m, k⟩ => by_contra fun out => k (sys.agreesOn (not_not.1 fun k => out (.inl ⟨m, k⟩))
      (fun X a X' b c => by linarith [steady X a X' b c, small hM 1 6]) ample.1 m.1 (by positivity) h₀ le (by positivity)
      (by linarith [small hM 1 3]) ?_)
    linarith [not_le.1 fun k => out (.inr ⟨m, k⟩), mul_le_mul_of_nonneg_right hε total.le]
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [small hM 1 2, small hM 1 3])

end

theorem exists_far : ∃ (k : ℕ) (M₀ : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M L : ℝ}, 𝒞.BoundedBy M →
    M₀ ≤ M → 1000 ≤ M → IsStepMarking g u₀ M z → M ^ k ≤ L →
    (∀ u, L * exp u₀ ≤ exp u → IsShell 𝒞 z u M L (exp u) (M⁻¹ ^ 3) (T.stepEta z)) ∧
    ∃ Z, (∀ᶠ X in comap Pt.u atTop, X ∈ Z) ∧ IsSteady g (T.stepEta z) Z L⁻¹ (3 * M⁻¹ ^ 6) ∧
      (∀ X ∈ Z, ∃ y : RealFiltration G.Sub, y.IsBounded L ∧ dist y (T.stepEta z X) ≤ M⁻¹ ^ 6) ∧ ∀ ω > 0, ∀ᶠ u in atTop,
      volume {x ∈ strip u (u + 1) | x ∈ Z ∧
        ¬IsFibreOn g T 𝒞.bad (T.stepEta z) Z x (T.stepEta z x) L⁻¹ (exp u) (exp u / L) (M⁻¹ ^ 3) (M⁻¹ ^ 3)} ≤ .ofReal ω := by
  obtain ⟨C, C', fibres⟩ := exists_smoothFibres
  obtain ⟨M₀, smoothing⟩ := exists_isSmoothing
  refine ⟨200 * C + 200 * C' + 700, M₀, fun {K _ _ Λ G g T 𝒞 z u₀ M L} b le hM hz hL => ?_⟩
  replace hL n (h : n ≤ 200 * C + 200 * C' + 700) : M ^ n ≤ L := (pow_le_pow_right₀ (by linarith only [hM]) h).trans hL
  have L0 : 0 < L := by linarith [hL 0 (by omega)]
  have pos n : 0 < M⁻¹ ^ n := by positivity
  obtain ⟨z', Z, sm, -⟩ := smoothing 𝒞 le b.doubling hz 0
  have steady := isSteady sm hM (hL _ (by omega))
  have main {M' u : ℝ} (hM' : M ^ 200 ≤ M') (far : M' ^ C' * exp u₀ ≤ exp u) : volume {x ∈ strip u (u + 1) | x ∈ Z ∧
      ¬IsFibreOn g T 𝒞.bad (T.stepEta z) Z x (T.stepEta z x) L⁻¹ (exp u) (exp u / L) (M⁻¹ ^ 3) (M⁻¹ ^ 3)} ≤ .ofReal M'⁻¹ := by
    refine le_trans (measure_mono ?_) ((fibres (boundedBy_mono b (by linarith [big hM 1 200])) sm.hasSize).far hM' (sm.high_eq ▸ far))
    have : (M ^ 200) ^ C ≤ L := by rw [← pow_mul]; exact hL _ (by omega)
    refine fun x ⟨m, mem, k⟩ => ⟨m, fun f => k ((isFibreOn sm hz hM f (by positivity) (sm.isBounded x)
      (by linarith only [abs_le.1 (sm.mean_le x mem)]) ?_).mono subset_rfl (by gcongr) le_rfl (by positivity) (by gcongr) ?_)⟩
    · rw [truncate_eq ((sm.isBounded x).mono (Real.le_coe_toNNReal _))]; exact sm.dist_le x mem
    · grw [inv_anti₀ (by positivity) hM', ← inv_pow, cancel hM 20 180]; linarith only [small hM 3 180, pos 3]
  refine ⟨fun u far => ?_, Z, sm.isAmple.2, steady, fun X m => ⟨_, (Fibres.isBounded_translate (sm.isBounded X) _).mono ?_,
    sm.dist_le X m⟩, fun ω hω => ?_⟩
  · have ample := sm.isAmple.weaken (le_trans (by grw [hL 640 (by omega)]) far) le_rfl
    refine ⟨Z, ample.weaken le_rfl (by linarith [small hM 3 40, pos 3]), steady, le_trans (measure_mono ?_)
      ((measure_union_le ..).trans ((add_le_add (ample.volume_le le_rfl) (main le_rfl (le_trans ?_ far))).trans ?_))⟩
    · exact fun x ⟨m, k⟩ => (em' (x ∈ Z)).imp (⟨m, ·⟩) (⟨m, ·, k⟩)
    · grw [← pow_mul, hL (200 * C') (by omega)]
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← inv_pow]
      exact ENNReal.ofReal_le_ofReal (by linarith [small hM 3 40, small hM 3 200, pos 3])
  · have a := abs_le.1 ((abs_mean_sub_le ..).trans ((sm.isBounded X).dist_le (by positivity)))
    have c := abs_le.1 (sm.mean_le X m)
    rw [mass_eq, sqrt_one, mean_zero] at a
    have : |-z'.mean| ≤ M ^ 12 + 1 := by rw [abs_le]; constructor <;> linarith [small hM 0 19]
    linarith [hL 13 (by omega), big hM 12 13, big hM 0 12]
  · filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (max (M ^ 200) ω⁻¹ ^ C' * exp u₀)] with u far
    exact (main (le_max_left ..) far).trans (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ hω (le_max_right ..)))

theorem exists_near : ∃ (k : ℕ) (M₀ : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M L : ℝ}, 𝒞.BoundedBy M →
    M₀ ≤ M → 1000 ≤ M → IsStepMarking g u₀ M z → M ^ k ≤ L → ∀ u,
    ∃ Z, IsAmple Z (L * (exp u + exp u₀)) (M⁻¹ ^ 3) ∧ IsSteady g (T.stepEta z) Z L⁻¹ (3 * M⁻¹ ^ 6) ∧
      volume {x ∈ strip u (u + 1) | ¬∃ h, HtLE h (L * (exp u + exp u₀)) ∧ IsFibreOn g T 𝒞.bad (T.stepEta z) Z x h L⁻¹
        (L * (exp u + exp u₀)) (exp u / L) (M⁻¹ ^ 3) (L * (1 + exp (u₀ - u)))} ≤ .ofReal (M⁻¹ ^ 3) := by
  obtain ⟨C, C', fibres⟩ := exists_smoothFibres
  obtain ⟨M₀, smoothing⟩ := exists_isSmoothing
  refine ⟨200 * C + 200 * C' + 700, M₀, fun {K _ _ Λ G g T 𝒞 z u₀ M L} b le hM hz hL u => ?_⟩
  replace hL n (h : n ≤ 200 * C + 200 * C' + 700) : M ^ n ≤ L := (pow_le_pow_right₀ (by linarith only [hM]) h).trans hL
  have L0 : 0 < L := by linarith [hL 0 (by omega)]
  have pos n : 0 < M⁻¹ ^ n := by positivity
  choose z' Z sm avoids using fun i : Fin (⌊M ^ 30⌋₊ + 1) => smoothing 𝒞 le b.doubling hz (u + (i : ℕ) * M⁻¹ ^ 30)
  have union {A : Fin (⌊M ^ 30⌋₊ + 1) → Set (Pt K)} (h : ∀ i, volume (A i) ≤ .ofReal (M⁻¹ ^ 40)) :
      volume (⋃ i, A i) ≤ .ofReal (M⁻¹ ^ 3) := by
    grw [measure_iUnion_fintype_le, Finset.sum_le_sum fun i _ => h i, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    grw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ, Nat.floor_le (by positivity)]
    linarith [cancel hM 30 10, small hM 3 10, small hM 3 40, pos 3]
  refine ⟨⋂ i, Z i, ⟨.iInter fun i => (sm i).isAmple.1, ?_, fun far => ?_⟩,
    fun X m X' m' => isSteady (sm 0) hM (hL _ (by omega)) X (mem_iInter.1 m 0) X' (mem_iInter.1 m' 0), ?_⟩
  · simpa only [mem_iInter, eventually_all] using fun i => (sm i).isAmple.2
  · rw [sdiff_iInter]
    exact union fun i => (sm i).isAmple.volume_le (le_trans (by grw [hL 640 (by omega), ← exp_nonneg u, zero_add]) far)
  have tiny n (h : n < 200) : (M ^ 200)⁻¹ ≤ M⁻¹ ^ n := by rw [← inv_pow]; linarith [small hM n 200 h, pos n]
  have each i := ((fibres (boundedBy_mono b (by linarith [big hM 1 200])) (sm i).hasSize).near
    (u := u + (i : ℕ) * M⁻¹ ^ 30) (u' := u + (i : ℕ) * M⁻¹ ^ 30 + M⁻¹ ^ 30) (by linarith [small hM 0 30])
    fun j x m => avoids i j x (by rw [abs_le]; constructor <;> linarith [m.1, m.2, tiny 30 (by omega), pos 30])).trans
    (ENNReal.ofReal_le_ofReal (tiny 40 (by omega)))
  refine le_trans (measure_mono ?_) (union each)
  rintro x ⟨m, k⟩
  obtain ⟨i, lo, hi⟩ : ∃ i : Fin (⌊M ^ 30⌋₊ + 1), (i : ℕ) ≤ (x.u - u) / M⁻¹ ^ 30 ∧ (x.u - u) / M⁻¹ ^ 30 ≤ (i : ℕ) + 1 :=
    ⟨⟨⌊(x.u - u) / M⁻¹ ^ 30⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by
      rw [div_le_iff₀ (pos _), cancel hM 30 0]; linarith [m.2]))⟩,
      Nat.floor_le (div_nonneg (sub_nonneg.2 m.1) (pos _).le), (Nat.lt_floor_add_one _).le⟩
  rw [le_div_iff₀ (pos _)] at lo
  rw [div_le_iff₀ (pos _)] at hi
  refine mem_iUnion.2 ⟨i, ⟨by linarith, by linarith⟩, fun ⟨h, bh, mean, ht, f⟩ => k ?_⟩
  have ge : u ≤ u + (i : ℕ) * M⁻¹ ^ 30 := le_add_of_nonneg_right (by positivity)
  have le : u + (i : ℕ) * M⁻¹ ^ 30 ≤ u + 1 := by linarith [m.2]
  generalize u + (i : ℕ) * M⁻¹ ^ 30 = a at ge le ht f
  rw [(sm i).high_eq] at ht f
  have h₁ : (M ^ 200) ^ C ≤ L := by rw [← pow_mul]; exact hL _ (by omega)
  have h₂ : M ^ 20 * (M ^ 200) ^ C' ≤ L := by rw [← pow_mul, ← pow_add]; exact hL _ (by omega)
  have far : (M ^ 200) ^ C' * (exp a + exp u₀) ≤ L * (exp u + exp u₀) := by
    grw [← h₂, mul_comm (M ^ 20), mul_assoc]
    gcongr _ * ?_
    grw [le, exp_add, exp_one_lt_three, ← big hM 0 20]
    linarith only [exp_pos u, exp_pos u₀]
  exact ⟨_, ((ht.truncate _).translate _).mono far, (isFibreOn (sm i) hz hM f (by positivity) bh
    (by linarith only [mean, tiny 19 (by omega)]) ((dist_self _).trans_le (pos _).le)).mono (iInter_subset Z i) (by gcongr) far
    (by positivity) (by gcongr) (by rw [← mul_assoc]; gcongr)⟩

theorem exists_isShell : ∃ (k : ℕ) (M₀ : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M L : ℝ}, 𝒞.BoundedBy M →
    M₀ ≤ M → 1000 ≤ M → IsStepMarking g u₀ M z → M ^ k ≤ L → ∀ u,
    ∃ h, IsShell 𝒞 z u M L (L * (exp u + exp u₀)) (L * (1 + exp (u₀ - u))) h ∧ ∀ x, HtLE (h x) (L ^ 2 * (exp u + exp u₀)) ∧
      ∀ [Registers G] {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Placement Ω},
        (∀ X, Registers.IsPoint P (T.stepEta z X)) → Registers.IsPoint P (h x) := by
  obtain ⟨k, M₀, near⟩ := exists_near
  refine ⟨4 * k + 20, M₀, fun {K _ _ Λ G g T 𝒞 z u₀ M L} b le hM hz hL u => ?_⟩
  replace hL n (h : n ≤ 4 * k + 20) : M ^ n ≤ L := (pow_le_pow_right₀ (by linarith only [hM]) h).trans hL
  have L0 : 0 < L := by linarith [hL 0 (by omega)]
  have pos n : 0 < M⁻¹ ^ n := by positivity
  have four : M ≤ M ^ 4 := by linarith [big hM 1 4]
  obtain ⟨Z, ample, steady, vol⟩ := near (L := L) (boundedBy_mono b four) (le.trans four) (hM.trans four) (hz.mono four)
    (by rw [← pow_mul]; exact hL _ (by omega)) u
  rw [show (M ^ 4)⁻¹ ^ 3 = M⁻¹ ^ 12 by ring] at ample vol
  have twelve : M⁻¹ ^ 12 ≤ M⁻¹ ^ 3 := by linarith [small hM 3 12, pos 3]
  let F x h ε := IsFibreOn g T 𝒞.bad (T.stepEta z) Z x h L⁻¹ (L * (exp u + exp u₀)) (exp u / L) ε (L * (1 + exp (u₀ - u)))
  suffices ∀ x, ∃ h, ((∃ h, HtLE h (L * (exp u + exp u₀)) ∧ F x h (M⁻¹ ^ 12)) → F x h (M⁻¹ ^ 3)) ∧
      HtLE h (L ^ 2 * (exp u + exp u₀)) ∧ ∀ [Registers G] {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Placement Ω},
        (∀ X, Registers.IsPoint P (T.stepEta z X)) → Registers.IsPoint P h by
    choose h imp rest using this
    refine ⟨h, ⟨Z, ample.weaken le_rfl twelve, fun X m X' m' k => (steady X m X' m' k).trans (by gcongr),
      le_trans (measure_mono ?_) (vol.trans (ENNReal.ofReal_le_ofReal twelve))⟩, rest⟩
    exact fun x ⟨m, k⟩ => ⟨m, mt (imp x) k⟩
  intro x
  by_cases ex : ∃ h, HtLE h (L * (exp u + exp u₀)) ∧ F x h (M⁻¹ ^ 12)
  swap
  · exact ⟨_, (absurd · ex), ((hz.htLE_stepEta T x (by positivity)).smul 0).mono (by simp; positivity),
      fun k => (Registers.isSubcone_isPoint _).2 0 _ (k x)⟩
  obtain ⟨h, ht, f⟩ := ex
  have : (comap (Pt.u (K := K)) atTop).NeBot := atTop_neBot.comap_of_surj fun u => ⟨.central u, rfl⟩
  obtain ⟨X, d, d0, large, c⟩ := (IsFibreOn.eventually_close f ample (by positivity) (by positivity)
    (M ^ 12 * (L * (exp u + exp u₀)))).exists
  obtain ⟨h', point, ht', close⟩ := c.exists_barycentre d0 ht (by positivity) large
  rw [div_mul_cancel_right₀ (by positivity), ← inv_pow] at close
  refine ⟨h', fun _ => IsFibreOn.imp f (by positivity) fun d d0 X c => (c.move d0 hz hM (by linarith [small hM 0 12])
    (le_of_sq_le_sq (by linarith [pos 12]) (by positivity)) (by rw [dist_self]; positivity)).mono d0
    (by linarith [small hM 3 12, pos 3]), ht'.mono ?_, fun k => point (k X)⟩
  grw [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) ((le_add_of_nonneg_right zero_le_three).trans (norm_add_le hz hM X)) 2]
  linarith [mul_le_mul_of_nonneg_right (show 121 / 4 * M ^ 16 ≤ L by linarith [big hM 16 17, hL 17 (by omega)]) ht.nonneg]

end Step

end FontaineMazurTheory.Local
