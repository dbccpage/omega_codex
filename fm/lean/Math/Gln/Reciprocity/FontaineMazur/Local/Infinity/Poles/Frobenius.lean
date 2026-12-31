import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Defs
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Frobenius

noncomputable section

open Real Filter Topology MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Local.Lattice FontaineMazurTheory.Local.Principle
open FontaineMazurTheory.Registers (Point)
open scoped NNReal

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} (T : Tower K Ω G) (H : Subgroup Gal(Ω/ℚ)) (u y : ℝ) {W W' : Type} [Fintype W] [Fintype W']

def stripWeight : T.Place → ℝ := {v | T.gal (T.sheet v) ∈ H}.indicator (T.stripDepth (u - 1) u (.central (u + y)))

open Classical in
theorem stripWeight_apply (v : T.Place) : stripWeight T H u y v =
    if T.gal (T.sheet v) ∈ H ∧ log (T.prime v) ∈ Set.Icc y (y + 1) then exp (u + y) / T.prime v else 0 := by
  simp only [stripWeight, Set.indicator_apply, stripDepth_apply, Set.mem_setOf_eq, Set.mem_Icc]
  grind

theorem stripWeight_nonneg : 0 ≤ stripWeight T H u y := Set.indicator_nonneg fun v _ => T.stripDepth_nonneg _ _ _ v

structure IsStrip (C : Probe T.toSites W) : Prop where
  fn_eq : ∀ {k v}, C.fn k v ≠ 0 → C.fn k v = stripWeight T H u y v
  sum_eq : ∑ k, C.depth k = T.chart (stripWeight T H u y)

variable {T H u y} {C : Probe T.toSites W}

theorem of_stripWeight_ne_zero {v} (ne : stripWeight T H u y v ≠ 0) : (T.prime v).Prime ∧ T.gal (T.sheet v) ∈ H ∧
    log (T.prime v) ∈ Set.Icc y (y + 1) ∧ stripWeight T H u y v ≤ exp u := by
  classical
  rw [stripWeight_apply] at ne ⊢
  obtain ⟨h, ne⟩ := ite_ne_right_iff.1 ne
  have hp := (T.prime_or v).resolve_left fun e => ne (by simp [e])
  refine ⟨hp, h.1, h.2, ?_⟩
  rw [if_pos h, ← exp_log (Nat.cast_pos.2 hp.pos), ← exp_sub]
  exact exp_le_exp.2 (by linarith [h.2.1])

theorem IsStrip.place (h : IsStrip T H u y C) {k v} (ne : C.fn k v ≠ 0) : (T.prime v).Prime ∧ T.gal (T.sheet v) ∈ H ∧
    log (T.prime v) ∈ Set.Icc y (y + 1) ∧ C.fn k v ≤ exp u := by
  have e := h.fn_eq ne
  rw [e] at ne ⊢
  exact of_stripWeight_ne_zero ne

theorem isMarkValue_filt {x : RealFiltration G.Sub} {M : ℝ} (h : IsMarkValue u M x) (e : Embedding G.toBundle G.toBundle) :
    IsMarkValue u M (e.filt x) :=
  ⟨(e.mean_filt x).trans h.mean_eq, fun R le =>
    have ⟨z, near, b, ht⟩ := h.approx R le
    ⟨e.filt z, (e.dist_filt ..).trans_le near, e.isBounded_filt b, ht.filt e⟩⟩

theorem act_congr {A : Type} {act : Gal(Ω/ℚ) → Equiv.Perm A} {N : Level Ω} (le : N.toSubgroup ≤ H)
    (mul : ∀ a ∈ H, ∀ b ∈ H, act (a * b) = act a * act b) (one : ∀ a ∈ N, act a = 1) {a b} (e : N.res a = N.res b) (m : a ∈ H) :
    b ∈ H ∧ act b = act a := by
  have k : a⁻¹ * b ∈ N := by rw [← N.res_eq_one, map_mul, map_inv, e, inv_mul_cancel]
  exact ⟨by simpa using mul_mem m (le k), by simpa [one _ k] using mul a m _ (le k)⟩

variable (hH : IsOpen (H : Set Gal(Ω/ℚ)))
include hH

variable (T) in
theorem measurableSet_sheet_mem : MeasurableSet {v | T.gal (T.sheet v) ∈ H} :=
  T.measurable_sheet (hH.preimage T.continuous_gal).measurableSet

theorem integrable_stripWeight : Integrable (stripWeight T H u y) :=
  (T.integrable_stripDepth ..).indicator (measurableSet_sheet_mem T hH)

theorem IsStrip.total (h : IsStrip T H u y C) : totalSize C.depth = ∫ v, stripWeight T H u y v := by
  rw [totalSize, ← size_sum, h.sum_eq, T.chart.size_eq (integrable_stripWeight hH)]

variable (T u y) in
theorem exists_isStrip (N : Level Ω) : ∃ (W : Type) (_ : Fintype W) (C : Probe T.toSites W) (v : W → T.Place),
    IsFine T N C v ∧ IsStrip T H u y C := by
  have meas : Measurable (T.stripDepth (u - 1) u (.central (u + y))) := by
    rw [funext (stripDepth_apply T.toSites _ _ _)]
    exact (measurable_from_nat (f := fun p : ℕ => if u + y - log p ∈ Set.Icc (u - 1) u then exp (u + y) / p else 0)).comp T.measurable_prime
  obtain ⟨W, _, C, v, fine, a, b, -⟩ := exists_isFine N (stripWeight_nonneg T H u y) (meas.indicator (measurableSet_sheet_mem T hH))
    (integrable_stripWeight hH) (.Iic ⌊exp (y + 1)⌋₊) fun v ne =>
      Finset.mem_Iic.2 (Nat.le_floor ((le_exp_log _).trans (exp_le_exp.2 (of_stripWeight_ne_zero ne).2.2.1.2)))
  exact ⟨W, _, C, v, fine, a, b⟩

variable (T) in
theorem exists_strip_density : ∃ κ > (0 : ℝ), ∀ᶠ M : ℝ in atTop, ∀ y ≥ 80 * log M, ∀ u,
    |(∫ v, stripWeight T H u y v) / exp (u + y) - κ| ≤ M⁻¹ ^ 3 := by
  classical
  obtain ⟨N, le⟩ : ∃ N : Level Ω, N.toSubgroup ≤ H := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hH H.one_mem
  obtain ⟨c, pos, u₀, h⟩ := Scheme.chebotarev T N
  let s : Finset Gal(N.Fixed/ℚ) := {γ | γ ∈ H.map N.res}
  have mem g : N.res g ∈ s ↔ g ∈ H := by
    rw [Finset.mem_filter_univ, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self (N.ker_res.trans_le le)]
  refine ⟨∑ _ ∈ s, (Fintype.card Gal(N.Fixed/ℚ) : ℝ)⁻¹, Finset.sum_pos (fun _ _ => by positivity) ⟨_, (mem 1).2 H.one_mem⟩, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (s.card * c), tendsto_log_atTop.eventually_ge_atTop (u₀ / 80)]
    with M M0 big far y hy u
  let f γ v : ℝ := (if log (T.prime v) ∈ Set.Icc y (y + 1) ∧ N.res (T.gal (T.sheet v)) = γ then 1 else 0) / (T.prime v : ℝ)
  have int γ : Integrable (f γ) := by
    refine (((integrable_stripWeight (T := T) (H := ⊤) (u := -y) (y := y) isOpen_univ).indicator
      (measurable_res T N (.singleton γ)))).congr (.of_forall fun v => ?_)
    by_cases e : N.res (T.gal (T.sheet v)) = γ <;> simp [f, e, stripWeight_apply, ite_div]
  have eq v : stripWeight T H u y v / exp (u + y) = ∑ γ ∈ s, f γ v := by
    rw [stripWeight_apply, ← Finset.sum_div]
    by_cases e : log (T.prime v) ∈ Set.Icc y (y + 1)
    · simp only [e, true_and, and_true, Finset.sum_ite_eq, mem]
      split_ifs
      · rw [div_right_comm, div_self (exp_ne_zero _)]
      · simp
    · simp only [e]; simp
  have small : exp (-y / 20) ≤ M⁻¹ ^ 4 := by
    rw [← le_log_iff_exp_le (by positivity), log_pow, log_inv]; push_cast; linarith
  rw [← integral_div, funext eq, integral_finset_sum _ fun γ _ => int γ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun γ _ => h y (by linarith) γ).trans ?_)
  grw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, big, small]
  exact le_of_eq (by field_simp)

variable [Registers G] {𝒱 : Set T.Place}

theorem IsStrip.sheetBarycentre_eq (h : IsStrip T H u y C) (pos : 0 < totalSize C.depth) {A : Type} [Finite A] [Nonempty A]
    {f : SimpleFunc K (RealFiltration G.Sub)} {z : W → G.points.Point A} (zero : ∀ k, T.gal k ∉ H → f k⁻¹ = 0)
    (eq : ∀ k v, C.fn k v ≠ 0 → f (T.sheet v)⁻¹ = Point.filt (z k)) :
    sheetBarycentre T.toSites u f (u + y) = (totalSize C.depth / exp (u + y)).toNNReal • Point.filt (bary C.apart z) := by
  have int := T.integrable_stripDepth (u - 1) u (.central (u + y))
  have nonneg := T.stripDepth_nonneg (u - 1) u (.central (u + y))
  have meas := measurableSet_sheet_mem T hH
  have ae : stripWeight T H u y =ᵐ[volume] ∑ k, C.fn k :=
    (T.chart.eq_iff (integrable_stripWeight hH) (integrable_finset_sum' _ fun k _ => C.integrable k)).1 <| by
      rw [← h.sum_eq, T.chart.map_sum fun k _ => C.integrable k]
  have key x : T.simplePairing (T.stripDepth (u - 1) u (.central (u + y))) (sheetData T.toSites f) x =
      ∑ k, pairing (C.depth k) x (Point.filt (z k)) := by
    rw [← Set.indicator_self_add_compl {v | T.gal (T.sheet v) ∈ H} (T.stripDepth _ _ _),
      T.simplePairing_add (int.indicator meas) (int.indicator meas.compl) (indicator_inf_indicator_eq_zero nonneg nonneg disjoint_compl_right),
      T.simplePairing_const (w := {v | T.gal (T.sheet v) ∈ H}ᶜ.indicator _) (x := sheetData T.toSites f) (a := 0)
        fun v ne => zero (T.sheet v) (Set.mem_of_indicator_ne_zero ne :),
      pairing_zero_right (T.chart.indicator_nonneg int nonneg meas.compl), add_zero,
      ← T.simplePairing_sum (x := sheetData T.toSites f) (fun k _ => C.integrable k) (fun k _ => C.nonneg k)
        (fun k _ l _ ne v => by_contra fun n => ne (C.disjoint (not_or.1 n).1 (not_or.1 n).2)) fun k _ => eq k]
    exact Finset.sum_congr rfl fun a _ => congrArg (pairing · x a) <|
      T.chart.congr_ae ((integrable_stripWeight hH).indicator (SimpleFunc.measurableSet_fiber ..)) ae.indicator
  have := T.isBarycentre_simpleCentre (sheetData T.toSites f) int nonneg
  rw [funext key] at this
  rw [sheetBarycentre, this.unique (isBarycentre_barycentre C.apart _)]
  change _ = _ • (totalSize C.depth)⁻¹.toNNReal • Point.filt (Point.gradient C.apart z)
  rw [smul_smul, Point.filt_gradient, ← toNNReal_mul (by positivity)]
  congr 2; field_simp

theorem IsBoundedBelowRealPlaces.eventually_isEquivariant (band : IsBoundedBelowRealPlaces T 𝒱)
    (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c) : ∀ᶠ M : ℝ in atTop, ∀ {N : Level Ω}, N.toSubgroup ≤ H →
    logRootDiscr N.Fixed ≤ M → (∀ p ∈ Primes.ramified N.Fixed, (p : ℝ) ≤ M) → ∀ {A : Type} [Finite A] [Nonempty A]
    {act : Gal(Ω/ℚ) → Equiv.Perm A}, (∀ a ∈ H, ∀ b ∈ H, act (a * b) = act a * act b) → (∀ a ∈ N, act a = 1) →
    ∀ {Z : G.points.Point A} {u}, IsMarkValue u M (Point.filt Z) →
    ∃ f, IsEquivariant (T := T.toSites) (T.gauge N 0) 𝒱 (N.toSubgroup.comap T.gal) (H.comap T.gal) u (M ^ 2) f ∧
      (∀ k, T.gal k ∉ H → f k⁻¹ = 0) ∧ ∀ k, T.gal k ∈ H → f k⁻¹ = Point.filt (G.points.relabel (act (T.gal k)) Z) := by
  classical
  obtain ⟨c, two, curves⟩ := T.exists_curves
  obtain ⟨m, m0, real⟩ := band.real
  have top := tendsto_pow_atTop (α := ℝ) two_ne_zero
  have small {a : ℝ} (h : 0 < a) : ∀ᶠ M : ℝ in atTop, (M ^ 2)⁻¹ ≤ a := top.inv_tendsto_atTop.eventually_le_const h
  have vol : 0 < volume.real (H.comap T.gal : Set K) :=
    ENNReal.toReal_pos ((hH.preimage T.continuous_gal).measure_ne_zero _ ⟨1, (H.comap T.gal).one_mem⟩) (measure_ne_top _ _)
  filter_upwards [eventually_ge_atTop (2 * c), small vol, small band.pos, small m0, top.eventually_ge_atTop (volume.real 𝒱)]
    with M big index low spread high N le discr ram A _ _ act mul one Z u value
  have sq : M ≤ M ^ 2 := by nlinarith
  let F g := if g ∈ H then Point.filt (G.points.relabel (act g) Z) else 0
  have congr {a b} (e : N.res a = N.res b) : F a = F b := by
    have := act_congr le mul one e
    have := act_congr le mul one e.symm
    grind
  obtain ⟨f, eq⟩ : ∃ f : SimpleFunc K (RealFiltration G.Sub), ∀ k, f k = F (T.gal k)⁻¹ :=
    ⟨(SimpleFunc.ofFinite (F ∘ Function.surjInv N.res_surjective)).comp _ (N.continuous_res.comp T.continuous_gal.inv).measurable,
      fun k => congr (Function.surjInv_eq ..)⟩
  have moves (σ : Equiv.Perm A) : ∃ e : Embedding G.toBundle G.toBundle, ∀ x, Point.filt (G.points.relabel σ x) = e.filt (Point.filt x) :=
    ⟨_, Point.filt_relabel σ⟩
  obtain ⟨𝒞, measures, -, bounded⟩ := curves N 0 (.inl rfl)
  refine ⟨f, ⟨⟨𝒞, bounded _ (by simp; nlinarith) fun p h => (ram p h).trans sq, measures⟩, inferInstance,
    fun x h => (of_len_lt h).1, Subgroup.comap_mono le, index, fun k n h => ?_, fun k (h : _ ∈ H) => ?_, fun k => ?_,
    band.measurable, ⟨low, high⟩, fun v h => ⟨?_, fun φ ⟨mem, (k : T.gal φ.sheet ∈ H)⟩ => ?_⟩⟩,
    fun k h => by simp [eq, F, h], fun k h => by simp only [eq, F, map_inv, inv_inv, if_pos h]⟩
  · rw [eq, eq]; exact congr (by simp only [map_inv, map_mul, N.res_eq_one.2 h, mul_one])
  · obtain ⟨e, he⟩ := moves (act (T.gal k)⁻¹)
    refine ⟨e, fun j => ?_⟩
    simp only [eq, F, map_mul, mul_inv_rev, mul_mem_cancel_left (inv_mem h)]
    split_ifs with hj
    · rw [mul _ (inv_mem h) _ hj]; exact (congrArg Point.filt (G.points.relabel_mul ..)).trans (he _)
    · simp
  · simp only [eq, F]
    split_ifs
    · obtain ⟨e, he⟩ := moves (act (T.gal k)⁻¹)
      rw [he]; exact isMarkValue_filt (value.mono sq) e
    · exact ⟨Point.mean_filt (0 : Point G A), fun R _ => ⟨0, by rw [dist_self]; positivity,
        FontaineMazurTheory.Pairing.isBounded_zero.mono (by positivity), (Lattice.htLE_zero (A := A)).mono (by positivity)⟩⟩
  · have s := isSpread_of_isRealPlace (real v h).1 (H.ker_le_comap T.gal)
    exact ⟨s.all, fun a b c => le_trans (by gcongr; linarith [(real v h).2]) (s.mass a b c)⟩
  · obtain ⟨j, -, -, ⟨e, conj⟩, all⟩ := (real v h).1.exists_conj
    change T.gal φ.sheet ∈ N
    rw [(all φ mem).resolve_right fun eq => complex _ k e (eq ▸ conj)]; exact one_mem N

theorem IsBoundedBelowRealPlaces.disagreement_bary_le_one (band : IsBoundedBelowRealPlaces T 𝒱) (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c) :
    ∃ c ≥ (80 : ℝ), ∀ᶠ M : ℝ in atTop, ∀ {N : Level Ω}, N.toSubgroup ≤ H → logRootDiscr N.Fixed ≤ M →
    (∀ p ∈ Primes.ramified N.Fixed, (p : ℝ) ≤ M) → ∀ {A : Type} [Finite A] [Nonempty A] {act : Gal(Ω/ℚ) → Equiv.Perm A},
    (∀ a ∈ H, ∀ b ∈ H, act (a * b) = act a * act b) → (∀ a ∈ N, act a = 1) → ∀ {Z : G.points.Point A} {u}, IsMarkValue u M (Point.filt Z) →
    ∀ {W W' : Type} [Fintype W] [Fintype W'] {C : Probe T.toSites W} {C' : Probe T.toSites W'} {y y'}, c * log M ≤ y → c * log M ≤ y' →
    IsStrip T H u y C → IsStrip T H u y' C' → ∀ {g : W → Equiv.Perm A} {g' : W' → Equiv.Perm A},
    (∀ k v, C.fn k v ≠ 0 → act (T.gal (T.sheet v)) = g k) → (∀ k v, C'.fn k v ≠ 0 → act (T.gal (T.sheet v)) = g' k) → ∀ t ≤ u,
    (G.pairingAt (exp t • T.depth 𝒱)).dis (bary C.apart fun k => G.points.relabel (g k) Z) (bary C'.apart fun k => G.points.relabel (g' k) Z) ≤ 1 := by
  obtain ⟨M₀, n, main⟩ := frobenius_at_infinity
  obtain ⟨κ, κ0, density⟩ := exists_strip_density T hH
  refine ⟨2 * n + 80, by simp, ?_⟩
  filter_upwards [density, band.eventually_isEquivariant hH complex, eventually_ge_atTop 1, eventually_ge_atTop M₀,
    tendsto_inv_atTop_zero.eventually_le_const (half_pos κ0),
    tendsto_inv_atTop_zero.eventually_le_const (show 0 < κ / 2 * (κ / 2) / (2 + 32 * κ) by positivity)]
    with M density equivariant M1 big half tiny N le discr ram A _ _ act mul one Z u value W W' _ _ C C' y y' hy hy' s s' g g' hg hg' t ht
  obtain ⟨f, e, zero, eq⟩ := equivariant le discr ram mul one value
  have M0 : 0 < M := by linarith
  have L := log_nonneg M1
  have nL : 0 ≤ n * log M := by positivity
  have pow (k : ℕ) : M⁻¹ ^ (k + 1) ≤ M⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ M1) k.succ_ne_zero
  have each {W : Type} [Fintype W] {C : Probe T.toSites W} {y} {g : W → Equiv.Perm A} (hy : (2 * n + 80) * log M ≤ y)
      (s : IsStrip T H u y C) (hg : ∀ k v, C.fn k v ≠ 0 → act (T.gal (T.sheet v)) = g k) :
      ∃ a : ℝ≥0, |a - κ| ≤ M⁻¹ ^ 3 ∧ ‖bary C.apart fun k => G.points.relabel (g k) Z‖ ≤ 2 * M ∧
        sheetBarycentre T.toSites u f (u + y) = a • Point.filt (bary C.apart fun k => G.points.relabel (g k) Z) := by
    have near := density y (by linarith) u
    rw [← s.total hH] at near
    have pos : 0 < totalSize C.depth / exp (u + y) := by linarith [(abs_le.1 near).1, pow 2]
    refine ⟨_, by rwa [coe_toNNReal _ pos.le], ?_, s.sheetBarycentre_eq hH ((div_pos_iff_of_pos_right (exp_pos _)).1 pos) zero
      fun k v ne => by rw [eq _ (s.place ne).2.1, hg k v ne]⟩
    rw [EuclideanCone.norm_def, ← bary_zero C.apart]
    refine dist_bary_le _ (by positivity) fun k => ?_
    rw [← EuclideanCone.norm_def, Traces.Points.norm_relabel]
    exact (value.norm_le M0.le).trans (by linarith)
  obtain ⟨a, near, norm, ea⟩ := each hy s hg
  obtain ⟨b, near', norm', eb⟩ := each hy' s' hg'
  generalize bary C.apart (fun k => G.points.relabel (g k) Z) = x at *
  generalize bary C'.apart (fun k => G.points.relabel (g' k) Z) = x' at *
  rw [abs_le] at near near'
  have ⟨a1, a2, b1, b2⟩ : κ / 2 ≤ a ∧ a ≤ 2 * κ ∧ κ / 2 ≤ b ∧ b ≤ 2 * κ := by and_intros <;> linarith [pow 2]
  have b0 : (0 : ℝ) < b := by linarith
  have far {y} (hy : (2 * n + 80) * log M ≤ y) : (M ^ 2) ^ n * exp u ≤ exp (u + y) ∧ (M ^ 2) ^ n * (exp t / b) ≤ exp (u + y) := by
    have := log_le_log (by positivity) (half.trans b1)
    rw [log_inv] at this
    constructor <;> rw [← log_le_iff_le_exp (by positivity)] <;>
      simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp] <;> push_cast <;> linarith
  have h := main (l := u + y) (l' := u + y') (δ := exp t / b) (by nlinarith) e (by positivity) (by rintro _ (rfl | rfl); exacts [far hy, far hy'])
  have D0 : 0 < T.depth 𝒱 := Principle.IsBand.depth_pos ⟨band.measurable, band.pos⟩
  have S0 := size_pos D0
  have δ0 : 0 ≤ (exp t / b) • T.depth 𝒱 := smul_nonneg (by positivity) D0.le
  have t0 : 0 < exp t • T.depth 𝒱 := Depth.pos_of_size_pos (smul_nonneg (exp_pos t).le D0.le) (by rw [size_smul]; positivity)
  have pair := (eq_div_iff (size_pos t0).ne').1 (Ground.pairingAt_pair t0 x x')
  rw [ea, eb, defect, pairing_smul_left δ0, pairing_smul_right δ0, smul_smul, mul_div_cancel₀ _ b0.ne', ← pair, size_smul, size_smul,
    EuclideanCone.norm_smul, EuclideanCone.norm_smul, show ‖Point.filt x‖ = ‖x‖ from rfl, show ‖Point.filt x'‖ = ‖x'‖ from rfl] at h
  refine sqrt_le_one.2 ?_
  generalize (G.pairingAt (exp t • T.depth 𝒱)).pair x x' = P at h ⊢
  have key : ((a * ‖x‖) ^ 2 + (b * ‖x'‖) ^ 2) / 2 - a * b * P ≤ M⁻¹ ^ 2 :=
    le_of_mul_le_mul_left (a := exp t / b * size (T.depth 𝒱)) ((h.trans_eq (by field_simp)).trans_eq' (by field_simp)) (by positivity)
  have err {c d r : ℝ} (c0 : 0 ≤ c) (hc : c ≤ 2 * κ) (hd : d ≤ 2 * M⁻¹ ^ 3) (r0 : 0 ≤ r) (hr : r ≤ 2 * M) : c * r ^ 2 * d ≤ 16 * κ * M⁻¹ := by
    grw [hd, hc, hr]; exact le_of_eq (by field_simp; norm_num)
  have e1 := err (d := b - a) a.coe_nonneg a2 (by linarith) (EuclideanCone.norm_nonneg x) norm
  have e2 := err (d := a - b) b.coe_nonneg b2 (by linarith) (EuclideanCone.norm_nonneg x') norm'
  have ab : κ / 2 * (κ / 2) ≤ a * b := by gcongr
  rw [le_div_iff₀ (by positivity)] at tiny
  exact le_of_mul_le_mul_left (a := (a * b : ℝ)) (by linarith [pow 1]) (ab.trans_lt' (by positivity))

end FontaineMazurTheory.Local.Infinity.Poles
