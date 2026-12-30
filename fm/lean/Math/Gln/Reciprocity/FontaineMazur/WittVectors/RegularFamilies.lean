import Gln.Reciprocity.FontaineMazur.WittVectors.Ground
import Gln.Reciprocity.FontaineMazur.Windows.Frobenius
import Gln.Reciprocity.FontaineMazur.Windows.Gaussian
import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints

noncomputable section

open NumberField IsDedekindDomain Function Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open MeasureTheory FontaineMazurTheory.Local FontaineMazurTheory.Cover AlgEquiv

variable {Λ : DepthSpace} {G : Ground Λ} {K Ω : Type} [Group K] [TowerGroup K] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {δ : Λ} {t ε M : ℝ}

theorem defect_smul_le (hδ : 0 ≤ δ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (x y : RealFiltration G.Sub) :
    defect (t • δ) x y ≤ t * defect δ x y := by
  simp only [defect, size_smul]
  linarith [mul_pairing_le_pairing_smul hδ x y h₀ h₁]

theorem defect_le_of_dist (hδ : 0 ≤ δ) (y z x : RealFiltration G.Sub) :
    defect δ y x ≤ size δ * dist y z ^ 2 + 2 * defect δ z x := by
  have s0 := size_nonneg hδ
  have d0 := defect_nonneg hδ z x
  have four := (le_abs_self _).trans (pairing_four_points hδ y z z x)
  have mean : dist y z * √(size δ * (2 * defect δ z x)) ≤ size δ * dist y z ^ 2 / 2 + defect δ z x := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (size δ * dist y z ^ 2 / 2 - defect δ z x)]
  have near := defect_le_dist_sq hδ y z
  have self := defect_nonneg hδ z z
  simp only [defect] at *
  linarith

theorem defect_sum {ι : Type*} {s : Finset ι} {d : ι → Λ} (h : Depth.Apart s d) (x y : RealFiltration G.Sub) :
    defect (∑ i ∈ s, d i) x y = ∑ i ∈ s, defect (d i) x y := by
  simp [defect, pairing_sum_depth h.nonneg h.disjoint, Finset.sum_mul]

section Sets
variable (T : Sites K Λ) {A : Set T.Place} (hA : MeasurableSet A) (fin : volume A ≠ ⊤) {ι : Type} {s : Finset ι} {c : T.Place → ι}
include hA fin

theorem integrable_indicator_one : Integrable (A.indicator (1 : T.Place → ℝ)) :=
  (integrable_indicator_iff hA).2 (integrableOn_const fin)

theorem depth_nonneg : 0 ≤ T.depth A :=
  T.chart.nonneg (integrable_indicator_one T hA fin) (Set.indicator_nonneg fun _ _ => zero_le_one)

theorem size_depth : size (T.depth A) = volume.real A :=
  (T.chart.size_eq (integrable_indicator_one T hA fin)).trans (integral_indicator_one hA)

theorem depth_partition (ht : 0 ≤ t) (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (cover : ∀ v ∈ A, c v ∈ s) :
    (Depth.Apart s fun i => t • T.depth (A ∩ c ⁻¹' {i})) ∧ t • T.depth A = ∑ i ∈ s, t • T.depth (A ∩ c ⁻¹' {i}) := by
  classical
  have int (i) (_ : i ∈ s) := integrable_indicator_one T (hA.inter (hc i)) (measure_ne_top_of_subset Set.inter_subset_left fin)
  have apart := T.chart.apart int (fun _ _ => Set.indicator_nonneg fun _ _ => zero_le_one) fun i _ j _ ne v => by
    simp only [Set.indicator_apply_eq_zero]; grind
  refine ⟨⟨fun i hi => smul_nonneg ht (apart.1 i hi), fun i hi j hj ne => Depth.smul_inf_smul_eq_zero (apart.2 i hi j hj ne) ht ht⟩, ?_⟩
  simp only [← Finset.smul_sum, Sites.depth, ← T.chart.map_sum int]
  congr 2
  funext v
  by_cases h : v ∈ A <;> simp [Set.indicator_apply, h, cover v]

theorem defect_inter_le (ht : 0 ≤ t) {B : Set T.Place} (hB : MeasurableSet B) (x y : RealFiltration G.Sub) :
    defect (t • T.depth (B ∩ A)) x y ≤ defect (t • T.depth A) x y := by
  obtain ⟨apart, eq⟩ := depth_partition T hA fin (c := (· ∈ B)) (s := .univ) ht
    (fun _ => hB.mem (measurableSet_singleton _)) fun _ _ => Finset.mem_univ _
  rw [eq, defect_sum apart]
  exact le_of_eq_of_le (by simp [Set.inter_comm])
    (Finset.single_le_sum (fun i hi => defect_nonneg (apart.1 i hi) x y) (Finset.mem_univ True))

theorem defect_le_sum (ht : 0 ≤ t) (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) (finite : ∀ i ∈ s, volume (c ⁻¹' {i}) ≠ ⊤)
    {y x : RealFiltration G.Sub} (z : ι → RealFiltration G.Sub) (cover : ∀ v ∈ A, c v ∈ s ∧ dist y (z (c v)) ≤ ε) :
    defect (t • T.depth A) y x ≤ ε ^ 2 * (t * volume.real A) + ∑ i ∈ s, 2 * defect (t • T.depth (c ⁻¹' {i})) (z i) x := by
  obtain ⟨apart, eq⟩ := depth_partition T hA fin ht hc fun v hv => (cover v hv).1
  rw [← size_depth T hA fin, ← size_smul, eq, defect_sum apart, size_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => (defect_le_of_dist (apart.1 i hi) y (z i) x).trans
    (add_le_add ?_ (by grw [defect_inter_le T (hc i) (finite i hi) ht hA]))
  obtain empty | ⟨v, hv, rfl⟩ := (A ∩ c ⁻¹' {i}).eq_empty_or_nonempty
  · simp [empty, size_depth T .empty (by simp)]
  have := size_nonneg (apart.1 _ hi)
  grw [(cover v hv).2, mul_comm]

end Sets

theorem dist_truncate_le_of_tails {x : RealFiltration G.Sub} {C : ℝ} {R : ℝ≥0} (pos : 0 < ε)
    (tails : ∀ a, |MetricLattice.layerCakeIntegrand val x.step a| ≤ exp (C - |a|)) (le : C + 4 / ε ^ 2 ≤ R) :
    dist x (x.truncate R) ≤ ε := by
  refine le_of_sq_le_sq ((x.dist_truncate_sq_le tails R).trans ?_) pos.le
  rw [← neg_sub, Real.exp_neg, ← div_eq_mul_inv, div_le_comm₀ (Real.exp_pos _) (by positivity)]
  linarith [Real.add_one_le_exp (R - C)]

theorem tails_of_isGaussian {x : RealFiltration G.Sub} (h : x.IsGaussian) (a : ℝ) :
    |MetricLattice.layerCakeIntegrand val x.step a| ≤ exp (‖x‖ ^ 2 - |a|) := by
  obtain rfl | ne := eq_or_ne x 0
  · rw [MetricLattice.layerCakeIntegrand, RealFiltration.step_zero, sub_self, abs_zero]
    positivity
  have pos : 0 < ‖x‖ ^ 2 := sq_pos_iff.2 (mt EuclideanCone.norm_eq_zero.1 ne)
  refine le_trans (b := exp (-a ^ 2 / (2 * ‖x‖ ^ 2))) ?_ (Real.exp_le_exp.2 ((div_le_iff₀ (by positivity)).2
    (by nlinarith [sq_nonneg (‖x‖ ^ 2 - |a|), sq_abs a])))
  rw [MetricLattice.layerCakeIntegrand]
  split_ifs with le
  · rw [abs_of_nonpos (sub_nonpos.2 (ValuedLattice.val_strictMono.monotone le_top))]
    simpa using h.one_sub_val_step_le le
  · rw [abs_of_nonneg (sub_nonneg.2 (ValuedLattice.val_strictMono.monotone bot_le))]
    simpa using h.val_step_le (not_le.1 le).le

variable (T : Tower K Ω G) {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] {N : Level Ω} (M₀ : ℝ≥0)

theorem isLocallyConstant_restrict : IsLocallyConstant (restrictNormalHom F : Gal(Ω/ℚ) → _) :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, (Level.ofField Ω F).isOpen.preimage (continuous_const_mul g⁻¹), by simp,
    fun g' h => (inv_mul_eq_one.1 (by simpa using (Level.mem_ofField Ω F).1 h)).symm⟩

theorem isRegular_of_primes (z : ℝ → Gal(F/ℚ) → RealFiltration G.Sub) (pos : 0 < ε) (hM : 1 < M)
    (level : ∀ u τ, ∀ γ ∈ N, z u (τ * restrictNormalHom F γ) = z u τ)
    (height : ∀ τ, ∃ C, ∀ u, ∃ y, dist (z u τ) y ≤ ε ∧ y.IsBounded M ∧ HtLE y (C * exp u))
    (cont : ∀ u v τ, |v - u| ≤ M⁻¹ → dist (z u τ) (z v τ) ≤ ε)
    (frob : ∀ η > (0 : ℝ), ∀ᶠ q : ℕ in .atTop, ∀ g u τ,
      letI d := exp u • (T.places.field (T.emb.comp (algebraMap F Ω))).galois q g
      defect d (z (u + log q) (g * τ)) (z u τ) ≤ η * size d) :
    T.IsRegular (T.gauge N M₀) ε M fun x => z x.u (restrictNormalHom F (T.gal x.sheet)) := by
  classical
  have M1 := inv_lt_one_of_one_lt₀ hM
  have near {x x' : Pt K} (h : (T.gauge N M₀).dist x x' ≤ M⁻¹) : |x'.u - x.u| ≤ 1 ∧
      dist (z x.u (restrictNormalHom F (T.gal x.sheet))) (z x'.u (restrictNormalHom F (T.gal x'.sheet))) ≤ ε := by
    have hu : |x'.u - x.u| ≤ M⁻¹ := by simpa [neg_add_eq_sub] using ((T.gauge N M₀).abs_u_le _).trans h
    have mem : T.gal (x⁻¹ * x').sheet ∈ N := by
      by_contra out
      rw [Gauge.dist, Tower.gauge_len, if_neg out] at h
      have := T.lieDist_nonneg (x⁻¹ * x').sheet 1
      exact (h.trans_lt M1).not_ge (le_add_of_nonneg_left (by positivity))
    have := cont _ _ (restrictNormalHom F (T.gal x.sheet)) hu
    rw [← level x'.u _ _ mem] at this
    exact ⟨hu.trans M1.le, by simpa using this⟩
  choose C height using height
  obtain ⟨c, hc⟩ := Finite.exists_le C
  refine ⟨pos, hM.le, ⟨c, 0, fun x _ => (height _ _).imp fun y h => ⟨h.1, h.2.1, h.2.2.mono (by grw [hc]; rfl)⟩⟩,
    ⟨0, fun _ _ _ h => (near h).2⟩, 0, fun x _ η hη => ?_⟩
  obtain ⟨q₀, hq₀⟩ := Filter.eventually_atTop.1 ((frob (η / (2 * log 4 * exp 1)) (by positivity)).and
    (Nat.cofinite_eq_atTop ▸ (Primes.ramified F).eventually_cofinite_notMem))
  refine ⟨x.u + 1 + log q₀, fun Y hY A hA fin mem => ?_⟩
  let S := {q ∈ Finset.Ioc 0 ⌊exp (Y.u - x.u + 1)⌋₊ | q.Prime}
  let c (v : T.Place) := (T.prime v, restrictNormalHom F (T.gal (T.sheet v)))
  have fibre (q g) : c ⁻¹' {(q, g)} = {v | T.prime v = q ∧ restrictNormalHom F (T.gal (T.sheet v)) = g} := by ext; simp [c]
  refine (defect_le_sum T.toSites hA fin (ε := ε) (c := c) (s := {q ∈ S | q₀ ≤ q} ×ˢ .univ) (div_nonneg (Real.exp_pos _).le (by linarith))
    (fun i => fibre i.1 i.2 ▸ (T.measurable_prime (measurableSet_singleton _)).inter
      (T.measurable_sheet (((isLocallyConstant_restrict (F := F)).comp_continuous T.continuous_gal).isOpen_fiber _).measurableSet))
    (fun i hi => measure_ne_top_of_subset (s := {v | T.prime v = i.1}) (fun _ h => congrArg Prod.fst h)
      (by rw [T.volume_prime (by grind)]; simp))
    (fun i => z (x.u + log i.1) (i.2 * restrictNormalHom F (T.gal x.sheet))) fun v hv => ?_).trans (add_le_add_right ?_ _)
  · obtain ⟨prime, h⟩ := mem v hv
    obtain ⟨hu, h⟩ := near h
    replace hu : |Y.u - (log (T.prime v) + x.u)| ≤ 1 := hu
    have q0 : (0 : ℝ) < T.prime v := Nat.cast_pos.2 prime.pos
    refine ⟨?_, by simpa [Sites.frob, dist_comm, add_comm, c] using h⟩
    simp only [Finset.mem_product, Finset.mem_filter, S, Finset.mem_Ioc, Finset.mem_univ, c]
    refine ⟨⟨⟨⟨prime.pos, Nat.le_floor ((Real.log_le_iff_le_exp q0).1 (by grind))⟩, prime⟩, not_lt.1 fun lt => ?_⟩, trivial⟩
    have := Real.log_lt_log q0 (Nat.cast_lt.2 lt)
    grind
  let V := (T.places.field (T.emb.comp (algebraMap F Ω))).galois
  calc _ ≤ ∑ q ∈ S with q₀ ≤ q, 2 * (η / (2 * log 4 * exp 1) * (exp x.u * log q)) := ?_
    _ ≤ ∑ q ∈ S, 2 * (η / (2 * log 4 * exp 1) * (exp x.u * log q)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity
    _ ≤ 2 * (η / (2 * log 4 * exp 1) * (exp x.u * (log 4 * exp (Y.u - x.u + 1)))) := by
      simp only [← Finset.mul_sum]
      gcongr
      exact Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add, Real.exp_sub, Pt.freq]; field_simp
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun q hq => ?_
  have prime : q.Prime := by grind
  obtain ⟨small, good⟩ := hq₀ q (Finset.mem_filter.1 hq).2
  rw [← T.places.primes.size_eq prime, ← V.sum_eq good]
  simp only [size_sum, Finset.mul_sum, fibre, T.depth_eq F prime good]
  refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ two_pos.le
  have nonneg := smul_nonneg (Real.exp_pos x.u).le (V.nonneg q g)
  rw [← size_smul, div_eq_inv_mul _ M, mul_smul]
  exact (defect_smul_le nonneg (by positivity) M1.le ..).trans
    ((mul_le_of_le_one_left (defect_nonneg nonneg ..) M1.le).trans (small ..))

variable [Registers G] {X : FiltrationCone F} (W : ReceivesPaths X G (T.places.field (T.emb.comp (algebraMap F Ω))))

theorem isRegular_window {κ : Type} [Fintype κ] {a : κ → DigitProfile} {U : SampleSpace → κ → 𝓞 F} (low : ∀ k, IsLow (a k))
    (full : ∀ g : Gal(F/ℚ), AlwaysFull X a fun o k => g • U o k) (level : ∀ γ ∈ N, ∀ o k, restrictNormalHom F γ • U o k = U o k)
    (pos : 0 < ε) (hM : 1 < M) (tails : profileInner a a + 16 / ε ^ 2 ≤ M)
    (cont : ∀ t, |t| ≤ M⁻¹ → 2 * (profileInner a a - profileInner a fun k => dilate t (a k)) ≤ ε ^ 2) :
    T.IsRegular (T.gauge N M₀) ε M fun x =>
      W.window (fun k => dilate x.u (a k)) fun o k => restrictNormalHom F (T.gal x.sheet) • U o k := by
  classical
  have same := profileInner_dilate (full 1).oneDigit
  refine isRegular_of_primes T M₀ (fun u τ => W.window (fun k => dilate u (a k)) fun o k => τ • U o k) pos hM
    (fun u τ γ hγ => by simp only [mul_smul, level γ hγ]) (fun τ => ?_) (fun u v τ le => ?_) fun η hη => ?_
  · lift M to ℝ≥0 using by linarith
    refine (W.exists_near_window (full τ) (ε := ε / 6) (by positivity)).imp fun C h u => ?_
    obtain ⟨y, near, ht⟩ := h u
    refine ⟨_, ?_, y.isBounded_truncate M, ht.truncate M⟩
    have := dist_truncate_le_of_tails (R := M) (half_pos pos) (tails_of_isGaussian (W.isGaussian_window ((full τ).dilate u)))
      (by rw [W.norm_window_sq ((full τ).dilate u), same]; linear_combination tails)
    generalize W.window (κ := κ) _ _ = x at near this ⊢
    linarith [dist_triangle x y (y.truncate M), Boxes.dist_truncate_le_add y x M, dist_comm x y]
  · refine le_of_sq_le_sq ((W.dist_window_sq_le ((full τ).dilate u) ((full τ).dilate v)).trans ?_) pos.le
    have := cont _ le
    rw [← same u fun k => dilate (v - u) (a k)] at this
    simp only [dilate_dilate, add_sub_cancel] at this
    rw [same, same]
    linarith
  · filter_upwards [W.eventually_frobenius low full hη] with q h g u τ
    simpa only [pow_one, Nat.cast_one, one_mul] using
      le_of_add_le_of_nonneg_right (h g 1 u τ) (defect_nonneg (smul_nonneg (Real.exp_pos u).le (PlaceDepths.nonneg ..)) ..)

omit M₀ T in
theorem isRegular_coneAdd_neg {T : Sites K Λ} {g : Gauge K} {A : Type} [Finite A] [Nonempty A] {y : Pt K → Point G A}
    (h : T.IsRegular g ε M fun x => (y x).filt) (large : 2 ^ 17 * log (Nat.card A) + 2 + 4 / ε ^ 2 ≤ M) :
    T.IsRegular g (2 * ε) (2 * M) fun x => (y x ∔ G.points.neg A).filt := by
  obtain ⟨pos, one, height, cont, congr⟩ := h
  have inv : (2 * M)⁻¹ ≤ M⁻¹ := by gcongr; linarith
  refine ⟨by positivity, by linarith, ?_, ?_, ?_⟩
  · peel height with c u₀ x hx h
    obtain ⟨z, near, bounded, ht⟩ := h
    lift M to ℝ≥0 using by linarith
    have norm : ‖point (G := G) ((Placement.std A 0).block (-1))‖ ^ 2 = log (Nat.card A) :=
      (congrArg (· ^ 2) (G.points.isOpposite A).norm_eq).trans (G.points.norm_whole_sq A)
    rw [two_mul, two_mul, ← add_zero (c * _)]
    exact ⟨_, (dist_coneAdd_coneAdd_le ..).trans (add_le_add near (dist_truncate_le_of_tails pos (tail_le _) (norm ▸ large))),
      Boxes.isBounded_coneAdd bounded (RealFiltration.isBounded_truncate _ M), ht.coneAdd ((htLE_point _).truncate M)⟩
  · exact cont.imp fun _ h x x' hx le => (dist_coneAdd_right_le ..).trans ((h x x' hx (le.trans inv)).trans (by linarith))
  peel 11 congr with u₀ x hx η hη u₁ Y hY B hB fin h
  intro mem
  have f0 : 0 < x.freq := Real.exp_pos _
  have Y0 : 0 < η * Y.freq := mul_pos hη (Real.exp_pos _)
  have nonneg := smul_nonneg (show 0 ≤ x.freq / M by positivity) (depth_nonneg T hB fin)
  rw [show x.freq / (2 * M) = 2⁻¹ * (x.freq / M) by ring, mul_smul]
  refine (defect_smul_le nonneg (by norm_num) (by norm_num) ..).trans ?_
  rw [Point.filt_coneAdd, Point.filt_coneAdd, defect_coneAdd_of_splits (x := (y x).filt) (y := (y Y).filt) nonneg
    (Point.isConeEmbedding_filt.isOpposite (G.points.isOpposite A).symm) (htLE_point _) (htLE_point _) (y x).splits.symm (y Y).splits.symm]
  linarith [h fun v hv => (mem v hv).imp_right (·.trans inv), show 0 ≤ ε ^ 2 * (x.freq / M * volume.real B) by positivity]

variable {O : Type} [CommRing O] {σ : O →+* 𝓞 F} (inj : Injective σ) {p k : ℕ} [hp : Fact p.Prime] {m n : Type} [Fintype m] [Fintype n]

theorem log_sub_abs_le_logInner_win (u v : ℝ) (j : ℕ) : log p - |v - u| ≤ logInner (win p (expFrequency u) j) (win p (expFrequency v) j) := by
  wlog le : u ≤ v
  · rw [abs_sub_comm, DigitProfile.logInner_comm]
    exact this v u j (by linarith)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  rw [abs_of_nonneg (sub_nonneg.2 le)]
  have eq : log (p * (p ^ j * exp u) / (p ^ j * exp v)) = log p - (v - u) := by
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_exp]; ring
  obtain neg | pos := le_total (log p - (v - u)) 0
  · exact neg.trans (integral_nonneg fun _ => by positivity)
  rw [← eq, Real.log_nonneg_iff (by positivity), one_le_div (by positivity)] at pos
  rw [← eq, ← one_mul (log _), ← Nat.cast_one, ← DigitProfile.logMass_window (by positivity) pos,
    ← DigitProfile.logInner_eq_logMass_of_eq_one_on_support (b := .window 1 (p ^ j * exp v) (p * (p ^ j * exp u)))
      (by simp +contextual [DigitProfile.window_apply])]
  simp only [win, coe_freq_eq_exp]
  exact (DigitProfile.isCompactlySupported_window _ (by positivity) _).logInner_le_logInner fun i μ =>
    mul_le_mul' (DigitProfile.window_mono (by gcongr) le_rfl i μ) (DigitProfile.window_mono le_rfl (by gcongr) i μ)

theorem isRegular_filt_stacksAt_crude {E : Gal(Ω/ℚ) → Matrix m n (Fin k → O)} (free : ∀ γ, FreeRows (E γ))
    (conj : ∀ γ i a j, σ (E γ i a j) = restrictNormalHom F γ • σ (E 1 i a j)) (level : ∀ γ ∈ N, E γ = E 1) (pos : 0 < ε) (le : ε ≤ 1)
    (large : 2 ^ 20 * ((Fintype.card m + Fintype.card n) * k * p + 1) ≤ M * ε ^ 2) :
    T.IsRegular (T.gauge N M₀) ε M fun x => Point.filt ((stacksAt W inj p k x.u).solutionGroupPoint (E (T.gal x.sheet))) := by
  classical
  obtain ⟨ε, rfl⟩ : ∃ e, ε = 2 * e := ⟨ε / 2, by ring⟩
  obtain ⟨M, rfl⟩ : ∃ e, M = 2 * e := ⟨M / 2, by ring⟩
  replace pos : 0 < ε := by linarith
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  have m0 : (0 : ℝ) ≤ Fintype.card m * k * p := by positivity
  have n0 : (0 : ℝ) ≤ Fintype.card n * k * p := by positivity
  have M0 : 0 < M := pos_of_mul_pos_left (b := ε ^ 2) (by linarith) (sq_nonneg ε)
  have big : M * (2 * ε) ^ 2 ≤ M := mul_le_of_le_one_right M0.le (pow_le_one₀ (by positivity) le)
  have inv : 1 / ε ^ 2 ≤ M / 64 := by rw [div_le_iff₀ (by positivity)]; linarith
  have logs (c : ℕ) : c * log (p ^ k : ℕ) ≤ c * k * p := by
    grw [Nat.cast_pow, Real.log_pow, Real.log_le_self p.cast_nonneg, mul_assoc]
  let Q := Placement.std (n → ZMod (p ^ k)) 0
  have conjugate (γ) : (fun o q => restrictNormalHom F γ • (forms σ (E 1) ∘ Q.get) o q) = forms σ (E γ) ∘ Q.get := by
    funext o q
    rw [← MulSemiringAction.toRingHom_apply]
    simp only [comp_apply, forms, values_apply, map_sum, map_mul, map_intCast, conj γ]
    rfl
  refine isRegular_coneAdd_neg ?_ (by
    rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.card_eq_fintype_card, div_eq_mul_one_div]
    linarith [logs (Fintype.card n)])
  convert isRegular_window T M₀ W (N := N) (M := M) (a := periods p k m 0) (U := forms σ (E 1) ∘ Q.get) (fun q j μ hμ => ?_)
    ((restrictNormalHom_surjective Ω).forall.2 fun γ => conjugate γ ▸ (free γ).alwaysFull X 0 inj Q.uniform)
    (fun γ hγ => congrFun₂ ((conjugate γ).trans (by rw [level γ hγ]))) pos (by linarith)
    (by rw [profileInner_periods, div_eq_mul_one_div]; linarith [logs (Fintype.card m)]) (fun t ht => ?_) using 2
  · rw [filt_point W inj (free _), conjugate, dilate_periods, zero_add]
  · rw [periods, win, DigitProfile.window_apply]
    split_ifs with h
    exacts [le_trans (by simpa using one_le_pow₀ p1) h.2.1.le, hμ.le]
  have : ∑ _ : m × Fin k, (log p - |t - 0|) ≤ profileInner (periods p k m 0) (periods p k m t) :=
    Finset.sum_le_sum fun q _ => log_sub_abs_le_logInner_win 0 t q.2
  have small : 2 * (Fintype.card m * k) * |t| ≤ ε ^ 2 := by
    grw [ht, mul_inv_le_iff₀ M0, le_mul_of_one_le_right (a := (Fintype.card m * k : ℝ)) (by positivity) p1]
    linarith
  rw [dilate_periods, zero_add, profileInner_periods]
  simp at this ⊢
  linarith

end FontaineMazurTheory.Witt
