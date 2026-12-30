import Gln.Reciprocity.FontaineMazur.Windows.Paths
import Gln.Reciprocity.FontaineMazur.Windows.Height

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace ReceivesPaths

variable (W : ReceivesPaths X G V) {a b c : κ → DigitProfile} {U U' : SampleSpace → κ → 𝓞 F} {t : ℝ≥0}
  {Z : SampleSpace → α} {E : SampleSpace → β}

open MeasureTheory in
theorem _root_.FontaineMazurTheory.Window.OneDigit.tendsto_logInner_dilate {a : DigitProfile} (h : OneDigit a) :
    Tendsto (fun u => logInner a (Window.dilate u a)) (𝓝 0) (𝓝 (logInner a a)) := by
  let f (v : ℝ) : ℝ := a 0 (exp v)
  obtain ⟨lo, pos, hi, inside⟩ := id h
  obtain ⟨t, le⟩ := exists_le_smul_one fun _ : Unit => a
  have mem : MemLp f 2 := HasCompactSupport.memLp_of_bound (C := t) (.intro (isCompact_Icc (a := log lo) (b := log hi))
    fun v out => NNReal.coe_eq_zero.2 (not_not.1 fun ne => out ⟨(Real.log_le_iff_le_exp pos).2 (inside ne).2.1.le,
      by simpa using Real.log_le_log (Real.exp_pos v) (inside ne).2.2⟩))
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun v => by simpa [f] using le () 0 (exp v))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have eq (u : ℝ) : logInner a (Window.dilate u a) = inner ℝ (DomAddAct.mk (-u) +ᵥ mem.toLp) mem.toLp := by
    rw [DomAddAct.mk_vadd_toLp, L2.inner_def, h.logInner_eq, ← Real.range_exp, ← Set.image_univ,
      integral_image_eq_integral_abs_deriv_smul .univ (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn,
      setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [mem.coeFn_toLp, MemLp.coeFn_toLp (f := fun v => f (-u +ᵥ v)) (mem.comp_measurePreserving (measurePreserving_vadd (-u) _))] with v h1 h2
    rw [h1, h2]
    simp [f, neg_add_eq_sub, Real.exp_sub, mul_div_cancel₀]
  refine Continuous.tendsto' ?_ _ _ (by simp)
  simp only [eq]
  exact ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const).inner continuous_const

omit [DecidableEq κ] in
theorem window_zero : W.window 0 U = 0 := (congrArg W.point (funext fun _ => X.digitPoint_zero)).trans W.point_zero

omit [DecidableEq ι] [DecidableEq κ] in
theorem window_comp (e : ι ↪ κ) (hU : IsLocal U) (zero : ∀ k ∉ Set.range e, a k = 0) : W.window (a ∘ e) (U · ∘ e) = W.window a U :=
  congrArg W.point (funext fun u => X.digitPoint_comp (a := fun k => dilate u (a k)) e hU fun k h => by simp [zero k h])

theorem window_linearMap (hU : IsLocal U) {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (det : T.det ≠ 0)
    (graded : ∀ i j, T.toMatrix' i j ≠ 0 → a i ≤ a j) : W.window a (T ∘ U) = W.window a U :=
  congrArg W.point (funext fun u => X.digitPoint_linearMap hU det fun i j ne => dilate_mono u (graded i j ne))

omit [DecidableEq κ] in
theorem window_smul_right (hU : IsLocal U) {r : 𝓞 F} (ne : r ≠ 0) : W.window a (r • U) = W.window a U :=
  congrArg W.point (funext fun _ => digitPoint_smul_right hU ne)

theorem window_add (h : AlwaysFull X (a + b) U) : W.window (a + b) U = W.window a U ∔ W.window b U :=
  (congrArg W.point (funext fun u => HasFullNorm.digitPoint_add (a := fun k => dilate u (a k)) (b := fun k => dilate u (b k)) (h.full u))).trans
    (W.point_coneAdd (h.of_le fun _ _ _ => le_self_add).isTame (h.of_le fun _ _ _ => le_add_self).isTame)

theorem window_sumElim {c : ι → DigitProfile} {T : SampleSpace → ι → 𝓞 F} (h : AlwaysFull X (Sum.elim a c) (concat U T)) :
    W.window (Sum.elim a c) (concat U T) = W.window a U ∔ W.window c T := by
  refine (congrArg W.point (funext fun u => ?_)).trans (W.point_coneAdd (h.comp Sum.inl_injective).isTame (h.comp Sum.inr_injective).isTame)
  rw [path, dilate_sumElim]
  exact HasFullNorm.digitPoint_sumElim (dilate_sumElim u a c ▸ h.full u)

section
variable (h : AlwaysFull X a U)
include h

theorem mean_window : (W.window a U).mean = 0 := W.mean_eq h.isTame

theorem dependsOnVar_window : DependsOnVar (W.window a U) U := W.dependsOnVar h.isTame fun _ => dependsOnVar_digitPoint

theorem isCentered_window : IsCentered (W.window a U) := W.isCentered h.isTame h.isLocal fun _ => dependsOnVar_digitPoint

theorem smul_window (g : LocalPerm) : g • W.window a U = W.window a (g • U) :=
  (W.point_perm h.isTame g).symm.trans (congrArg W.point (funext fun _ => X.smul_digitPoint g))

theorem window_smul (t : ℝ≥0) : W.window (t • a) U = t • W.window a U :=
  (congrArg W.point (funext fun u => X.digitPoint_smul (a := fun k => dilate u (a k)) t)).trans (W.point_smul h.isTame t)

theorem inner_window (hb : b ≤ a) (hc : c ≤ a) : ⟪W.window b U, W.window c U⟫ = profileInner b c :=
  W.inner_eq (h.of_le hb).isTame (h.of_le hc).isTame fun u =>
    ((h.full u).inner_digitPoint_of_le (fun k => dilate_mono u (hb k)) fun k => dilate_mono u (hc k)).trans
      (profileInner_dilate (h.of_le hb).oneDigit u c)

theorem norm_window_sq : ‖W.window a U‖ ^ 2 = profileInner a a := by
  rw [← EuclideanCone.inner_self, W.inner_window h le_rfl le_rfl]

theorem profileInner_le (h' : AlwaysFull X b U) : profileInner a b ≤ ⟪W.window a U, W.window b U⟫ :=
  W.le_inner h.isTame h'.isTame fun u => by
    have := (h.full u).profileInner_le_inner (h'.full u).absorbsTranslation (h'.full u).isCompactlySupported
    rwa [profileInner_dilate h.oneDigit, ← (h.full u).reduce_digitPoint, X.isConeEmbedding_reduce.map_inner] at this

theorem dist_window_sq_le (h' : AlwaysFull X b U) :
    dist (W.window a U) (W.window b U) ^ 2 ≤ profileInner a a + profileInner b b - 2 * profileInner a b := by
  grw [dist_sq_eq, W.norm_window_sq h, W.norm_window_sq h', W.profileInner_le h h']

theorem uniformContinuous_window : UniformContinuous fun u => W.window (fun k => dilate u (a k)) U := by
  have lim := (tendsto_finsetSum Finset.univ fun k _ => (h.oneDigit k).tendsto_logInner_dilate)
  refine Metric.uniformContinuous_iff.2 fun ε pos => ?_
  obtain ⟨θ, hθ, near⟩ := Metric.eventually_nhds_iff.1 (lim.eventually_const_lt (sub_lt_self _ (show 0 < ε ^ 2 / 2 by positivity)))
  refine ⟨θ, hθ, fun {u v} lt => lt_of_pow_lt_pow_left₀ 2 pos.le ((W.dist_window_sq_le (h.dilate u) (h.dilate v)).trans_lt ?_)⟩
  have eq := profileInner_dilate h.oneDigit u fun k => dilate (v - u) (a k)
  simp only [dilate_dilate, add_sub_cancel] at eq
  simp only [eq, profileInner_dilate h.oneDigit]
  unfold profileInner
  linarith [near (y := v - u) (by rwa [dist_zero_right, ← dist_eq_norm'])]

theorem inner_window_info (hE : Uniform E) (factors : U.FactorsThrough E) : ⟪W.window a U, info _ E⟫ = profileMass a :=
  W.point_info hE.isLocal ▸ W.inner_eq h.isTame (isTame_info E) fun u =>
    ((h.full u).inner_digitPoint_info hE factors).trans (Finset.sum_congr rfl fun k _ => (h.oneDigit k).logMass_dilate u)

theorem window_eq_info (indicator : IsIndicator a) (hE : Uniform E) (factors : U.FactorsThrough E)
    (eq : entropy E = profileMass a) : W.window a U = info _ E := eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  rw [W.norm_window_sq h, indicator.profileInner_self, norm_info_sq hE.isLocal, eq, W.inner_window_info h hE factors, two_mul]

theorem dist_window_le (h' : AlwaysFull X a U') (le : a ≤ t • 1) :
    dist (W.window a U) (W.window a U') ≤ 4 * t * √(entropy (U - U')) :=
  W.dist_le h.isTame h'.isTame fun u => X.dist_digitPoint_le_mul_sqrt_entropy h.isLocal h'.isLocal (dilate_le_smul le u)

theorem window_add_coneAdd_info (indep : Independent U Z) (factors : U'.FactorsThrough Z) (le : a ≤ t • 1) :
    W.window a (U + U') ∔ t • info _ Z = W.window a U ∔ t • info _ Z := by
  have tame := (isTame_info (X := X) Z).smul t
  rw [← W.point_info indep.right, ← W.point_smul (isTame_info Z), window, window, ← W.point_coneAdd h.isTame tame,
    ← W.point_coneAdd (h.add_of_independent (indep.mono .rfl factors)).isTame tame]
  exact congrArg W.point (funext fun u => (h.full u).digitPoint_add_coneAdd_info indep factors (dilate_le_smul le u))

theorem window_add_coneAdd_window (h' : AlwaysFull X b U') (indep : Independent U U') (le : a ≤ b) :
    W.window a (U + U') ∔ W.window b U' = W.window a U ∔ W.window b U' := by
  rw [window, window, window, ← W.point_coneAdd h.isTame h'.isTame, ← W.point_coneAdd (h.add_of_independent indep).isTame h'.isTame]
  refine congrArg W.point (funext fun u => (h.full u).digitPoint_add_coneAdd_of_absorbsTranslation ?_ h'.isLocal
    (indep.inner_eq_zero (X := X) dependsOnVar_digitPoint dependsOnVar_digitPoint).le)
  simpa only [one_smul, path] using (h'.full u).absorbsTranslation.smul_of_le (fun k => dilate_mono u (le k)) 1

theorem inner_window_nonneg {y : RealFiltration G.Sub} [IsCentered y] (hy : IsFinitelySupported y) : 0 ≤ ⟪y, W.window a U⟫ := by
  obtain ⟨I, hI⟩ := hy
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  obtain ⟨d, ω⟩ : Σ d, Module.Basis (Fin d) ℤ (κ → 𝓞 F) := ⟨_, Module.finBasis ..⟩
  obtain ⟨B, short⟩ := LatticeBox.exists_coordLE ω h.isLocal.finite_range
  suffices near : ∀ K : ℕ, 1 ≤ K → 0 ≤ ⟪y, W.window a U⟫ + 4 * ϱ * (2 * √d / K) * ‖y‖ by
    have limit := ((tendsto_const_div_atTop_nhds_zero_nat (2 * √d)).const_mul (4 * ϱ : ℝ)).mul_const ‖y‖
    simpa using ge_of_tendsto (limit.const_add _) (eventually_atTop.2 ⟨1, near⟩)
  intro K one_le
  obtain ⟨E, hE, apart⟩ := ((isLocal_pattern I).prodMk h.isLocal).exists_uniform_independent (Fin d → ZMod (K ^ 4 * B + 1))
  let D := LatticeBox.boxRep ω ∘ E
  let S := LatticeBox.boxRep ω ∘ (E + LatticeBox.coordMod ω _ ∘ U)
  have fresh : Independent D (pair (pattern I) U) := apart.comp_left _
  have indep : Independent S (pair (pattern I) U) :=
    (hE.add_comp_and_independent apart (LatticeBox.coordMod ω _ ·.2)).2.comp_left _
  have dep := (dependsOnVar_info (X := RealFiltration G.Sub) fresh.left).nnreal_smul ϱ
  have tame := (h.add_of_independent fresh.of_pair_right.symm).isTame
  replace hI := hI.pair_left U
  have := W.isCentered_window h
  have absorbed := inner_add_inner_le y (W.window a (U + D)) (ϱ • info _ D)
  rw [W.window_add_coneAdd_info h fresh.of_pair_right.symm .rfl bounded, fresh.symm.inner_eq_zero hI dep, coneAdd_comm,
    EuclideanCone.inner_comm y (_ ∔ _), fresh.inner_coneAdd_left dep ((W.dependsOnVar_window h).pair_right _) hI] at absorbed
  have near := W.dist_le (c := 4 * ϱ * (2 * √d / K)) tame (tame.condProj S) fun u => by
    refine ((dependsOnVar_digitPoint (a := fun k => dilate u (a k))).dist_condProj_le _).trans ?_
    grw [path, add_comm U, X.dist_digitPoint_le_mul_sqrt_entropy (ϱ := ϱ) (fresh.left.add h.isLocal) indep.left (dilate_le_smul bounded u),
      (short U (⟨·, rfl⟩)).sqrt_entropy_carry_le hE apart.of_pair_right (K := K) (mod_cast one_le) (by simp), Fintype.card_fin]
  have := W.isCentered (tame.condProj S) indep.left fun _ => dependsOnVar_condProj _ _
  have zero := indep.inner_eq_zero (W.dependsOnVar (tame.condProj S) fun _ => dependsOnVar_condProj _ _) hI
  simp only [EuclideanCone.inner_comm y, window] at absorbed ⊢
  linarith [inner_le_inner_add_of_dist_le near y]

theorem inner_window_add (indep : Independent U Z) (factors : U'.FactorsThrough Z) {y : RealFiltration G.Sub} [IsCentered y]
    (hy : DependsOnVar y Z) : ⟪y, W.window a (U + U')⟫ = 0 := by
  refine le_antisymm ?_ (W.inner_window_nonneg (h.add_of_independent (indep.mono .rfl factors)) (hy.isFinitelySupported indep.right))
  obtain ⟨t, le⟩ := exists_le_smul_one a
  have := W.isCentered_window h
  have super := inner_add_inner_le y (W.window a (U + U')) (t • info _ Z)
  rw [W.window_add_coneAdd_info h indep factors le, EuclideanCone.inner_comm y (_ ∔ _),
    indep.inner_coneAdd_left (W.dependsOnVar_window h) ((dependsOnVar_info indep.right).nnreal_smul t) hy,
    EuclideanCone.inner_comm _ y] at super
  linarith

theorem exists_near_window {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, ∀ u, ∃ y, dist (W.window (fun k => dilate u (a k)) U) y ≤ ε ∧ HtLE y (C * exp u) := by
  obtain ⟨C, hC⟩ := h.isTame.height _ (half_pos pos)
  refine ⟨C + 1, fun u => W.exists_near (D := C * exp u) (h.dilate u).isTame (fun v => ?_) (half_lt_self pos) (by linarith [Real.exp_pos u])⟩
  rw [path_dilate]
  exact (hC _).mono le_rfl (by rw [Real.exp_add]; linarith)

end

theorem window_val {p n : ℕ} (hp : p.Prime) {lo : ℝ} (pos : 0 < lo) {E : SampleSpace → κ → ZMod (p ^ n)} (hE : Uniform E) :
    W.window (fun _ => .window 1 lo (p ^ n * lo)) (fun o k => (E o k).val) = info _ E := by
  refine W.window_eq_info (alwaysFull_val hp pos (fun _ => DigitProfile.isSupportedIn_window _ _ _) hE) isIndicator_window hE
    (fun _ _ h => by simp only [h]) ?_
  simp [LatticeBox.entropy_eq_card_mul_log hE, profileMass, (isWindowSum_window hp pos 1 n).logMass_eq]

end ReceivesPaths

variable (X) in
theorem eventually_height {a : κ → DigitProfile} (ha : ∀ k, OneDigit (a k)) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop,
    ∀ {Λ} {G : Ground Λ} [Registers G] {P} {V : FieldDepths P F} (W : ReceivesPaths X G V) U, AlwaysFull X a U →
    (∀ o k, house (U o k : F) ≤ exp s) → ∀ u, ∃ y, dist (W.window (fun k => dilate u (a k)) U) y ≤ ε ∧
      HtLE y ((∑ k, lebesgueWeight (a k) + ε) * s * exp u) := by
  filter_upwards [eventually_nearHeightLE X ha (half_pos pos), eventually_gt_atTop 0] with s hs s0 Λ G _ P V W U h small u
  refine W.exists_near (D := (∑ k, lebesgueWeight (a k) + ε / 2) * s * exp u) (h.dilate u).isTame (fun v => ?_)
    (half_lt_self pos) (by gcongr; linarith)
  rw [path_dilate]
  exact (hs U _ (h.full _) small).mono le_rfl (by rw [Real.exp_add]; linarith)

variable (X) in
theorem exists_height_rate : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
    ∀ {Λ} {G : Ground Λ} [Registers G] {P} {V : FieldDepths P F} (W : ReceivesPaths X G V) (lo hi : ℝ)
    (U : SampleSpace → Unit → 𝓞 F), 0 < lo → lo ≤ hi → AlwaysFull X (fun _ => .window 1 lo hi) U → (∀ o k, house (U o k : F) ≤ exp s) →
    ∃ y, dist (W.window (fun _ => .window 1 lo hi) U) y ≤ (1 + log (hi / lo)) * s ^ (-c) ∧ HtLE y (s * (hi - lo + hi * s ^ (-c))) := by
  obtain ⟨c, pos, rate⟩ := exists_rate X
  refine ⟨c / 2, half_pos pos, ?_⟩
  filter_upwards [rate, eventually_gt_atTop 1] with s hs s1 Λ G _ P V W lo hi U low le h small
  have lt : s ^ (-c) < s ^ (-(c / 2)) := Real.rpow_lt_rpow_of_exponent_lt s1 (by linarith)
  have := Real.log_nonneg ((one_le_div low).2 le)
  have := low.trans_le le
  refine W.exists_near (r := (1 + log (hi / lo)) * s ^ (-c)) (D := s * (hi - lo + hi * s ^ (-c))) h.isTame (fun u => ?_)
    (by gcongr _ * ?_) (by gcongr _ * (_ + _ * ?_))
  have full := h.full u
  simp only [path, dilate_window] at full ⊢
  exact (hs _ _ U (by positivity) (by gcongr) full small).mono (by rw [mul_div_mul_right _ _ (Real.exp_ne_zero u)]) (by linarith)

end FontaineMazurTheory.Window
