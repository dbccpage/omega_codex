import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.TestFunctions
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Generic
import Gln.GaussianModel.AllRanks.SmallDirections.TranslationNorm
namespace FormsAsCovers.Blur.Equation
open Grand Chain 𝔸 Hodge MeasureTheory Set Filter Topology

variable {n p : ℕ} {c : Chain n} {e : ℝ}

instance instSFiniteForallFin𝔸EarlyFwd : SFinite (c.fwd.early e) := inferInstanceAs (SFinite (Measure.sum _))

theorem exists_first (a : ∀ k, c.anomaly k = 0) : ∃ s, c.Atomic s ∧ ∀ x ∈ c.fwd.stab s, x = 0 := by
  have sharp := c.beginsSharp (by simp [Chain.z, a])
  have pp : c.leg.Prime := c.exists_leg.choose_spec.1
  have z : (c.leg : ℚ) ≠ 0 := by simpa using pp.ne_zero
  have : NeZero (c.leg * 1) := ⟨by simpa using z⟩
  obtain ⟨r, p⟩ := sharp.exists_time_eq (c.leg * 1)
  obtain ⟨r', q⟩ := sharp.exists_time_eq 1
  obtain ⟨s₁, A⟩ := c.exists_atomic
  obtain ⟨s₀, good⟩ : ∃ s₀, ∀ s ≤ s₀, c.Atomic s ∧ (∀ k : ℚ, ∀ x ∈ c.fwd.stab s, k • x ∈ c.fwd.stab s) ∧ ∀ x ∈ c.fwd.stab s, real x = 0 → x = 0 := eventually_atBot.1 <| by
    filter_upwards [eventually_le_atBot r, eventually_le_atBot r', eventually_le_atBot s₁, c.eventually_mem_box (Chain.isCompact_box 0 1) z] with s l l' le small
    replace A := A.mono le
    have e : c.time (c.leg * 1) s = c.time 1 s := by 
      have zero (q) : (c.fwd.green s s).real (box 0 q) = 0 := by
        have k := congrArg (Measure.real · (box 0 q)) (c.fwd.add (le_refl s) le_rfl)
        rwa [measureReal_add_apply (Chain.isCompact_box ..).measure_ne_top (Chain.isCompact_box ..).measure_ne_top, add_eq_left] at k
      rw [p s l s le_rfl A, q s l' s le_rfl A, zero, zero]
    have inv (N : ℕ) (x) (m : x ∈ c.fwd.stab s) : (N : ℚ)⁻¹ • x ∈ c.fwd.stab s := by
      induction N using induction_on_primes with
      | zero => simp
      | one => simpa
      | prime_mul l N prime ih =>
        rw [Nat.cast_mul, mul_inv, mul_smul]
        obtain rfl | ne := eq_or_ne c.leg l
        swap; exact sharp.inv_smul_mem (by rwa [Nat.prime_dvd_prime_iff_eq pp prime]) A ih
        have i := c.smul_mem_group_mul 1 (x := (c.leg : ℚ)⁻¹ • (N : ℚ)⁻¹ • x) (t := c.time 1 s) pp.ne_zero
        rw [a, add_zero, A.group_time 1, ← e, A.group_time (c.leg * 1), smul_inv_smul₀ z] at i
        exact i.1 ih
    have all (k : ℚ) (x) (m : x ∈ c.fwd.stab s) : k • x ∈ c.fwd.stab s := by
      simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← div_eq_mul_inv, Rat.num_div_den] using zsmul_mem (inv k.den x m) k.num
    refine ⟨A, all, fun x m o => by_contra fun ne => ?_⟩
    have eq : vec 0 (finite x) = x := by rw [← o]; rfl
    obtain ⟨y, m, int, out⟩ := exists_primitive (H := c.fwd.stab s) pp (fun k => ne (by rw [← eq, k]; rfl)) (sharp.isLocal A m o) fun k => by
      convert all k x m using 1; rw [← smul_zero k, ← o, ← map_smul, ← map_smul]; rfl
    exact out (small _ m ⟨by simp, int⟩).2
  let V (s : Iic s₀) : Submodule ℚ (Fin n → 𝔸) := ⟨(c.fwd.stab s).toAddSubmonoid, fun k _ => (good s s.2).2.1 k _⟩
  have f (s) : Module.Finite ℚ (V s) := by
    refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := n) fun t l => ?_).trans_lt Cardinal.natCast_lt_aleph0)
    have l := l.map' (real ∘ₗ (V s).subtype) (LinearMap.ker_eq_bot'.2 fun x r => Subtype.ext ((good s s.2).2.2 _ x.2 r))
    simpa using (independent_real (good s s.2).1.lineless (x := fun i : t => i.1.1) (·.1.2) (l.restrict_scalars' ℤ)).fintype_card_le_finrank
  set s := Function.argmin fun s => Module.finrank ℚ (V s)
  refine ⟨s, (good s s.2).1, fun x m => c.eq_zero_of_mem_stab fun t => (le_total s.1 t).elim (c.stab_mono · m) fun l => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le (S₁ := V ⟨t, l.trans s.2⟩) (S₂ := V s) (c.stab_mono l) (Function.argmin_le (fun s => Module.finrank ℚ (V s)) _)).ge m

theorem exists_not_atomic (a : ∀ k, c.mirror.anomaly k = 0) : ∃ s, ¬c.Atomic s := by
  obtain ⟨s, A, zero⟩ := exists_first a
  refine ⟨-s, not_not.2 (.inl ((hasRealLine_top c.dim_ne_zero).mono fun u _ r t l => (c.isTransform r t).map_add_iff.2 ?_))⟩
  filter_upwards [(c.mirror.beginsSharp (by simp [Chain.z, a])).ae_mem (A.mono (neg_le.1 l)) (-t)] with x m
  simp [zero x (c.mirror.stab_mono (neg_le.1 l) m)]

theorem ae_early_of (z : c.z = 0) (h : ∀ s, c.Atomic s ↔ s < e) : ∀ᵐ x ∂c.fwd.early e, ∃ s, c.Atomic s ∧ x ∈ c.fwd.stab s := by
  set E := (⋃ s : {s : ℚ // c.Atomic s}, (c.fwd.stab s.1 : Set (Fin n → 𝔸)))ᶜ
  have m : MeasurableSet E := (MeasurableSet.iUnion fun _ => (c.isClosed_stab _).measurableSet).compl
  have z (a) : c.fwd.green a e E = 0 := by
    rw [m.measure_eq_iSup_isCompact]; simp only [ENNReal.iSup_eq_zero]
    refine fun K l k => c.green_eq_zero_of_lt k fun s b => ?_
    obtain ⟨t, b, A⟩ := exists_rat_btwn b
    rw [← (h _)] at A
    exact measure_mono_null (fun x a b => l a (mem_iUnion.2 ⟨⟨t, A⟩, b⟩)) (ae_iff.1 (ae_mono (c.fwd.green_mono le_rfl b.le) ((c.beginsSharp z).ae_mem A a)))
  have := tendsto_nhds_unique (tendsto_early c e m) (tendsto_const_nhds.congr fun a => (z a).symm)
  filter_upwards [mem_ae_iff.2 this] with x k
  obtain ⟨s, k⟩ := mem_iUnion.1 k; exact ⟨_, s.2, k⟩

theorem val_eq_early (ψ : Exponent n) (h : ∀ t, ∫ x, ψ.val x ∂c.fwd.green e t = 0) : c.val ψ = ∫ x, ψ.val x ∂c.fwd.early e := by
  rw [← c.upto_of_zero ψ.apply_zero]
  exact tendsto_nhds_unique (c.tendsto_upto_atTop ψ.integral_eq) (tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop e).mono fun t l => sub_eq_zero.1 ((c.upto_sub l _).trans (h t)))

theorem continuous_G_translate (c : Chain n) (φ : Test (Fin n) ℝ) : Continuous fun a => c.G (Test.translate a φ) := continuous_iff_continuousAt.2 fun b => by
  have e (a) : Test.translate a φ = Test.translate (a - b) (Test.translate b φ) := by ext; simp [sub_sub]
  rw [ContinuousAt, funext fun a => congrArg c.G (e a)]
  generalize Test.translate b φ = φ
  obtain ⟨k, C, l⟩ := c.exists_abs_G_le φ.level_ne_zero
  have zero : Test.translate 0 φ = φ := by ext; simp
  refine Tendsto.comp (g := fun a => c.G (Test.translate a φ)) (tendsto_sub_nhds_zero_iff.1 ?_) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, zero] using (Test.tendsto_gauge_translate φ 0 k).const_mul |C|)
  filter_upwards [((isOpen_lattice (q := (φ.level : ℚ)⁻¹) (by simpa using φ.level_ne_zero)).preimage continuous_finite).mem_nhds (x := 0) (by simp)] with a m
  have dvd := Test.level_translate_dvd dvd_rfl m
  rw [← map_sub]
  exact (l _ (Test.level_sub_dvd dvd dvd_rfl)).trans (mul_le_mul (le_abs_self C) (le_mul_of_one_le_left (Test.seminorm_nonneg ..)
    (one_le_pow₀ (Nat.one_le_cast.2 (Test.level_pos _)))) (Test.seminorm_nonneg ..) (abs_nonneg C))

theorem IsShrinkingTestFamily.tendsto {D} (h : IsShrinkingTestFamily p 1 D) (z : c.z = 0) {a : Fin n → 𝔸} (ne : real a ≠ 0)
    (loc : ∀ᵐ x ∂c.fwd.early e, x - a ∈ box 0 1 → finite (x - a) ∈ lattice (Fin n) p) :
    Tendsto (fun m => ∫ x, D m (x - a) ∂c.fwd.early e) atTop (𝓝 ((c.fwd.early e).real ((· - a) ⁻¹' box 0 1))) ∧ c.fwd.early e ((· - a) ⁻¹' box 0 1) ≠ ⊤ := by
  have k (r) : IsCompact ((· - a) ⁻¹' box r 1) := (Homeomorph.subRight a).isCompact_preimage.2 (Chain.isCompact_box ..)
  have pos := half_pos (norm_pos_iff.2 ne)
  obtain ⟨r, A⟩ := c.exists_atomic
  have fin : c.fwd.early e ((· - a) ⁻¹' box (‖real a‖ / 2) 1) ≠ ⊤ := by
    obtain ⟨s, m, l, l'⟩ := ((c.eventually_mem_box (k (‖real a‖ / 2)) one_ne_zero).and ((eventually_le_atBot e).and (eventually_le_atBot r))).exists
    have null : c.fwd.early s ((· - a) ⁻¹' box (‖real a‖ / 2) 1) = 0 := measure_eq_zero_iff_ae_notMem.2 <| (ae_early z (A.mono l')).mono fun x j i =>
      (half_lt_self (norm_pos_iff.2 ne)).not_ge (by simpa [(mem_box_zero.1 (m x j i)).1] using i.1)
    rw [← c.fwd.early_add l, Measure.add_apply, null, zero_add]
    exact (k _).measure_ne_top
  refine ⟨?_, ne_top_of_le_ne_top fin (measure_mono fun _ m => ⟨m.1.trans pos.le, m.2⟩)⟩
  obtain ⟨C, bound⟩ := h.bound
  have zero {r} (p : 0 < r) : ∀ᶠ m in atTop, ∀ x, x ∉ box r 1 → D m x = 0 := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun m l x =>
    not_imp_comm.1 fun z => (h.1 m x z).imp_left (·.trans (by simpa using l))
  rw [← integral_indicator_one (k 0).measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun m => ((D m).continuous.comp (continuous_sub_right a)).aestronglyMeasurable)
    ((zero pos).mono fun m z => .of_forall fun x => ?_) ((integrableOn_const (C := C) fin).integrable_indicator (k _).measurableSet) (loc.mono fun x loc => ?_)
  · by_cases i : x - a ∈ box (‖real a‖ / 2) 1 <;> simp [i, z, bound]
  by_cases i : x - a ∈ box 0 1
  · simp [i, h.3 _ _ (mem_box_zero.1 i).1 (loc i)]
  rw [indicator_of_notMem (by exact i)]
  obtain far | out := not_and_or.1 i
  · exact tendsto_nhds_of_eventually_eq ((zero (half_pos (not_le.1 far))).mono fun _ z => z _ fun m => (half_lt_self (not_le.1 far)).not_ge m.1)
  exact tendsto_nhds_of_eventually_eq ((zero one_pos).mono fun _ z => z _ fun m => out m.2)

set_option maxHeartbeats 800000 in
variable (n) in
theorem exists_criterion : ∃ 𝓘 : Set (Set (Exponent n)), 𝓘.Countable ∧ (∀ Φ ∈ 𝓘, Φ.Finite ∧ ∀ c : Chain n, IsProper c → ∃ ψ ∈ Φ, c.val ψ ≤ 0) ∧
    ∀ c : Chain n, (∀ k, c.anomaly k = 0) → (∀ k, c.mirror.anomaly k = 0) → (∀ Φ ∈ 𝓘, ∃ ψ ∈ Φ, c.val ψ ≤ 0) → ¬c.InTube := by
  choose 𝓓 fin probe key using fun p : {p : ℕ // p.Prime} => exists_finite_testFamilies_nonpos n p.2
  obtain ⟨Z, count, dense⟩ := TopologicalSpace.exists_countable_dense (Bool → Fin n → Fin n → 𝔸)
  let Free (m : ℕ) (a : Bool → Fin n → Fin n → 𝔸) := ∀ y : Fin n → Fin n → 𝔸, (∀ i, ∃ b, y i - a b i ∈ box (m + 1 : ℝ)⁻¹ 1) → LinearIndependent ℝ fun i => real (y i)
  let Δ (a : Bool → Fin n → Fin n → 𝔸) (i) : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ := Test.translate (a false i) - Test.translate (a true i)
  have away {m : ℕ} {a : Bool → Fin n → Fin n → 𝔸} {i : Fin n} {x : Fin n → 𝔸} {φ : Test (Fin n) ℝ} (sub : ∀ x, φ x ≠ 0 → x ∈ box (m + 1 : ℝ)⁻¹ 1) (out : ∀ b, x - a b i ∉ box (m + 1 : ℝ)⁻¹ 1) (b : Bool) :
      φ (x - a b (i : Fin n)) = 0 := not_imp_comm.1 (sub _) (out b)
  have origin {m a} (free : Free m a) (i b) : 0 - a b i ∉ box (m + 1 : ℝ)⁻¹ 1 := fun k => (free (fun j => if j = i then 0 else a b j) fun j =>
    ⟨b, by split_ifs with e; exacts [e ▸ k, ⟨by simp; positivity, by simp⟩]⟩).ne_zero i (by simp)
  have unit {m a} (free : Free m a) (i) {φ : Test (Fin n) ℝ} (sub : ∀ x, φ x ≠ 0 → x ∈ box (m + 1 : ℝ)⁻¹ 1) : ∃ ψ : Exponent n, ψ.val = Δ a i φ :=
    ⟨⟨_, (congrArg₂ (· - ·) (away sub (origin free i) _) (away sub (origin free i) _)).trans (sub_self 0),
      (integral_sub (Test.integrable _) (Test.integrable _)).trans (by simp [integral_sub_right_eq_self])⟩, rfl⟩
  refine ⟨(fun k : _ × ℕ × _ => Exponent.val ⁻¹' ⋃ i, (fun D => Δ k.2.2 i (D k.2.1)) '' 𝓓 k.1) '' {k | k.2.2 ∈ Z ∧ Free k.2.1 k.2.2},
    ((countable_univ.prod (countable_univ.prod count)).mono fun _ m => by exact ⟨trivial, trivial, m.1⟩).image _, forall_mem_image.2 fun ⟨p, m, a⟩ ⟨_, free⟩ =>
    ⟨(finite_iUnion fun _ => (fin p).image _).preimage (f := Exponent.val) (fun _ _ _ _ => Exponent.ext), fun c h => ?_⟩, fun c an an' all tube => ?_⟩
  · obtain ⟨i, miss⟩ : ∃ i, ∀ s, c.Atomic s → ∀ x ∈ c.fwd.stab s, ∀ b, x - a b i ∉ box (m + 1 : ℝ)⁻¹ 1 := by
      by_contra! no
      choose s A y mem near using no
      have : NeZero n := ⟨c.dim_ne_zero⟩
      obtain ⟨j, max⟩ := Finite.exists_max s
      exact h.realSpan_ne (A j) (top_unique (((free y near).span_eq_top_of_card_eq_finrank (by simp)).ge.trans
        (Submodule.span_mono (range_subset_iff.2 fun i => mem_image_of_mem _ (c.stab_mono (max i) (mem i))))))
    obtain ⟨D, mem, le⟩ := key p (c.fwd.stab (edge c)) (not_not.1 (mt h.atomic_iff.1 (lt_irrefl _))) m (c.G ∘ₗ Δ a i) fun φ sub killed => by
      obtain ⟨ψ, e⟩ := unit free i sub
      have zero (t b) : ∫ x, φ (x - b) ∂c.fwd.green (edge c) t = 0 := by
        have emb := measurableEmbedding_subRight b
        rw [← emb.integral_map]
        refine killed _ inferInstance (fun f => emb.integrable_map_iff.2 ((c.isTransform _ t).left (Test.translate b f))) fun u m => ?_
        conv_rhs => rw [← m _ t le_rfl]
        rw [Measure.map_map (by fun_prop) emb.measurable, Measure.map_map emb.measurable (by fun_prop)]; simp only [Function.comp_def, add_sub_assoc]
      rw [LinearMap.comp_apply, ← e, ← val_apply, val_eq_early (e := edge c) ψ fun t => e ▸
        (integral_sub ((c.isTransform _ t).left _) ((c.isTransform _ t).left _)).trans (by simp [zero]), e]
      exact integral_eq_zero_of_ae (h.ae_early_edge.mono fun x ⟨s, A, k⟩ => by simp [Δ, away sub (miss s A x k)])
    obtain ⟨ψ, e⟩ := unit free i ((probe p D mem).1 m)
    exact ⟨ψ, mem_iUnion.2 ⟨i, D, mem, e.symm⟩, by rwa [val_apply, e]⟩
  have z : c.z = 0 := by simp [Chain.z, an]
  have sharp := c.beginsSharp z
  have pp : c.leg.Prime := c.exists_leg.choose_spec.1
  obtain ⟨e, atomic, core, -⟩ := c.atomic_cases.resolve_left fun k => (exists_not_atomic an').elim fun s no => no (k.1 s)
  obtain ⟨u, ne, line⟩ := core ▸ c.hasRealLine_core tube
  obtain ⟨_, ⟨s, A, rfl⟩, full⟩ := (c.inTube_iff (.sym 1)).1 tube
  obtain ⟨x, mem, basis⟩ : ∃ x : Fin n → Fin n → 𝔸, (∀ i, x i ∈ c.fwd.stab s) ∧ LinearIndependent ℝ fun i => real (x i) := by
    have k := Submodule.exists_fun_fin_finrank_span_eq ℝ (real '' (c.fwd.stab s : Set (Fin n → 𝔸)))
    rw [← realSpan, (c.full_of_sharp (.sym 1) z A).1 full, finrank_top, finrank_euclideanSpace_fin] at k
    obtain ⟨f, m, -, l⟩ := k
    choose x m e using m
    exact ⟨x, m, funext e ▸ l⟩
  obtain ⟨r, pr, near⟩ := Metric.eventually_nhds_iff.1 basis.eventually
  let a (t : ℝ) (b : Bool) (i) := vec ((if b then t else 0) • u) 0 + x i
  have o : IsOpen {a : Bool → Fin n → Fin n → 𝔸 | ∀ b i, dist (real (a b i)) (real (x i)) < r / 2} := by
    simp only [ofPred_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have free : ∀ᶠ m in atTop, ∀ a : Bool → Fin n → Fin n → 𝔸, (∀ b i, dist (real (a b i)) (real (x i)) < r / 2) → Free m a :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos pr)).mono fun m l a close y k => near <| (dist_pi_lt_iff pr).2 fun i => by
      obtain ⟨b, k, -⟩ := k i
      rw [map_sub, ← dist_eq_norm, ← one_div] at k; linarith [dist_triangle (real (y i)) (real (a b i)) (real (x i)), close b i]
  obtain ⟨t, null, close⟩ := ((countable_iUnion fun i => Measure.countable_meas_pos_of_disjoint_iUnion (μ := c.fwd.early e) (As := fun t => (· - a t true i) ⁻¹' box 0 1)
    (fun _ => measurable_sub_const _ (Chain.isCompact_box ..).measurableSet) fun t t' k => disjoint_left.2 fun y p q => k <| smul_left_injective ℝ ne <| by
      simpa [a] using (mem_box_zero.1 p).1.trans (mem_box_zero.1 q).1.symm).dense_compl ℝ).exists_mem_open
    (o.preimage (f := a) (continuous_pi fun b => by cases b <;> simp only [a, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop)) ⟨0, by simp [a, pr]⟩
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred, not_exists, not_lt, nonpos_iff_eq_zero] at null
  obtain ⟨p, big, prime⟩ := Nat.exists_infinite_primes (c.leg + 1)
  have base (i) : a t false i = x i := by simp [a]
  have late : ∀ᶠ m in atTop, ∀ i, ∀ D ∈ 𝓓 ⟨p, prime⟩, 0 < c.G (Δ (a t) i (D m)) := eventually_all.2 fun i => (fin _).eventually_all.2 fun D md => by
    have h := probe _ D md
    have nz (b) : real (a t b i) ≠ 0 := (free.exists.choose_spec _ close (a t b) fun _ => ⟨b, by simp; positivity, by simp⟩).ne_zero i
    obtain ⟨one, finite⟩ := h.tendsto (e := e) z (nz false) <| (ae_early_of z atomic).mono fun y ⟨s', B, k⟩ m => by
      rw [base, mem_box_zero] at *
      exact (sharp.isLocal (s := max s s') (max_rec' _ A B) (sub_mem (c.stab_mono le_sup_right k) (c.stab_mono le_sup_left (mem i))) m.1).mem_lattice pp m.2
        (by rw [Nat.prime_dvd_prime_iff_eq pp prime]; omega)
    have two := (h.tendsto (e := e) z (nz true) ((measure_eq_zero_iff_ae_notMem.1 (null i)).mono fun _ out m => (out m).elim)).1
    rw [measureReal_def, null i] at two
    obtain ⟨s', l, B⟩ := A.exists_gt
    have pos := ENNReal.toReal_pos (fun k => sharp.box_ne_zero B l one_ne_zero <| by
      rw [← (neg_mem (mem i)) s s' le_rfl, Measure.map_apply (by fun_prop) (Chain.isCompact_box ..).measurableSet]
      simpa only [base, neg_add_eq_sub] using (c.fwd.green_le_early (a := s) ((atomic _).1 B).le).absolutelyContinuous k) finite
    filter_upwards [free, two.eventually_lt one pos] with m free lt
    obtain ⟨ψ, eq⟩ := unit (free _ close) i (h.1 m)
    have int (b) := c.fwd.integrable_early (φ := Test.translate (a t b i) (D m)) (away (h.1 m) (origin (free _ close) i) b) e
    rw [← eq, ← val_apply, val_eq_early (e := e) ψ fun r => eq ▸ (integral_sub ((c.isTransform _ r).left _) ((c.isTransform _ r).left _)).trans (sub_eq_zero.2 <| by
      simpa [a, sub_sub] using (integral_translate_of_map (line t e r le_rfl) (Test.translate (x i) (D m))).symm), eq]
    exact (sub_pos.2 lt).trans_eq (integral_sub (int _) (int _)).symm
  obtain ⟨m, free, pos⟩ := (free.and late).exists
  obtain ⟨b, mZ, close, pos⟩ := dense.inter_nhds_nonempty <| inter_mem (o.mem_nhds close) <| eventually_all.2 fun i => (fin _).eventually_all.2 fun D md =>
    Tendsto.eventually_const_lt (f := fun a => c.G (Δ a i (D m))) (pos i D md) <| by
      have := continuous_G_translate c (D m)
      exact Continuous.continuousAt (by simp only [Δ, LinearMap.sub_apply, map_sub]; exact (this.comp (by fun_prop)).sub (this.comp (by fun_prop)))
  obtain ⟨ψ, k, le⟩ := all _ ⟨(⟨p, prime⟩, m, b), ⟨mZ, free b close⟩, rfl⟩
  obtain ⟨i, D, md, e⟩ := mem_iUnion.1 k
  exact le.not_gt ((pos i D md).trans_eq (congrArg c.G e))

end FormsAsCovers.Blur.Equation
