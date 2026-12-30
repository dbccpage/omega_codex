import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.IndependentMarks
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Controls
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Orbits
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Staircase
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Place

namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ}

theorem eventually_near {s} {b : Fin s → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) (v) :
    ∀ᶠ w in 𝓝 v, ∃ e : Fin s → ℤ_[ℓ], w = v + ∑ j, (ℓ * e j) • b j := by
  have d : (of b).det ≠ 0 := fun e =>
    have ⟨w, n, z⟩ := exists_vecMul_eq_zero_iff.2 e
    n (vecMul_injective_iff.2 h (z.trans (zero_vecMul _).symm))
  have d : ℓ * (of b).det ≠ 0 := mul_ne_zero (NeZero.ne _) d
  filter_upwards [Metric.ball_mem_nhds v (norm_pos_iff.2 d)] with w m
  have (j : Fin s) : ℓ * (of b).det ∣ (w - v) j := (ValuationRing.dvd_total _ _).resolve_right fun ⟨e, k⟩ =>
    (mem_ball_iff_norm.1 m).not_ge (by grw [k, norm_mul, e.norm_le_one, norm_le_pi_norm, mul_one])
  choose e k using this
  refine ⟨e ᵥ* (of b).adjugate, eq_add_of_sub_eq' (.trans ?_ (vecMul_eq_sum ((ℓ : ℤ_[ℓ]) • e ᵥ* (of b).adjugate) (of b)))⟩
  rw [smul_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_smul]
  exact funext k

theorem Orbit.exists_places (o : Orbit M) {P : GalQ → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ U h, MeasurableSet U ∧ h * (placesOver D o.p).real U = 1 ∧
    ∀ v ∈ U, ∃ g, P g ∧ M.form o.i (T.galois (T.θ (o.p, v) ^ o.k)) = M.form o.i (g * o.σ * g⁻¹) := by
  obtain ⟨E, _, l⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 h
  refine ⟨_, _, (Traces.measurableSet_conjMod T E.fixingSubgroup_isOpen o.F).preimage (f := fun v => T.θ (o.p, v)) (by fun_prop),
    inv_mul_cancel₀ (ENNReal.toReal_pos (Traces.measure_conjMod_pos T E.fixingSubgroup_isOpen o.frob).ne' (by simp)).ne',
    fun v ⟨g, m, e⟩ => ⟨g, l m, ?_⟩⟩
  simp only [Coefs.form, Orbit.σ, ← conj_pow, map_pow, act_eq o.good e]

variable [Averaging L] (B : Frame M) [Box T c B]

include B in
theorem exists_point {s : ℕ} (o : Fin (s + 1) → Orbit M) {h : _ → ℝ} (h0 : ∀ j, 0 < h j) {ε : ℝ} (ε0 : 0 < ε) {K : ℕ} (ten : 10 ≤ K) :
    ∀ᶠ N in atTop, ∀ δ, T.IsShift c M δ → IsPlain (K * N) δ → ∃ z ∈ unitBand Z (log (K * N : ℕ) ^ 4), ∃ Y : L.SubspaceFlag, ∀ j,
      Y.height ≤ .ofReal (ε * Z.exp z) ∧ ‖Y‖ ≤ √(M.s + ε) ∧ ∫⁻ v, .ofReal (1 - response v (h j * Z.exp z * D.ord (o j).p v)
        (T.natural c M N (K * N) δ (o j).i (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)) Y) ∂placesOver D (o j).p ≤ .ofReal ε := by
  filter_upwards [eventually_all.2 fun j => Box.prime (T := T) (c := c) (B := B) K _ (o j).k (o j).i (o j).good _ (h0 j) (ε / (s + 1)) (by positivity),
    eventually_gt_atTop M.slack] with N b big δ shift plain
  have l : N + M.slack ≤ K * N := by nlinarith
  have := T.marked_main c B (by omega) l shift.real
  let Y := T.box c B N (K * N) δ 0
  let F (j z) := (Y z).height / .ofReal (Z.exp z) + .ofReal |‖Y z‖ ^ 2 - M.s| + ∫⁻ v, .ofReal (1 - response v (h j * Z.exp z * D.ord (o j).p v)
    (T.natural c M N (K * N) δ (o j).i (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)) (Y z)) ∂placesOver D (o j).p
  have m (j) : Measurable (F j) := by
    have := (T.bddFlags_natural c (by omega) l shift.real (o j).i).1
    exact .add (by fun_prop) (.lintegral_prod_right (by fun_prop))
  obtain ⟨z, i, e⟩ := exists_le_setLAverage (μ := volume) (s := unitBand Z (log (K * N : ℕ) ^ 4)) (by simp) (by simp)
    (Finset.measurable_sum .univ fun j _ => m j).aemeasurable
  rw [setLAverage_eq, volume_band_eq_one, div_one, lintegral_finsetSum _ fun j _ => m j] at e
  replace e := e.trans (Finset.sum_le_sum fun j _ => b j (K * N) (by gcongr) (by simp) δ shift plain)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, show ∑ _ : Fin (s + 1), ε / (s + 1) = ε by simp; field_simp] at e
  refine ⟨z, i, Y z, fun j => ?_⟩
  replace e := (Finset.single_le_sum (f := (F · z)) (by simp) (Finset.mem_univ j)).trans e
  refine ⟨?_, le_sqrt_of_sq_le (sub_le_iff_le_add'.1 (le_of_abs_le ((ENNReal.ofReal_le_ofReal_iff ε0.le).1
    (le_of_add_le_right (le_of_add_le_left e))))), le_of_add_le_right e⟩
  rw [ENNReal.ofReal_mul ε0.le, ← ENNReal.div_le_iff_le_mul (by simp) (by simp)]
  exact le_of_add_le_left (le_of_add_le_left e)

include B in
theorem not_coordinate {x : Fin M.s → ℤ_[ℓ]} {α β : ℂ} (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) (β1 : ‖β‖ ≤ 1)
    (slides : ∀ u : ℂ, T.Slide c M fun _ ζ => (u * (β * (α * Z.pos ζ).exp)).re) {o : Fin (M.s + 1) → Orbit M} {a : _ → ℤ}
    (inj : Function.Injective fun j => (o j).p) (ind : LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (o j).i (o j).σ) (a j) : _ → ℤ_[ℓ]))
    {K : ℕ} (ten : 10 ≤ K) {C : ℝ} (large : ℓ ≤ C) : ∀ᶠ N in atTop, ∃ y : ZMod (ℓ ^ (K * N)), ∀ (q : ℤ) (u : ℂ), ‖u‖ ≤ C ^ (K * N) → ∃ j,
      ((ℓ ^ N) ^ 2 : ℝ)⁻¹ < dist (↑(u * (β * (o j).pow α)).re + q • fracPow (K * N) (M.form (o j).i (o j).σ ⬝ᵥ x)) (a j • y.toAddCircle) := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have cont (j) : Tendsto (fun g => (Fin.snoc (M.form (o j).i (g * (o j).σ * g⁻¹)) (a j) : _ → ℤ_[ℓ])) (𝓝 1)
      (𝓝 (Fin.snoc (M.form (o j).i (o j).σ) (a j))) :=
    .finSnoc (((continuous_form _).tendsto _).comp (Continuous.tendsto' (by fun_prop) _ _ (by simp))) tendsto_const_nhds
  choose V h meas load conj using fun j => (o j).exists_places T ((cl (o j).i (o j).σ).and ((cont j).eventually (eventually_near ind _)))
  obtain ⟨ε, ε0, gap⟩ : ∃ ε > 0, (√(M.s + 1) + ε * (M.s + 1)) * √(M.s + ε) + ε < M.s + 1 - ε * ∑ j, h j :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      simpa using lt_of_lt_of_eq (a := √(M.s + 1) * √M.s) (by gcongr; simp) (mul_self_sqrt (x := M.s + 1) (by positivity)))).exists_gt
  obtain ⟨n₀, stair⟩ := c.exists_stair ind
  let w (j) := β * (o j).pow α
  have t : Tendsto (fun N : ℕ => c.C * ((1 + ‖w‖) / ℓ ^ N) ^ (3⁻¹ : ℝ) + c.C / √N) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one)).rpow_const (p := 3⁻¹) (by simp)).const_mul c.C).add
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [exists_point T c B o (fun j => pos_of_mul_pos_left ((load j).symm ▸ one_pos : 0 < h j * (placesOver D (o j).p).real (V j))
    measureReal_nonneg) ε0 ten, eventually_gt_atTop (M.slack + n₀), t.eventually_le_const ε0,
    (tendsto_id.const_mul_atTop' (r := K) (by omega)).eventually (exists_shift (ℓ := ℓ) Z α (one.le.trans large))] with N point big small shift
  dsimp only [id] at shift
  by_contra! close
  choose q u le close using close
  obtain ⟨U, fin, plain, part⟩ := shift u le
  have shift : T.IsShift c M fun ζ x => (U x * (β * (α * Z.pos ζ).exp)).re :=
    ⟨fin.imp fun _ d _ _ _ e => by simp only [d e], fun _ => by fun_prop, fun _ => slides _⟩
  obtain ⟨z, m, Y, good⟩ := point _ shift (plain β β1)
  obtain ⟨Q, U', off, near⟩ := part _ m
  obtain ⟨γ, new⟩ := exists_coordinate c N M.s Q
  obtain ⟨S, dep⟩ := off.finitary
  obtain ⟨ϱ, y, st, stair⟩ := stair N (by omega) (K * N) (by nlinarith) (Q.digits ∪ S)
  let τ := R.gate γ * R.gate (push 0 (K * N) fun t => q (Q.read t) • x) * R.gate (M.gate 0 (K * N) (T.galois z⁻¹))
  have := crowd (Y := τ • Y) (δ := ε) (S := Z.exp z) inj meas load (fun j => ((T.bddFlags_natural c (N := N) (n := K * N) (by omega) (by nlinarith)
    shift.real (o j).i).comp (g := fun v => T.θ ((o j).p, v) ^ (o j).k * z⁻¹) (by fun_prop)).aut τ) st (fun j v => (in_neutral_aut τ).2 (T.neutral_natural c _ _ _ _ _)) ?_
    (exp_pos _) ε0.le (by simpa using (good 0).1) fun j => by simpa only [rampPairing_aut] using (good j).2.2
  · rw [norm_aut] at this
    grw [(good 0).2.1] at this
    exact gap.not_ge (by simpa using this)
  intro j v m
  obtain ⟨g, ⟨same, e, form⟩, conj⟩ := conj j v m
  have pos (t) : U t * (β * (α * Z.pos (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)).exp) = U t / (α * Z.pos z).exp * w j := by
    simp [w, Orbit.pow, T.pos_θ, mul_add, Complex.exp_add, Complex.exp_neg, ← Complex.exp_nat_mul]; ring_nf
  let δ (t) : UnitAddCircle := a j • (Q.read t).toAddCircle + ↑(U' t * w j).re
  have d : DependsOn δ ↑(Q.digits ∪ S) := fun s t e => by
    simp only [δ, Q.dependsOn fun i m => e i (Finset.mem_union_left _ m), dep fun i m => e i (Finset.mem_union_right _ m)]
  refine (d2_triangle ..).trans ((add_le_add ((d2_add_add_le ..).trans ?_) (stair j e δ d)).trans small)
  rw [← form, d2_self, zero_add]
  rw [← new _ (a j) _ (off.comp fun u => ↑(u * w j).re)]
  simp only [τ, mul_smul, d2_aut, Tower.natural, pos]
  rw [c.galois_mark, map_mul T.galois, mul_inv_cancel_right, conj, c.push_mark (Q.finitary.map fun t => q t • x)]
  have ample := M.ample (N := N) (n := K * N) (by omega) (by nlinarith)
  refine le_of_le_of_eq (c.d2_mark_le (ε := (1 + ‖w‖) / (ℓ ^ N) ^ 2) (ample _ _) ?_ ⟨_, d⟩ fun t => ?_) (by congr 2; field_simp)
  · exact (fin.pair Q.finitary).imp fun _ d _ _ e => by simp only [Prod.mk.inj (d e)]
  rw [dotProduct_smul, same, map_zsmul, add_div, one_div, dist_eq_norm]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le ((dist_eq_norm ..).symm.trans_le (close (Q.read t) j))
    ((QuotientAddGroup.norm_mk_le_norm (m := ((U t / (α * Z.pos z).exp - (u (Q.read t) + U' t)) * w j).re)).trans ?_))
  · simp only [δ, sub_mul, add_mul, Complex.sub_re, Complex.add_re, AddCircle.coe_sub, AddCircle.coe_add, w]; abel
  have : ((ℓ : ℝ) ^ N) ^ 2 ≤ C ^ (K * N) := by grw [← large, ← pow_mul]; exact pow_le_pow_right₀ one.le (by nlinarith)
  rw [le_div_iff₀' (by positivity)]
  grw [Real.norm_eq_abs, Complex.abs_re_le_norm, norm_mul, norm_le_pi_norm w, this, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (near t)

end GaussianFoundations.SlidingFunctions.Relations
