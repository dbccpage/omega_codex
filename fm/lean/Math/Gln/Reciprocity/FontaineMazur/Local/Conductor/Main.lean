import Gln.Reciprocity.FontaineMazur.Local.Conductor.LipschitzDivisorsCost
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor

noncomputable section

open Set Filter Topology
open Real hiding pi

namespace FontaineMazurTheory.Local.Conductor

open Cover

variable {K K₁ K₂ : Type} [Group K] [TowerGroup K] [Group K₁] [SheetGroup K₁] [Group K₂] [SheetGroup K₂] {Λ : DepthSpace}
  {G : Ground Λ} {law₁ : FrobeniusLaw K₁} {law₂ : FrobeniusLaw K₂} {π₁ : K →* K₁} {π₂ : K →* K₂} {Q₁ : Form K₁} {Q₂ : Form K₂}
  {r a a' b b' : ℝ} {f f' t t' : Pt K → ℝ} {β : ℝ → ℝ}

open Zeros (outer atOne IsSmoothInEntries isTest_outer)

theorem min_le_one_sub_re {z : ℂ} (h : ‖z‖ ≤ 1) (M : ℕ) : min 1 (M * (1 - z.re) / 4) ≤ 2 * (1 - (((1 + z) / 2) ^ M).re) := by
  obtain ⟨lo, hi⟩ := abs_le.1 (z.abs_re_le_norm.trans h)
  have half : ‖(1 + z) / 2‖ ≤ -((1 - z.re) / 4) + 1 := le_of_sq_le_sq (by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) h
    rw [Complex.sq_norm, Complex.normSq_apply] at this ⊢
    simp
    nlinarith [sq_nonneg (1 - z.re)]) (by linarith)
  have pow : (((1 + z) / 2) ^ M).re ≤ exp (-(M * (1 - z.re) / 4)) := by
    grw [Complex.re_le_norm, norm_pow, half.trans (add_one_le_exp _), ← exp_nat_mul]
    exact exp_le_exp.2 (by linarith)
  have s0 : 0 ≤ M * (1 - z.re) / 4 := by have := sub_nonneg.2 hi; positivity
  generalize M * (1 - z.re) / 4 = s at *
  have : exp (-s) * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add]; simp
  nlinarith [min_le_left 1 s, min_le_right 1 s, exp_pos (-s)]

open scoped Matrix.Norms.Operator in
theorem isSmoothInEntries_trace {ι : Type} [Fintype ι] [DecidableEq ι] (U : K₁ →* Matrix.unitaryGroup ι ℂ) (hU : Continuous U) :
    IsSmoothInEntries fun k => (U k).1.trace :=
  (Zeros.Spectrum.isSmoothInEntries_hom ((Submonoid.subtype _).comp U) (continuous_subtype_val.comp hU)).comp
    (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff

theorem exists_logCostWidthConstant_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : K₁ →* Matrix.unitaryGroup ι ℂ) (hU : Continuous U) {m C : ℝ}
    (hβ : Weil.IsTest β) (β0 : 0 ≤ β) (m0 : 0 < m) (large : ∀ u, |u| ≤ r → m ≤ β u)
    (bound : ∀ n : ℕ, -(C * log (2 + n)) ≤ atOne Q₁ (fun k => (((U k).1.trace / Fintype.card ι) ^ n).re) β) :
    ∃ a b, LogCostLinearBound π₁ Q₁ r (fun x => unitaryLen (U (π₁ x.sheet))) a b := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, .zero fun _ => (unitaryLen_eq_zero _).2 (Subsingleton.elim ..)⟩
  have d1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let z k : ℂ := (U k).1.trace / Fintype.card ι
  let F (j l : ℕ) k := (z k ^ j * ((1 + z k) / 2) ^ l).re
  have smooth j l : IsSmoothInEntries (F j l) := (isSmoothInEntries_trace U hU).comp
    (F := fun t : ℂ => ((t / Fintype.card ι) ^ j * ((1 + t / Fintype.card ι) / 2) ^ l).re) (Complex.reCLM.contDiff.comp
    (f := fun t : ℂ => (t / Fintype.card ι) ^ j * ((1 + t / Fintype.card ι) / 2) ^ l) (by
      simp only [div_eq_mul_inv]; fun_prop))
  have mixed (M l : ℕ) : ∀ j, j + l ≤ M → -(|C| * log (2 + M)) ≤ atOne Q₁ (F j l) β := by
    induction l with
    | zero =>
      refine fun j le => le_trans (neg_le_neg ?_) (by simpa only [F, pow_zero, mul_one] using bound j)
      exact mul_le_mul (le_abs_self C) (by gcongr; exact le) (log_nonneg (by linarith [j.cast_nonneg (α := ℝ)])) (abs_nonneg C)
    | succ l ih =>
      intro j le
      have e : (2 : ℝ) • F j (l + 1) = F j l + F (j + 1) l := funext fun k => by
        simp only [F, Pi.smul_apply, Pi.add_apply, two_smul, ← Complex.add_re]; congr 1; ring
      have := congrArg (atOne Q₁ · β) e
      simp only [Zeros.atOne_smul Q₁ (smooth ..) _ hβ, Zeros.atOne_add Q₁ (smooth ..) (smooth ..) hβ] at this
      linarith [ih j (by omega), ih (j + 1) (by omega)]
  have l0 : 0 ≤ log (10 * Fintype.card ι) := log_nonneg (by linarith)
  refine ⟨2 / m * (|Weil.pairing β 0| + |C| * log (10 * Fintype.card ι)), 2 / m * (|C| * log 4), by positivity, by positivity, fun n => ?_⟩
  obtain ⟨M, eM⟩ : ∃ M : ℕ, (M : ℝ) = 8 * Fintype.card ι * (2 ^ n) ^ 2 := ⟨8 * Fintype.card ι * (2 ^ n) ^ 2, by push_cast; rfl⟩
  have value k : min 1 ((2 ^ n * unitaryLen (U k)) ^ 2) ≤ 2 * (1 - F 0 M k) := by
    simp only [F, pow_zero, one_mul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (min_le_one_sub_re (z := z k) ?_ M)
    · rw [mul_pow, unitaryLen_sq, eM, Complex.div_natCast_re]; field_simp; ring
    · rw [norm_div, Complex.norm_natCast]; exact div_le_one_of_le₀ (norm_trace_le _) (by positivity)
  have nonneg k : 0 ≤ 1 - F 0 M k := by linarith [value k, le_min zero_le_one (sq_nonneg (2 ^ n * unitaryLen (U k)))]
  have size : log (2 + M) ≤ log (10 * Fintype.card ι) + n * log 4 := by
    rw [← log_pow, ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    rw [eM, pow_right_comm]; norm_num
    nlinarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 4)]
  have base : HasTestDivisorMajorantCost π₁ Q₁ r (fun x => m * (1 - F 0 M (π₁ x.sheet))) (|Weil.pairing β 0| + |C| * (log (10 * Fintype.card ι) + n * log 4)) := by
    refine ⟨outer β (1 - F 0 M), ⟨isTest_outer hβ (IsSmoothInEntries.one.sub (smooth ..)), fun x => mul_nonneg (β0 _) (nonneg _)⟩,
      by simp [outer, F, z], fun x hx => mul_le_mul_of_nonneg_right (large _ hx) (nonneg _), ?_⟩
    rw [← atOne, Zeros.atOne_sub Q₁ .one (smooth ..) hβ, Zeros.atOne_one Q₁ hβ]
    linarith [mixed M M 0 (by omega), le_abs_self (Weil.pairing β 0), mul_le_mul_of_nonneg_left size (abs_nonneg C)]
  exact (base.smul (b := 2 / m) (by positivity)).mono (fun x _ => (value _).trans_eq (by field_simp)) (le_of_eq (by ring))

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G)

theorem logCostWidthConstant_level {B : ℝ → ℝ} (hB : IsPlateau 2 B) (r1 : r ≤ 1) (N : Level Ω) {V₁ : Cover.Places T.primes law₁} (c₁ : T.IsCover G π₁ V₁ Q₁)
    (ker : ∀ k, π₁ k = 1 → T.gal k ∈ N) :
    LogCostLinearBound π₁ Q₁ r (T.gauge N 0).len (|Weil.pairing B 0| + 5 + NumberField.logRootDiscr N.Fixed) 1 := by
  classical
  obtain ⟨V, Q, c⟩ := T.galoisCover N
  obtain ⟨β, hβ⟩ := exists_isPlateau one_pos
  have := NumberField.logRootDiscr_nonneg N.Fixed
  refine LogCostLinearBound.pullback ⟨by positivity, zero_le_one, fun n => ?_⟩ c₁ c fun k h => N.res_eq_one.2 (ker k h)
  let g u := (1 - u ^ 2) * β u
  have one : g 0 = 1 := by simp [g, hβ.eq_one 0]
  have range u : 0 ≤ g u ∧ g u ≤ 1 - min 1 (u ^ 2) := by
    rcases le_total 1 |u| with h | h
    · simp [g, hβ.eq_zero u h]
    · have := (sq_le_one_iff_abs_le_one u).2 h
      rw [min_eq_right this]
      exact ⟨mul_nonneg (by linarith) (hβ.nonneg u), mul_le_of_le_one_right (by linarith) (hβ.le_one u)⟩
  have lip u : 1 - g u ≤ 2 * |u| := by
    rcases le_total |u| (1 / 2) with h | h
    · simp only [g, hβ.eq_one u h]; nlinarith [sq_abs u, abs_nonneg u]
    · linarith [(range u).1]
  have big : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have test : Weil.IsTest fun u => g (2 ^ n * u) :=
    ⟨by have := hβ.isTest.1; fun_prop, (hβ.isTest.2.mul_left (f := fun u => 1 - u ^ 2)).comp_smul (c := (2 : ℝ) ^ n) (by positivity)⟩
  have hD : IsTestDivisor (outer (fun u => g (2 ^ n * u)) fun κ : Gal(N.Fixed/ℚ) => if κ = 1 then 1 else 0) :=
    ⟨isTest_outer test (.of_finite _), fun x => mul_nonneg (range _).1 (by positivity)⟩
  have cost := c.hasCurve.conductorLE hD (x := 1) (M := 1) (A := 2 * 2 ^ n) (by linarith) (by simp [outer, one]) fun v => by
    simpa [outer, one, mul_assoc] using lip (2 ^ n * v)
  have flat {u} (h : |u| ≤ 1) : B u = 1 := hB.eq_one u (by linarith)
  refine ⟨_, (isTestDivisor_base hB.isTest hB.nonneg).sub hD fun x => ?_, by simp [outer, one, flat], fun x hx => ?_, ?_⟩
  · refine (mul_le_of_le_one_right (range _).1 (by dsimp only; split_ifs <;> norm_num)).trans ?_
    rcases le_total |x.u| 1 with h | h
    · rw [base_apply, flat h]; exact (range _).2.trans (sub_le_self _ (by positivity))
    · simpa [g, hβ.eq_zero (2 ^ n * x.u) (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith)] using hB.nonneg x.u
  · by_cases mem : T.gal x.sheet ∈ N
    · have := le_sub_comm.1 (range (2 ^ n * x.u)).2
      simpa [outer, project, flat (hx.trans r1), mem, mul_pow] using this
    · simp [outer, flat (hx.trans r1), mem]
  · rw [Kernel.form_sub Q (isTest_base hB.isTest) hD.1, Q.map_base hB.isTest, Pt.one_u]
    rw [Pt.frequency_one, log_mul two_ne_zero (by positivity), log_pow] at cost
    nlinarith [le_abs_self (Weil.pairing B 0), log_two_lt_d9, n.cast_nonneg (α := ℝ)]

theorem _root_.FontaineMazurTheory.Local.Tower.logConductor_of_powers {V₂ : Cover.Places T.primes law₂} (c : T.IsCover G π₂ V₂ Q₂) (N₀ : Level Ω)
    (ker : ∀ k, T.gal k ∈ N₀ → T.rep k = 1 → π₂ k = 1) {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (U : ∀ j, K₂ →* Matrix.unitaryGroup (ι j) ℂ) (hU : ∀ j, Continuous (U j))
    (faithful : ∀ k, T.gal k ∈ N₀ → (∀ j, U j (π₂ k) = 1) → T.rep k = 1) (hβ : Weil.IsTest β) (β0 : 0 ≤ β) (pos : 0 < β 0)
    (bound : ∀ j, ∃ C, ∀ n : ℕ, -(C * log (2 + n)) ≤ Q₂ (fun x => β x.u * (((U j x.sheet).1.trace / Fintype.card (ι j)) ^ n).re) 1) :
    T.LogConductor := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨r, r0, r1, large⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ u, |u| ≤ r → β 0 / 2 ≤ β u := by
    obtain ⟨r, r0, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((hβ.1.continuous.tendsto 0).eventually_const_le (half_lt_self pos))
    exact ⟨min r 1, by positivity, min_le_right .., fun u hu => h (by simpa using hu.trans (min_le_left ..))⟩
  have sum (s : Finset J) : ∃ a b, LogCostLinearBound π₂ Q₂ r (fun x => ∑ j ∈ s, unitaryLen (U j (π₂ x.sheet))) a b := by
    induction s using Finset.induction with
    | empty => exact ⟨0, 0, .zero (by simp)⟩
    | insert j s new ih =>
      obtain ⟨_, _, h⟩ := exists_logCostWidthConstant_unitary (π₁ := π₂) (U j) (hU j) hβ β0 (half_pos pos) large (bound j).choose_spec
      obtain ⟨_, _, h'⟩ := ih
      simp only [Finset.sum_insert new]
      exact ⟨_, _, h.add h'⟩
  obtain ⟨a, b, lie⟩ := sum .univ
  have s0 k : 0 ≤ ∑ j, unitaryLen (U j (π₂ k)) := Finset.sum_nonneg fun _ _ => unitaryLen_nonneg _
  have g0 (g : Gauge K) x : 0 ≤ g.len x := (abs_nonneg _).trans (g.abs_u_le x)
  have sheet N M (x : Pt K) : (T.gauge N M).len ⟨0, x.sheet⟩ ≤ (T.gauge N M).len x := by simp; positivity
  obtain ⟨C, C0, hC⟩ : ∃ C ≥ 0, ∀ k, T.lieDist k 1 ≤ C * ((T.gauge N₀ 0).len ⟨0, k⟩ + ∑ j, unitaryLen (U j (π₂ k))) := by
    refine exists_dist_le (((T.gauge N₀ 0).continuous.comp (by fun_prop)).add (continuous_finset_sum _ fun j _ =>
      continuous_unitaryLen.comp ((hU j).comp c.continuous))) (fun k => add_nonneg (g0 ..) (s0 k)) (by simp [unitaryLen]) (fun k l => ?_)
      (ℓ := fun k => (T.gauge N₀ 0).len ⟨0, k⟩ + ∑ j, unitaryLen (U j (π₂ k)))
      (X := EuclideanSpace ℝ (Fin T.rank × Fin T.rank)) ⟨⟨fun M => WithLp.toLp 2 fun i => M i.1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      T.rep T.continuous_rep fun k z => ?_
    · rw [add_add_add_comm, ← Finset.sum_add_distrib]
      exact add_le_add (len_sheet_mul ..) (Finset.sum_le_sum fun j _ => by rw [map_mul, map_mul]; exact unitaryLen_mul ..)
    · obtain ⟨z, z'⟩ := (add_eq_zero_iff_of_nonneg (g0 ..) (s0 k)).1 z
      exact faithful k (by simpa using z) fun j =>
        (unitaryLen_eq_zero _).1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => unitaryLen_nonneg _).1 z' j (by simp))
  obtain ⟨B, hB⟩ := exists_isPlateau two_pos
  obtain ⟨γ, hγ⟩ := exists_isPlateau r0
  have ⟨a0, b0, _⟩ := lie
  have l0 : 0 ≤ log (2 + C) := log_nonneg (by linarith)
  have Δ0 (N : Level Ω) := NumberField.logRootDiscr_nonneg N.Fixed
  obtain ⟨A, hA⟩ := ((eventually_ge_atTop (16 * (6 + 4 * b))).and (eventually_ge_atTop (|Weil.pairing γ 0| +
    8 * (6 * (|Weil.pairing B 0| + 5) + 4 * (NumberField.logRootDiscr N₀.Fixed + a) + (6 + 4 * b) * (2 * log (2 + C) + 2))))).exists
  refine ⟨A, fun N K' _ _ law' ϖ V' Q' c' ker' M D hD D1 lip => ?_⟩
  obtain ⟨K₁, _, _, law₁, π₁, V₁, Q₁, c₁, -, ker₁⟩ := T.jointCover (N ⊓ N₀)
  have both g : g ∈ N ⊓ N₀ ↔ g ∈ N ∧ g ∈ N₀ := .rfl
  obtain ⟨E, hE, e, form⟩ := c₁.exists_pullback c' (fun k h => (ker' k).2 (((ker₁ k).1 h).imp_left And.left)) hD.1
  have M0 := M.coe_nonneg
  have cost := ((logCostWidthConstant_level T hB r1 N c₁ fun k h => ((ker₁ k).1 h).1.1).add ((logCostWidthConstant_level T hB r1 N₀ c₁ fun k h => ((ker₁ k).1 h).1.2).add
    (lie.pullback c₁ c fun k h => ker k ((ker₁ k).1 h).1.2 ((ker₁ k).1 h).2))).scale (A := (1 + M) * (2 + C)) (by nlinarith)
    (g0 (T.gauge (N ⊓ N₀) (M + 1))) fun x => ?_
  swap
  · have split : (T.gauge (N ⊓ N₀) (M + 1)).len x ≤ (1 + M) * ((T.gauge N 0).len x + (T.gauge N₀ 0).len x + T.lieDist x.sheet 1) := by
      by_cases h : T.gal x.sheet ∈ N <;> by_cases h' : T.gal x.sheet ∈ N₀ <;> simp [both, h, h'] <;> nlinarith [abs_nonneg x.u]
    rw [mul_assoc]
    refine split.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [hC x.sheet, sheet N₀ 0 x, g0 (T.gauge N 0) x, g0 (T.gauge N₀ 0) x, s0 x.sheet]
  have e1 : E 1 = D 1 := by simpa only [map_one] using e 1
  have key := cost.le_pairing c₁ hγ r0 r1 (sheet _ _) (fun k z => (ker₁ k).2 ?_) hE (fun x => (hD.nonneg _).trans (e x).ge) (e1.trans_le (D1 1)) fun x => ?_
  · have f1 : Q₁ E 1 = Q' D 1 := by simpa only [map_one] using form 1
    rw [f1, log_mul (by positivity) (by positivity)] at key
    linarith [hA.2, mul_le_mul_of_nonneg_right hA.1 (log_nonneg (by linarith : (1 : ℝ) ≤ 1 + M)),
      mul_le_mul_of_nonneg_right (by linarith [hA.1] : 16 ≤ A) (Δ0 N)]
  · have := T.lieDist_nonneg k 1
    rw [← map_one T.rep, ← T.lieDist_eq_zero]
    simp only [Tower.gauge_len, abs_zero, NNReal.coe_add, NNReal.coe_one] at z
    split_ifs at z with h
    · exact ⟨h, by nlinarith⟩
    · exfalso; nlinarith
  · have := (abs_le.1 (lip 1 x)).2
    simp only [Function.comp, map_one, Gauge.dist, inv_one, one_mul] at this
    rw [e1, e]
    refine this.trans ?_
    by_cases h : T.gal x.sheet ∈ N <;> by_cases h' : T.gal x.sheet ∈ N₀ <;> simp [both, h, h'] <;>
      linarith [abs_nonneg x.u, T.lieDist_nonneg x.sheet 1]

end FontaineMazurTheory.Local.Conductor
