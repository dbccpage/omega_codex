import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.ChernFormApproximation
import Gln.GaussianModel.RationalPoints.Construction.Plane.MemberInstability
import Gln.GaussianModel.RationalPoints.Construction.Plane.FiniteSample

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open Filter Topology Matrix Zeros SlopeInstability Mixture
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)]
  [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)] [∀ ω, RankLattice (α ω)] {M : ∀ ω, Member e (I ω) (α ω)} {W : ℕ → Mixture (View M)} {w : ℕ → Mixture Ω}
  {D β : ℝ}

theorem Good.le (h : Good W D) (l : ∀ n, ∀ p ∈ (W n).support, (M p.ω).chain ≤ p.chain)
    (f : ∀ n, β ≤ (W n).eval fun p => (M p.ω).forgets (p.L *ᵥ unit none)) : β ≤ D := le_of_not_gt fun lt => by
  obtain ⟨A, a⟩ := h.moments (.A, none) 1
  obtain ⟨B, b⟩ := h.moments (.M, none) 1
  refine (eventually_eval_lt ⟨A + B, fun n => (eval_fun_add ..).trans_le (add_le_add (a n) (b n))⟩ lt fun t pos =>
    ⟨_, means_congr (means_add (h.second .A .M none none none none) (means_mul (t⁻¹ + 1) (means_add (h.spread (.A, none)) (h.spread (.M, none)))))
      (fun _ => rfl) (by rw [expected, unit_dot]; simp [one_add_one_eq_two]), fun n p m => ?_⟩).exists.elim fun n k => (f n).not_gt k
  grw [Member.forgets_eq, grPair_mono _ _ (l n p m), grPair_le _ _ _ (fun j => test (.A, none) (p.chern j)) (fun j => test (.M, none) (p.chern j)) pos]
  simp only [View.extra, p.split_mean]
  simp only [Member.flag, Member.pair_Φ, Member.norm_Φ_sq, spreadAt, flagAt, test, View.chern, entry_pull, View.mean, DegreeData.mean, mul_one]
  linarith

theorem eval_expected (P : Mixture Ω) (D : Ω → ℝ) (σ τ s t s' t') : (P.eval fun ω => expected (D ω) σ τ s t s' t') = expected (P.eval D) σ τ s t s' t' := by
  simp only [expected]; split_ifs <;> simp only [mul_div_assoc, eval_mul_const, eval_fun_zero]

structure Close (P : Mixture (View M)) (D δ : ℝ) : Prop where
  instability (a) : P.eval (·.instabilityAt (test a)) ≤ δ
  error (a) : P.eval (·.errorAt (test a)) ≤ δ
  second (σ τ i j k l) : |P.eval (·.extra fun g => entry σ (unit i) (unit j) g * entry τ (unit k) (unit l) g) -
    expected D σ τ (unit i) (unit j) (unit k) (unit l)| ≤ δ

variable [∀ ω, CompleteSpace (α ω)] (minimal : Spectrum.N.Minimal π e)
include minimal

variable (M) in
theorem exists_views : ∃ R : ℕ → ℝ, ∀ ε > 0, ∃ K : ℝ, ∀ n : ℕ, ∀ η > 0, ∀ ω, ∃ (P : Mixture (View M)) (D : ℝ), P.eval (fun p => rk (⊤ : α p.ω)) = rk (⊤ : α ω) ∧
    (∀ p ∈ P.support, p.ω = ω ∧ (M p.ω).chain ≤ p.chain ∧ p.Rational) ∧ Close P D (ε * ∑ σ, (M ω).gauss ((M ω).moment σ 1) + K * (M ω).warmth + η) ∧
    (M ω).gauss (M ω).forgets - η ≤ P.eval (fun p => (M p.ω).forgets (p.L *ᵥ unit none)) ∧
    ∀ a, ∀ k < n, P.eval (fun p => p.split.mean (test a · ^ (2 * k))) ≤ R k * (M ω).gauss ((M ω).moment a.1 k) + η := by
  obtain ⟨R, H⟩ := exists_sample (Side.m e)
  refine ⟨R, fun ε pos => (H ε pos).imp fun K H n η pos ω => ?_⟩
  have T i := Finset.mem_image_of_mem unit (Finset.mem_univ i)
  obtain ⟨P, D, one, sup, loss, f, sec⟩ := H ((M ω).system minimal) ⟨_, (M ω).finite_chain⟩ (M ω).scale (Finset.univ.image unit) (J := Option (Side × Fin n))
    (·.elim (M ω).forgets fun j => (M ω).moment j.1 j.2) (·.elim 1 (·.2)) (Finset.forall_mem_image.2 fun i _ => unit_dot i)
    (Option.rec (M ω).forgets_spec fun _ => (M ω).moment_spec ..) η pos
  have A σ : dual (Pi.single σ ((M ω).scale ^ 2 • 1)) = (M ω).P σ := LinearMap.ext fun g => by
    rw [dual_apply, value, Fintype.sum_eq_single σ (by simp +contextual)]; simp [Member.P, entry_single, Matrix.trace, Finset.mul_sum]
  have B σ s : second ((M ω).system minimal).base (outerProductOnSide σ s s) (outerProductOnSide σ s s) = (M ω).moment σ 1 s := by
    simp only [second, Member.eval_base, ← dual_apply, dual_outerProduct, Member.mean_split, Member.moment, mul_one, sq]
  have C X : second ((M ω).system minimal).err X X = ∑ b, dual X ((M ω).size b) ^ 2 := by simp only [second, Member.eval_err, ← dual_apply, sq]
  simp only [B, C, Member.system_chainInstability, A] at loss sec
  let v (p : {c // (M ω).V.FiniteMeanSquareSlope c} × Matrix (I ω) (Fin 2) ℝ) : View M := ⟨ω, p.1, p.1.2, p.2⟩
  have L p (a : Tests) : max ((v p).instabilityAt (test a)) ((v p).errorAt (test a)) ≤ ((M ω).system minimal).loss p.1 (p.2 *ᵥ unit a.2) := by
    have pos σ : (outerProductOnSide σ (p.2 *ᵥ unit a.2) (p.2 *ᵥ unit a.2)).Pos := fun τ => by
      rw [outerProductOnSide, Pi.single_apply]; split_ifs; exacts [posSemidef_vecMulVec_self_star _, .zero]
    have x σ := sub_nonneg.2 (((M ω).system minimal).law_le p.1 (pos σ))
    have y σ := sub_nonneg.2 (((M ω).system minimal).base_le p.1 (pos σ))
    have z X : 0 ≤ second ((M ω).system minimal).err X X := by rw [C]; positivity
    refine le_trans (max_le (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (y _)) (z _)) (le_add_of_nonneg_of_le (add_nonneg (x _) (y _)) ?_))
      (Finset.single_le_sum (fun σ _ => add_nonneg (add_nonneg (x σ) (y σ)) (z (outerProductOnSide σ _ _))) (Finset.mem_univ a.1))
    · change (M ω).V.instability p.1 (test a ∘ₗ pull p.2) ≤ _
      simp only [show test a ∘ₗ pull (e := e) p.2 = _ from LinearMap.ext fun g => entry_pull p.2 g .., DegreeData.instability, second, Member.eval_law, ← dual_apply,
        dual_outerProduct, Member.system_chainInstability, sq, le_rfl]
    · simp only [C, dual_outerProduct, ← entry_pull]; exact le_rfl
  refine ⟨.map v P, D, ?_, fun _ mem => by obtain ⟨p, m, rfl⟩ := mem_map mem; exact ⟨rfl, sup p m⟩, ⟨fun a => ?_, fun a => ?_, fun σ τ i j k l => ?_⟩, ?_,
    fun a k lt => ?_⟩ <;> rw [eval_map]
  · simpa only [one, one_mul] using P.eval_mul_const (fun _ => 1) (rk (⊤ : α ω))
  · exact (P.eval_mono fun p => le_of_max_le_left (L p a)).trans (loss _ (T _))
  · exact (P.eval_mono fun p => le_of_max_le_right (L p a)).trans (loss _ (T _))
  · have := sec σ τ _ (T i) _ (T j) _ (T k) _ (T l)
    simp only [second, Member.eval_law, Member.eval_base, ← dual_apply, dual_outerProduct, ← entry_pull] at this
    exact this
  · exact (f _ (T none) none).1
  · simp only [View.split_mean, test, entry_pull]; exact (f _ (T a.2) (some (a.1, ⟨k, lt⟩))).2

theorem exists_stage (h : HasBoundedMoments M w) : ∃ K : Side → ℕ → ℝ, ∃ β > 0, ∀ n : ℕ, ∀ δ > 0, ∃ (P : Mixture (View M)) (D : ℝ), ∃ k ≥ n,
    P.eval (fun p => rk (⊤ : α p.ω)) = 1 ∧ (∀ p ∈ P.support, p.ω ∈ (w k).support ∧ (M p.ω).chain ≤ p.chain ∧ p.Rational) ∧ Close P D δ ∧
    β ≤ P.eval (fun p => (M p.ω).forgets (p.L *ᵥ unit none)) ∧ ∀ a, ∀ k < n, P.eval (fun p => p.split.mean (test a · ^ (2 * k))) ≤ K a.1 k := by
  obtain ⟨R, H⟩ := exists_views M minimal
  obtain ⟨β, βpos, forgets⟩ := h.forgets
  choose B moments using h.moments
  refine ⟨fun σ k => |R k| * B σ k + β, β / 2, half_pos βpos, fun n δ δpos => ?_⟩
  have third : 0 < δ / 3 := by positivity
  obtain ⟨ε, pos, a⟩ := exists_pos_mul_lt third (∑ σ, B σ 1)
  obtain ⟨K, H⟩ := H ε pos
  obtain ⟨k, le, b, c⟩ := ((eventually_ge_atTop n).and (((h.meanTendstoZero.const_mul K).eventually_lt_const (u := δ / 3) (by simpa)).and forgets)).exists
  obtain ⟨η, ηpos, d⟩ := exists_eval_const_le (w k) (lt_min third (half_pos βpos))
  rw [le_min_iff] at d
  choose P D one sup close f mom using H n η ηpos
  have small : (w k).eval (fun ω => ε * ∑ σ, (M ω).gauss ((M ω).moment σ 1) + K * (M ω).warmth + η) ≤ δ := by
    grw [eval_fun_add, eval_fun_add, eval_const_mul, eval_const_mul, eval_fun_sum, Finset.sum_le_sum fun σ _ => moments σ 1 k]; linarith [d.1]
  refine ⟨bind (w k) P, (w k).eval D, k, le, ?_, fun p m => let ⟨ω, m, n⟩ := mem_bind m; ⟨(sup ω p n).1 ▸ m, (sup ω p n).2⟩,
    ⟨fun a => ?_, fun a => ?_, fun σ τ i j i' j' => ?_⟩, ?_, fun a i lt => ?_⟩ <;> rw [eval_bind]
  · simp only [one, h.rank]
  · exact ((w k).eval_mono fun ω => (close ω).instability a).trans small
  · exact ((w k).eval_mono fun ω => (close ω).error a).trans small
  · refine le_trans (le_of_eq_of_le ?_ (abs_eval_le fun ω => (close ω).second σ τ i j i' j')) small
    rw [eval_fun_sub, eval_expected]
  · grw [← (w k).eval_mono f, eval_fun_sub]; linarith [d.2]
  · have : 0 ≤ (w k).eval fun ω => (M ω).gauss ((M ω).moment a.1 i) := (w k).eval_nonneg fun ω =>
      MeasureTheory.integral_nonneg fun ξ => ((M ω).moment_spec a.1 i).2.1 ((M ω).scale • ξ)
    grw [(w k).eval_mono fun ω => mom ω a i lt, eval_fun_add, eval_const_mul]
    exact add_le_add (mul_le_mul (le_abs_self _) (moments ..) this (abs_nonneg _)) (by linarith [d.2])

theorem exists_good (h : HasBoundedMoments M w) : ∃ D > 0, ∃ W : ℕ → Mixture (View M), Good W D ∧ ∀ n, ∃ k ≥ n, ∀ p ∈ (W n).support, p.ω ∈ (w k).support := by
  obtain ⟨K, β, pos, H⟩ := exists_stage minimal h
  obtain ⟨δ, -, δpos, lim⟩ := exists_seq_strictAnti_tendsto' (one_pos (α := ℝ))
  choose W D k le one sup close f mom using fun n => H (n + 2) (δ n) (δpos n).1
  obtain ⟨D', -, φ, mono, t⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := K .A 1 + K .M 1 + 3)) (x := D) fun n => by
    have A σ τ := abs_le.1 (((close n).second σ τ none none none none).trans (δpos n).2.le)
    have B σ := mom n (σ, none) 1 (by omega)
    have C (v : View M → View M) (s : ℝ) := (W n).eval_nonneg fun p => (M (v p).ω).V.mean_nonneg (v p).chain fun g =>
      sq_nonneg (test (.A, none) (pull (v p).L g) + s * test (.M, none) (pull (v p).L g))
    have E (a s b : ℝ) : (a + s * b) ^ 2 = a * a + 2 * s * (a * b) + s ^ 2 * (b * b) := by ring
    simp only [E, DegreeData.mean_add, DegreeData.mean_const_mul, eval_fun_add, eval_const_mul, test] at C
    simp only [View.extra, eval_fun_sub, expected, unit_dot, View.mean, test, mul_one, sq] at A B
    have X := A .A .M; have Y := A .A .A; have Z := A .M .M
    simp only [ite_true, reduceCtorEq, ite_false] at X Y Z
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [X.1, X.2, Y.2, Z.2, B .A, B .M, C (·) 1, C (·) (-1), C (·.split) 1, C (·.split) (-1)]
  have lim := lim.comp mono.tendsto_atTop
  have good : Good (W ∘ φ) D' := by
    refine ⟨fun _ => one _, fun _ p m => (sup _ p m).2.2, fun a => squeeze_zero (fun n => ?_) (fun _ => (close _).instability a) lim,
      fun a => squeeze_zero (fun n => eval_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun _ => (close _).error a) lim,
      fun a i => ?_, fun σ τ i j k l => .congr_dist (f₁ := fun n => expected (D (φ n)) σ τ (unit i) (unit j) (unit k) (unit l)) ?_
        (squeeze_zero (fun _ => dist_nonneg) (fun _ => (dist_comm ..).trans_le ((close _).second ..)) lim)⟩
    · exact (eval_fun_zero _).ge.trans (eval_le_eval fun p m => let ⟨R, k⟩ := (sup _ p m).2.2.exists_test a; DegreeData.instability_nonneg (k ▸ p.finite.mix R))
    · exact (isBoundedUnder_of_eventually_le ((eventually_ge_atTop i).mono fun n l => mom (φ n) a i
        (by linarith [mono.le_apply (x := n)]))).bddAbove_range.imp fun _ k n => k ⟨n, rfl⟩
    · simp only [expected]; split_ifs; exacts [tendsto_const_nhds, (t.mul_const _).div_const _]
  exact ⟨D', pos.trans_le (good.le (fun _ p m => (sup _ p m).2.1) fun _ => f _), _, good,
    fun n => ⟨k (φ n), by linarith [mono.le_apply (x := n), le (φ n)], fun p m => (sup _ p m).1⟩⟩

end GaussianFoundations.Points.Construction.Plane.Limit
