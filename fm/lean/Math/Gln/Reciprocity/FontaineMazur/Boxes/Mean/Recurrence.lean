import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Frobenius

noncomputable section

open Finset Real Filter Topology NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}
  {ι : InfinitePlace B.E} {β K : ℝ} {a : Γ → ℕ → ℂ} {κ : ℝ → ℂ}

namespace Mean

theorem null_strain {M : ℕ → Model} {Ω A : ℕ → Type} [∀ t, Finite (Ω t)] [∀ t, Nonempty (Ω t)]
    [∀ t, AddCommGroup (A t)] [∀ t, Finite (A t)] {θ : ∀ t, Ω t → A t} {x : ∀ t, (M t).Point (Ω t)}
    {y : ∀ t, (M t).Point (A t)} {q : ℕ} (hq : q.Prime) {u e : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : Null fun t => 𝔼 v : (M t).Place q, arrowDefectAt ((M t).atDepth v (exp (u t))) (θ t) (x t) (y t))
    (he : Null fun t => √(e t)) (hx : ∀ t, ‖x t‖ ≤ C * √t) (hy : ∀ t, ‖y t‖ ≤ C * √t)
    (height : ∀ᶠ t in atTop, (M t).HeightLE ((M t).sum (x t) (y t)) (exp (u t) * e t)) :
    Null fun t => strain (θ t) (x t) (y t) := by
  refine (((h.add he).const_mul (by positivity : 0 ≤ 8 * C)).add (he.const_mul zero_le_four)).of_sq_le ?_
  filter_upwards [height, he 1 one_pos] with t height small
  refine ((M t).dist_sq_le_expect_gap hq (exp_pos _) ((M t).height_relabel height _) height).trans ?_
  have norm := ((M t).norm_sum_le _ _).trans (add_le_add (hx t) (hy t))
  have nonneg : 0 ≤ 𝔼 v : (M t).Place q, arrowDefectAt ((M t).atDepth v (exp (u t))) (θ t) (x t) (y t) :=
    expect_nonneg fun _ _ => Points.Pairing.gap_nonneg ..
  have := mul_le_mul_of_nonneg_right norm (add_nonneg nonneg (sqrt_nonneg (e t)))
  simp only [Points.norm_relabel, arrowDefectAt] at this ⊢
  linarith [mul_le_mul_of_nonneg_right small (sqrt_nonneg (e t)),
    mul_self_sqrt (nonneg_of_mul_nonneg_right ((M t).height_nonneg height) (exp_pos _))]

theorem Run.not_null_dist (r : Run W L) (ha : R.IsRealVector W ι β a) (balanced : R.IsBalanced) {g : Γ}
    (marked : R.weight g ≠ 0) {m : ℝ} (hm : 0 < m) {c : ℕ → ℝ → Γ → ℂ}
    (hc : ∀ t, IsSlope β a (r.x t) K (c t)) (large : ∀ t, m ≤ ‖c t 0 g‖) :
    ¬Null fun t => dist (graph R t (r.S t) (line ι t (c t)) (r.x t)) ((r.S t).sum ((r.S t).whole _) 0) := by
  intro null
  obtain ⟨θ, hθ, deficit⟩ := exists_deficit ha K marked hm
  obtain ⟨t, deficit, near, ht⟩ := ((deficit r).and (((null.const_mul
    (by positivity : 0 ≤ 2 * √(L.rank * B.unit) + heft R * √B.unit)).eventually_mul_le (half_pos hθ)).and
    (eventually_le_mul 1 hθ))).exists
  have := norm_sq_le_integral (isBarycentre_graph R t (r.S t) (line ι t (c t)) (r.x t)) (height_data _ _ _ _ _)
    ((r.S t).constant_sum ((r.S t).height_whole _) (r.S t).height_zero)
  grw [deficit _ (hc t) (large t), integral_norm_data_le] at this
  rw [Points.norm_sum_zero, Points.norm_whole_sq, L.log_card_reg, norm_whole_reg, balanced.total_eq] at this
  linarith

theorem norm_whole_seeds (P : Points) (n t : ℕ) : ‖P.whole (Fin n → B.Digits t)‖ = √(n * B.unit) * √t := by
  rw [← sqrt_sq (EuclideanCone.norm_nonneg _), P.norm_whole_sq, ← sqrt_mul' _ t.cast_nonneg, Nat.card_fun,
    Nat.cast_pow, Real.log_pow, B.log_card_digits, Nat.card_fin, mul_comm (t : ℝ), mul_assoc]

end Mean

open Mean in
theorem AdicRep.Reader.IsRealVector.tendsto_recurrence (ha : R.IsRealVector W ι β a) (balanced : R.IsBalanced)
    (integral : R.IsIntegral W) (stages : ∀ N, ∃ S : W.Stage, S.level ≤ L.kernel N ∧ S.HasVariation)
    {q : ℕ} (hq : q.Prime) (good : q ∉ W.bad) (split : ∀ φ, W.IsFrob q φ → φ ∈ L.coarse) {n : ℕ}
    {c : ℕ → 𝓞 B.E} (relation : ∀ φ, W.IsFrob q φ → ∀ f,
      ∑ j ∈ Finset.range n, algebraMap _ B.Adic (c j) • L.ρ (φ⁻¹ ^ j) f = 0)
    (hκ : IsKernel K κ) {g : Γ} (marked : R.weight g ≠ 0) :
    Tendsto (fun x => ∑ j ∈ Finset.range n, B.emb (c j) ι * meanSlope β κ (a g) x (j * log q))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun m hm => ?_
  by_contra! often
  obtain ⟨r, large, one, many⟩ := exists_run ha integral stages n fun _ => often
  let s (t u g) := meanSlope β κ (a g) (r.x t) u
  have hs (t) : IsSlope β a (r.x t) K (s t) := ⟨κ, hκ, fun _ _ => rfl⟩
  let f (t) (j : Fin n) (u g) := B.emb (c j) ι * s t (u + (j : ℕ) * log q) g
  obtain ⟨K', hf⟩ : ∃ K' : Fin n → ℝ, ∀ t j, IsSlope β a (r.x t) (K' j) (f t j) :=
    ⟨_, fun t j => ((hs t).shift (le_refl |(j : ℕ) * log q|)).const_mul (le_refl ‖B.emb (c j) ι‖)⟩
  let U (t) := graph R t (r.S t) (line ι t (s t)) (r.x t)
  let J (t) := graph R t (r.S t) (lines ι t (f t)) (r.x t)
  let k := #(B.ball (3 * B.radius)) ^ n
  obtain ⟨C, tightU⟩ := one.isTight_line balanced K
  obtain ⟨C', tightJ⟩ := many.isTight balanced (∑ j, max B.radius 1 * K' j) k
  replace tightU := tightU.mono fun t h => h _ (hs t) _ le_rfl
  replace tightJ := tightJ.mono fun t h => h (fun u g z => ∑ j, B.seed (z j) ι * f t j u g)
    (fun z => .sum fun j => (hf t j).const_mul (norm_seed_apply_le ι _)) (nearlyAdditive_lines ι t (f t)) _ le_rfl
  have at_q : Null fun t => 𝔼 v : (r.S t).Place q,
      arrowDefectAt ((r.S t).atDepth v (exp (r.x t))) (fun w => (0, fun _ => w.2)) (U t) (J t) := by
    refine (Null.sum univ fun j : Fin n => (Null.const (heft R * cost B ‖B.emb (c j)‖ k)).add
      ((one.null_gap balanced ha hq good split hs j).const_mul zero_le_two)).mono (.of_forall fun t => ?_)
    have sum (v : (r.S t).Place q) : (fun w : L.Reg t × B.Digits t => ((0 : L.Reg t), fun _ : Fin n => w.2)) =
        ∑ j : Fin n, (fun w => (algebraMap _ B.Adic (c j) • w.1, Pi.single j w.2)) ∘
          (L.act t (((r.S t).frob v)⁻¹ ^ (j : ℕ))).prodCongr (.refl (B.Digits t)) := by
      funext ⟨x, z⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Finset.sum_apply]
      refine Prod.ext ?_ (by rw [Prod.snd_sum]; exact (univ_sum_single _).symm)
      have := congrArg (Submodule.mkQ _ : L.M →ₗ[B.Adic] L.Reg t) (relation _ ((r.S t).isFrob hq good v) x)
      rw [sum_range, map_sum] at this
      rw [Prod.fst_sum]
      exact this.symm
    refine (expect_le_expect fun v _ => (congrArg (arrowDefectAt _ · _ _) (sum v)).trans_le (arrowDefectAt_sum ..)).trans ?_
    rw [expect_sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [mul_expect, ← Fintype.expect_const (ι := (r.S t).Place q) (heft R * _ : ℝ), ← expect_add_distrib]
    refine expect_le_expect fun v _ => (arrowDefectAt_comp_le ..).trans (add_le_add ?_ le_rfl)
    refine strain_graph_le R _ _ (nearlyAdditive_lines ι t _) _ (Pi.single j) fun u g z => ?_
    rw [lines, line, smul_along, Fintype.sum_eq_single j fun i ne => by simp [ne], Pi.single_eq_same, mul_left_comm]
  have lt : (7 / 8 : ℝ) < 1 := by norm_num
  have arrow : Null fun t => strain (fun w => (0, fun _ => w.2)) (U t) (J t) := by
    refine null_strain (M := fun t => (r.S t).toModel) (C := heft R * √B.unit) hq (by positivity) at_q
      (.sqrt_rpow (6 * (C + C')) lt) (fun _ => norm_graph_le ..) (fun _ => norm_graph_le ..) ?_
    filter_upwards [tightU, tightJ] with t hU hJ
    exact (r.S t).height_mono ((r.S t).height_sum (hU.heightLE (isBarycentre_graph ..))
      (hJ.heightLE (isBarycentre_graph ..))) (by linarith)
  have blind : Null fun t => strain (fun z : B.Digits t => (0, fun _ => z)) 0 (J t) +
      ‖J t ∔ (r.S t).sum ((r.S t).neg _) 0‖ := by
    refine ((arrow.add ((Null.sqrt_rpow (3 * C) lt).const_mul zero_le_two)).add (.sqrt_rpow (3 * C') lt)).mono ?_
    filter_upwards [tightU, tightJ] with t hU hJ
    grw [strain_zero_le _ (U t), mul_assoc, mul_assoc]
    gcongr
    exacts [le_sqrt_of_sq_le (hU.norm_coneAdd_sq_le (isBarycentre_graph ..)),
      le_sqrt_of_sq_le (hJ.norm_coneAdd_sq_le (isBarycentre_graph ..))]
  refine r.not_null_dist ha balanced marked hm (fun t => (IsSlope.sum (hf t)).const_mul (le_refl ‖(-1 : ℂ)‖))
    (fun t => by simpa [f, s, sum_range] using large t) ?_
  refine (((Null.const (heft R * (cost B 0 k + B.error 0))).add blind).add
    (blind.const_mul (by positivity : 0 ≤ 2 * (1 + heft R) * √(n * B.unit))).sqrt).mono (.of_forall fun t => ?_)
  refine (dist_graph_le R _ _ (nearlyAdditive_lines ι t (f t)) (fun z _ => z) (fun u g z => ?_) le_rfl).trans ?_
  · rw [lines, line, ← mul_sum, neg_one_mul, mul_neg, map_neg, neg_neg]
  · rw [norm_whole_seeds]
    exact add_le_add le_rfl (sqrt_le_sqrt (le_of_eq (by simp only [J]; ring)))

end FontaineMazurTheory.Boxes
