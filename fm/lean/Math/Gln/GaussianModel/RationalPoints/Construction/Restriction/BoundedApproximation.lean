import Gln.GaussianModel.RationalPoints.Construction.Restriction.OneChain
import Gln.GaussianModel.RationalPoints.Construction.Instability.BoundedChains

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut.Probed
open Filter Topology MeasureTheory Mixture SlopeInstability
open Finset (range)
open scoped NNReal
variable {Z : Flow} {S : Zeros.Spectrum Z} {U α D E : Type*} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]
  [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {X : Directions D E} {V : DegreeData α X} {χ : D → D → ℝ} {n : Form U}
  (A : Probed U V χ) {c : Chain V.Fin} {y : ℕ → Chain V.Fin}

theorem mono_centred (c : Chain V.Fin) (x) : Monotone (A.centred c x) := fun _ _ _ => by
  simp only [centred, Finset.sum_apply]; exact Finset.sum_le_sum fun j _ => (A.piece c j).mono x (by gcongr)

theorem tendsto_centred (t : V.Tends y atTop c) (x a) : Tendsto (fun i => A.centred (y i) x a) atTop (𝓝 (A.centred c x a)) := by
  simp only [centred, Finset.sum_apply, t.n]
  refine tendsto_finsetSum _ fun j _ => (A.tendsto t j x _).congr_dist ?_
  have T := (((t.along (X.ev (A.dir x)) (j + 1)).sub (t.along (X.ev (A.dir x)) j)).sub ((t.rank j).mul_const (A.form (V.chern c j) x))).abs
  simp only [← V.mul_chern, A.ev_eq, ← mul_sub, sub_self, abs_mul, abs_zero, mul_zero, abs_of_nonneg (Chain.rank_nonneg ..)] at T
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) T
  have h (u v) := (A.piece (y i) j).le_add x (a - u) (u - v)
  simp only [sub_add_sub_cancel, ← sub_le_iff_le_add'] at h
  exact abs_sub_le_iff.2 ⟨h _ _, (h _ _).trans_eq (by rw [abs_sub_comm])⟩

theorem tendsto_integral (t : V.Tends y atTop c) (x) (b : ℝ) :
    Tendsto (fun i => ∫ a in -b..b, A.centred (y i) x a) atTop (𝓝 (∫ a in -b..b, A.centred c x a)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A.centred c x (max (-b) b) + 1)
    (.of_forall fun _ => (A.mono_centred _ x).measurable.aestronglyMeasurable) ?_ intervalIntegrable_const (.of_forall fun a _ => A.tendsto_centred t x a)
  refine ((A.tendsto_centred t x _).eventually_le_const (lt_add_one (A.centred c x (max (-b) b)))).mono fun i l => .of_forall fun a m => ?_
  refine (Real.norm_of_nonneg ?_).trans_le ((A.mono_centred _ x m.2).trans l)
  simp only [centred, Finset.sum_apply]; exact Finset.sum_nonneg fun j _ => (A.piece _ j).nonneg ..

omit [FiniteDimensional ℝ U] in
theorem mean_form (c : Chain V.Fin) (f : E → Form U) (x) : V.mean c (f · x) = (∑ j ∈ range c.n, c.rank j • f (V.chern c j)) x := by simp [DegreeData.mean]

section
variable (d : n.PosDef) (t : ∀ B : LinearMap.BilinForm ℝ E, Tendsto (fun i => V.mean (y i) fun g => B g g) atTop (𝓝 (V.mean c fun g => B g g)))
include d t

theorem eventually_disc {ε : ℝ} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ x v, A.disc (y i) x v ≤ A.disc c x v + ε * n x * n v := by
  obtain ⟨f, e⟩ : ∃ f : ℕ → U → Form U, ∀ i x v, f i x v = (V.mean (y i) fun g => (A.form g).ch x v) - V.mean c fun g => (A.form g).ch x v :=
    ⟨fun i x => _ - _, fun i x v => by rw [mean_form, mean_form, Form.sub_apply]⟩
  have one (v) {ε : ℝ} (p : 0 < ε) : ∀ᶠ i in atTop, ∀ x, |f i x v| ≤ ε * n x := by
    refine (eventually_form_le (g := (f · v)) d (fun x => ?_) p).mono fun i h x => by simpa only [e, Form.auxForm_comm _ v] using h x
    simp only [e, ← A.chernForm_dir_eq, tendsto_sub_nhds_zero_iff]
    exact t ((LinearMap.mul ℝ ℝ).compl₁₂ (X.ev _) (X.ev _) - X.mixed _ _)
  have := eventually_form_le (l := Filter.comap Prod.fst atTop) (g := fun i : ℕ × U => (n i.2)⁻¹ • f i.1 i.2) d (fun v => Metric.nhds_basis_closedBall.tendsto_right_iff.2
    fun ε p => ((one v p).comap _).mono fun i h => by simpa [abs_of_nonneg (d.nonneg _)] using inv_mul_le_of_le_mul₀ (d.nonneg _) p.le ((h _).trans_eq (mul_comm ..))) p
  filter_upwards [eventually_comap.1 this] with i h x v
  obtain rfl | o := eq_or_ne x 0; simp [disc, DegreeData.disc, funext (A.chernForm_dir_eq _ _), Form.chernForm_apply]
  have := (inv_mul_le_iff₀ (d x o)).1 ((le_abs_self _).trans (h (i, x) rfl v))
  simp only [disc, DegreeData.disc, funext (A.chernForm_dir_eq _ _)]; linarith [e i x v]

omit t in
theorem exists_disc_le (Q : Mixture D) : ∃ B, ∀ y : ℕ → Chain V.Fin,
    (∀ B : LinearMap.BilinForm ℝ E, Tendsto (fun i => V.mean (y i) fun g => B g g) atTop (𝓝 (V.mean c fun g => B g g))) →
      ∀ᶠ i in atTop, ∀ x, n x = 1 → Q.eval (V.disc (y i) χ (A.dir x)) ≤ B := by
  obtain ⟨f, e⟩ : ∃ f : Chain V.Fin → Form U, ∀ c x, (V.mean c fun g => X.mix Q g * X.ev (A.dir x) g) = f c x :=
    ⟨_, fun c x => by simp only [A.ev_eq]; exact mean_form c (fun g => X.mix Q g • A.form g) x⟩
  choose g low using A.below
  choose B le using exists_form_le d
  refine ⟨1 + B (f c) - Q.eval fun v => -B (g v), fun y t => ?_⟩
  filter_upwards [eventually_form_le (g := fun i => f (y i) - f c) d (fun x => by
    simp only [Form.sub_apply, ← e, tendsto_sub_nhds_zero_iff]; exact t ((LinearMap.mul ℝ ℝ).compl₁₂ _ _)) one_pos] with i h x u
  have a := (abs_le.1 (h x)).2
  have b := (abs_le.1 (le (f c) x)).2
  unfold DegreeData.disc; rw [eval_fun_sub, ← V.mean_eval]; refine sub_le_sub ?_ (Q.eval_mono fun v => ?_)
  · refine (V.mean_mono _ fun g => ?_).trans ((e _ x).trans_le (by rw [u] at a b; rw [Form.sub_apply] at a; linarith))
    rw [mul_comm, X.mix_apply, ← eval_const_mul]; exact Q.eval_mono fun v => sub_le_self _ (X.mixed_nonneg ..)
  · simpa [u] using (abs_le.1 (le (g v) x)).1.trans (low v x)

end

variable [CompleteSpace α] [FiniteDimensional ℝ E] (cools : V.Cools χ) (f : V.FiniteMeanSquareSlope c)
include cools f

theorem restricted : Restricted (rk (⊤ : α)) (A.centred c) (A.instability c) (A.disc c) := fun n P C x b η p => by
  have : Nonempty D := ⟨A.dir 0⟩
  obtain ⟨Q, pos⟩ := X.exists_positive
  obtain ⟨B, far⟩ := A.exists_disc_le (c := c) C.posDef Q
  let e (τ : ℝ) := (τ * (C.c + P.eval n + B) + (2 * ((√(A.instability c P) + τ * √(V.instability c (X.mix Q))) ^ 2 + 2 * τ - A.instability c P) +
    2 * C.c * τ * (P.eval n + B) + C.c ^ 2 * τ) / (C.c * C.θ)) / (C.c * C.θ)
  obtain ⟨τ, small, o⟩ : ∃ τ, e τ ≤ η ∧ 0 < τ := (((((by fun_prop : Continuous e).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const
    (by simpa [e, Real.sq_sqrt (show 0 ≤ A.instability c P from V.instability_nonneg (f.mix _))])).and (eventually_mem_nhdsWithin (s := .Ioi 0))).exists
  lift τ to ℝ≥0 using o.le
  have pos' := (pos.smul (c := τ) o).add_left (.map A.dir P)
  obtain ⟨y, t, finite, bounded, mean, heat⟩ := cools.exists_bounded (T := ∅) pos' f
  obtain ⟨i, near, far, disc, heat, square⟩ := (((A.tendsto_integral t x b).eventually_const_le (sub_lt_self _ p)).and <| (far y mean).and <|
    (A.eventually_disc C.posDef mean o).and <| (heat _ (.inl rfl) τ o).and <|
    (mean ((LinearMap.mul ℝ ℝ).compl₁₂ (X.mix (.map A.dir P + τ • Q)) (X.mix (.map A.dir P + τ • Q)))).eventually_const_le (sub_lt_self _ o)).exists
  refine ⟨_, (A.restricts C (pos.smul (c := τ) o) (finite i) (bounded i)).weaken fun x u => ?_, by linarith⟩
  have u' := (n.apply_neg x).trans u
  have total : V.instability (y i) (X.mix (.map A.dir P + τ • Q)) ≤ (√(A.instability c P) + τ * √(V.instability c (X.mix Q))) ^ 2 + 2 * τ := by
    have := V.sqrt_instability_add (f.mix (.map A.dir P)) (f.mix (τ • Q))
    rw [← X.mix_add, X.mix_smul, V.instability_smul _ _ o.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq o.le, Real.sqrt_le_iff] at this
    grw [instability, ← this.2]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', ← sq] at square
    unfold DegreeData.instability; linarith
  have rest {v} (w : n v = 1) : (.map A.dir (C.rest x) + τ • Q : Mixture D).eval (V.disc (y i) χ (A.dir v)) ≤ (C.rest x).eval (A.disc c v) + τ * (P.eval n + B) := by
    have := (C.rest x).eval_mono (disc v)
    grw [eval_fun_add, eval_const_mul, w, C.rest_le u] at this
    grw [eval_add, eval_smul, far v w, eval_map]; unfold Probed.disc at this ⊢; linarith
  have other := cools.instability_le (.map A.dir (C.rest x) + τ • Q) (C.c • dirac (A.dir (-x))) (finite i)
  rw [add_comm _ (C.c • _), ← A.mix_eq C u] at other
  simp only [eval_smul, eval_dirac, ← Probed.disc.eq_1 A] at other
  have := C.share.1
  grw [other, total, rest u, rest u', disc, disc, u, u', ← small]
  apply le_of_eq; simp only [Choices.error, e]; ring

omit cools f [CompleteSpace α] [FiniteDimensional ℝ E] in
theorem integral_centred (x) {b : ℝ} (l : 0 ≤ b) : (∀ j, Integrable (fun σ => truncated b (σ - A.form (V.chern c j) x)) (A.law (c j) (c (j + 1)) x)) ∧
    2 * (∫ a in -b..b, A.centred c x a) - rk (⊤ : α) * b ^ 2 = ∑ j ∈ range c.n, ∫ σ, truncated b (σ - A.form (V.chern c j) x) ∂A.law (c j) (c (j + 1)) x := by
  choose fin mass i mean e using fun j => A.isLaw (c.mem j) (c.mem (j + 1)) (c.monotone j.le_succ) x
  choose k h using fun j => integral_truncated (g := A.form (V.chern c j) x) (i j) (by rw [mean, mass, ← V.smul_chern, map_smul]; rfl) l
  simp only [centred, Finset.sum_apply, ← h, ← e, mass, Finset.sum_sub_distrib (fun _ => (2 : ℝ) * _), ← Finset.mul_sum, ← Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun j _ => Monotone.intervalIntegrable fun _ _ _ => (A.piece c j).mono x (by gcongr), ← c.sum_rank]
  exact ⟨k, rfl⟩

variable [S.Growth] {q : Form U} (low : ∀ x v, -(q x * q v) ≤ χ (A.dir x) (A.dir v))
include low

theorem memLp (x) {j} (l : j < c.n) : MemLp (fun σ => σ) 2 (A.law (c j) (c (j + 1)) x) := by
  obtain ⟨n, d⟩ := Form.exists_posDef U
  obtain ⟨P, pos⟩ := Mixture.exists_positive U
  obtain ⟨K, -, h⟩ := exists_restricted_le d pos
  choose B le using exists_form_le d
  have two (g : Form U) (x v) : g x * g v ≤ B g ^ 2 * n x * n v := by
    linarith [le_abs_self (g x * g v), abs_mul (g x) (g v), mul_le_mul (le g x) (le g v) (abs_nonneg _) ((abs_nonneg _).trans (le g x))]
  obtain ⟨ε, p, instability, large⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (A.instability c P)).and
    (eventually_ge_atTop ((V.mean c fun g => B (A.form g) ^ 2) + B q ^ 2)))).exists
  have := h (J := Unit) (w := 1) zero_le_one (fun _ => A.restricted cools f) p (by simpa) (fun x v => by
    have ⟨_, _⟩ := And.intro (d.nonneg x) (d.nonneg v)
    have : V.mean c (X.ch (A.dir x) (A.dir v)) ≤ V.mean c fun g => n x * n v * B (A.form g) ^ 2 :=
      V.mean_mono c fun g => by rw [A.chernForm_dir_eq, Form.chernForm_apply]; linarith [two (A.form g) x v, sq_nonneg ‖(A.form g).kappa x v‖]
    grw [Fintype.sum_unique, Pi.one_apply, one_mul, disc, DegreeData.disc, this, V.mean_const_mul, ← low, two q, ← large]; linarith) x
  have fin := (A.isLaw (c.mem j) (c.mem (j + 1)) (c.monotone j.le_succ) x).1
  refine memLp_of_truncated fun b o => ⟨(A.integral_centred x o).1 j, le_trans ?_ (this b o)⟩
  rw [Fintype.sum_unique, Pi.one_apply, one_mul, (A.integral_centred x o).2]
  exact Finset.single_le_sum (f := fun j => ∫ σ, truncated b (σ - A.form (V.chern c j) x) ∂A.law (c j) (c (j + 1)) x)
    (fun _ _ => integral_nonneg fun _ => (truncated_mem o _).1) (Finset.mem_range.2 l)

theorem controls : Controls (A.var c) (A.instability c) (A.disc c) :=
  ⟨_, _, A.restricted cools f, fun x => (tendsto_finsetSum _ fun j m =>
    have := (A.isLaw (c.mem j) (c.mem (j + 1)) (c.monotone j.le_succ) x).1
    tendsto_variance (A.memLp cools f low x (Finset.mem_range.1 m)) _).congr' ((eventually_ge_atTop 0).mono fun _ l => (A.integral_centred x l).2.symm)⟩

end GaussianFoundations.Points.Construction.Cut.Probed
