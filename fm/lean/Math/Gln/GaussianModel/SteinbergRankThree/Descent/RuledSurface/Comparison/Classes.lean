import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.ProportionalVolumes
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace SteinbergRankThree.Descent.Compare.Link
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun Surf)
variable {G : HaarGroup} {B : Base G} {T : Surf B.k} (σ : Link B T) {X Y : Sys B.Ω}

theorem exists_tendsto (i) : ∃ X : ℕ → _, (∀ n, B.V.Finite (X n)) ∧ Tendsto (fun n => B.V.cls (X n)) atTop (𝓝 (σ.N i)) ∧
    Tendsto (fun n => T.cls (σ.sys (X n))) atTop (𝓝 (Pi.single i 1, 0)) := by
  obtain ⟨X, o, t⟩ := σ.dense i
  have d (j) : Tendsto (fun n => (T.cls (σ.sys (X n))).1 j) atTop (𝓝 ((Pi.single i 1 : Fin 2 → ℝ) j)) := by
    convert ((continuous_const (y := σ.N (1 - j)).hodgeDot continuous_id).tendsto _).comp t using 2
    · exact σ.degree (o _) j
    · fin_cases i <;> fin_cases j <;> simp [σ.N_dot]
  refine ⟨X, (σ.finite <| o ·), t, (tendsto_pi_nhds.2 d).prodMk_nhds <| squeeze_zero_norm (fun n => Real.le_sqrt_of_sq_le (Surf.nef_cls _).norm_snd_sq_le) ?_⟩
  convert ((d 0).mul (d 1)).sqrt
  fin_cases i <;> simp

theorem dot_cls (x : B.V.Finite X) (y : B.V.Finite Y) : Surf.dot (T.cls (σ.sys X)) (T.cls (σ.sys Y)) = B.V.cls X ⬝ B.V.cls Y := by
  choose Z z a b using σ.exists_tendsto
  have dot {f g : ℕ → B.SurfaceClass} {α β} (a : Tendsto f atTop (𝓝 α)) (b : Tendsto g atTop (𝓝 β)) : Tendsto (fun n => f n ⬝ g n) atTop (𝓝 (α ⬝ β)) :=
    ((continuous_fst.hodgeDot continuous_snd).tendsto _).comp (a.prodMk_nhds b)
  have mul {X Y} (x : B.V.Finite X) (y : B.V.Finite Y) : T.cls (σ.sys (X * Y)) = T.cls (σ.sys X) + T.cls (σ.sys Y) := by
    rw [σ.sys_mul x.over y.over, Surf.cls_mul (σ.fixed x) (σ.fixed y)]
  obtain ⟨c, h⟩ : ∃ c, ∀ {X}, B.V.Finite X → Surf.dot (T.cls (σ.sys X)) (T.cls (σ.sys X)) = 2 * c * (B.V.cls X ⬝ B.V.cls X) := by
    obtain ⟨n, v, w⟩ := (((dot ((a 0).add (a 1)) ((a 0).add (a 1))).eventually_const_lt (u := 0) (by simp [σ.N_dot])).and
      ((((b 0).add (b 1)).dot ((b 0).add (b 1))).eventually_const_lt (u := 0) (by simp))).exists
    rw [← cls_mul (z 0 n) (z 1 n)] at v; rw [← mul (z 0 n) (z 1 n)] at w
    exact ⟨_, σ.sq_eq ((z 0 n).mul (z 1 n)) v (half_pos (div_pos w v)) (by field)⟩
  replace h {X Y} (x : B.V.Finite X) (y : B.V.Finite Y) : Surf.dot (T.cls (σ.sys X)) (T.cls (σ.sys Y)) = 2 * c * (B.V.cls X ⬝ B.V.cls Y) := by
    have := h (x.mul y)
    simp only [mul x y, cls_mul x y, dot_add, add_dot, Surf.dot_add_left, Surf.dot_add_right, h x, h y, dot_comm (B.V.cls Y) (B.V.cls X),
      Surf.dot_comm (T.cls (σ.sys Y)) (T.cls (σ.sys X))] at this
    linarith
  have := tendsto_nhds_unique (((b 0).dot (b 1)).congr fun n => h (z 0 n) (z 1 n)) ((dot (a 0) (a 1)).const_mul _)
  rw [h x y, ← show 1 = 2 * c by simpa [σ.N_dot], one_mul]

theorem cls_fst (x : B.V.Finite X) (i) : (T.cls (σ.sys X)).1 i = σ.N (1 - i) ⬝ B.V.cls X := by
  obtain ⟨Z, z, a, b⟩ := σ.exists_tendsto (1 - i)
  have := tendsto_nhds_unique ((b.dot tendsto_const_nhds).congr fun n => σ.dot_cls (z n) x) (((continuous_id.hodgeDot continuous_const).tendsto _).comp a)
  fin_cases i <;> simpa

theorem exists_cls (Y) : ∃ X, B.V.Finite X ∧ T.cls (σ.sys X) = T.cls Y := by
  by_cases y : T.Fixed Y
  · obtain ⟨X, h⟩ := σ.exists_sys Y
    obtain ⟨o, rfl⟩ := h y.isOver
    exact ⟨X, (σ.fixed_iff o).1 y, rfl⟩
  · exact ⟨1, .one, by rw [Surf.cls_of_not y, show σ.sys 1 = 1 from σ.sys_pow .one 0, Surf.cls_one]⟩

theorem exists_cl : ∃ f : B.SurfaceClass ≃L[ℝ] T.SystemClass₂, ∀ X, B.V.Finite X → f (B.V.cls X) = T.cls (σ.sys X) := by
  classical
  let i := Finsupp.linearCombination ℝ B.V.cls
  let j := Finsupp.linearCombination ℝ fun X => if B.V.Finite X then T.cls (σ.sys X) else 0
  have e (a b) : Surf.dot (j a) (j b) = i a ⬝ i b := by
    simp only [i, j, Finsupp.linearCombination_apply, Finsupp.sum, sum_dot, dot_sum, Surf.dot_sum_left, Surf.dot_sum_right]
    congr! 2 with Y - X -
    by_cases x : B.V.Finite X <;> by_cases y : B.V.Finite Y <;> simp [x, y, σ.dot_cls, cls_of_not]
  have fst (a k) : (j a).1 k = σ.N (1 - k) ⬝ i a := by
    simp only [i, j, Finsupp.linearCombination_apply, Finsupp.sum, dot_sum, Prod.fst_sum, Finset.sum_apply]
    congr! 1 with X -
    by_cases x : B.V.Finite X <;> simp [x, σ.cls_fst, cls_of_not]
  have di : DenseRange i := by simpa only [← Finsupp.range_linearCombination] using! dense_cls (V := B.V)
  have dj : DenseRange j := by
    let M := (LinearMap.range j).topologicalClosure
    have nef {α} (n : Surf.Nef α) : α ∈ M := closure_mono (by
      rintro _ ⟨Y, rfl⟩; obtain ⟨X, x, e⟩ := σ.exists_cls Y; exact ⟨.single X 1, by simp [j, x, e]⟩) n
    have r (a : Fin 2 → ℝ) : (a, 0) ∈ M := by simpa using M.sub_mem (nef (T.nef_rulings (posPart_nonneg a))) (nef (T.nef_rulings (negPart_nonneg a)))
    have p (D : T.Prim) : (0, D) ∈ M := by
      induction D using Surf.Prim.induction with
      | closed => exact (Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)
      | of X => simpa [Prod.sub_def] using M.sub_mem (nef (Surf.nef_cls X)) (r (T.cls X).1)
      | add _ _ a b => simpa using M.add_mem a b
      | smul t _ a => simpa using M.smul_mem t a
    exact fun α => show α ∈ M by simpa using M.add_mem (r α.1) (p α.2)
  have up : ∃ C, ∀ a, ‖j a‖ ≤ C * ‖i a‖ := ⟨‖σ.N‖ + 1, fun a => by
    have d (k) : |(j a).1 k| ≤ ‖σ.N‖ * ‖i a‖ := by grw [fst, abs_dot_le, norm_le_pi_norm σ.N]
    have m : (j a).1 0 * (j a).1 1 ≤ ‖σ.N‖ * ‖i a‖ * (‖σ.N‖ * ‖i a‖) := by grw [le_abs_self (_ * (j a).1 1), abs_mul, d, d]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (d k).trans (by gcongr; simp)) (le_of_sq_le_sq ?_ (by positivity))
    linarith [(e a a).symm.trans (Surf.dot_self _), neg_le_of_abs_le (abs_dot_le (i a) (i a)), sq_nonneg ‖i a‖, mul_nonneg (norm_nonneg σ.N) (sq_nonneg ‖i a‖)]⟩
  have down : ∃ C, ∀ a, ‖i a‖ ≤ C * ‖j a‖ := by
    obtain ⟨b, t⟩ : ∃ b, Timelike (i b) := let ⟨Z, _, _, t⟩ := B.V.exists_timelike; ⟨.single Z 1, by simpa [i]⟩
    obtain ⟨C, p, h⟩ := t.exists_norm_le
    refine ⟨√(48 * C) * ‖j b‖, fun a => le_of_sq_le_sq ?_ (by positivity)⟩
    have : 2 * Surf.dot (j b) (j a) ^ 2 - Surf.dot (j b) (j b) * Surf.dot (j a) (j a) ≤ 48 * ‖j b‖ ^ 2 * ‖j a‖ ^ 2 := by
      grw [sub_eq_add_neg, neg_le_abs, abs_mul, ← sq_abs, Surf.abs_dot_le, Surf.abs_dot_le, Surf.abs_dot_le]; linarith
    grw [h, ← e, ← e, ← e, this, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith
  exact ⟨(LinearEquiv.refl ..).extend i j di up dj down, fun X x => by
    simpa [i, j, x] using (LinearEquiv.refl ℝ _).extend_eq i j di up dj down (.single X 1)⟩

@[irreducible] def cl : B.SurfaceClass ≃L[ℝ] T.SystemClass₂ := σ.exists_cl.choose

theorem cl_cls (x : B.V.Finite X) : σ.cl (B.V.cls X) = T.cls (σ.sys X) := by unfold cl; exact σ.exists_cl.choose_spec X x

theorem dot_cl (a b) : Surf.dot (σ.cl a) (σ.cl b) = a ⬝ b := by
  have ext {a} (h : ∀ X, B.V.Finite X → Surf.dot (σ.cl a) (σ.cl (B.V.cls X)) = a ⬝ B.V.cls X) (b) : Surf.dot (σ.cl a) (σ.cl b) = a ⬝ b :=
    congr($(ext_cls (f := (Surf.dotL (σ.cl a)).comp σ.cl.toContinuousLinearMap) (g := form a) h) b)
  refine ext (fun X x => ?_) b
  rw [Surf.dot_comm, dot_comm]
  exact ext (fun Y y => by rw [σ.cl_cls x, σ.cl_cls y, σ.dot_cls x y]) a

theorem cl_N (i) : σ.cl (σ.N i) = (Pi.single i 1, 0) :=
  let ⟨_, x, a, b⟩ := σ.exists_tendsto i; tendsto_nhds_unique (((σ.cl.continuous.tendsto _).comp a).congr fun n => σ.cl_cls (x n)) b

theorem cl_fst (a i) : (σ.cl a).1 i = σ.N (1 - i) ⬝ a := by rw [← σ.dot_cl, cl_N]; fin_cases i <;> simp

def same : Same B.V ⟨B.k, T⟩ where
  emb := σ.emb
  const x := ⟨fun c => let ⟨_, c, e⟩ := (σ.const_iff _).1 c
    eq_of_dist_eq_zero ((σ.emb.dist_eq (B.V.le c) x).symm.trans (dist_eq_zero.2 e)) ▸ c, σ.const⟩
  field := σ.field_iff
  fixed := σ.fixed_iff
  cl := σ.cl
  cl_cls := σ.cl_cls
  dot_cl := σ.dot_cl
  nef_cl {a} := by
    refine ⟨fun n => σ.cl.symm_apply_apply a ▸ ?_, fun n => n.induction (Surf.isClosed_nef.preimage σ.cl.continuous) fun X x t p => ?_⟩
    · refine n.induction (P := fun α => Nef (σ.cl.symm α)) (isClosed_nef.preimage σ.cl.symm.continuous) fun Y _ => ?_
      obtain ⟨X, x, e⟩ := σ.exists_cls Y
      rw [← e, ← σ.cl_cls x, σ.cl.symm_apply_apply]; exact nef_cls X
    · simpa [σ.cl_cls x] using (Surf.nef_cls _).smul p

end SteinbergRankThree.Descent.Compare.Link
