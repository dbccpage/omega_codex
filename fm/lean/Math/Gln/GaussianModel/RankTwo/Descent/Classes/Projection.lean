import Gln.GaussianModel.RankTwo.Descent.Classes.Defs
import Gln.GaussianModel.RankTwo.Descent.Classes.Values
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.BaseChange.Functoriality
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent
open scoped RealInnerProductSpace

namespace Descent
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {V : Variety Ω (Fin 2)} {X Y : ℕ → Sys Ω} {N A : Ω.Sub Unit}

namespace Moves

theorem le (m : Moves X Y) (n) : (Y n).kernel ≤ (Y n).source := by
  obtain ⟨N, A, B, l, rfl, rfl, -⟩ := m
  simpa using l n

theorem map (m : Moves X Y) (x : Point Ω Ω') (r : ∀ n, (sysAt x (X n)).rank = (X n).rank) : Moves (fun n => sysAt x (X n)) fun n => sysAt x (Y n) := by
  obtain ⟨N, A, B, l, rfl, rfl, t⟩ := m
  simp only [sysAt_sys, Sys.rank_sys] at r ⊢
  refine ⟨_, _, _, fun n => x.mono (l n), rfl, rfl, squeeze_zero (fun n => div_nonneg dist_nonneg (exc_nonneg ..)) (fun n => ?_) t⟩
  have := r n
  rw [r, ← x.map_inf_of_rk (by simp only [excess_eq_rank_sub_rank_inf₂, x.rk_eq] at this; linarith)]
  exact div_le_div_of_nonneg_right (x.dist_le ..) (exc_nonneg ..)

variable [Complete Ω]

theorem incl (m : Moves X Y) (o : V.family.Over X) : V.family.Incl X Y ∧ V.family.Incl Y X := by
  obtain ⟨N, A, B, l, rfl, rfl, t⟩ := m
  exact (Varieties.Limit.tendsto_share o (.of_forall l) t).2

theorem rational (m : Moves X Y) (o : V.family.Over X) (r : V.family.Rational Y) : V.family.Rational X := (m.incl o).1.rational o r

theorem cls_eq (m : Moves X Y) (o : V.family.Over X) (r : V.family.Rational Y) : V.family.cls X = V.family.cls Y :=
  ((m.incl o).1.cls_le o r).antisymm ((m.incl o).2.cls_le r.over (m.rational o r))

end Moves

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {l : Filter J} {u : J → H} {C : ℝ}

theorem isClosed_tendsto_inner (b : ∀ᶠ n in l, ‖u n‖ ≤ C) : IsClosed {v | Tendsto (⟪v, u ·⟫) l (𝓝 0)} := by
  refine isClosed_of_closure_subset fun v h => Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos e) C
  obtain ⟨w, t, near⟩ := Metric.mem_closure_iff.1 h δ d
  filter_upwards [b, Metric.tendsto_nhds.1 t _ (half_pos e)] with n b t
  have := (abs_real_inner_le_norm (v - w) (u n)).trans (mul_le_mul (dist_eq_norm v w ▸ near.le) b (norm_nonneg _) d.le)
  simp only [inner_sub_left, dist_zero_right, Real.norm_eq_abs] at this t ⊢
  linarith [abs_sub_abs_le_abs_sub ⟪v, u n⟫ ⟪w, u n⟫]

theorem exists_small_sum [l.NeBot] {P : J → Prop} (p : ∀ᶠ n in l, P n) (b : ∀ᶠ n in l, ‖u n‖ ≤ C) (w : ∀ v, Tendsto (⟪v, u ·⟫) l (𝓝 0)) (m : ℕ) :
    ∃ t : Fin m → J, (∀ i, P (t i)) ∧ ‖∑ i, u (t i)‖ ^ 2 ≤ m * (C ^ 2 + 2) := by
  induction m with
  | zero => exact ⟨![], by simp⟩
  | succ m h =>
    obtain ⟨t, q, h⟩ := h
    obtain ⟨n, p, b, w⟩ := (p.and (b.and ((w (∑ i, u (t i))).eventually_le_const one_pos))).exists
    refine ⟨Fin.cons n t, Fin.cases p q, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    rw [add_comm, norm_add_sq_real]
    nlinarith [norm_nonneg (u n)]

end Descent

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] {X Y : ℕ → Sys (Fun k)}

theorem Descent.Moves.point (m : Moves X Y) (l : ∀ n, (X n).kernel ≤ (X n).source) (x : Point k k') :
    Moves (fun n => Fun.sys x (X n)) fun n => Fun.sys x (Y n) := m.map _ fun n => rank_sysAt _ (l n)

namespace Surf
variable [Complete E] [Complete k] {S : Surf E} {T : Surf k} {f : SitedFieldEmbedding E k}

theorem exists_moves (r : T.V.family.Rational X) : ∃ Y, Moves X Y ∧ T.V.family.Converges Y := by
  obtain ⟨B, l, t, c⟩ := Varieties.Rational.exists_converges (𝓕 := T.V.family) (N := fun n => (X n).source) (A := fun n => (X n).kernel) (by simpa using r)
  exact ⟨_, ⟨_, _, B, l, by simp, rfl, t⟩, c⟩

theorem tendsto_fst_proj (c : T.V.family.Converges X) : Tendsto (fun n => (T.cls (X n)).1) (hyperfilter ℕ) (𝓝 (T.proj (T.V.family.cls X)).1) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  rw [proj_fst, Varieties.degree_cls c.rational]
  exact (c.tendsto i).congr' (c.term.mono fun n x => (div_one _).trans (Fixed.cls_fst x i).symm)

theorem exists_norm_sub_proj_le (c : T.V.family.Converges X) : ∃ C, ∀ᶠ n in hyperfilter ℕ, ‖(T.cls (X n)).2 - (T.proj (T.V.family.cls X)).2‖ ≤ C := by
  have t := tendsto_pi_nhds.1 (tendsto_fst_proj c)
  exact ⟨_, ((((t 0).add (t 1)).div_const 2).eventually_le_const (lt_add_one _)).mono fun n h => norm_sub_le_of_le ((nef_cls _).norm_snd_le.trans h) le_rfl⟩

theorem tendsto_inner_proj (c : T.V.family.Converges X) (D) : Tendsto (fun n => ⟪D, (T.cls (X n)).2 - (T.proj (T.V.family.cls X)).2⟫) (hyperfilter ℕ) (𝓝 0) := by
  induction D using Prim.induction with
  | closed => exact (exists_norm_sub_proj_le c).elim fun _ => isClosed_tendsto_inner
  | add _ _ a b => simpa [inner_add_left] using a.add b
  | smul t _ a => simpa [inner_smul_left] using a.const_mul t
  | of Y =>
    by_cases y : T.Fixed Y
    swap
    · simp [cls_of_not y]
    have t := tendsto_pi_nhds.1 (tendsto_fst_proj c)
    have d : Tendsto (fun n => dot (T.cls Y) (T.cls (X n))) (hyperfilter ℕ) (𝓝 (dot (T.cls Y) (T.proj (T.V.family.cls X)))) := by
      simp only [dot_cls, dot_cls_proj, ← Varieties.dot_apply]
      exact (Varieties.Converges.tendsto_dot ⟨y, .of_forall fun _ => y, by simp⟩ c).congr fun _ => by rw [Variety.family_unit, one_pow, div_one]; rfl
    simp only [inner_sub_right, tendsto_sub_nhds_zero_iff]
    convert ((((t 1).const_mul ((T.cls Y).1 0)).add ((t 0).const_mul ((T.cls Y).1 1))).sub d).div_const 2 using 2 <;> simp only [dot] <;> ring

theorem tendsto_dot_proj (c : T.V.family.Converges X) (η : T.SystemClass₂) :
    Tendsto (fun n => dot η (T.cls (X n))) (hyperfilter ℕ) (𝓝 (dot η (T.proj (T.V.family.cls X)))) := by
  have t := tendsto_pi_nhds.1 (tendsto_fst_proj c)
  exact (((t 1).const_mul _).add ((t 0).const_mul _)).sub (.const_mul _ (tendsto_sub_nhds_zero_iff.1 (by simpa only [inner_sub_right] using tendsto_inner_proj c η.2)))

theorem exists_mean (c : T.V.family.Converges X) {P : ℕ → Prop} (p : ∀ᶠ n in hyperfilter ℕ, P n) {ε : ℝ} (e : 0 < ε) :
    ∃ m > 0, ∃ t : Fin m → ℕ, (∀ i, P (t i)) ∧ ‖(m : ℝ)⁻¹ • ∑ i, T.cls (X (t i)) - T.proj (T.V.family.cls X)‖ ≤ ε := by
  obtain ⟨C, b⟩ := exists_norm_sub_proj_le c
  obtain ⟨m, lt⟩ := exists_nat_gt ((C ^ 2 + 2) / ε ^ 2)
  have z : (0 : ℝ) < m := lt_trans (by positivity) lt
  obtain ⟨t, q, h⟩ := exists_small_sum (p.and (Metric.tendsto_nhds.1 (tendsto_fst_proj c) ε e)) b (tendsto_inner_proj c) m
  have : ‖∑ i, (T.cls (X (t i)) - T.proj (T.V.family.cls X))‖ ≤ m * ε := by
    rw [norm_prod_le_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨(norm_sum_le_of_le _ (n := fun _ => ε) fun i _ => (dist_eq_norm ..).ge.trans (q i).2.le).trans (by simp),
      le_of_sq_le_sq (h.trans (by rw [div_lt_iff₀ (by positivity)] at lt; nlinarith)) (by positivity)⟩
  refine ⟨m, mod_cast z, t, fun i => (q i).1, le_of_mul_le_mul_left ?_ z⟩
  rw [← norm_smul_of_nonneg z.le, smul_sub, smul_inv_smul₀ z.ne']
  simpa [Nat.cast_smul_eq_nsmul] using this

theorem nef_proj {ξ : T.V.family.Cl} (n : Varieties.Nef ξ) : Nef (T.proj ξ) := by
  obtain ⟨X, r, rfl⟩ := n.exists_cls
  obtain ⟨Y, m, c⟩ := exists_moves r
  rw [m.cls_eq r.over c.rational]
  refine isClosed_nef.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨m, -, t, -, h⟩ := exists_mean c (.of_forall fun _ => trivial) (half_pos e)
  exact ⟨_, (Nef.sum fun _ _ => nef_cls _).smul (by positivity), (dist_eq_norm' ..).trans_lt (h.trans_lt (half_lt_self e))⟩

theorem proj_le {ξ η : T.V.family.Cl} (l : Varieties.NumLe ξ η) : T.proj ξ ≼ T.proj η := by
  refine ⟨fun i => by simpa [Varieties.dot_ruling] using l (T.V.family.nef_ruling (i - 1)), fun n => ?_⟩
  exact n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X _ => by simpa only [dot_cls_proj, Varieties.dot_apply] using l (.cls fun _ => X)

theorem IsChange.cl_proj (h : S.IsChange T f) {X} (r : S.V.family.Rational X) :
    h.cl (S.proj (S.V.family.cls X)) = T.proj (T.V.family.cls fun n => Fun.sys f.toPoint (X n)) := by
  obtain ⟨Y, m, c⟩ := exists_moves r
  obtain ⟨e, q⟩ := h.exists_funSys
  have s X : e.family.sys X = fun n => Fun.sys f.toPoint (X n) := funext fun _ => q _
  have d : T.V.family.Converges (e.family.sys Y) := ⟨e.family.rational c.rational, c.term.mono fun _ => e.family.rational, fun i => by
    rw [e.family.deg c.rational.over]
    exact (c.tendsto i).congr' (c.term.mono fun n x => congrArg (· i / _) (e.family.deg x.over).symm)⟩
  have m' : Moves (e.family.sys X) (e.family.sys Y) := by
    rw [s, s]
    refine m.map (Fun.point f.toPoint) fun n => ?_
    rw [← (X n).sys_source]
    simp only [sysAt_sys, funPoint_toPoint, Sys.rank_sys, Emb.excess_hom_eq]
  rw [← s, m'.cls_eq (e.family.over r.over) d.rational, m.cls_eq r.over c.rational]
  have u := c.term.mono fun n x => h.cl_cls x
  refine Prod.ext (tendsto_nhds_unique_of_eventuallyEq (tendsto_fst_proj c) (tendsto_fst_proj d) (u.mono fun n u => ?_)) (ext_inner_left ℝ fun D => ?_)
  · simp only [s, ← u, cl_fst]
  · have a := tendsto_inner_proj c (h.prim.toContinuousLinearMap.adjoint D)
    have b := tendsto_inner_proj d D
    simp only [inner_sub_right, tendsto_sub_nhds_zero_iff, ContinuousLinearMap.adjoint_inner_left] at a b
    exact tendsto_nhds_unique_of_eventuallyEq a b (u.mono fun n u => by simp [s, ← u])

end Surf
end RankTwoForms
