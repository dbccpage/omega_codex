import Gln.GaussianModel.RankTwo.Descent.Classes.DegreeSemicontinuity
import Gln.GaussianModel.RankTwo.Descent.Classes.Roofs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Surf
open scoped RealInnerProductSpace
variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {S : Surf E} {T : Surf k} {T' : Surf k'}
  {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {x : Point k k'} {X Y : Sys (Fun k)} {α β γ : S.SystemClass₂} {ε : ℝ}

namespace Descent

theorem le_of_dot_le (h : ∀ γ, Nef γ → dot γ α ≤ dot γ β) : α ≼ β :=
  ⟨fun i => by have := h _ (S.nef_rulings (a := Pi.single (i + 1) 1) (by simp)); fin_cases i <;> simpa using this, h _⟩

theorem dot_le_of_near (n : Nef γ) (h : dist α β ≤ ε) : dot γ α ≤ dot γ β + 4 * ε * (γ.1 0 + γ.1 1) := by
  have := (le_abs_self _).trans (abs_dot_le γ (α - β))
  rw [dot_sub_right, ← dist_eq_norm] at this
  linarith [mul_le_mul n.norm_le h dist_nonneg ((norm_nonneg _).trans n.norm_le)]

theorem dist_cl (h : S.IsChange T f) : dist (h.cl α) (h.cl β) = dist α β := by simp [Prod.dist_eq]

theorem exists_near_sub (α : S.SystemClass₂) (e : 0 < ε) : ∃ X Y, S.Fixed X ∧ S.Fixed Y ∧ dist α (S.cls X - S.cls Y) ≤ ε := by
  let K := (Submodule.span ℝ (.range S.cls)).topologicalClosure
  have n {α} (n : Nef α) : α ∈ K := closure_mono Submodule.subset_span n
  have r a : (a, 0) ∈ K := by simpa using K.sub_mem (n (S.nef_rulings (posPart_nonneg a))) (n (S.nef_rulings (negPart_nonneg a)))
  have p D : (0, D) ∈ K := Prim.induction (P := fun D => (0, D) ∈ K) (isClosed_closure.preimage (by fun_prop))
    (fun X => by simpa [Prod.sub_def] using K.sub_mem (n (nef_cls X)) (r (S.cls X).1)) (fun _ _ a b => by simpa using K.add_mem a b) (fun t _ a => by simpa using K.smul_mem t a) D
  obtain ⟨β, m, d⟩ := Metric.mem_closure_iff.1 (show α ∈ K by simpa using K.add_mem (r α.1) (p α.2)) ε e
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  obtain ⟨X, x, a⟩ := exists_cls_sum (S := S) c.support id fun X _ => posPart_nonneg (c X)
  obtain ⟨Y, y, b⟩ := exists_cls_sum (S := S) c.support id fun X _ => negPart_nonneg (c X)
  exact ⟨X, Y, x, y, by simpa only [a, b, ← Finset.sum_sub_distrib, ← sub_smul, posPart_sub_negPart, Finsupp.sum, id] using d.le⟩

theorem precedes_of_le {P Q} (x : T.Fixed X) (y : T.Fixed Y) (le : T.cls X + (fun _ => ε, 0) ≼ T.cls Y) (p : T.V.family.Rational P) (q : T.V.family.Rational Q)
    (e : T.V.family.cls Q - T.V.family.cls P = T.V.family.cls (fun _ => Y) - T.V.family.cls (fun _ => X) - ε • T.V.family.rulings) : T.V.family.Precedes P Q := by
  refine Varieties.precedes_of_moving p q ?_
  filter_upwards [slow_pos, slow_tendsto, Varieties.up_cls x, Varieties.up_cls y, Roofs.lift_rulings T.V.family] with u p top ux uy o ξ n
  obtain ⟨Z, c, rfl⟩ : ∃ Z, (T.V.family.scale u).Converges Z ∧ ξ = (T.V.family.scale u).cls Z := by
    obtain ⟨Z, z, rfl⟩ := n.exists_cls
    rw [← funext fun n => (Z n).sys_source] at z ⊢
    obtain ⟨B, l, t, c⟩ := z.exists_converges
    obtain ⟨-, i, j⟩ := Varieties.Limit.tendsto_share z.over (.of_forall l) t
    exact ⟨_, c, (i.cls_le z.over c.rational).antisymm (j.cls_le c.rational.over z)⟩
  have unit n : (T.V.family.scale u).unit n = u n := (T.V.family.unit_scale p n).trans (one_mul _)
  have z n : (u n : ℝ) ≠ 0 := mod_cast (p n).ne'
  have t {X} (x : T.Fixed X) := (c.tendsto_dot (Varieties.Rational.converges_pow (k := u) (t := 1) x top (by simp [z])).2).congr
    (f₂ := fun n => dot (T.cls (Z n)) (T.cls X) / u n) fun n => by
      change T.V.family.dot (T.V.family.cls _) (T.V.family.cls _) / _ = _
      rw [unit, Varieties.dot_apply, ← dot_cls, cls_pow x, dot_smul_right, sq, mul_div_mul_left _ _ (z n)]
  have d i := (c.tendsto i).congr' (f₂ := fun n => (T.cls (Z n)).1 i / u n) (c.term.mono fun n z => congrArg₂ (· / ·) (Fixed.cls_fst (S := T) z i).symm (unit n))
  have := le_of_tendsto_of_tendsto' ((t x).add (((d 1).const_mul ε).add ((d 0).const_mul ε))) (t y) fun n => by
    simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right (le.dot (nef_cls (Z n))) (u n).cast_nonneg
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, ← Varieties.dot_apply, e,
    map_sub, map_add, map_smul, ux, uy, o, Varieties.dot_comm _ (Varieties.rulings _), Varieties.dot_rulings_cls c.rational, smul_eq_mul]
  linarith

theorem exists_full (h : T.IsPoint T' x) (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) : ∃ B ≠ ⊥, ∃ c > (0 : ℝ), T.Fixed (sys ⊤ B) ∧
    T.cls (sys ⊤ B) = c • T.cls X ∧ T'.cls (Fun.sys x (sys ⊤ B)) = c • T'.cls (Fun.sys x X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have q := h.fixed p r
  simp only [map_toPPoint_sys, Sys.rank_sys, fixed_sys] at p q r
  obtain ⟨B, b, lo, hi, e, e'⟩ : ∃ B, T.V.Subsheaf B ∧ B ≠ ⊥ ∧ 0 < exc ⊤ B ∧ T.poles B = T.poles (N ⊓ A) ∧
      T'.poles (ι := Unit) (Fun.point x B) = T'.poles (Fun.point x (N ⊓ A)) := by
    by_cases z : N ⊓ A = ⊥
    · obtain ⟨B, c, -, half⟩ := T.rich.ample.exists_rk (t := 1 / 2) Set.countable_empty (by norm_num) (by norm_num)
      exact ⟨B, subsheaf_const c, by rintro rfl; simp at half, by norm_num [exc, half], by simp [z, poles_const c], by simp [z, poles_const (const_funPoint T' x c)]⟩
    · exact ⟨_, p.2.2.2, z, p.2.2.1.trans_le (by gcongr <;> simp), rfl, rfl⟩
  have a := poles_kernel (S := T) (Class.top _) b.1
  have a' := poles_kernel (S := T') (Class.top _) (h.field b.1)
  rw [top_inf_eq, e, poles_kernel p.1 p.2.1] at a
  rw [top_inf_eq, e', (Fun.point x).map_inf_of_rk (by simp only [excess_eq_rank_sub_rank_inf₂, (Fun.point x).rk_eq] at r; linarith), poles_kernel q.1 q.2.1, r,
    show exc ⊤ (Fun.point x B) = exc ⊤ B by simp [exc]] at a'
  exact ⟨B, lo, _, mul_pos (inv_pos.2 hi) p.2.2.1, fixed_sys.2 ⟨Class.top _, b.1, hi, by rwa [top_inf_eq]⟩, by rw [mul_smul, a, inv_smul_smul₀ hi.ne'],
    by rw [mul_smul, Fun.sys, Fun.sys, map_toPPoint_sys, map_toPPoint_sys, a', inv_smul_smul₀ hi.ne']; simp⟩

end Descent

namespace Surf.IsChange
variable (h : S.IsChange T f) (h' : S.IsChange T' f')

theorem cls_point_le_cls (e : x.comp f.toPoint = f'.toPoint) (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) {Y} (e0 : 0 < ε)
    (le : T.cls X + (fun _ => ε, 0) ≼ h.cl (S.cls Y)) : T'.cls (Fun.sys x X) ≼ h'.cl (S.cls Y) := by
  have pt := isPoint_of_comp h h' e
  obtain ⟨B, z, c, c0, b, eq, eq'⟩ := exists_full pt p r
  obtain ⟨Z, y, cls⟩ := exists_cls_smul (S := S) Y c0.le
  obtain ⟨W, w⟩ := Varieties.exists_box T.V.family (a := fun _ => c * ε / 2) fun _ => by positivity
  obtain ⟨g, q⟩ := h.exists_funSys
  obtain ⟨g', q'⟩ := h'.exists_funSys
  have b' := pt.fixed b (rank_sysAt _ (by simp))
  have v := w.even.rational
  have := precedes_of_le (ε := c * ε) b (h.fixed y) (by simpa [← h.cl_cls y, eq, cls, Pi.smul_def] using le.smul c0.le) ((v.mul b).mul v) (h.fixed y) (by
    rw [Varieties.cls_mul (v.mul b) v, Varieties.cls_mul v b, Roofs.cls_box w]; module)
  rw [← q] at this
  have s : 0 < T.V.family.vol (T.V.family.cls W) := by rw [vol_box w]; positivity
  have d := divides_of_precedes (Y := fun _ => Z) g g' (Fun.point x) (fun _ => const_funPoint T' x) (fun Y => by rw [q, q']; exact funSys_funSys e Y)
    this w (by positivity) b z b'.over y v (half_lt_self s) (lt_max_of_lt_left one_pos) (le_max_right ..)
  have : T'.cls (Fun.sys x (sys ⊤ B)) ≼ T'.cls (g'.sys Z) := by rw [← proj_cls, ← proj_cls]; exact proj_le (d.numLe (half_pos s) (by positivity) b' (g'.family.rational y))
  simpa [q', ← h'.cl_cls y, eq', cls, c0.ne'] using this.smul (inv_pos.2 c0).le

theorem cls_point_le (e : x.comp f.toPoint = f'.toPoint) (p : T.Fixed X) (r : (Fun.sys x X).rank = X.rank) (le : T.cls X ≼ h.cl α) :
    T'.cls (Fun.sys x X) ≼ h'.cl α := by
  refine le_of_dot_le fun η n => Degree.le_of_small (fun ε => dot η (h'.cl α) + 9 * ε * (η.1 0 + η.1 1)) fun ε e0 => ?_
  obtain ⟨Y, Z, -, z, d⟩ := exists_near_sub (α + (fun _ => 5 * ε, 0)) e0
  have := (h.cls_point_le_cls h' (Y := Y) e (p.mul (h.fixed z)) (by simp [funSys_mul, funSys_funSys e, rank_funSys, r]) e0 (le_of_dot_le fun γ n => by
    have := dot_le_of_near n ((dist_cl h).trans_le d)
    simp [cls_mul p (h.fixed z), ← h.cl_cls z, show ∀ a, h.cl (a, 0) = (a, 0) by simp [cl]] at this ⊢
    linarith [le.dot n])).dot n
  rw [funSys_mul, funSys_funSys e, cls_mul ((isPoint_of_comp h h' e).fixed p r) (h'.fixed z), ← h'.cl_cls z] at this
  have near := dot_le_of_near n ((dist_cl h').trans_le (dist_comm (α + _) _ ▸ d))
  simp [show ∀ a, h'.cl (a, 0) = (a, 0) by simp [cl]] at this near
  linarith

theorem proj_point_le {X} (e : x.comp f.toPoint = f'.toPoint) (r : T.V.family.Rational X) (l : ∀ n, (X n).kernel ≤ (X n).source)
    (le : T.proj (T.V.family.cls X) ≼ h.cl α) : T'.proj (T'.V.family.cls fun n => Fun.sys x (X n)) ≼ h'.cl α := by
  obtain ⟨Y, c, l, t, -, eq, eq'⟩ := (isPoint_of_comp h h' e).exists_converges r fun n => rank_sysAt _ (l n)
  rw [eq] at le
  rw [eq']
  refine le_of_dot_le fun η n => n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Z z => le_of_forall_gt_imp_ge_of_dense fun v lt =>
    dot_proj_le_of_fixed (tendsto_fst_proj c) t z (Ultrafilter.frequently_iff_eventually.1 fun big => ?_)
  obtain ⟨ε, e0, lt⟩ := Degree.exists_small (fun ε => dot (T'.cls Z) (h'.cl (α + (fun _ => 4 * ε, 0)))) (b := v) (by simpa [← Pi.zero_def, ← Prod.zero_eq_mk])
  obtain ⟨m, m0, s, p, near⟩ := exists_mean c (c.term.and (t.and big)) e0
  have m0 : (0 : ℝ) < m := mod_cast m0
  have fixed i (_ : i ∈ Finset.univ) : T.Fixed (Y (s i)) := (p i).1
  have := (h.cls_point_le h' (α := (m : ℝ) • (α + (fun _ => 4 * ε, 0))) e (.prod fixed)
    (Finset.prod_induction _ (fun X => (Fun.sys x X).rank = X.rank) (by simp +contextual [funSys_mul]) (by simp) fun _ _ => l _) (le_of_dot_le fun γ n => by
      have := dot_le_of_near n ((dist_eq_norm ..).trans_le near)
      rw [dot_smul_right] at this
      rw [cls_prod fixed, map_smul, dot_smul_right, ← inv_mul_le_iff₀ m0]
      refine this.trans ?_
      simp [show ∀ a, h.cl (a, 0) = (a, 0) by simp [cl]]
      linarith [le.dot n])).dot (nef_cls Z)
  rw [funSys_eq, map_prod, cls_prod (X := fun i => sysAt _ _) fun i _ => (p i).2.1.1, dot_sum_right, map_smul, dot_smul_right] at this
  exact lt.not_ge (le_of_mul_le_mul_left (le_trans (by simp) ((Finset.sum_le_sum fun i _ => le_of_not_ge (p i).2.2).trans this)) m0)

theorem cl_le_iff : h.cl α ≼ h.cl β ↔ α ≼ β := by
  refine ⟨fun l => ⟨l.fst, fun n => by simpa using l.dot (h.nef n)⟩, fun l => ?_⟩
  exact ((refl S).cls_point_le h (x := f.toPoint) (α := β - α) rfl .one (by simp) (l.congr (by ext <;> simp))).congr (by simp)

theorem nef_of_dot {η : T.SystemClass₂} (n : Nef η) (e : ∀ β, dot η (h.cl β) = dot α β) : Nef α := by
  by_contra no
  obtain ⟨φ, u, lt, gt⟩ := geometric_hahn_banach_point_closed convex_nef isClosed_nef no
  obtain ⟨β, eq⟩ : ∃ β, ∀ γ, φ γ = dot γ β := by
    refine ⟨(![φ (![0, 1], 0), φ (![1, 0], 0)], (-1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ _).symm (φ ∘L .inr ..)), fun γ => ?_⟩
    nth_rw 1 [show γ = γ.1 0 • (![1, 0], 0) + γ.1 1 • (![0, 1], 0) + (0, γ.2) by simp [Prod.ext_iff, funext_iff]]
    simp only [map_add, map_smul]
    simp [dot, real_inner_smul_left, real_inner_comm _ γ.2]
    ring
  have u0 : u < 0 := by simpa using gt 0 Nef.zero
  have : 0 ≼ β := le_of_dot_le fun γ n => le_of_forall_nat_mul (s := -u) fun m => by simpa [eq] using (gt _ (n.smul m.cast_nonneg)).le
  exact (lt.trans u0).not_ge (by simpa [eq, e] using (h.cl_le_iff.2 this).dot n)

theorem exists_nef {a η} (n : Nef ((a, η) : T.SystemClass₂)) : ∃ η', Nef ((a, η') : S.SystemClass₂) ∧ ∀ D, ‖D - η'‖ ≤ ‖h.prim D - η‖ := by
  obtain ⟨η', e⟩ : ∃ η', ∀ D, ⟪η', D⟫ = ⟪η, h.prim D⟫ := ⟨_, fun D => h.prim.toContinuousLinearMap.adjoint_inner_left D η⟩
  refine ⟨η', h.nef_of_dot n fun β => by simp [dot, e], fun D => ?_⟩
  have := real_inner_le_norm (h.prim D - η) (h.prim (D - η'))
  rw [inner_sub_left, ← e, h.prim.inner_map_map, ← inner_sub_left, real_inner_self_eq_norm_sq, h.prim.norm_map] at this
  nlinarith [norm_nonneg (h.prim D - η)]

theorem nef_iff : Nef (h.cl α) ↔ Nef α := ⟨fun n => h.nef_of_dot n (h.dot_cl α), h.nef⟩

theorem isTrue_iff {D : S.Prim} : IsTrue (h.prim D) ↔ IsTrue D := by simp [IsTrue, ← h.nef_iff, cl]

end Surf.IsChange
end RankTwoForms
