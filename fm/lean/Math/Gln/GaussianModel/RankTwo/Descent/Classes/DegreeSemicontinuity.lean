import Gln.GaussianModel.RankTwo.Descent.Classes.Projection
import Gln.GaussianModel.RankTwo.Descent.Classes.LongCutBound

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Surf
variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {S : Surf E} {T : Surf k} {T' : Surf k'}
  {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {x : Point k k'} {X Y : ℕ → Sys (Fun k)} {Z : Sys (Fun k)} {α : S.SystemClass₂} {a : Fin 2 → ℝ} {v : ℝ}

namespace Descent

theorem const_funPoint (T' : Surf k') (x : Point k k') {K : (Fun k).Sub Unit} (c : T.V.const K) : T'.V.const (Fun.point x K) := by
  rw [const_eq] at c ⊢
  obtain ⟨K, -, rfl⟩ := c
  exact ⟨x K, trivial, (funPoint_const ..).symm⟩

theorem rational_of_fixed {d : ℕ → Fin 2 → ℝ} (t : Tendsto d (hyperfilter ℕ) (𝓝 a)) (h : ∀ᶠ n in hyperfilter ℕ, T.Fixed (X n) ∧ (T.cls (X n)).1 ≤ d n) :
    T.V.family.Rational X ∧ (∀ i, T.V.family.deg X i ≤ a i) ∧
      ∀ v, (∀ᶠ n in hyperfilter ℕ, dot (T.cls (X n)) (T.cls (X n)) ≤ v) → T.V.family.dot (T.V.family.cls X) (T.V.family.cls X) ≤ v := by
  obtain ⟨r, le, vol⟩ := Varieties.Over.rational_of_terms (𝓕 := T.V.family) (X := X) (a := a) (h.mono fun _ h => h.1.isOver) (h.mono fun _ h => h.1) fun i c l => by
    filter_upwards [h, (tendsto_pi_nhds.1 t i).eventually_le_const l] with n h l using (h.1.cls_fst i).ge.trans ((h.2 i).trans (l.trans (mul_one c).ge))
  refine ⟨r, le, fun v h => ?_⟩
  have := vol (v / 2) (h.mono fun n h => show T.V.family.vol (T.V.family.cls _) ≤ _ by rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls]; simp; linarith)
  linarith [Varieties.vol_eq_dot (T.V.family.cls X)]

theorem dot_proj_le_of_fixed {d : ℕ → Fin 2 → ℝ} (t : Tendsto d (hyperfilter ℕ) (𝓝 a)) (h : ∀ᶠ n in hyperfilter ℕ, T.Fixed (X n) ∧ (T.cls (X n)).1 ≤ d n)
    (z : T.Fixed Z) (l : ∀ᶠ n in hyperfilter ℕ, dot (T.cls Z) (T.cls (X n)) ≤ v) : dot (T.cls Z) (T.proj (T.V.family.cls X)) ≤ v := by
  refine le_of_forall_nat_mul (s := a 0 * a 1 + 1) fun m => ?_
  have u := tendsto_pi_nhds.1 t
  have := (rational_of_fixed (T := T) (X := (fun _ => Z) ^ m * X) (t.const_add (T.cls (Z ^ m)).1)
    (h.mono fun n h => ⟨(z.pow m).mul h.1, by simpa [cls_mul (z.pow m) h.1] using h.2⟩)).2.2 (m ^ 2 * dot (T.cls Z) (T.cls Z) + 2 * (m * v + (a 0 * a 1 + 1))) (by
      filter_upwards [h, l, ((u 0).mul (u 1)).eventually_le_const (lt_add_one _)] with n h l b
      have p := (nef_cls (S := T) (X n)).fst_nonneg
      simp only [Pi.mul_apply, Pi.pow_apply, cls_mul (z.pow m) h.1, cls_pow z, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm _ (T.cls Z)]
      linarith [dot_self (T.cls (X n)), sq_nonneg ‖(T.cls (X n)).2‖, mul_le_mul (h.2 0) (h.2 1) (p 1) ((p 0).trans (h.2 0)), mul_le_mul_of_nonneg_left l m.cast_nonneg])
  rw [Varieties.cls_mul (Varieties.Rational.pow z m) (rational_of_fixed t h).1, Varieties.cls_pow z] at this
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_cls, dot_cls_proj, ← Varieties.dot_apply,
    Varieties.dot_comm (T.V.family.cls X)] at this ⊢
  linarith [(Varieties.Nef.cls (𝓕 := T.V.family) X).dot_nonneg (.cls X)]

theorem rank_funSys (f : SitedFieldEmbedding E k) (X : Sys (Fun E)) : (Fun.sys f.toPoint X).rank = X.rank := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [map_toPPoint_sys, funPoint_toPoint, Sys.rank_sys, Emb.excess_hom_eq]

end Descent

namespace Surf.IsPoint
variable (h : T.IsPoint T' x)
include h

theorem «over» (o : T.V.family.Over X) (l : ∀ n, (Fun.sys x (X n)).rank = (X n).rank) : T'.V.family.Over fun n => Fun.sys x (X n) :=
  Eventually.mono o fun n o => Sys.over_sys.2 ⟨const_funPoint (T := T) T' x o.source, h.field o.kernel, o.pos.trans_eq ((l n).symm.trans (Sys.rank_sys ..))⟩

theorem exists_converges (r : T.V.family.Rational X) (l : ∀ n, (Fun.sys x (X n)).rank = (X n).rank) : ∃ Y, T.V.family.Converges Y ∧
    (∀ n, (Fun.sys x (Y n)).rank = (Y n).rank) ∧ (∀ᶠ n in hyperfilter ℕ, T'.Fixed (Fun.sys x (Y n)) ∧ (T'.cls (Fun.sys x (Y n))).1 ≤ (T.cls (Y n)).1) ∧
    T'.V.family.Rational (fun n => Fun.sys x (X n)) ∧ T.V.family.cls X = T.V.family.cls Y ∧
    T'.V.family.cls (fun n => Fun.sys x (X n)) = T'.V.family.cls fun n => Fun.sys x (Y n) := by
  obtain ⟨Y, m, c⟩ := exists_moves r
  have e n := rank_sysAt (Fun.point x) (m.le n)
  have t := c.term.mono fun n y => And.intro (h.fixed y (e n)) (h.degrees_le y (e n))
  have y := (rational_of_fixed (tendsto_fst_proj c) t).1
  exact ⟨Y, c, e, t, (m.map _ l).rational (h.over r.over l) y, m.cls_eq r.over c.rational, (m.map _ l).cls_eq (h.over r.over l) y⟩

theorem falls (r : T.V.family.Rational X) (l : ∀ n, (Fun.sys x (X n)).rank = (X n).rank) :
    letI X' := fun n => Fun.sys x (X n)
    T'.V.family.Rational X' ∧ (∀ i, T'.V.family.deg X' i ≤ T.V.family.deg X i) ∧
      T'.V.family.dot (T'.V.family.cls X') (T'.V.family.cls X') ≤ T.V.family.dot (T.V.family.cls X) (T.V.family.cls X) := by
  obtain ⟨Y, c, l, t, r', e, e'⟩ := h.exists_converges r l
  obtain ⟨y, d, vol⟩ := rational_of_fixed (tendsto_fst_proj c) t
  refine ⟨r', fun i => ?_, ?_⟩
  · rw [← Varieties.degree_cls r, ← Varieties.degree_cls r', e, e', Varieties.degree_cls y]
    exact d i
  rw [e, e']
  refine le_of_forall_gt_imp_ge_of_dense fun v lt => vol v ?_
  filter_upwards [c.term, (c.tendsto_dot c).eventually_le_const lt] with n y le
  have := h.sq_le (α := Unit) (a := 0) (c := 1) (fun _ => y) (fun _ => l n) zero_le_one le_rfl
  rw [Variety.family_unit, one_pow, div_one, Varieties.dot_apply] at le
  exact le_trans (by simpa using this) ((dot_cls ..).trans_le le)

theorem rational (r : T.V.family.Rational X) (l : ∀ n, (X n).kernel ≤ (X n).source) : T'.V.family.Rational fun n => Fun.sys x (X n) :=
  (h.falls r fun n => rank_sysAt _ (l n)).1

theorem deg_le (r : T.V.family.Rational X) (l : ∀ n, (X n).kernel ≤ (X n).source) (i) : T'.V.family.deg (fun n => Fun.sys x (X n)) i ≤ T.V.family.deg X i :=
  (h.falls r fun n => rank_sysAt _ (l n)).2.1 i

theorem dot_self_le_of_rank {J : Type} [Fintype J] {X : J → ℕ → Sys (Fun k)} (c : J → ℕ) (r : ∀ j, T.V.family.Rational (X j))
    (l : ∀ j n, (Fun.sys x (X j n)).rank = (X j n).rank) :
    letI ξ := ∑ j, (c j : ℝ) • T.V.family.cls (X j)
    letI ξ' := ∑ j, (c j : ℝ) • T'.V.family.cls fun n => Fun.sys x (X j n)
    T'.V.family.dot ξ' ξ' ≤ T.V.family.dot ξ ξ := by
  let M : AddSubmonoid (T.V.family.Cl × T'.V.family.Cl) := {
    carrier := {p | ∃ X, T.V.family.Rational X ∧ (∀ n, (Fun.sys x (X n)).rank = (X n).rank) ∧ T.V.family.cls X = p.1 ∧ T'.V.family.cls (fun n => Fun.sys x (X n)) = p.2}
    zero_mem' := ⟨1, .one, by simp, Varieties.cls_one, by simpa [Pi.one_def] using Varieties.cls_one⟩
    add_mem' := fun ⟨X, r, l, a, b⟩ ⟨Y, s, m, c, d⟩ => ⟨X * Y, r.mul s, by simp [funSys_mul, l, m], by simp [Varieties.cls_mul r s, a, c], by
      rw [Prod.snd_add, ← b, ← d, ← Varieties.cls_mul (h.falls r l).1 (h.falls s m).1]; simp [funSys_mul, Pi.mul_def]⟩ }
  obtain ⟨Y, r, l, a, b⟩ := M.sum_mem (t := .univ) fun j _ => M.nsmul_mem (x := (T.V.family.cls (X j), T'.V.family.cls fun n => Fun.sys x (X j n))) ⟨X j, r j, l j, rfl, rfl⟩ (c j)
  simpa only [a, b, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Nat.cast_smul_eq_nsmul] using (h.falls r l).2.2

theorem dot_self_le {J : Type} [Fintype J] {X : J → ℕ → Sys (Fun k)} {c : J → ℝ} (r : ∀ j, T.V.family.Rational (X j))
    (l : ∀ j n, (X j n).kernel ≤ (X j n).source) (p : 0 ≤ c) :
    letI ξ := ∑ j, c j • T.V.family.cls (X j)
    letI ξ' := ∑ j, c j • T'.V.family.cls fun n => Fun.sys x (X j n)
    T'.V.family.dot ξ' ξ' ≤ T.V.family.dot ξ ξ := by
  have t {H : Type} [SeminormedAddCommGroup H] [NormedSpace ℝ H] (v : J → H) : Tendsto (fun m : ℝ => m⁻¹ • ∑ j, (⌊c j * m⌋₊ : ℝ) • v j) atTop (𝓝 (∑ j, c j • v j)) := by
    simpa only [Finset.smul_sum, smul_smul, inv_mul_eq_div] using tendsto_finsetSum _ fun j _ => (tendsto_nat_floor_mul_div_atTop (p j)).smul_const (v j)
  refine le_of_tendsto_of_tendsto' ((t _).dot_cl (t _)) ((t _).dot_cl (t _)) fun m => ?_
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  exact mul_le_mul_of_nonneg_left (h.dot_self_le_of_rank _ r fun j n => rank_sysAt _ (l j n)) (mul_self_nonneg _)

theorem dot_le_of_rank (r : T.V.family.Rational X) (l : ∀ n, (Fun.sys x (X n)).rank = (X n).rank) (s : T.V.family.Rational Y)
    (m : ∀ n, (Fun.sys x (Y n)).rank = (Y n).rank) (v : T.V.family.vol (T.V.family.cls Y) ≤ T'.V.family.vol (T'.V.family.cls fun n => Fun.sys x (Y n))) :
    T'.V.family.dot (T'.V.family.cls fun n => Fun.sys x (Y n)) (T'.V.family.cls fun n => Fun.sys x (X n)) ≤ T.V.family.dot (T.V.family.cls Y) (T.V.family.cls X) := by
  refine le_of_forall_nat_mul (s := T.V.family.vol (T.V.family.cls X)) fun n => ?_
  have := h.dot_self_le_of_rank (X := ![X, Y]) ![1, n] (Fin.forall_fin_two.2 ⟨r, s⟩) (Fin.forall_fin_two.2 ⟨l, m⟩)
  simp [Varieties.dot_comm (T.V.family.cls X), Varieties.dot_comm (T'.V.family.cls fun n => Fun.sys x (X n))] at this
  simp only [Varieties.vol_eq_dot] at v ⊢
  have p := Varieties.Nef.cls (𝓕 := T'.V.family) fun n => Fun.sys x (X n)
  linarith [p.dot_nonneg p, mul_le_mul_of_nonneg_left v (sq_nonneg (n : ℝ))]

theorem dot_le (r : T.V.family.Rational X) (l : ∀ n, (X n).kernel ≤ (X n).source) (s : T.V.family.Rational Y)
    (m : ∀ n, (Y n).kernel ≤ (Y n).source) (v : T.V.family.vol (T.V.family.cls Y) ≤ T'.V.family.vol (T'.V.family.cls fun n => Fun.sys x (Y n))) :
    T'.V.family.dot (T'.V.family.cls fun n => Fun.sys x (Y n)) (T'.V.family.cls fun n => Fun.sys x (X n)) ≤ T.V.family.dot (T.V.family.cls Y) (T.V.family.cls X) :=
  h.dot_le_of_rank r (fun n => rank_sysAt _ (l n)) s (fun n => rank_sysAt _ (m n)) v

end Surf.IsPoint

theorem Descent.isPoint_of_comp (h : S.IsChange T f) (h' : S.IsChange T' f') (e : x.comp f.toPoint = f'.toPoint) : T.IsPoint T' x := ⟨E, _, ‹_›, S, f, f', h, h', e⟩

theorem Surf.IsChange.dot_proj_point (h : S.IsChange T f) (h' : S.IsChange T' f') (e : x.comp f.toPoint = f'.toPoint) (r : T.V.family.Rational X)
    (l : ∀ n, (X n).kernel ≤ (X n).source) (n : Nef α) :
    dot (h'.cl α) (T'.proj (T'.V.family.cls fun n => Fun.sys x (X n))) ≤ dot (h.cl α) (T.proj (T.V.family.cls X)) := by
  refine n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  have v := (h.dot_cl (S.cls Y) (S.cls Y)).trans (h'.dot_cl ..).symm
  simp only [h.cl_cls y, h'.cl_cls y, dot_cls_proj, dot_cls, ← Varieties.dot_apply] at v ⊢
  simpa only [funSys_funSys e] using (isPoint_of_comp h h' e).dot_le_of_rank r (fun n => rank_sysAt _ (l n)) (h.fixed y)
    (fun _ => by rw [funSys_funSys e, rank_funSys, rank_funSys]) (by simp only [funSys_funSys e, Varieties.vol_eq_dot, v, le_rfl])

end RankTwoForms
