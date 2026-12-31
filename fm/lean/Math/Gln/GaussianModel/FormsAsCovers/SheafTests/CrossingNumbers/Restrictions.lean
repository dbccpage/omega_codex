import Gln.GaussianModel.FormsAsCovers.SheafTests.DegreeNorms
import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchFarTest
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.LogConeClassAdditivity

noncomputable section
namespace FormsAsCovers.Tests
variable {P : Type} {T : Sheaves P} {Q : T.Ob → Prop} {A B C M : T.Ob} {t s : T.Ob → ℝ} {u v z D D' : P → ℝ} {R c : ℝ}

namespace Sheaves

theorem pow_pred_mem_triv (d : u ∈ T.Div) : (1 - T.shift u) ^ (2 * T.C - 1) ∈ T.triv := by
  obtain ⟨v, a, b⟩ := mem_span_cone.1 d
  have e := shift_add d (neg_mem (mem_div b))
  rw [show u + -(v + u) = -v by ring] at e
  rw [show 1 - T.shift u = (1 - T.shift (-v)) + -T.shift u * (1 - T.shift (-(v + u))) by rw [e]; ring]
  refine Ideal.add_pow_mem_of_pow_mem_of_le (m := T.C) (n := T.C) _ (Ideal.subset_span ⟨v, a, rfl⟩) ?_ (by omega)
  rw [mul_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v + u, b, rfl⟩)

theorem IsThick.todd_add (q : T.IsThick Q) (h : T.Additive Q t) (d : D ∈ T.Div) (d' : D' ∈ T.Div) (a : Q A) (b : Q B)
    (e : T.Ext (T.twist (-D') A) C B) (e' : T.Ext (T.twist (-D) B) C A) :
    T.act (T.todd (D + D')) t C = T.act (T.todd D) t A + T.act (T.todd D') t B := by
  let f (M) : T.Ring →+ ℝ := .mk' (T.act · t M) (by simp)
  have c := q.ext₂ e (q.twist _ a) b
  have z {M D} (m : Q M) (d : D ∈ T.Div) (c) : f M (c * (1 - T.shift (-D)) ^ (2 * T.C - 1)) = 0 :=
    q.act_triv (Ideal.mul_mem_left _ _ (pow_pred_mem_triv (neg_mem d))) h m
  have s {A B D} (a : Q A) (b : Q B) (d : D ∈ T.Div) (e : T.Ext (T.twist (-D) A) C B) (x) : f C x = f A (x * (1 - (1 - T.shift (-D)))) + f B x := by
    simpa [f, mul_comm x, act_shift (neg_mem d)] using q.additive_act h x e (q.twist _ a) c b
  have k : 1 - T.shift (-(D + D')) = 1 - T.shift (-D) + (1 - T.shift (-D')) - (1 - T.shift (-D)) * (1 - T.shift (-D')) := by
    rw [neg_add, shift_add (neg_mem d) (neg_mem d')]; ring
  rw [todd, k]
  exact log_add_cones (by have := T.one_le; omega) (s a b d' e) (s b a d e') (z a d) (z b d') (k ▸ z c (add_mem d d'))

variable (T D) in
def res : Module.End ℝ (T.Ob → ℝ) := .funLeft ℝ ℝ (T.cone D) * T.act (T.todd D)

theorem res_apply : T.res D t M = T.act (T.todd D) t (T.cone D M) := rfl

theorem act_comp_cone (e : T.Eff D) (x) : T.act x (fun M => t (T.cone D M)) M = T.act x t (T.cone D M) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp [a, b]
  | single u c => simp [T.cone_twist e u.2]

theorem act_res_apply (e : T.Eff D) (x) : T.act x (T.res D t) M = T.act (x * T.todd D) t (T.cone D M) := by
  rw [map_mul]; exact act_comp_cone e x

theorem res_act (e : T.Eff D) (x) : T.res D (T.act x t) = T.act x (T.res D t) := by
  ext M; rw [act_res_apply e, mul_comm, map_mul]; rfl

theorem res_op (e : T.Eff D) (ζ) : T.res D (T.op ζ t) = T.op ζ (T.res D t) := res_act e _

theorem res_comm (e : T.Eff D) (e' : T.Eff D') : T.res D (T.res D' t) = T.res D' (T.res D t) := by
  ext M; rw [res_apply, res_apply, act_res_apply e, act_res_apply e', mul_comm, T.cone_comm e e']

theorem mass_cone_le (e : T.Eff D) (l : 1 ≤ R) (d : T.Dom R D) (M) : T.mass (T.cone D M) ≤ T.price R * T.mass M := by
  obtain ⟨A, x, m, -⟩ := T.rotate (T.ext_cone e M)
  have : 1 + T.cost R ≤ T.price R := by nlinarith [cost_price_sheavesConstant_sq_le_normConstant (T := T) l, cost_two_le_sheavesConstant (T := T) l]
  nlinarith [T.mass_ext x, d.neg.mass_le l M, T.mass_nonneg M]

namespace IsThick
variable (q : T.IsThick Q) (e : T.Eff D)
include q e

theorem res_eq_op (h : T.Additive Q t) (m : Q M) : T.res D t M = T.op (.X D) t M := by
  rw [op_X, log, map_mul]; exact (q.act_cone (q.additive_act h _) e m).symm

theorem res_congr (h : ∀ N, Q N → T.LiesOn D N → t N = s N) (m : Q M) : T.res D t M = T.res D s M :=
  (q.and (thick_liesOn D)).act_congr (fun N n => h N n.1 n.2) _ ⟨q.cone e m, liesOn_cone e M⟩

theorem additive_res (h : T.Additive (fun N => Q N ∧ T.LiesOn D N) t) : T.Additive Q (T.res D t) := fun _ _ _ x a b c =>
  (q.and (thick_liesOn D)).additive_act h _ (T.cone_ext e x) ⟨q.cone e a, liesOn_cone e _⟩ ⟨q.cone e b, liesOn_cone e _⟩ ⟨q.cone e c, liesOn_cone e _⟩

theorem isTest_res (h : T.IsTest (fun N => Q N ∧ T.LiesOn D N) c t) (l : 1 ≤ R) (d : T.Dom R D) : T.IsTest Q (T.price R ^ 2 * c) (T.res D t) := by
  have k := (normLE_todd_log l d).1 (q.and (thick_liesOn D)) h
  refine ⟨q.additive_res e h.additive, mul_nonneg (sq_nonneg _) h.nonneg, fun {M} m => (k.le ⟨q.cone e m, liesOn_cone e M⟩).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left (mass_cone_le e l d M) k.nonneg]

theorem exists_res (h : T.IsTest (fun N => Q N ∧ T.LiesOn D N) c t) : ∃ a, T.IsTest Q a (T.res D t) :=
  let ⟨_, l, d⟩ := exists_dom e.1; ⟨_, q.isTest_res e h l d⟩

theorem res_add (e' : T.Eff D') (h : T.Additive (fun N => Q N ∧ T.LiesOn (D + D') N) t) (m : Q M) :
    T.res (D + D') t M = T.res D t M + T.res D' t M :=
  (q.and (thick_liesOn _)).todd_add h e.1 e'.1 ⟨q.cone e m, (liesOn_cone e M).mono fun p _ => le_add_of_nonneg_right (e'.2 p)⟩
    ⟨q.cone e' m, (liesOn_cone e' M).mono fun p _ => le_add_of_nonneg_left (e.2 p)⟩ (T.cone_add e e' M) (add_comm D D' ▸ T.cone_add e' e M)

end IsThick

variable (T) in
structure Formal (z : P → ℝ) where
  cone : (P → ℝ) → T.Ob
  liesOn {D : P → ℝ} : T.Eff D → Below D z → T.LiesOn D (cone D)
  add {D D' : P → ℝ} : T.Eff D → T.Eff D' → Below D z → Below D' z → T.Ext (T.twist (-D') (cone D)) (cone (D + D')) (cone D')
  comm {D D' : P → ℝ} : T.Eff D → T.Eff D' → Below D z → Below D' z → T.cone D (cone D') = T.cone D' (cone D)

variable (T) in
def formal (z : P → ℝ) (M : T.Ob) : T.Formal z :=
  ⟨(T.cone · M), fun e _ => liesOn_cone e M, fun e e' _ _ => T.cone_add e e' M, fun e e' _ _ => T.cone_comm e e' M⟩

namespace Formal
variable (F : T.Formal z)

def In (Q : T.Ob → Prop) : Prop := ∀ ⦃D⦄, T.Eff D → Below D z → Q (F.cone D)

def res (D : P → ℝ) : (T.Ob → ℝ) →ₗ[ℝ] ℝ := .proj (F.cone D) ∘ₗ T.act (T.todd D)

theorem res_apply : F.res D t = T.act (T.todd D) t (F.cone D) := rfl

def twist (u : T.Div) : T.Formal z where
  cone D := T.twist u (F.cone D)
  liesOn e b := (thick_liesOn _).twist _ (F.liesOn e b)
  add e e' b b' := by
    rw [← T.twist_add (neg_mem e'.1) u.2, add_comm, T.twist_add u.2 (neg_mem e'.1)]; exact T.ext_twist _ (F.add e e' b b')
  comm e e' b b' := by rw [T.cone_twist e u.2, T.cone_twist e' u.2, F.comm e e' b b']

def restrict (h : T.Eff u) : T.Formal z where
  cone D := T.cone u (F.cone D)
  liesOn e b := (thick_liesOn _).cone h (F.liesOn e b)
  add e e' b b' := T.cone_twist h (neg_mem e'.1) _ ▸ T.cone_ext h (F.add e e' b b')
  comm e e' b b' := by rw [T.cone_comm e h, T.cone_comm e' h, F.comm e e' b b']

theorem res_res (e : T.Eff D) (e' : T.Eff D') (b : Below D z) (b' : Below D' z) : F.res D (T.res D' t) = F.res D' (T.res D t) := by
  rw [res_apply, res_apply, act_res_apply e, act_res_apply e', mul_comm, F.comm e e' b b']

variable {F} (f : F.In Q) (q : T.IsThick Q)
include f q

theorem In.res_congr (e : T.Eff D) (b : Below D z) (h : ∀ N, Q N → T.LiesOn D N → t N = s N) : F.res D t = F.res D s :=
  (q.and (thick_liesOn D)).act_congr (fun N n => h N n.1 n.2) _ ⟨f e b, F.liesOn e b⟩

theorem In.res_add (h : T.Additive Q t) (e : T.Eff D) (e' : T.Eff D') (b : Below D z) (b' : Below D' z) :
    F.res (D + D') t = F.res D t + F.res D' t :=
  q.todd_add h e.1 e'.1 (f e b) (f e' b') (F.add e e' b b') (add_comm D D' ▸ F.add e' e b' b)

theorem In.res_X (h : T.Additive Q t) (e : T.Eff D) (e' : T.Eff D') (b : Below D z) (b' : Below D' z) :
    F.res D (T.op (.X D') t) = F.res D' (T.op (.X D) t) := by
  rw [← f.res_congr q e b fun _ m _ => q.res_eq_op e' h m, ← f.res_congr q e' b' fun _ m _ => q.res_eq_op e h m, F.res_res e e' b b']

end Formal
end Sheaves
end FormsAsCovers.Tests
