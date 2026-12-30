import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Curve.Translation
import Gln.GaussianModel.Foundations.RiemannRoch.Basic
import Gln.GaussianModel.Foundations.CodesAndCurves.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Galois Places MeasureTheory

namespace Integers
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι] {X : L.Sub ι}

structure Realisation (N : Cover Θ Z) (L' : Lin) [World L'] [Sheaves L'] [Places L'] where
  ext : Ext L L'
  keeps : ext.Keeps
  swaps : (Neutral : Class L').HasSwaps
  curve : Curve L' Z
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → curve.C (ext X)
  alg {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → curve.Alg (ext X)
  code : ∃ A, N.field A ∧ ∀ z, curve.A z = ext (N.act z A)
  off (t) : On curve.σ.sitesᶜ (ext (Θ.A t))
  rich : ∃ b : Probe.Bounds .line, b.Lipschitz ∧ Probe.Rich b curve.C.toClass fun t => ext (Θ.A (Flow.line.pos t))
  generic (D : Class L') (G : Set (Equiv.Perm Site)) : D ≤ curve.C.toClass → D.IsCountable → G.Countable →
    ∃ Y, IsGeneric curve.C (fun t : Flow.line => ext (Θ.A (Flow.line.pos t))) D G Y ∧
      volume {v : L'.Place | ∃ s, ∀ t, val v (ext (Θ.A (Flow.line.pos t))) = val v (Y (t * s))} ≠ 0

class CoversAreCurves : Prop where
  fixed {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L'),
    ∀ {Z : Flow} (N : Cover Θ Z), ∃ R : Realisation N L', R.ext = φ

theorem CoversAreCurves.out [CoversAreCurves] [HasCopies L] (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L'), Nonempty (Realisation N L') :=
  let ⟨L', _, _, _, _, h⟩ := fixed Θ; ⟨L', _, _, _, (h N).nonempty⟩

class ThetaIsCurve : Prop where
  out {L : Lin} [World L] (Θ : Theta L) : (Neutral : Class L).HasSwaps →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (c : Curve L' .line), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
      (∀ t, c.A t = φ (Θ.A (Flow.line.pos t))) ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)

namespace Realisation
variable {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L')

def field : SubField L' := ⟨R.curve.Alg, R.curve.closed_alg, fun _ _ => R.curve.alg_perm.2⟩

theorem alg_le_above : R.curve.Alg ≤ R.ext.above N.field.toClass := by
  obtain ⟨A, m, e⟩ := R.code
  exact R.curve.alg_le (R.ext.closed_above N.field.closed) (fun _ _ _ h => R.ext.neutral_le_above N.act.constants_le (R.curve.C.neutral h))
    fun g z => by rw [e, ← R.ext.map_perm]; exact R.ext.above_self (N.field.perm_mem g (N.act.mem z m))

theorem eventually_tr {Y : L'.Sub ι} (h : R.curve.Alg Y) (u) : ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u Y) = N.act u (c Y) := by
  have good {ι : Type} [Finite ι] {Y : L'.Sub ι} (h : R.curve.Alg Y) :
      ∀ᶠ c : Copy L' L in R.ext.copies, c.dom Y ∧ c.dom (R.curve.tr u Y) ∧ N.field (c Y) :=
    (R.ext.eventually_dom _).and ((R.ext.eventually_dom _).and (R.alg_le_above h))
  obtain ⟨A, m, e⟩ := R.code
  obtain ⟨X, x, l⟩ := Class.closure_iff_seq.1 h
  have key n : ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u (X n)) = N.act u (c (X n)) := by
    refine Class.adjoin_induction (p := fun Y => ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u Y) = N.act u (c Y)) (x n)
      (fun X k => ?_) (fun p => ?_) (fun X Y a b h k => ?_) (fun f X a h => ?_) fun f X a h => ?_
    · filter_upwards [R.ext.eventually_dom X] with c d using by simp [k, c.neutral d (R.curve.C.neutral k)]
    · rw [Curve.tr_perm, Curve.tr_code, e, e, ← R.ext.map_perm, ← R.ext.map_perm]
      filter_upwards [R.ext.eventually_fix (perm p.1 (N.act (p.2 * u) A)), R.ext.eventually_fix (perm p.1 (N.act p.2 A))] with c a b
      rw [a, b, PartialFieldEmb.map_perm _ _ (N.act.mem _ m), N.act.apply_apply _ _ m]
    all_goals replace a := R.curve.alg_of_expr a
    · replace b := R.curve.alg_of_expr b
      filter_upwards [h, k, good a, good b] with c h k s t using by simp [a, b, h, k, s, t]
    all_goals filter_upwards [h, good a] with c h s using by simp [a, h, s]
  have a n := R.curve.alg_of_expr (x n)
  filter_upwards [eventually_countable_forall.2 fun n => (key n).and (good (a n)), good h] with c k s
  refine tendsto_nhds_unique ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.2.1) s.2.1).2 (((R.curve.tr u).tendsto_iff (.of_forall a) h).2 l)) ?_
  simp only [fun n => (k n).1]
  exact ((N.act u).tendsto_iff (.of_forall fun n => (k n).2.2.2) s.2.2).2 ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.1) s.1).2 l)

variable [HasCopies L]

theorem tr_ext (h : N.field X) (u) : R.curve.tr u (R.ext X) = R.ext (N.act u X) := by
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨c, a, b, e, d, d'⟩ := ((R.eventually_tr (R.alg h) u).and ((R.ext.eventually_fix X).and ((R.ext.eventually_fix (N.act u X)).and
    ((R.ext.eventually_dom (R.curve.tr u (R.ext X))).and (R.ext.eventually_dom (R.ext (N.act u X))))))).exists
  rw [← c.emb.eq_iff d d', a, b, e]

theorem alg_theta (t) : R.curve.Alg (R.ext (Θ.A t)) := R.alg (N.le (Θ.mem t))
theorem tr_theta (u t) : R.curve.tr u (R.ext (Θ.A t)) = R.ext (Θ.A (t + Z.pos u)) := by rw [R.tr_ext (N.le (Θ.mem t)), N.act_theta]

end Realisation

theorem Above.injective_theta (N : Above Θ Z) : Function.Injective Θ.A := by
  refine Function.Injective.of_lt_imp_ne fun s t l e => ?_
  have per : Function.Periodic Θ.A (t - s) := fun x => by
    have := congrArg (N.act (Z.real (x - s)) ·) e
    simp only [N.act_theta, Z.pos_real] at this
    convert this.symm using 2 <;> ring
  obtain ⟨C, h⟩ := Θ.ht_le
  obtain ⟨a, b, ne⟩ := Θ.exists_ne
  have lim : Tendsto (fun n : ℕ => C * Real.exp (a - n * (t - s))) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_left _ a (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l))))).const_mul C
  have n : Neutral (Θ.A a) := neutral_iff_le.2 ⟨(h a).1, mul_zero C ▸ ge_of_tendsto' lim fun n => per.sub_nat_mul_eq n ▸ (h _).2⟩
  exact ne (by simpa [n] using N.act_theta (Z.real (b - a)) a)

@[simps C A] def Realisation.base [HasCopies L] {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') : Curve L' .line where
  C := R.curve.C
  A t := R.ext (Θ.A (Flow.line.pos t))
  bdl t := R.ext.bdl_iff.2 (Θ.ht_le.choose_spec _).1
  continuous := R.ext.continuous.comp (Θ.uniformContinuous.continuous.comp Flow.line.continuous_pos)
  ht_le := Θ.ht_le.imp fun _ h t => (R.ext.ht_eq (h _).1).trans_le (h _).2
  injective _ _ e := Flow.line.ext (N.injective_theta (R.ext.eq_iff.1 e))
  rk_translate u n g z K k := by
    have a k := (R.curve.alg_perm (g := g k)).2 (R.alg_theta (Flow.line.pos (z k)))
    refine .trans ?_ (R.curve.rk_tr (Z.real (Flow.line.pos u)) _)
    rw [PHom.map_inf _ (R.curve.Alg.pi a) (R.curve.alg_of_const k), PHom.map_pi _ a]
    simp [R.tr_theta, k]
  σ := R.curve.σ.restrict fun _ => R.curve.reg_of_alg (R.alg_theta _)
  off _ := R.off _
  exists_generic := R.generic

end Integers
end GaussianFoundations
