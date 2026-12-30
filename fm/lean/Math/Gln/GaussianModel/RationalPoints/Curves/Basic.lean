import Gln.GaussianModel.RationalPoints.Statement.Theorems
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Defs
import Gln.GaussianModel.RationalPoints.Curves.HeightPreservingCopies
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Points.CurveOf
open Filter Topology Integers Galois
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (C : CurveOf k N)
  {ι : Type} [Finite ι] {X : L.Sub ι} {Y : C.L'.Sub ι}

theorem neutral_swaps : (Neutral : Class C.L').HasSwaps := fun g R c f _ _ X ε p =>
  let ⟨θ, G, Y, m, h⟩ := C.swaps g R c f X ε p; ⟨θ, G, Y, C.c.C.neutral m, h⟩

section
variable [Scalars k L]

instance : Scalars k C.L' := ⟨fun a => let ⟨_, g, n, o⟩ := Scalars.graph (L := L) a; ⟨_, C.scalars a g, C.φ.neutral_iff.2 n, C.φ.on_iff.2 o⟩⟩
instance : C.φ.KeepsScalars k := C.φ.toHom.keepsScalars_iff.2 C.scalars
instance : C.c.Equipped k := { mem a := by simpa using C.const (Neutral.scalar a), swaps := C.swaps }

theorem eventually_scalar (a : k) : ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, c.dom (scalar C.L' a) ∧ c (scalar C.L' a) = scalar L a :=
  (C.φ.exact_dom _).and (by simpa using C.φ.exact_fix (scalar L a))

end

theorem field_A (z) : N.field (C.A z) := C.field ▸ fieldOf_self C.A z

theorem alg (h : N.field X) : C.c.Alg (C.φ X) :=
  (fieldOf_le (F := .preimage C.φ.toFieldEmbedding ⟨C.c.Alg, C.c.closed_alg, fun _ _ => C.c.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => C.c.alg_of_const (C.const n), fun z => by have := C.c.alg_code z; rwa [C.code] at this⟩ (C.field.ge h)

theorem tr_φ (h : N.field X) (u) : C.c.tr u (C.φ X) = C.φ (N.act u X) := by
  let T : PartialFieldEmb ⟨C.c.Alg, C.c.closed_alg, fun _ _ => C.c.alg_perm.2⟩ C.L' := ⟨C.c.tr u, fun _ _ _ => C.c.tr_perm ..⟩
  exact fieldOf_ext (T.comp (C.φ.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => C.alg) (C.φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) C.field.le C.field.le
    (fun n => (C.c.tr_const (C.const n)).trans (congrArg (C.φ ·) (N.act.const u n)).symm)
    (fun z => show C.c.tr u (C.φ _) = C.φ _ by rw [C.act_A, ← C.code, ← C.code, Curve.tr_code]) (C.field.ge h)

instance [Large L] : C.φ.exactCopies.NeBot := C.φ.neBot_exactCopies C.keeps C.neutral_swaps
instance [Large L] : C.φ.copies.NeBot := .mono inferInstance C.φ.exactCopies_le

theorem alg_le_above : C.c.Alg ≤ C.φ.above N.field.toClass :=
  C.c.alg_le (C.φ.closed_above N.field.closed) (fun _ _ _ h => C.φ.neutral_le_above N.act.constants_le (C.c.C.neutral h))
    fun g z => by rw [C.code, ← C.φ.map_perm]; exact C.φ.above_self (N.field.perm_mem g (C.field_A z))

theorem eventually_field (h : C.c.Alg Y) : ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, N.field (c Y) := C.φ.exactCopies_le (C.alg_le_above h)

private theorem good (h : C.c.Alg Y) : ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, c.dom Y ∧ (∀ u, c.dom (C.c.tr u Y)) ∧ N.field (c Y) :=
  (C.φ.exact_dom _).and (((C.φ.eventually_forall_dom (C.c.continuous_tr Y)).filter_mono C.φ.exactCopies_le).and (C.eventually_field h))

private theorem eventually_tr_one (h : C.c.Alg Y) (u) : ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, c (C.c.tr u Y) = N.act u (c Y) := by
  obtain ⟨X, x, l⟩ := Class.closure_iff_seq.1 h
  have key n : ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, c (C.c.tr u (X n)) = N.act u (c (X n)) := by
    refine Class.adjoin_induction (p := fun Y => ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, c (C.c.tr u Y) = N.act u (c Y)) (x n)
      (fun X k => ?_) (fun p => ?_) (fun X Y a b h k => ?_) (fun f X a h => ?_) fun f X a h => ?_
    · filter_upwards [C.φ.exact_dom X] with c d using by simp [k, N.act.const, c.neutral d (C.c.C.neutral k)]
    · rw [Curve.tr_perm, Curve.tr_code, C.code, C.code, ← C.φ.map_perm, ← C.φ.map_perm]
      filter_upwards [C.φ.exact_fix (perm p.1 (C.A (p.2 * u))), C.φ.exact_fix (perm p.1 (C.A p.2))] with c a b
      rw [a, b, PartialFieldEmb.map_perm _ _ (C.field_A _), C.act_A]
    all_goals replace a := C.c.alg_of_expr a
    · replace b := C.c.alg_of_expr b
      filter_upwards [h, k, C.good a, C.good b] with c h k s t using by simp [a, b, h, k, s, t]
    all_goals filter_upwards [h, C.good a] with c h s using by simp [a, h, s]
  have a n := C.c.alg_of_expr (x n)
  filter_upwards [eventually_countable_forall.2 fun n => (key n).and (C.good (a n)), C.good h] with c k s
  refine tendsto_nhds_unique ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.2.1 u) (s.2.1 u)).2 (((C.c.tr u).tendsto_iff (.of_forall a) h).2 l)) ?_
  simp only [fun n => (k n).1]
  exact ((N.act u).tendsto_iff (.of_forall fun n => (k n).2.2.2) s.2.2).2 ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.1) s.1).2 l)

theorem eventually_tr (h : C.c.Alg Y) :
    ∀ᶠ c : Copy C.L' L in C.φ.exactCopies, ∀ u, c.dom (C.c.tr u Y) ∧ c (C.c.tr u Y) = N.act u (c Y) := by
  obtain ⟨s, n, d⟩ := TopologicalSpace.exists_countable_dense Z
  filter_upwards [(eventually_countable_ball n).2 fun u _ => C.eventually_tr_one h u, C.good h] with c e g u
  exact ⟨g.2.1 u, d.induction e (isClosed_eq (c.emb.continuous g.2.1 (C.c.continuous_tr Y)) (N.act.continuous g.2.2)) u⟩

theorem alg_iff [Large L] : C.c.Alg (C.φ X) ↔ N.field X :=
  ⟨fun h => let ⟨_, m, e⟩ := ((C.eventually_field h).and (C.φ.exact_fix X)).exists; e ▸ m, C.alg⟩

end GaussianFoundations.Points.CurveOf
