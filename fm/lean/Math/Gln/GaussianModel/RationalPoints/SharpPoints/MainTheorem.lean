import Gln.GaussianModel.RationalPoints.SharpPoints.HeightSemicontinuity
import Gln.GaussianModel.RationalPoints.SharpPoints.Averaging
import Gln.GaussianModel.RationalPoints.Curves.Basic
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.Defs

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point Integers
open scoped InnerProductSpace
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {P Q : Point k L}

instance RationalPointsTheorem.hasScalars : N.field.toClass.HasScalars k := ⟨fun a => N.act.constants_le (Neutral.scalar a)⟩

instance RationalPointsTheorem.keepsScalars (z) : (N.act z).KeepsScalars k := PHom.keepsScalars_of_fixed _ Neutral N.act.constants_le fun _ => N.act.const z

theorem CurveOf.scalesHeights_act (C : CurveOf k N) (z) : ScalesHeights (N.act z).toPHom (Z.exp z) := by
  have h {X : L.Sub (Fin 4)} (m : N.field X) (b : Bdl X) := C.tr_φ m z ▸ C.c.bundle_translate_and_height (C.alg m) (C.φ.bdl_iff.2 b) z
  exact ⟨fun g _ => N.field.perm_mem g, fun g _ => (N.act z).map_perm g, fun m b => C.φ.bdl_iff.1 (h m b).1,
    fun m b => by rw [← C.φ.ht_eq b, ← (h m b).2, C.φ.ht_eq (C.φ.bdl_iff.1 (h m b).1)]⟩

variable [Ground k]

theorem rational_copy (p : P ∈ rational k N) (g) : P.copy g ∈ rational k N := over_iff.2 (by simpa using ⟨p.mem _, p.bdl⟩)

namespace CurveOf
variable (C : CurveOf k N)
include C

theorem rational_act (p : P ∈ rational k N) (z) : P.push (N.act z).toPHom ∈ rational k N :=
  over_iff.2 ⟨push_apply (E := line) (N.act z).toPHom (p.mem _) ▸ N.act.mem z (p.mem _), (C.scalesHeights_act z).bundle_push_line (p.mem _) p.bdl⟩

theorem nonempty_H1 : Nonempty (H1 k N (spanned fun P : rational k N => P.1.cls)) := by
  let u (P : rational k N) := P.1.cls
  have d := C.scalesHeights_act
  obtain ⟨R, h⟩ := exists_rep_of_spanning_family (dense_toSpanned u) (fun z P => ⟨_, C.rational_act P.2 z⟩)
    (fun z P Q => (inner_cls (C.rational_act P.2 z).bdl (C.rational_act Q.2 z).bdl).trans
      (((d z).pairing (P.2.mem _) P.2.bdl (Q.2.mem _) Q.2.bdl).trans (congrArg _ (inner_cls P.2.bdl Q.2.bdl).symm)))
    (fun P => Subtype.ext (Point.ext ((push_apply _ (P.2.mem _)).trans (N.act.one_apply (P.2.mem _)))))
    (fun z z' P => Subtype.ext (Point.ext (by
      simp only [push_apply _ ((C.rational_act P.2 z).mem _), push_apply _ (P.2.mem _)]; exact (N.act.mul_apply _ _ (P.2.mem _)).symm)))
    fun P => tendsto_subtype_rng.2 (tendsto_cls_push d (Z.continuous_exp.tendsto' 1 1 Z.exp_one) (P.2.mem _) P.2.bdl
      ((N.act.continuous (P.2.mem _)).tendsto' 1 _ (N.act.one_apply (P.2.mem _))))
  obtain ⟨f, e⟩ : ∃ f : Point k L → spanned u, ∀ {P} p, f P = toSpanned u ⟨P, p⟩ :=
    ⟨fun P => (spanned u).orthogonalProjectionOnto P.cls, fun p => starProjection_spanned u ⟨_, p⟩⟩
  have c {P} (p : P ∈ rational k N) : (f P).1 = P.cls := congrArg Subtype.val (e p)
  refine ⟨inferInstance, f, (dense_toSpanned u).mono (Submodule.span_mono (Set.range_subset_iff.2 fun (P : rational k N) => ⟨P.1, P.2, e P.2⟩)),
    fun p q s => ?_, fun p q s => ?_, fun p t => ?_, fun {P Q} g p q => ?_, R.U, R.U_mul, R.continuous, fun {P Q} z p q => ?_⟩
  · obtain ⟨i, rfl⟩ := isSum_iff.1 s
    rw [Submodule.coe_inner, c p, c q, inner_cls p.bdl q.bdl, canonical_add p.bdl q.bdl i]
  · obtain ⟨i, rfl⟩ := isSum_iff.1 s
    rw [Subtype.ext_iff, Submodule.coe_add, c p, c q, c (Over.add p q (joint_of_indep i)), cls_add p.bdl q.bdl i]
  · rw [isTurn_iff.1 t, Subtype.ext_iff, Submodule.coe_smul, c p, c (Over.smul p _), cls_smul p.bdl]; simp [GaussianInt.toComplex_def']
  · rw [Point.ext (Q := P.copy g) (q.trans (hom_apply _).symm), Subtype.ext_iff, c p, c (rational_copy p g), cls_copy p.bdl]
  · rw [Point.ext (q.trans (push_apply _ (p.mem _)).symm), e p, e (C.rational_act p z)]; exact h z ⟨P, p⟩

theorem theorem1 : RationalPointsTheorem k N where
  ext := Point.ext
  pair c e x y a b a' b' := (exists_hasCoords (k := k) c e x y).imp fun _ h => ⟨h.isOver x y _ a b a' b', h⟩
  sum p q i := ⟨_, ⟨Over.add p q (joint_of_indep i), isSum_add i⟩, fun _ h => (isSum_iff.1 h.2).2⟩
  turn p := ⟨_, Over.smul p _, isTurn_smul _⟩
  copy g p := ⟨_, rational_copy p g, hom_apply _⟩
  translate z p := ⟨_, C.rational_act p z, push_apply _ (p.mem _)⟩
  tate p := tendsto_tate p.bdl
  exists_H1 := ⟨_, _, _, C.nonempty_H1⟩

end CurveOf

namespace H1
variable (h : H1 k N H)

theorem inner_cls (p : P ∈ rational k N) (q : Q ∈ rational k N) : ⟪h.cls P, h.cls Q⟫_ℂ = P.pairing Q := by
  have re {Q} (q : Q ∈ rational k N) : (⟪h.cls P, h.cls Q⟫_ℂ).re = (⟪P.cls, Q.cls⟫_ℂ).re := by
    obtain ⟨g, i⟩ := exists_indep (P line) (Q line)
    have i : Indep (P line) (Q.copy g line) := by simpa
    simpa [canonical_add p.bdl (bundle_copy_line q.bdl g) i, pairing_copy_right p.bdl q.bdl, h.copy g q (hom_apply _), Point.inner_cls p.bdl q.bdl] using
      (h.height p (rational_copy q g) (isSum_add i)).symm
  rw [← Point.inner_cls p.bdl q.bdl]
  exact Complex.ext (re q) (by
    simpa [h.turn q (isTurn_smul Q), cls_smul q.bdl, inner_smul_right, GaussianInt.toComplex_def'] using re (Over.smul q (⟨0, 1⟩ : GaussianInt)))

theorem dense_range : Dense (Submodule.span ℂ (Set.range fun P : rational k N => h.cls P) : Set H) := Set.image_eq_range .. ▸ h.dense

theorem exists_isometry {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {v : Point k L → H'}
    (e : ∀ {P Q}, P ∈ rational k N → Q ∈ rational k N → ⟪v P, v Q⟫_ℂ = P.pairing Q) : ∃ f : H →ₗᵢ[ℂ] H', ∀ P ∈ rational k N, f (h.cls P) = v P :=
  (Height.exists_isometry (v := fun P => v P.1) h.dense_range fun P Q => (e P.2 Q.2).trans (h.inner_cls P.2 Q.2).symm).imp fun _ => Subtype.forall.1

theorem norm_cls (p : P ∈ rational k N) : ‖h.cls P‖ = ‖P.cls‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h.inner_cls p p, Point.inner_cls p.bdl p.bdl]

variable {h} in
theorem Sharp.seq {P : ℕ → Point k L} {u} (s : h.Sharp P u) : SharpSeq (hyperfilter ℕ) P :=
  have t := s.cls.norm.congr fun r => h.norm_cls (s.mem r)
  .of_norm (fun r => (s.mem r).bdl) t (sub_self (‖u‖ ^ 2) ▸ s.naive.sub (t.pow 2))

theorem exists_sharp_point_of_returns (C : CurveOf k N) (d : UnitaryFlowRepresentation.HasRecurrence ⟨h.U, h.U_mul, h.continuous⟩) (u : H) : ∃ P, h.Sharp P u := by
  obtain ⟨f, e⟩ := h.exists_isometry fun p q => Point.inner_cls p.bdl q.bdl
  have c {P v} (p : P ∈ rational k N) (q : P.cls = f v) : h.cls P = v := f.injective ((e P p).trans q)
  obtain ⟨P, v, p, t, -, n⟩ := Spans.exists_seq (K := N.field.toClass) (f := f) ⟨fun g _ => N.field.perm_mem g, fun z P v p q => ⟨_, C.rational_act p z,
    by rw [← e _ (C.rational_act p z), h.translate z p (push_apply _ (p.mem _)), c p q], (C.scalesHeights_act z).blur p.bdl (p.mem _)⟩,
    h.dense.mono (Submodule.span_mono (Set.image_subset_iff.2 fun P p => ⟨P, p, (e P p).symm⟩))⟩ d u
  exact ⟨P, fun r => (p r).1, (t.congr fun r => (c (p r).1 (p r).2).symm).mono_left Nat.hyperfilter_le_atTop, n.mono_left Nat.hyperfilter_le_atTop⟩

end H1
end GaussianFoundations.Points
