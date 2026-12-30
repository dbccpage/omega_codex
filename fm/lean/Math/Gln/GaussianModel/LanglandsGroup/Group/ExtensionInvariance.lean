import Gln.GaussianModel.LanglandsGroup.Group.Morphisms
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Covers.GroupSurjective
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open Maass.Legs (CoverPoint ConstantOrbits)
open GaussianFoundations.Motives.GaloisCurveConstruction (SameField)

variable {L L' : Lin} [World L] [World L'] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {p : Nat.Primes} {z : Z}

theorem SameGroup.of_sameField {Θ' : Integers.Theta L} (h : SameField Θ Θ') : SameGroup Θ Θ' := fun Z _ N _ a =>
  SameGroup.of_bijective (N' := h.cover N) (f := .id Z) a (by rwa [IsAbsolute, h.field])
    (.of_exists (fun _ => rfl) (.of_forall fun p => (exists_frobenius N p).imp fun _ k => ⟨k, k.1, k.2⟩)) Function.bijective_id a

theorem exists_finitary (Θ : Integers.Theta L) :
    ∃ Θ' : Integers.Theta L, (∀ t, RankTwoForms.finitary (Θ'.A t)) ∧ Θ'.primes = Θ.primes ∧ SameField Θ Θ' := by
  have s : Site := Classical.arbitrary _
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (fun r : ℚ => Θ.A r) Set.countable_empty (Set.notMem_empty s)
  have i : Isometry fun X : L.Sub Unit => turn T X := .of_dist_eq (dist_turn p)
  have u : UniformContinuous fun t => turn T (Θ.A t) := i.uniformContinuous.comp Θ.uniformContinuous
  let Θ' : Integers.Theta L := open SteinbergRankThree.Constants.Small in
    ⟨Θ.primes, _, u, Θ.ht_le.imp fun _ h t => ⟨Bdl.turn n.1 (h t).1, (ht_turn p n (h t).1).trans_le (h t).2⟩,
      by simpa only [distAt_turn p n] using Θ.congruent, Θ.exists_ne.imp fun _ => .imp fun _ => i.injective.ne⟩
  refine ⟨Θ', fun t => ⟨{s}, Set.finite_singleton s, Rat.denseRange_cast.induction_on (p := fun t => On {s} (turn T (Θ.A t))) t
    ((On.closed _ _).preimage u.continuous) (by simpa using o)⟩, rfl,
    (fieldOf_le.2 ⟨Θ.constants_le, fun t => Θ.cover.act.turn_mem n (Θ.mem t)⟩).antisymm (fieldOf_le.2 ⟨Θ'.constants_le, fun t => ?_⟩),
    fun u t => (Θ.cover.act.apply_turn u n (Θ.mem t)).trans (congrArg _ (Θ.cover.act_theta u t))⟩
  have := Θ'.field.comap (f := .pull Prod.fst) (Θ'.field.unpack (Θ'.field.packAlong (Θ'.constants_le n)) (Θ'.mem t))
  rw [show Θ'.A t = turn T (Θ.A t) from rfl, unpack_turn p] at this
  exact (congrArg (Θ'.field ·) (by ext; simp)).mp this

variable [Integers.Large L'] {φ : Ext L L'}

theorem exists_enlarges (N : Cover Θ Z) (_ : φ.KeepsSlopes) : ∃ N', Enlarges N φ N' := by
  have h : SteinbergRankThree.Constants.KeepsTheta (φ.toFieldEmbedding.toPartialFieldEmb N.field) (Θ.map φ.weak) := ⟨fun _ => rfl, φ.neutral_iff.2⟩
  obtain ⟨⟨Y, M⟩, le⟩ := h.eventually_le.exists
  obtain ⟨f, e⟩ := h.exists_extends (N' := M) le
  obtain ⟨N', r⟩ := Motives.GaloisCurveConstruction.exists_quotient M ⟨f, e.onto, e.pos⟩
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} (x : N.field X) : N'.field (φ X) :=
    r.mem.2 ⟨e.mem x, fun u (k : f u = 1) => (e.act u x).trans (by rw [k, N.act.one_apply x]; rfl)⟩
  have act {ι : Type} [Finite ι] z {X : L.Sub ι} (x : N.field X) : N'.act z (φ X) = φ (N.act z X) := by
    obtain ⟨u, rfl⟩ := e.onto z
    exact (r.act (mem x) u).trans (e.act u x)
  have le : constants L' ⊔ N.field.image φ.toFieldEmbedding ≤ N'.field := sup_le N'.act.constants_le (by rintro _ _ _ ⟨X, x, rfl⟩; exact mem x)
  have old {ι : Type} [Finite ι] {X : L.Sub ι} (x : N.field X) : (constants L' ⊔ N.field.image φ.toFieldEmbedding) (φ X) := SubField.sup_right ⟨X, x, rfl⟩
  refine ⟨N', le.antisymm' fun ι _ X x => N'.facts.intermediate (fieldOf_le.2 ⟨le_sup_left, fun t => old (N.le (Θ.mem t))⟩) le x fun g k => ?_, act⟩
  rw [N'.galExt_apply, N.faithful g g.2 fun ι _ X x => φ.eq_iff.1 ((act g x).symm.trans (k ι _ (old x))), N'.act.one_apply x]

namespace Enlarges
variable {N' : Cover (Θ.map φ.weak) Z} (e : Enlarges N φ N')
include e

theorem isAbsolute (k : φ.KeepsSlopes) (a : IsAbsolute N) : IsAbsolute N' := by
  rw [IsAbsolute, e.field_eq]; exact (theorem6 Θ N.galExt a L' φ k).1

theorem isFrobenius (h : IsFrobenius N' p z) : IsFrobenius N p z := by
  obtain ⟨pos, Ω, _, x, m, l⟩ := h
  let y : CoverPoint N Ω := x.comp (.ofPEmb (φ.toPartialRankEmbedding _) N.act.constants_le fun g X _ => φ.map_perm g X) (fun _ _ _ => φ.neutral_iff.2)
    fun _ _ X a => e.field_eq.ge (SubField.sup_right ⟨X, a, rfl⟩)
  have period : z ∈ y.periods := fun ι _ X a => (congrArg (x ·) (e.act z a)).symm.trans (m ι _ (e.field_eq.ge (SubField.sup_right ⟨X, a, rfl⟩)))
  let K := (Θ.map φ.weak).cover
  have act u {X : L.Sub Unit} (a : Θ.field X) : K.act u (φ X) = φ (Θ.cover.act u X) := Absolute.act_ext K.toAbove u a
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  obtain ⟨v, length, -⟩ := Maass.Legs.Frozen.exists_place (Motives.GaloisCurveConstruction.arithmetic R) p
  obtain ⟨X, a, u, ne⟩ := Group.exists_moves (Θ := Θ) (Motives.GaloisCurveConstruction.arithmetic R) (R.ext.comp φ)
    (fun _ a => ⟨R.alg (Absolute.theta_mem a), fun u => (R.tr_ext (Absolute.theta_mem a) u).trans (congrArg (R.ext ·) (act u a))⟩) length
  obtain ⟨g, meet⟩ := ConstantOrbits.meet _ x.base (Group.hasLength_point R length) (CoverPoint.unramified_line _) (x.hasLength_base l)
  have b := Θ.cover.act.mem g⁻¹ a
  refine ⟨pos, Ω, _, y, period, hasLength_of_moves (u := Z.real (Flow.line.pos u)) pos y period b fun same => ne ?_⟩
  rw [N.apply_eq Θ.cover.toAbove (u' := u) (Z.pos_real _) b, Θ.cover.act.apply_apply _ _ a, mul_comm'] at same
  have key u : ∃ C, Neutral C ∧ Places.val v (R.ext (φ (Θ.cover.act (u * g) X))) = Places.val v (R.ext C) ∧ y (Θ.cover.act u X) = x C := by
    have b := Θ.cover.act.mem u a
    rw [Θ.cover.act.mul_apply _ _ a, ← act g b]; exact meet _ _ (Absolute.theta_mem b)
  obtain ⟨C, c, h, k⟩ := key (u * g⁻¹)
  obtain ⟨C', c', h', k'⟩ := key g⁻¹
  obtain rfl := (x.const.eq_iff c c').1 (k.symm.trans (same.trans k'))
  simpa [Θ.cover.act.one_apply a] using h.trans h'.symm

theorem isMorphism : IsMorphism N' N (.id Z) :=
  .of_exists (fun _ => rfl) (.of_forall fun p => (exists_frobenius N' p).imp fun _ h => ⟨h, e.isFrobenius h⟩)

end Enlarges

theorem sameGroup_map (Θ : Integers.Theta L) (k : φ.KeepsSlopes) : SameGroup Θ (Θ.map φ.weak) := fun _ _ N _ a =>
  have ⟨_, e⟩ := exists_enlarges N k
  (SameGroup.of_bijective (e.isAbsolute k a) a e.isMorphism Function.bijective_id).symm a

end LanglandsGroupTheory
