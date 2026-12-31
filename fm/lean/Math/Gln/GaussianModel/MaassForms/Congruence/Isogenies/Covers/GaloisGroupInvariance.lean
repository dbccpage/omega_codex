import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.Defs
import Gln.GaussianModel.Foundations.Integers.Main
noncomputable section
namespace Maass.Congruence.Covers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Absolute

variable {L L' : Lin} [World L] [World L'] [HasCopies L] [HasCopies L'] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) (φ : Ext L L')

theorem exists_sameCover (keeps : φ.KeepsSlopes) : ∃ N' : Cover (Θ.map φ.weak) Z, SameCover φ N N' := by
  let Θ' := Θ.map φ.weak
  obtain ⟨A, a, -, -, gen⟩ := N.exists_generator
  let B (z) := φ (N.act z A)
  have mem : N.field ≤ (fieldOf B).preimage φ.toFieldEmbedding :=
    gen.ge.trans (fieldOf_le.2 ⟨fun _ _ _ n => constants_le_fieldOf B (φ.neutral_iff.2 n), fieldOf_self B⟩)
  have le : Θ'.field ≤ fieldOf B := fieldOf_le.2 ⟨constants_le_fieldOf B, fun t => mem (N.le (Θ.mem t))⟩
  have range : (φ.toFieldEmbedding.toPartialFieldEmb N.field).range ≤ fieldOf B := by rintro _ _ _ ⟨X, m, rfl⟩; exact mem m
  have eq : Θ'.field ⊔ (φ.toFieldEmbedding.toPartialFieldEmb N.field).range = fieldOf B := (sup_le le range).antisymm
    (fieldOf_le.2 ⟨Θ'.constants_le.trans le_sup_left, fun z => SubField.sup_right ⟨_, N.act.mem z a, rfl⟩⟩)
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ : IsGaloisExt Θ'.field (fieldOf B) := eq ▸
    (N.galExt.isGaloisExt.hasRoots (rich Θ.constants_le) (φ.toFieldEmbedding.toPartialFieldEmb _) fun _ _ _ => theta_mem).isGaloisExt (hasPackings Θ'.constants_le)
  obtain ⟨f, -, onto, res⟩ := N.galExt.exists_onto E (φ.toFieldEmbedding.toPartialFieldEmb _) (fun _ _ X _ => ⟨theta_mem, fun m =>
    φ.mem_of_above (keeps.keeps Θ.primes) HasCopies.swaps ((eventually_act Θ'.cover.toAbove m).mono fun _ => And.left)⟩) range
  let K := Θ'.cover
  obtain ⟨β, ext, -⟩ := (facts E Θ'.constants_le).flow (fun t => K.act (Flow.line.real t)) fun ι _ X m =>
    ⟨fun _ => K.act.mem _ m, K.act.one_apply m, fun s t => K.act.mul_apply (Flow.line.real s) (Flow.line.real t) m, K.act.continuous m⟩
  obtain ⟨ρ, hρ⟩ := exists_acts (A := B) (φ.continuous.comp (N.act.continuous a)) (.id _) fun u => by
    obtain ⟨g, e⟩ := N.galExt.conjugate ((β (Z.pos u)).comp (φ.toFieldEmbedding.toPartialFieldEmb _) mem) (φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) fun _ _ X m =>
      (congrArg (φ ·) (N.apply_eq Θ.cover.toAbove rfl m)).trans ((ext _ (theta_mem m)).trans (act_ext K.toAbove (Flow.line.real (Z.pos u)) m)).symm
    obtain ⟨h, rfl⟩ := onto g
    refine ⟨(β (Z.pos u)).comp (E h) fun _ _ _ => E.mem h, fun _ _ X n => ?_, fun z => ?_⟩
    · rw [PartialFieldEmb.comp_apply, E.fixes h (Θ'.constants_le n), ext _ (Θ'.constants_le n)]; exact K.act.const _ n
    · exact ((congrArg (β _ ·) (res h (N.act.mem z a))).trans (e (N.act.mem z a)).symm).trans (congrArg (φ ·) (N.act.apply_apply z u a))
  have act (u) {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : ρ u (φ X) = φ (N.act u X) :=
    fieldOf_ext ((ρ u).comp (φ.toFieldEmbedding.toPartialFieldEmb _) mem) (φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) gen.le gen.le
      (fun n => (ρ.const u (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (N.act.const u n).symm))
      (fun z => (hρ u z).trans (congrArg (φ ·) (N.act.mul_apply z u a))) (gen.ge m)
  refine ⟨⟨⟨_, ρ, le, fun u t => (act u (N.le (Θ.mem t))).trans (congrArg (φ ·) (N.act_theta u t))⟩,
    fun g p k => N.faithful g p fun ι _ X m => φ.eq_iff.1 ((act g m).symm.trans (k ι _ (mem m))),
    fun m k => E.fixed_iff.2 ⟨m, fun h => .trans ?_ (k (f h) (f h).2)⟩⟩, fun _ => rfl, fun m => mem m, act⟩
  exact fieldOf_ext (E h) (ρ (f h)) le_rfl le_rfl (fun n => (E.fixes h (Θ'.constants_le n)).trans (ρ.const _ n).symm)
    (fun z => (res h (N.act.mem z a)).trans (act _ (N.act.mem z a)).symm) m

end Maass.Congruence.Covers
