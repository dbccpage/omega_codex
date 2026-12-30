import Gln.GaussianModel.RankTwo.Points.Statement
import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.Twist
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Generic

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {a b : F.I → Leg} {s w : Leg}

namespace IsFar
variable (l : F.IsFar a b s w) (Y : Rules W) (B : F.I → G) {c : F.I → Cls}
include l

theorem member_mul (α : F.I → Motives.Qbar) (m) :
    F.member Y (fun i => .on (c i) (B i) (F.p i).leg 1 (α i)) (m * .ofLegs s w) = F.member Y (fun i => .on (c i) (B i) (a i) (b i) (α i)) m := by
  refine .trans ?_ (congrFun (member_asymptotic_on Y l.asymptotic_fst l.asymptotic_snd (tendsto_const_nhds.congr fun _ => (mul_inv_cancel _).symm) _ .rfl) m)
  simp [member, Rules.member, Member.problem, mul_assoc]

theorem value_mul (z m) : F.value Y z (m * .ofLegs s w) = F.member Y (fun i => .on (-(F.p i).cls) ((z i).1 * dil (F.p i).leg⁻¹) (a i) (b i) (z i).2) m := l.member_mul ..

theorem member_mirror (m : Member) :
    F.member Y (fun i => .on (c i) (B i) (F.p i).leg 1 0) (m.mirror * .ofLegs s w) = F.member Y (fun i => .on (-c i) (B i * fricke) (b i) (a i) 0) m :=
  (l.member_mul Y B _ _).trans <| F.limit.lim_congr <| .of_forall fun i =>
    (Y.val_eq (by simpa [Generic.flip] using near_flip m.mirror (P := .on (c i) (B i) (a i) (b i) 0) rfl)).symm

end IsFar

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

private theorem comp_const (σ : Symmetry S) {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : S.const X) :
    f.comp σ.const (S.const.toLin X) = f (S.const.toLin (σ.emb X)) := by
  rw [← S.const.incl_toLin c, ← σ.incl_const]; simp only [SubField.toLin_incl]; rfl

theorem Embeds.scaled (e : F.Embeds R f) (l : F.IsFar a b s w) : F.EmbedsAt R (f.comp (Symmetry.act S (.ofLegs s w)).const) a b := e.scale l (comp_const _)

theorem Embeds.mirrored (e : F.Embeds R f) (l : F.IsFar a b s w) :
    F.EmbedsAt R ((f.comp (Symmetry.act S (.ofLegs s w)).const).comp (Symmetry.mirror S).const) b a := (e.scaled l).mirror (comp_const _)

namespace IsGood
variable (h : F.IsGood R f)

abbrev scaled (s w) : Quadrics S (f.comp (Symmetry.act S (.ofLegs s w)).const) :=
  ⟨(F.sample R f).twist _, F.w, h.generic.twist _, F.plane, h.law, h.separate.act _, (h.poised.act h.generic s w).balanced, h.ruled.act h.generic rfl⟩

abbrev mirrored (s w) : Quadrics S ((f.comp (Symmetry.act S (.ofLegs s w)).const).comp (Symmetry.mirror S).const) :=
  ⟨((F.sample R f).twist _).twist _, F.w, (h.generic.twist _).twist _, F.plane, h.law, (h.separate.act _).mirror,
    ((h.poised.act h.generic s w).mirror (h.generic.twist _)).balanced, (h.ruled.act h.generic rfl).mirror (h.generic.twist _)⟩

variable (l : F.IsFar a b s w) {z : F.Pt} {B : F.I → G} {c : F.I → Cls} (k : F.value Y.toRules z = F.member Y.toRules fun i => .on (c i) (B i) (F.p i).leg 1 0)
include l k

theorem scaled_value : (h.scaled s w).value z = F.member Y.toRules fun i => .on (c i) (B i) (a i) (b i) 0 :=
  funext fun m => (congrFun k _).trans (l.member_mul _ B _ m)

theorem mirrored_value : (h.mirrored s w).value z = F.member Y.toRules fun i => .on (-c i) (B i * fricke) (b i) (a i) 0 :=
  funext fun m => (congrFun k _).trans (l.member_mirror _ B m)

end IsGood
end RankTwoForms.Points.Far
