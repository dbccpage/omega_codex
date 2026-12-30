import Gln.GaussianModel.Foundations.Moduli.Invariant.Line
import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Basic

noncomputable section
namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Filter Topology Galois Set Tripod
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Ω : Lin} [Tensor Ω] (c : SmoothCurve L)
  {ι : Type} [Finite ι] {X : L.Sub ι} {q : ℝ} {M : SubField L}

def tangentType (x : c.Valued Ω) : TripodRankType Ω := .lim c.stages (c.tripod · x)

def moduli : SubField L := (c.tangentType c.self).field c.consts

theorem consts_le_moduli : c.consts ≤ c.moduli := TripodRankType.le_field

theorem packings_field : c.field.HasPackings := SubField.HasPackings.mono (k := c.consts) c.C.ample.packing c.consts_le

def translation (ξ : ℝ) : PartialFieldEmb c.field L := ⟨c.flow ξ, fun g _ _ => c.tr_perm _ g _⟩

@[simp] theorem translation_apply (ξ) : c.translation ξ X = c.flow ξ X := rfl

variable [Complete Ω] [Tripod.Theory]

section
variable {c} {c' : SmoothCurve L'} {x : c.Valued Ω} {x' : c'.Valued Ω}

theorem SameTangent.type_eq (h : c.SameTangent c' q x x') (p : 0 < q) : c.tangentType x = (c'.tangentType x').rescale p :=
  (sameTangent_iff_same.1 h).lim_eq.trans (TripodRankType.lim_rescale p)

theorem SameTangent.type_eq_one (h : c.SameTangent c' 1 x x') : c.tangentType x = c'.tangentType x' := by
  simpa [tangentType] using (sameTangent_iff_same.1 h).lim_eq

theorem SameTangent.moduli_eq {c' : SmoothCurve L} (h : c'.SameTangent c q c'.self c.self) (p : 0 < q) (e : c'.consts = c.consts) :
    c'.moduli = c.moduli := by rw [moduli, h.type_eq p, TripodRankType.field_rescale, e, moduli]

end

variable [Converges]

theorem takes (σ : PartialFieldEmb c.field Ω) : TripodRankType.Takes σ (c.tangentType c.self) (c.tangentType (c.embed σ)) := by
  simp only [tangentType, tripod_embed]; exact (Moved.embed _).cauchy.takes (F := c.field) c.alg_tripod σ

theorem type_in : (c.tangentType c.self).In c.field := (c.takes (c.translation 0)).left

theorem moduli_le : c.moduli ≤ c.field := c.type_in.field_le c.packings_field c.consts_le

theorem range_moduli (σ : PartialFieldEmb c.field Ω) : (σ.restrict c.moduli_le).range = (c.tangentType (c.embed σ)).field (σ.restrict c.consts_le).range :=
  (c.takes σ).range_field c.packings_field c.consts_le

theorem takes_flow (ξ) : TripodRankType.Takes (c.translation ξ) (c.tangentType c.self) ((c.tangentType c.self).rescale (Real.exp_pos (-ξ))) := by
  have : c.SameTangent c (Real.exp (-ξ)) (c.shift ξ c.self) c.self := Real.exp_neg ξ ▸ ((Moved.embed _).sameTangent_shift ξ).symm (Real.exp_pos ξ)
  rw [← this.type_eq]; exact c.takes (c.translation ξ)

theorem flow_shadow (r : InvariantExpression L ι) (m : c.C r.rel) (ξ s) :
    c.flow ξ (r.shadow (c.tangentType c.self) s) = (r.rescale (Real.exp_pos (-ξ))).shadow (c.tangentType c.self) s := by
  have e : r.map (c.translation ξ) = r := congrArg (InvariantExpression.mk r.p · r.S r.countable) (c.tr_const m)
  rw [← c.translation_apply, ((c.takes_flow ξ).shadow c.packings_field r (c.alg_of_const m) s).2, e, InvariantExpression.shadow_rescale]

theorem moduli_flow (ξ) (h : c.moduli X) : c.moduli (c.flow ξ X) :=
  (TripodRankType.field_le (k := c.consts) (M := Integers.into (c.translation ξ) c.moduli) (fun _ _ X (m : c.C X) => by simp [c.alg_of_const m, m, c.consts_le_moduli m])
    (fun _ _ r m s => Integers.into_apply.2 ⟨c.moduli_le (TripodRankType.shadow_mem r m s), by
      rw [translation_apply, c.flow_shadow r m]; exact TripodRankType.shadow_mem (r.rescale _) m s⟩) h).2

theorem isModuli_moduli : c.IsModuli c.moduli := ⟨c.moduli_le, fun {Ω _ _ σ A} h => by
  obtain ⟨_, s⟩ := (Moved.embed σ).isTangent_iff.1 h
  rw [invariants_eq, ← s.lim_eq]; exact c.range_moduli σ⟩

theorem isModuli_iff : c.IsModuli M ↔ M = c.moduli := by
  refine ⟨fun h => ?_, fun e => e ▸ c.isModuli_moduli⟩
  obtain ⟨Ω, _, _, j, A, (t : c.IsTangent (c.embed (j.toPartialFieldEmb _)) A), -⟩ := Moved.exists_tangent (x := c.self) (.embed _)
  have e : M.image j = c.moduli.image j := (h.eq t).trans (c.isModuli_moduli.eq t).symm
  simpa using congrArg (SubField.preimage j) e

theorem existsUnique_moduli : ∃! M, c.IsModuli M := by simp [isModuli_iff]

end GaussianFoundations.Moduli.SmoothCurve
