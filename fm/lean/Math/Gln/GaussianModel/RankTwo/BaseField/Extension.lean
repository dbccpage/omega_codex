import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.Extension
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace RankTwoForms.Integers.Theta.Over
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass.Congruence
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [Large L] [World L'] [Sheaves L'] [Places L'] [Large L'] {Θ : Theta L} (O : Θ.Over)
  (φ : Ext L L') (k : φ.Keeps)

def map : (Θ.map φ.weak).Over :=
  have c := (Covers.exists_sameCover O.N φ k.slopes).choose_spec
  { old := O.old.map φ.weak
    auxiliary_comparison := fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => (fieldOf_le (F := .preimage φ.toFieldEmbedding (Θ.map φ.weak).field)).2
      ⟨fun _ _ _ n => constants_le_fieldOf _ (φ.neutral_iff.2 n), (Θ.map φ.weak).mem⟩ (O.auxiliary_comparison (O.old.mem t))⟩
    div 𝔭 := φ.div (O.div 𝔭)
    div_eq p := (congrArg φ.div (O.div_eq p)).trans (map_smul ..)
    Z := O.Z
    N := _
    part := O.part.map c
    le := fieldOf_le.2 ⟨Acts.constants_le (GaussianFoundations.Integers.Above.act _), fun t => c.mem (O.le (Θ.mem t))⟩
    posn := O.posn
    continuous_toLogPosition := O.continuous_toLogPosition
    position_surjective := O.position_surjective
    toLogPosition_fst := O.toLogPosition_fst
    act_theta u t := (c.act _ (O.le (Θ.mem t))).trans (congrArg (φ ·) (O.act_theta u t))
    mem_of_fix h := O.mem_of_fix fun t => φ.eq_iff.1 ((c.act _ (O.le (Θ.mem t))).symm.trans (h t))
    position_frobenius := O.position_frobenius
    hecke := O.hecke
    classField := ⟨O.classField.always φ, fun ψ => O.classField.always (ψ.comp φ), O.classField.code.map (·.map φ), by
      obtain ⟨E, _, _, _, div, deg, f, c, le, h⟩ := O.classField.out
      exact ⟨E, _, _, _, _, deg, Maass.Legs.Square.factors_map f φ, c.map (·.map φ), fun 𝔓 => map_smul φ.div _ (O.div _) ▸ φ.div_mono (le 𝔓), h⟩⟩ }

theorem sameCover : SameCover φ O.N (O.map φ k).N := (Covers.exists_sameCover O.N φ k.slopes).choose_spec

end RankTwoForms.Integers.Theta.Over
