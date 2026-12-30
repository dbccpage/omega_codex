import Gln.GaussianModel.Foundations.Moduli.Defs

namespace GaussianFoundations.Moduli
open Galois

class Meeting : Prop where
  out {L L' K : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor K] [Complete K] (c : SmoothCurve L)
    (c' : SmoothCurve L') (e : PartialFieldEmb c.consts K) (e' : PartialFieldEmb c'.consts K) : {p | c.HasChar p ∧ c'.HasChar p}.Infinite →
      ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding K Ω) (σ : PartialFieldEmb c.field Ω) (σ' : PartialFieldEmb c'.field Ω),
        (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.C X → σ X = j (e X)) ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L'.Sub ι⦄, c'.C X → σ' X = j (e' X)) ∧
          ((⊤ : SubField K).Rich → (⊤ : SubField Ω).Rich) ∧ c.SameTangent c' 1 (c.embed σ) (c'.embed σ')

end GaussianFoundations.Moduli
