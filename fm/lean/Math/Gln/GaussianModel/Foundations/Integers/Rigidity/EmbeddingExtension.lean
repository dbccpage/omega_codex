import Gln.GaussianModel.Foundations.Integers.Rigidity.FlowEquivariance
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve

namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z}

theorem exists_extension (R : Realisation N L') (τ : PartialFieldEmb Θ.field L) (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X)
    (mem : ∀ t, N.field (τ (Θ.A t))) : ∃ τ' : Embedding R.base R.curve, ∀ t, τ' (R.base.A t) = R.ext (τ (Θ.A (line.pos t))) :=
  exists_embedding R.base_C (fun t => R.alg (mem (line.pos t))) <| .of_pi fun n g K k => by
    have := R.ext.neBot_copies R.keeps R.swaps
    let X := pi fun j => perm (g j).1 (Θ.A (line.pos (g j).2))
    have m : Θ.field X := Θ.field.pi (by simp)
    have copy (X : L.Sub (Fin n × Unit)) : ∀ᶠ c : Copy L' L in R.ext.copies, rk (R.ext X ⊓ K) = rk (X ⊓ c K) := by
      filter_upwards [R.ext.eventually_dom K, R.ext.eventually_dom (R.ext X), R.ext.eventually_fix X] with c d d' e
      rw [← c.emb.rk_eq (c.dom.inf d' d), c.emb.map_inf d' d, e]
    obtain ⟨c, d, e, e'⟩ := ((R.ext.eventually_dom K).and ((copy X).and (copy (τ X)))).exists
    have neutral := c.neutral d (R.curve.C.neutral k)
    have m' := Θ.constants_le neutral
    rw [← const _ _ neutral, ← τ.map_inf m m', τ.rk_eq (Θ.field.inf m m'), ← e] at e'
    simpa [X, τ.map_perm, R.ext.map_perm] using e'

end GaussianFoundations.Integers.Rigid
