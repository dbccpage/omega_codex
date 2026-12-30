import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Width
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Sheaves.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass Equiv

variable {L : Lin} [World L] {R n : ℕ} {Q : Partition L (Perm (Fin R))} {U : L.Sub Unit} {V : L.Div}

theorem meanWidth_le_distAt (q : Q.In Neutral) (u : Neutral U) (p : 0 ≤ V) (d : 0 < ddeg V) (y : Fin R → Fin n → Bool) (X : L.Sub Unit) :
    meanWidth Q y U ≤ meanWidth Q y X + 4 * √(distAt V X U) := meanWidth_le Q y fun A => by
  have e (A) : rk (red V U ⊓ red V (summands Q A)) = rk (U ⊓ summands Q A) := by rw [← red_inf u (summands_mem Q q)]; exact (red V).rk_eq _
  have l (A) : rk (X ⊓ summands Q A) ≤ rk (red V X ⊓ red V (summands Q A)) := ((red V).rk_eq _).ge.trans (rk_mono (Lax.inf_le ..))
  rw [distAt_eq ⟨p, d⟩]; unfold cutWidth
  linarith [failure_le (red V U) (red V X) (red V (summands Q A)) (red V (summands Q Aᶜ)), e A, e Aᶜ, l A, l Aᶜ, (red V).rk_eq U, (red V).rk_eq X]

end LanglandsGroupTheory.Hard
