import Gln.GaussianModel.RankTwo.Automorphic.Covers.GeometricConclusions
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Main
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Main
import Gln.GaussianModel.RankTwo.Automorphic.GeometricHypotheses
import Gln.GaussianModel.RankTwo.Automorphic.Primes.Correlation
import Gln.GaussianModel.RankTwo.BaseField.Existence.Main
import Gln.GaussianModel.RankTwo.Geometry

namespace RankTwoForms
open Automorphic

theorem settles [HasUnitarity] [HasStandard] [HasSaving] [HasFourth] [Known.RankinSelberg] : FormsHaveCoverTraces datum := fun h => by
  obtain ⟨τ, L, _, _, W, Γ, B, Θ, Q, gives, old, div, swaps, hard, strong, _, _⟩ := exists_baseField h
  have : Nonempty Θ.Over := ⟨Q.O⟩
  refine ⟨τ, L, _, ‹_›, W, Γ, fun f n d => ?_⟩
  obtain ⟨φ, θ, c, e⟩ := Forms.exists_form n d
  obtain ⟨Z, N, P, χ, h, e⟩ := (correlates_traces Γ Q.O old div c e
    (fun tight _ phase => geometry W Q swaps (by simp [gives.primes_eq]) hard strong tight phase) (tight_eigenvalue f)).rep
  obtain ⟨ρ, c, t⟩ := isChar_iff.1 h
  exact ⟨Z, N, P, ⟨ρ, c⟩, e.mono fun _ => (t _).trans⟩

end RankTwoForms
