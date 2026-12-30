import Gln.GaussianModel.Varieties.Descent.Saturated
namespace GaussianVarieties.Germs
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {S : Blocks} (γ : Germs F R)
  (X : Variety Qbar) [Embedded X S]

theorem rational_eq_top [IsHard (lin F)] [AlgClosed F] [γ.HasSections] : γ.rational X = ⊤ := by
  cases isEmpty_or_nonempty S.ι
  exacts [rational_of_isEmpty (γ := γ) (X := X), eq_top_iff.2 fun _ _ => mem_rational_of_sat ((Descent.rational_of_saturated γ.sat X).ge trivial)]
end GaussianVarieties.Germs
