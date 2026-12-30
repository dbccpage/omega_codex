import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Ramified
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Tangent

namespace ShtukaTheory.Abelian.Reference.Approx

theorem exists_discriminants {m e : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (h : Fin e → MvPolynomial (Fin m) ℚ) [I.IsPrime]
    [Algebra.Smooth ℚ (MvPolynomial (Fin m) ℚ ⧸ I)] (H : Integral I h) : ∃ D, ∀ᶠ v in large, Discriminants I h D v :=
  Disc.discriminants_of (fun _ _ _ _ => Tangent.finrank_tangent_le H) H

end ShtukaTheory.Abelian.Reference.Approx
