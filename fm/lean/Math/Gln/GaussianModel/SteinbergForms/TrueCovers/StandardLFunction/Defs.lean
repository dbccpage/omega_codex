import Gln.GaussianModel.SteinbergForms.TrueCovers.Defs
import Gln.GaussianModel.SteinbergForms.Statement.Rational

namespace SteinbergForms.Actual
open Filter GaussianFoundations LanglandsGroupTheory SteinbergForms.Statement
open GaussianFoundations.Ideles (Place pnorm)

class NoExceptions : Prop where
  out {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {n : ℕ} (f : CuspForm n) {β : Place ℚ → Multiset ℂ} :
    Equipped L → 3 ≤ n → (∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1) → Represents Θ β →
    (∀ᶠ v : Place ℚ in cofinite, ∃ M, ¬pnorm v ∣ M ∧ ∀ᶠ w in cofinite, pnorm w ≡ pnorm v [MOD M] → (f.satake w).sum = (β w).sum) → f.satake =ᶠ[cofinite] β

end SteinbergForms.Actual
