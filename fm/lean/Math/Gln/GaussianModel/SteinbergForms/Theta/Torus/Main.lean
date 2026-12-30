import Gln.GaussianModel.SteinbergForms.Theta.Torus.Morphisms
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Regular

namespace SteinbergForms.Theta.Polarised
open GaussianFoundations Maass Abelian

variable (ι : Type) [Fintype ι] [Nonempty ι]

theorem exists_regular (C : ℝ) : ∃ c > 0, ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} [A.Algebraic] {y : Polarised A}, y.Round C →
    ∀ {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ) (p : Pattern L V), p.Regular (y.family W γ) (Fintype.card ι) c :=
  (exists_fills ι C).imp fun _ => .imp_right fun h _ _ _ _ _ _ r _ _ _ W _ γ => (h r W γ).regular

end SteinbergForms.Theta.Polarised
