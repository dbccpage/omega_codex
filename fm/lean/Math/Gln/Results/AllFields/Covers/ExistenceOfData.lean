import Gln.GaussianModel.RationalPoints.Main
import Gln.GaussianModel.RationalPoints.Duality.Uniqueness
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Independence

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Zeros
open GaussianFoundations GaussianFoundations.Points GaussianFoundations.Integers

def PresentationsExist : Prop := ∀ (k : Type) [Field k] [Ground k],
  ((∀ (μ : Type) [Finite μ] (E : M k → Submodule k (μ → k)), IsBundle E → Nonempty (Presentation E)) ∧ Nonempty (Presentation (line (k := k)))) ∧
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] [Module k L.M] [Scalars k L] (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H) (C : CurveOf k N), ∃ (S : Set Site) (g : Equiv.Perm Site),
      S.Countable ∧ C.c.σ.sites ⊆ S ∧ Disjoint S (g '' S) ∧ ∀ (n : ℕ) (u : Fin n → H), ∃ P, h.SharpOn (S \ C.c.σ.sites) P u

theorem presentationsExist_holds : PresentationsExist := fun k _ _ => ⟨⟨fun _ _ _ h => (isBundle_iff.1 h).nonempty_presentation, inferInstance⟩, fun L _ _ _ _ _ _ Θ Z N lie H _ _ h C =>
  have p := GaussianFoundations.Points.main.1.2 k L Θ Z N lie
  (H1.exists_sharpOn p.1 (p.2 H h).2.2.sharp C.c.σ.countable).imp fun _ => .imp fun _ x => ⟨x.1, x.2.1, x.2.2.1, fun _ => x.2.2.2⟩⟩

end MainClauses.ArithmeticGeometry.Zeros
