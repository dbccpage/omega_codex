import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass
variable {G : HaarGroup} {A : Base G}

theorem Flow.Pointed.exists_ruling {Φ : A.Flow} (h : Φ.Pointed) : ∃ (I : Type) (𝒰 : Ultrafilter I) (B : A.Over),
    Unbounded (𝒰 : Filter I) ∧ (∃ (f : B.Hom (A.self.upow 𝒰)) (g : _), f.comp g = (A.self.upow 𝒰).id) ∧ Nonempty B.Ruling :=
  let ⟨I, 𝒰, B, u, f, ⟨R⟩⟩ := h.exists_packings; ⟨I, 𝒰, B, u, f, R.nonempty_ruling⟩

end SteinbergRankThree.Descent.Base
