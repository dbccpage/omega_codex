import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Semicontinuous.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety

def Hodge.Variety.Semicontinuous {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} (ξ : V.Cl) : Prop := ∀ ⦃X ε⦄, V.Finite X → 0 < ε →
  ∃ δ > 0, ∀ Y, V.Finite Y → Sys.Covers V.const δ Y X → Sys.Covers V.const δ X Y → ξ ⬝ V.cls X ≤ ξ ⬝ V.cls Y + ε

theorem Descent.Base.Flow.IsNull.semicontinuous {G : HaarGroup} {B : Base G} {Φ : B.Flow} {N : B.SurfaceClass} (h : Φ.IsNull N) : Variety.Semicontinuous N :=
  fun _ _ x e => let ⟨δ, d, k⟩ := h.exists_dot_le x e; ⟨δ, d, fun Y y c _ => k Y y c⟩

end SteinbergRankThree
