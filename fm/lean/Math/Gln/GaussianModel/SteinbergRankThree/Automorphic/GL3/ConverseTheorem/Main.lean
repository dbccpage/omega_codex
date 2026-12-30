import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FromFamily
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Main

namespace AutomorphicGLn
open Statement

theorem hasFamilies {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (h : F.SatisfiesClassicalTheorems) :
    Converse.HasFamilies F :=
  have ⟨⟨P⟩, _, V⟩ := h; Family.hasFamilies P V

theorem converseTheorems : ConverseTheorems :=
  ⟨fun _ _ _ _ _ h => Converse.overQuadratic h.1.some (hasFamilies h), fun _ _ ⟨P, h⟩ =>
    Converse.overRationals P (fun k _ _ _ => (h k).1.1.some) (fun k _ _ _ => (h k).2) fun k _ _ _ => hasFamilies (h k).1⟩

end AutomorphicGLn
