import Gln.GaussianModel.SteinbergForms.Lamination.Defs
import Gln.GaussianModel.SteinbergForms.HalfSpace.VertexSections

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half MeasureTheory
open scoped Pointwise

variable [Datum]

def vertexGroup : Subgroup D'ˣ := (MulAction.stabilizer LocalGL₂ (region Hs₂ 0)).comap unitMat

def vertexVolume : ℝ := (covolume (vertexGroup.map toTranslationGroup) Gd).toReal

def chi : ℝ := (exists_volume m).choose

@[irreducible] def rate : ℝ := ((m.factorial * chi) ^ 2 * vertexVolume) ^ ((2 * m : ℕ) : ℝ)⁻¹

end SteinbergForms.Lam
