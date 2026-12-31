import Gln.Results.AllFields.ClassicalForms.Steps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Filter Matrix Complex
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk q finitePlaceEmbedding Sat KO Unif InfAt)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep HasPolynomial HasLevel FiniteLevel monic)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def St_line : Prop := AllF fun F _ _ => ∀ π : Rep F 2, AuxiliaryRepCondition π → ∀ k, ∀ φ ∈ π.V, ∀ ψ ∈ π.V, φ ≠ 0 → Weighted k φ → Weighted k ψ →
  ψ ∈ Submodule.span ℂ (Set.range fun y => rt (finiteAdelicInclusion y) φ)

end MainClauses.ArithmeticGeometry.Congruence
