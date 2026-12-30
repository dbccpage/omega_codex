import Gln.Results.AllFields.ArchimedeanComponents.Components
import Gln.Results.AllFields.ArchimedeanComponents.CoefficientDecay
import Gln.Results.AllFields.ArchimedeanComponents.IrreducibleModules
import Gln.Results.AllFields.ArchimedeanComponents.BoundedExtension
import Gln.Results.AllFields.ArchimedeanComponents.UnitarisedComponent
import Gln.Results.AllFields.ArchimedeanComponents.PeterssonProduct
import Gln.Results.AllFields.ArchimedeanComponents.StandardModules
import Gln.Results.AllFields.ArchimedeanComponents.WeakContainment
import Gln.Results.AllFields.ArchimedeanComponents.KunzeStein
import Gln.Results.AllFields.ArchimedeanComponents.DiagonalCoefficient
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Functoriality.SmallRank.Assembly.CuspForms.DefinitionComparison

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Infinity

theorem result (F : Type) [Field F] [NumberField F] : Result F := by
  have e := s_extend s_bridge s_module
  obtain ⟨a, ε, r, l⟩ := MainClauses.ArithmeticGeometry.models.2.1.2.2.1
  refine join ⟨s_bridge, s_module, s_xi, s_trivial, s_all s_module, s_one s_bridge s_module, s_decay s_bridge s_module, e, s_schur, s_regular s_weak s_back⟩
    (s_component s_bridge s_module e s_schur) (s_global s_bridge s_module) (s_standard s_bridge) (fun n π τ c u => ?_) fun n pos => ?_
  · obtain ⟨φ, h⟩ := ((MainClauses.ArithmeticGeometry.Model.inputs.xt.2.2 a ε r l).1 F n π c).2.1
    exact ⟨_, h.2 τ, ((((MainClauses.ArithmeticGeometry.models.2.2.2.2 a ε r l).2 F).1 n π c u).2.1 φ h).2 τ⟩
  · obtain ⟨f, rfl, -⟩ := RamanujanSelberg.cuspFormExistsEveryRank_holds F n pos
    exact ((MainClauses.ArithmeticGeometry.Model.inputs.checks.2.1 F).2 f).imp fun _ h => ⟨h.1, h.2.1⟩

end MainClauses.ArithmeticGeometry.Infinity
