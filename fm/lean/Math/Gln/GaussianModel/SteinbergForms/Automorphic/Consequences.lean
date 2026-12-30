import Gln.GaussianModel.SteinbergForms.Automorphic.Main
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Main
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.Ramanujan.Main

namespace SteinbergForms.Analysis
variable (geometry : Geometry)
include geometry

theorem claims : Statement.Claims := geometry.claims RamanujanBound.Main.ramanujan

theorem virtualCovers : Statement.VirtualCovers := geometry.virtualCovers

end SteinbergForms.Analysis
