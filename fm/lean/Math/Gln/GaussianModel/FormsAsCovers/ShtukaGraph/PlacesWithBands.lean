import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.Toric.Defs

namespace FormsAsCovers.Graph
open Grand
noncomputable section

variable (n : ℕ) [HasField n]

def base : ℕ := fdeg n

instance baseField : HasField (base n) := ⟨Fld n, 1, one_pos, one_mul _⟩

instance : NeZero (base n) := HasField.neZero _

@[simp] theorem frank_base : frank (base n) = 1 := rfl

abbrev Joint := Exponent n × Exponent (base n)

@[ext] structure Pair where
  chain : Chain n
  det : Chain (base n)
  fixed : chain.IsFixed
  det_fixed : det.IsFixed
  first (a : (Fld n)ˣ) : det.fieldAnomaly a = chain.fieldAnomaly a
  second (a : (Fld n)ˣ) : det.fieldMirror.fieldAnomaly a = chain.fieldMirror.fieldAnomaly a

variable {n}

def Joint.gauge (k : ℕ) (φ : Joint n) : ℝ := φ.1.gauge k + φ.2.gauge k

def Pair.val (p : Pair n) : Val (Joint n) := p.chain.val.coprod p.det.val

end
end FormsAsCovers.Graph
