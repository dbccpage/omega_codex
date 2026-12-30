import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.AllRanks.Units.Defs

noncomputable section
namespace GaussianTensorProducts.Product
open Grand

variable {n d : ℕ}

def pairVal (p : Chain n × Chain d) : Val (Exponent n × Exponent d) := p.1.val.coprod p.2.val

@[simp] theorem pairVal_apply (p : Chain n × Chain d) (φ) : pairVal p φ = p.1.val φ.1 + p.2.val φ.2 := rfl

structure SameLegs (p : Chain n × Chain d) : Prop where
  first : p.1.anomaly = p.2.anomaly
  second : p.1.mirror.anomaly = p.2.mirror.anomaly

def cheb (φ : Exponent n × Exponent d) : ℝ := φ.1.val.chebNorm + φ.2.val.chebNorm

end GaussianTensorProducts.Product
