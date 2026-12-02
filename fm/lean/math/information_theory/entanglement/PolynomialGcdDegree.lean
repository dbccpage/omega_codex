import analysis.quantum.ppt_square.Mod131Powers01
import analysis.quantum.ppt_square.Mod131Powers02
import analysis.quantum.ppt_square.Mod131Powers03
import analysis.quantum.ppt_square.Mod131Powers04
import analysis.quantum.ppt_square.Mod131Data
import analysis.quantum.ppt_square.Mod131Products
import analysis.quantum.ppt_square.Mod131Reduction
import analysis.quantum.ppt_square.Mod139Powers01
import analysis.quantum.ppt_square.Mod139Powers02
import analysis.quantum.ppt_square.Mod139Powers03
import analysis.quantum.ppt_square.Mod139Powers04
import analysis.quantum.ppt_square.Mod139Powers05
import analysis.quantum.ppt_square.Mod139Data
import analysis.quantum.ppt_square.Mod139Products
import analysis.quantum.ppt_square.Mod139Reduction
import analysis.quantum.ppt_square.Mod41Powers01
import analysis.quantum.ppt_square.Mod41Powers02
import analysis.quantum.ppt_square.Mod41Powers03
import analysis.quantum.ppt_square.Mod41Powers04
import analysis.quantum.ppt_square.Mod41Powers05
import analysis.quantum.ppt_square.Mod41Powers06
import analysis.quantum.ppt_square.Mod41Data
import analysis.quantum.ppt_square.Mod41Products
import analysis.quantum.ppt_square.Mod41Reduction
import analysis.quantum.ppt_square.ModularSupport
import analysis.quantum.ppt_square.GaloisAction

namespace OAI

open Polynomial
noncomputable section
namespace PolynomialGcdDegree
attribute [local instance] Classical.propDecidable
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
def dg (e : ℕ) : Prop := (EuclideanDomain.gcd ModularPencil.P41.f (X^e-X)).natDegree = 0
def dgc (e : ℕ) : Prop := by
  classical
  exact (EuclideanDomain.gcd ModularPencil.P41.f (X^e-X)).natDegree = 0
lemma bridge (e n : ℕ) (h : ModularPencil.P41.degreeCert e n) :
    (EuclideanDomain.gcd ModularPencil.P41.f (X^e-X)).natDegree = n := by
  unfold ModularPencil.P41.degreeCert at h
  convert h using 2
lemma concrete : dg (41^4) := by
  exact bridge (41^4) 0 ModularPencil.P41.gcd_degree4

end PolynomialGcdDegree

end

end OAI
