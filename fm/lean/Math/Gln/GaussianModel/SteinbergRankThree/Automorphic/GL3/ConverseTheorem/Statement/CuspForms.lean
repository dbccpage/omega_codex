import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Sequences

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField ComplexConjugate

structure Forms (k : Type) [Field k] [NumberField k] where
  Form : Type
  rank : Form → ℕ
  α : Form → Place k → Multiset ℂ
  cond : Form → Ideal (𝓞 k)
  arch : Form → Multiset (ℤ × ℂ)

namespace Forms
variable {k : Type} [Field k] [NumberField k] (F : Forms k) (σ : F.Form)

def seq : Power k → ℂ := powerSums (F.α σ)

def archConductor : ℝ := ((F.arch σ).map fun x : ℤ × ℂ => (2 + ‖x.2 + x.1‖ / 2) * (2 + ‖x.2 - x.1‖ / 2)).prod

def conductor : ℝ := Ideal.absNorm (F.cond σ) * F.archConductor σ

structure IsRegular : Prop where
  odd : Odd (F.rank σ)
  three_le : 3 ≤ F.rank σ
  selfDual (v) : F.α σ (bar v) = (F.α σ v).map conj
  arch : ∃ m : Multiset ℤ, m.Nodup ∧ F.arch σ = m.map fun a => (2 * a, 0)

end Forms
end AutomorphicGLn.Statement
