import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

structure Witness (M : K.Mod Unit) (A I : P → K.Sub Unit) (θ : ℝ) where
  length : ℕ
  Z : Fin length → K.Mod Unit
  le (l) : Z l ≤ twist (-θ) M
  sites : Set Site
  countable : sites.Countable
  on_block (z) : On sites (I z)
  copy : Fin length → Equiv.Perm Site
  lies (l) : Lies (copy l '' sites)ᶜ (Z l)
  on_kernel (l z) : On (copy l '' sites)ᶜ (A z)
  lies_base (l) : Lies (copy l '' sites)ᶜ M

namespace Witness
variable {M : K.Mod Unit} {A I : P → K.Sub Unit} {θ : ℝ} (W : Witness M A I θ)

def lattice : K.Mod Unit := M ⊔ univ.sup W.Z

def without (e : ℝ) (l : Fin W.length) : K.Mod Unit := M ⊔ (univ.erase l).sup W.Z ⊔ twist e (W.Z l)

def gain (e : ℝ) (a i : K.Sub Unit) : ℝ := ∑ l, len W.lattice (W.without e l ⊔ sub (a ⊔ perm (W.copy l) i)) / e

end Witness

def Witnessed (w : Weight P) (M : K.Mod Unit) (A I : P → K.Sub Unit) (θ e j γ : ℝ) : Prop :=
  ∃ W : Witness M A I θ, W.length ≤ j ∧ γ ≤ w fun z => W.gain e (A z) (I z)

end RankTwoForms.Congruence
