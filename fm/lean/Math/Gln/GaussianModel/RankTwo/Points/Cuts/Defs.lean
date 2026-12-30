import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations Maass Finset
variable {K : Lin} [Tensor K] {P : Type}

structure CutChain (N : K.Sub Unit) (S T : Set Site) (n : ℕ) (Y : ℕ → K.Sub Unit) (g : ℕ → Equiv.Perm Site) : Prop where
  le : Y 0 ≤ N
  anti : Antitone Y
  sites : ∀ l < n, Disjoint S (g l '' T) ∧ On (g l '' T)ᶜ (Y l)

def Weight.CutSharesBoundedOff (w : Weight P) (N : K.Sub Unit) (A B : P → K.Sub Unit) (S T : Set Site) (d η : ℝ) : Prop := ∀ ⦃n Y g⦄, CutChain N S T n Y g →
  ∑ l ∈ range n, (w fun z => exc (Y l) (Y (l + 1) ⊔ (A z ⊔ perm (g l) (B z)))) ≤ d + n * η

def Weight.CutSharesBoundedOffCountable (w : Weight P) (N : K.Sub Unit) (A B : P → K.Sub Unit) (d η : ℝ) : Prop :=
  ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ w.CutSharesBoundedOff N A B S T d η

def Samp.SampledCutSharesBounded (X : Samp K P) (w : Weight P) (V : Samp K P) (d η : ℝ) : Prop :=
  V.size = 1 ∧ w.CutSharesBoundedOffCountable X.source X.kernel V.kernel (d * w X.rank) (η * w (X * V).rank)

end RankTwoForms
