import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.Foundations.Flag.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (k : SubField Ω) (x : GaussianFoundations.Flag (Ω.Sub Unit))

inductive IsCopySum : ℕ → GaussianFoundations.Flag (Ω.Sub Unit) → Prop
  | zero : IsCopySum 0 0
  | succ {d y} (g : Equiv.Perm Site) (S : Set Site) : IsCopySum d y → (∀ t, On S (y t)) → (∀ t, On Sᶜ (perm g (x t))) →
    IsCopySum (d + 1) (y + x.map (.ofEmb (perm g)))

def IsStack (a b : ℝ) (X : Ω.Sub Unit) : Prop :=
  ∃ u : Label Ω ℝ, u.IsUniform ∧ u.In k.toClass ∧ u.HasIntegral (fun t => x (a + (b - a) * t)) X

def IsGauss (d : ℕ) (ρ : ℝ) (G : Ω.Sub Unit) : Prop := ∃ y, IsCopySum x d y ∧ IsStack k y (d * x.mean - ρ * √d) (d * x.mean + ρ * √d) G

end Maass
