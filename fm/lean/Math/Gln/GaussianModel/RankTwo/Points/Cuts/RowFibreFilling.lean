import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} [Finite α] {w : Weight P}

def leadValues (τ : ℝ) (E : α → K.Sub Unit) : K.Res.Sub (α × Unit) := lead τ ((ball 0 : K.Mod Unit).map (.pull Prod.snd) ⊔ sub (pi E))

def Grids.FillsRow (G : Grids K w) (V : Samp K P) (a τ η : ℝ) : Prop := ∀ (B) [HasLim B], sampledSystem₂ ⊤ B = V → ∀ᶠ C in G.filter, ∀ (r) (s : Finset C.γ),
  C.γ.mass s ≤ a →
  (C.γ.ε / C.μ * G.mean fun ω => exc ⊤ (leadValues τ (fun c : s => (C.cone ω).ker r c) ⊔ .pi fun c : s => red (B (C.pt ω r c)))) ≤ η * w V.rank

end RankTwoForms.Component
