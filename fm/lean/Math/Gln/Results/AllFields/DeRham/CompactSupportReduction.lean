import Gln.Results.AllFields.NormalCone.Statement
import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

open CategoryTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

theorem core_of (double : St_Double) (into : St_Into) (union : St_Union) (under : St_Under) : St_Core := by
  intro k _ ℓ _ Y g Q W hQ hW i r ρ c hρ
  obtain ⟨E, f, hf, hd⟩ := double k g Q W hQ hW
  obtain ⟨d, hg⟩ := hQ.2 Y (𝟙 Y) hQ.1.top
  rw [Category.id_comp] at hg
  have := hg.isProper
  obtain ⟨s, σ, hσ, dr⟩ := union k ℓ f hf i c
  exact under k ℓ _ _ ρ σ c (into k ℓ g W f hd i) hρ hσ dr

theorem core (glue : St_Glue) (kernel : ∀ (p : ℕ) [Fact p.Prime], St_Kernel p) (sum : ∀ (p : ℕ) [Fact p.Prime], St_Sum p)
    (charts : ∀ (p : ℕ) [Fact p.Prime], St_Charts p) (points : ∀ (p : ℕ) [Fact p.Prime], St_Kernel p → St_Points p)
    (descent : ∀ (p : ℕ) [Fact p.Prime], St_Glue → St_Kernel p → St_Descent p) (patch : ∀ (p : ℕ) [Fact p.Prime], St_Charts p → St_Patch p)
    (cover : ∀ (p : ℕ) [Fact p.Prime], St_Kernel p → St_Patch p → St_Cover p)
    (weights : ∀ (p : ℕ) [Fact p.Prime], St_Sum p → St_Points p → St_Descent p → St_Cover p → St_Weights p)
    (stable : St_Stable) (fin : St_Fin) (model : St_Model)
    (overQp : St_Stable → St_Fin → St_Model → (∀ (p : ℕ) [Fact p.Prime], St_Weights p) → SimpleWeightsOverQp₂)
    (union : St_Stable → St_Fin → SimpleWeightsOverQp₂ → St_Union) (double : St_Double) (into : St_Into) (under : St_Under) : St_Core :=
  core_of double into (union stable fin (overQp stable fin model fun p _ =>
    weights p (sum p) (points p (kernel p)) (descent p glue (kernel p)) (cover p (kernel p) (patch p (charts p))))) under

end MainClauses.ArithmeticGeometry.Mixed.Dr
