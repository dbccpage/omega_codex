import Gln.GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EllipticTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem one_form (f : RankTwoForms.Statement.Eigenform K) : IsCuspForm f.φ ∧ ∀ v : Pl K, ¬v.asIdeal ∣ f.level → Sat v f.φ (FiniteCoverTheory.Statement.satake f v) := GeneralLinearForms.Examples₂.s_one K f

theorem exists_form (pos : 0 < n) : ∃ f : Form K, f.n = n := (GeneralLinearForms.Examples₂.forms.every K n pos).imp fun _ => And.left

theorem every_form (pos : 0 < n) (f : FormsOfAllRanks.Statement.Eigenform n K) : ∃ g : Form K, ∀ v ∉ f.S, Sat v g.φ (FormsAsCovers.Statement.params f v) :=
  (GeneralLinearForms.LanglandsGroupStatements.s_eig K).2 n pos (GeneralLinearForms.Link.ofReleaseK f)

theorem ram_cusp {φ : G K n → ℂ} (h : IsCuspForm φ) : RamanujanBound.Statement.IsCuspForm φ := GeneralLinearForms.Link.isCuspK_iff.1 (GeneralLinearForms.LanglandsGroupStatements.isCuspK_of_isCuspForm h)

theorem ram_satake {φ : G K n → ℂ} {v : Pl K} {α : Fin n → ℂ} : RamanujanBound.Statement.HasSatake v φ α ↔ (∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) ∧ ∀ ϖ, Unif v ϖ → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    hecke v (blockScalarDiagonal j ϖ) φ g = (√(q v) ^ (j * (n - j)) * ∑ s ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ s, α i) * φ g :=
  GeneralLinearForms.Link.hasSatakeK_iff.symm.trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end MainClauses.ArithmeticGeometry.Eigen
