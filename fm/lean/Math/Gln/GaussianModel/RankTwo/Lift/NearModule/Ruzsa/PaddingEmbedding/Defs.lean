import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

def Pad.Embeds (Z : Pad S) (b : Fin 2 → ℝ) (e : ℝ) : Prop := ∀ δ > 0, ∃ (F : Form 𝓛) (U : Set Site), U.Countable ∧ F.sites ⊆ U ∧
  (∃ D s, Degrees S j (fun _ => δ) D ∧ Plain δ δ b s ∧ F.Is D s) ∧
  ∀ (T : Form 𝓛) (R : E.Sub Unit), T.Valid → Disjoint U T.sites → On (T * F).sites R → exc (Fun.const E R) (T * F).A ≤ e * (T * F).rank →
    ∃ R' ≤ T.N, exc (Fun.const E R') (Fun.const E T.N ⊓ T.A ⊔ fn S j Z.A) ≤ 9 * e * (T.rank * Z.rank) ∧
      ∀ η > 0, ∀ᶠ Θ : ℝ in atTop, ∀ u ∈ legBox 0 1, ∀ Y ≤ T.N, On Uᶜ Y →
        excMod Θ (𝓛.emb u (Y ⊓ j Z.N)) (𝓛.emb u R') ≤ (1 + e) * (Z.rank / F.rank) * excMod Θ (𝓛.emb u (Y ⊓ F.N)) (𝓛.emb u R) + η

def HasPads : Prop := ∀ (c c' : Leg) ⦃z e : ℝ⦄, 0 < z → 0 < e → e ≤ 1 → ∃ η > 0, ∀ X (Z : Pad S), Descent.IsBox S z η X →
  sys (S.const.incl Z.N) Z.A = (S.act (.ofLegs c c')).sysMap X → Z.Embeds 𝓛 ![c * (z + e), c' * (z + e)] e

end RankTwoForms.Lift.Near
