import Gln.GaussianModel.RankTwo.Algebraicity.Statement
import Gln.GaussianModel.RankTwo.Multipliers.Defs

namespace RankTwoForms.Algebraicity₂

instance theoremB [Multipliers] [Blindings] [Narrowing] : TheoremB where
  out {K F} O e a D hard plus minus recurrent := by
    by_contra no
    obtain ⟨c, c0, blind⟩ := Blindings.out ⟨a, plus, minus⟩ no
    obtain ⟨C, labels⟩ := Multipliers.out O e plus minus c0
    obtain ⟨η₀, pos, labels⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 labels
    obtain ⟨η, small, β, _, card, narrow⟩ := Narrowing.out C hard c0 pos
    obtain ⟨ε, ε0, labels⟩ := labels small β card
    obtain ⟨Q, γ, averaged, nef, near⟩ := recurrent ε ε0
    obtain ⟨P, I, 𝒰, close, ⟨L⟩⟩ := labels Q γ nef near
    exact narrow (K.diag 𝒰).emb L (blind P close Q averaged I 𝒰)

end RankTwoForms.Algebraicity₂
