import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.ThetaValues
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Coordinates
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Existence
import Gln.GaussianModel.SteinbergRankThree.Line.Legs.TwoLegFunction

namespace SteinbergRankThree.Line
open GaussianFoundations Filter

instance [Datum] : SmallLaws where
  out {F} _ _ v j _ L L' _ _ _ _ _ _ Θ W _ _ Λ 𝒱 := by
    by_cases le : (𝒱 : Filter ℕ) ≤ atTop
    swap; · exact .of_forall fun _ _ _ _ _ _ => ⟨∅, Set.countable_empty, .of_forall fun _ _ _ _ _ _ 𝔇 => (le 𝔇.free).elim⟩
    obtain ⟨S⟩ : Nonempty (Theta.Design v (W.wide j)) := inferInstance
    filter_upwards [S.eventually_legs le Θ] with N h A ψ true inert st
    obtain ⟨flows, legs⟩ := h A true
    obtain ⟨s, c, h⟩ := exists_small_values st flows inert legs
    refine ⟨s, c, h.mono fun 𝔽 h K _ _ _ _ 𝔇 emb 𝕜 Q C keeps eq num line full => ?_⟩
    let D : DeepLine v j _ 𝒱 := ⟨𝔇, num, line⟩
    refine (D.setting (S.stretch Λ)).law line full fun x b => ?_
    replace b := (S.B_stretch Λ).le b
    refine (h D emb keeps (@eq Unit _) x b).imp fun X => .imp_right fun h z c r => (h z c r).trans ?_
    rw [Flow.exp, A.pos_eq r]
    exact (D.Θ_eq st flows b _ (Real.exp_pos _)).symm

end SteinbergRankThree.Line
