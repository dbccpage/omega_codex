import Gln.Reciprocity.RegularWeight.Families.LimitPoints.FrameAndPoint
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalFrameExists

theorem tr_alg {L : Fld} [NumberField L] [IsCMField L] {w u : AdelicSymplecticBasics.Pl L} (h : w = u) (x : L) :
    (h ▸ (algebraMap L (Fv L w) x) : Fv L u) = algebraMap L (Fv L u) x := by
  subst h; rfl

section kap
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {LA : LocalDataAtPrime l O E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} {Lc : LocalDataAtPrime l O E}
  {pv : Lc.V → AdelicSymplecticBasics.Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} {I : LocalDataIso LA Lc.dbl}

theorem kap_f (hf : ∀ v, ∃ h : pa (I.pv (v, false)) = pv v, ∀ x, κ v (I.fk (v, false) x) = h ▸ κa _ x) (v : Lc.V) (x : L) :
    κ v (I.fk (v, false) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ x := by
  obtain ⟨h1, e1⟩ := hf v
  rw [e1, RingEquiv.apply_symm_apply]
  exact tr_alg h1 x

theorem kap_t (ht : ∀ v, ∃ h : cP (pa (I.pv (v, true))) = pv v, ∀ x, κ v (I.fk (v, true) x) = UnitaryLift.cL h (κa _ x))
    (v : Lc.V) (x : L) :
    κ v (I.fk (v, true) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x) := by
  obtain ⟨h2, e2⟩ := ht v
  rw [e2, RingEquiv.apply_symm_apply]
  exact UnitaryLift.completionConj_embedding h2 x

end kap

theorem frEx_of (hL : T.LocHalf) (hG : T.GlobEx) : FramePointStatements.T.FrEx := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 ix J S hA hB _ O' _ LB 𝔇 W ϖ s _ _ _ lam i M u 𝒦 z f w₀ _ hy
  obtain ⟨Lc, pv, κ, v₀, I, hloc, hv0, -, -, -, hf, ht⟩ := hL l L (OE E) E W.LA W.pa W.κa W.loc w₀ hy.w0
  obtain ⟨⟨G⟩, -⟩ := hG L l (OE E) E Lc pv κ hloc
  refine ⟨⟨Lc, pv, κ, G, v₀, fun e k => cond e.2 (-i (W.D.em.symm (I.em e)) (k.cast W.rk.symm))
    (i (W.D.em.symm (I.em e)) (k.cast W.rk.symm).rev), I⟩, ⟨hloc, hv0, ?_, ?_, ?_⟩⟩
  · intro v
    dsimp only
    obtain ⟨h1, -⟩ := hf v
    obtain ⟨h2, -⟩ := ht v
    exact ⟨h1, by rw [← h2, UnitaryLift.conjPlace_conjPlace₆]⟩
  · exact fun v x => ⟨kap_f hf v x, kap_t ht v x⟩
  · intro e k
    dsimp only
    exact ⟨rfl, rfl⟩

end LocalFrameExists
end Classicality
