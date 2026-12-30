import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.Graph
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.FrobeniusAdjoint
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.WildInertia
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LeadingDigits

namespace ShtukaTheory.Positive.Setting
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)
variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [S.HasAverages] [Shtuka.HasCross W]

omit [S.HasAverages] in
theorem inZ : Forms.TwoAdicPartInSpreadFlag S := fun _ _ φ hs le =>
  have n := (Shtuka.standard_self hs).sizeLE
  le_sup_left.trans (S.basic_le_Z φ ⟨hs, hs, n, n.mono (Nat.cast_nonneg _)⟩ le)

theorem basic_graph {δ s s' : I → ℝ} {τ : ℕ} (h : S.flags.Near δ s) (h' : S.flags.Near δ s') (le : τ ≤ 3 * S.top) :
    let φ := W.generic I
    S.flags.Graph φ τ (φ.N (S.flags.P s τ) ⊔ φ.N (S.flags.Lo δ τ) ⊔ (φ.N (S.flags.P s' τ) ⊔ φ.N (S.flags.Un τ))) :=
  Forms.graph S h h' le S.inZ

theorem adjoint : S.Adjoint := Forms.adjoint S S.inZ

theorem not_wild (full : S.F.Full) (unit : S.flags.HasUnit S.p) : ¬S.X.Wild S.K S.p := Forms.not_wild S S.inZ full unit

end ShtukaTheory.Positive.Setting
