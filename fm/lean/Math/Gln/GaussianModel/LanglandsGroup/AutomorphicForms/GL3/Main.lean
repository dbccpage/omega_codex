import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Trichotomy
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Steinberg
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Congruence

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Filter NumberField
open GaussianFoundations.Ideles (Place pnorm)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {E D : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [IsGalois ℚ E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] {div : Place E → L.Div} {f : SteinbergRankThree.Statement.Eigenform E D} {w : Place E}
  (fields : RayClassTheory.HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) (c : SteinbergRankThree.CongruenceIn Θ div f.α)
  (nine : Module.finrank E D = 9) (r : SteinbergRankThree.Statement.IsRational w) (st : f.Steinberg w)
include fields codes c nine r st

theorem represents_steinberg (n : ¬f.Degenerate) : Represents Θ fun v => {f.α v 0, f.α v 1, f.α v 2} := by
  obtain ⟨ℓ, _, e, m, a, b⟩ := SteinbergRankThree.exists_datum nine r st.choose
  let : SteinbergRankThree.Datum := { E, D, finrank_D := nine, ℓ, lam := w, embL := e, norm_embL := a, matL := m, matL_algebraMap := b }
  exact RankThree.steinberg (f := f) fields codes c st n

theorem represents_rankThree [CountablyMany] [Motives.HasReadings L]
    (characters : ∀ (k : Type) [Field k] [NumberField k] (α : Place k → Multiset ℂ), Statement.IsCharacter α → Represents Θ α)
    (forms : ∀ α : Place ℚ → Multiset ℂ, Statement.IsCuspForm α → Represents Θ α) {Q : RationalCuspForms} {F : AllForms} (K : AllSatisfyClassicalTheorems Q F)
    (pub : ∀ π, Q.rank π = 3 → SteinbergRankThree.Full.Statement.RankThreeCuspFormHypotheses Q π) (three : Module.finrank ℚ E = 3) {π : Q.Form} {χ : ℕ → ℂ}
    (char : SteinbergRankThree.Full.Statement.IsCharacter fun p : Place ℚ => χ (pnorm p))
    (base : SteinbergRankThree.Full.Statement.IsBaseChange (fun p => (Q.α π p).map (χ p * ·)) f.α) : Represents Θ fun p : Place ℚ => Q.α π (pnorm p) := by
  obtain ⟨ℓ, _, e, m, a, b⟩ := SteinbergRankThree.exists_datum nine r st.choose
  let : SteinbergRankThree.Datum := { E, D, finrank_D := nine, ℓ, lam := w, embL := e, norm_embL := a, matL := m, matL_algebraMap := b }
  exact RankThree.rankThree characters forms K pub (f := f) fields codes c st three char base

end LanglandsGroupTheory
