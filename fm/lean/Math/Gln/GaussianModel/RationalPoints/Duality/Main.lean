import Gln.GaussianModel.RationalPoints.Curves.Main
import Gln.GaussianModel.RationalPoints.Duality.CurveCupProduct
import Gln.GaussianModel.RationalPoints.Scalars.SeparablyClosed
import Gln.GaussianModel.RationalPoints.Smearing.Main

noncomputable section
namespace GaussianFoundations.Points
open Zeros Integers

section
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L]
  [Module k L'.M] [Scalars k L'] {Z : Flow} [Integers.Large L] {Θ : Integers.Theta L} {N : Cover Θ Z}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)
  (C : CurveOf k N) (Λ : Flat C.c L') [Λ.emb.KeepsScalars k] [C.c.Spectral] (lie : Z.Lie) (orders : C.c.spectrum.Orders N)
include Λ lie orders

theorem H1.theoremB_and_D : h.TheoremB ∧ h.RationalPointsDuality :=
  have : C.c.spectrum.Growth := C.c.solved.gives.growth lie
  let ⟨_, _, cup, vol⟩ := h.exists_cup_of_surjective C Λ (h.embed_surjective C Λ lie (Λ.discrete k))
  ⟨theoremB_of_cup orders cup lie, theoremD_of_cup orders cup C.theorem1 (h.exists_sharp C Λ (Λ.discrete k)) C (Classical.arbitrary _) vol⟩

theorem H1.theoremC (vectors : ∀ χ t, C.c.spectrum.m χ t ≠ 0 → ∃ (σ : URep Z) (s : ℝ), σ.Irreducible ∧
    (σ.char = χ ∧ s = t ∨ star σ.char = χ ∧ -s = t) ∧ (Λ.rep k).Attains C.c.spectrum σ s) : h.ZerosArePoints₂ := by
  have : C.c.spectrum.Growth := C.c.solved.gives.growth lie
  have onto := h.embed_surjective C Λ lie (Λ.discrete k)
  obtain ⟨ω, ε, cup, -⟩ := h.exists_cup_of_surjective C Λ onto
  obtain ⟨f, -, comm⟩ := h.exists_inverse C Λ onto
  obtain ⟨B, D⟩ := h.theoremB_and_D C Λ lie orders
  exact theoremC_of_cup orders cup B D fun χ t n => let ⟨σ, s, i, e, a⟩ := vectors χ t n; ⟨σ, s, i, e, a.map f comm⟩

end

theorem pointsAreZeros : PointsAreZeros := by
  refine ⟨scalarsExist, fun k _ _ L _ _ _ _ _ _ Θ Z N lie => ?_⟩
  obtain ⟨C, _, orders⟩ := exists_curve k N lie
  obtain ⟨L', _, ⟨Λ⟩⟩ : ∃ (L' : Lin) (_ : World L'), Nonempty (Flat C.c L') :=
    let ⟨L', w, ⟨Λ⟩⟩ := Limit.exists_power (L := C.L'); ⟨L', w, ⟨⟨Λ⟩⟩⟩
  obtain ⟨_, _, _⟩ := Λ.emb.exists_scalars (k := k)
  have : C.c.spectrum.Growth := C.c.solved.gives.growth lie
  exact ⟨C.theorem1, fun H _ _ h => ⟨h.pairsSpan C Λ lie (Λ.discrete k), h.theoremB_and_D C Λ lie orders⟩⟩

end GaussianFoundations.Points
