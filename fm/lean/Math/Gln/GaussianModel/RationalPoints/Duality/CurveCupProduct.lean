import Gln.GaussianModel.RationalPoints.Duality.Theorems
import Gln.GaussianModel.RationalPoints.Duality.IsomorphismInvariance
import Gln.GaussianModel.RationalPoints.SquareVolumes.Main

noncomputable section
namespace GaussianFoundations.Points
open Zeros Integers
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow}

namespace Flat
variable (k) [Sheaves L] [Places L] {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] (Λ : Flat c L') [Λ.emb.KeepsScalars k]

theorem hodge : (Λ.rep k).Hodge c.spectrum (fun P : {P : Point k L' // P.Sharp ∧ Λ.Continuous P} => Λ.cls P.1)
    fun P P' Q Q' => Square.Ω Λ P.1 P'.1 Q.1 Q'.1 :=
  Square.hodge Λ Subtype.val (·.2.1) (·.2.2) fun z P => ⟨⟨_, P.2.1.push (Λ.dilates _) (P.2.2.mem _), P.2.2.move (.const z)⟩, rfl⟩

theorem bessel : (Λ.rep k).Bessel c.spectrum := (Λ.hodge k).bessel (Λ.imitates k)

theorem discrete : (Λ.rep k).Discrete := (Λ.bessel k).discrete

end Flat

namespace H1
variable [Integers.Large L] {Θ : Integers.Theta L} {N : Cover Θ Z} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)
  (C : CurveOf k N) (Λ : Flat C.c L') [Λ.emb.KeepsScalars k] (onto : Function.Surjective (h.embed C Λ))
include onto

omit [Integers.Large L] in
theorem exists_inverse : ∃ f : Λ.H k →ₗᵢ[ℂ] H, (∀ u, f (h.embed C Λ u) = u) ∧ ∀ z v, h.zRep.U z (f v) = f ((Λ.rep k).U z v) := by
  obtain ⟨f, e⟩ : ∃ f : Λ.H k →ₗᵢ[ℂ] H, ∀ u, f (h.embed C Λ u) = u :=
    ⟨(LinearIsometryEquiv.ofSurjective _ onto).symm.toLinearIsometry, (LinearIsometryEquiv.ofSurjective _ onto).symm_apply_apply⟩
  exact ⟨f, e, fun z => onto.forall.2 fun u => by rw [← embed_U, e, e]; rfl⟩

theorem exists_cup_of_surjective [C.c.Spectral] [C.c.spectrum.Growth] : ∃ ω ε, h.zRep.Cup C.c.spectrum ω ε ∧ h.IsCup ω ε := by
  have := h.complete
  obtain ⟨f, inv, comm⟩ := h.exists_inverse C Λ onto
  obtain ⟨ω, ε, cup, eq⟩ := ((Λ.hodge k).map f comm).exists_cup fun u =>
    let ⟨P, s, c, e⟩ := Λ.exists_sharp (Λ.discrete k) (h.embed C Λ u)
    ⟨⟨P, s, c⟩, (congrArg f e).trans (inv u)⟩
  refine ⟨ω, ε, cup, Square.isCup h C Λ cup.sign cup.alternating fun R u m => ?_⟩
  simpa only [(m _).2.2, inv] using eq ⟨_, (m 0).1, (m 0).2.1⟩ ⟨_, (m 1).1, (m 1).2.1⟩ ⟨_, (m 2).1, (m 2).2.1⟩ ⟨_, (m 3).1, (m 3).2.1⟩

end H1
end GaussianFoundations.Points
