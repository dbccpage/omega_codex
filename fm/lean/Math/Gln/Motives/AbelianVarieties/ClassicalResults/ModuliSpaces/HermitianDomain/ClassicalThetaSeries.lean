import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.OsgoodLemma
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Semicharacter
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.BasePointFree
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Rigidity

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.Move1
open ShtukaTheory.Abelian
open SiegelFamily (sym siegel classicalThetaSeries pos IsClassicalThetaFunction Par Good ProjectiveMapComplex)

theorem ah : SiegelFamily.AppellHumbertInputs :=
  ⟨AppellHumbert₂.osgood, AppellHumbert₂.log, AppellHumbert₂.liouville, AppellHumbert₂.semi, AppellHumbert₂.symplectic, AppellHumbert₂.fourier, AppellHumbert₂.count AppellHumbert₂.symplectic AppellHumbert₂.fourier⟩
theorem series : SiegelFamily.StSeries := SiegelFamily.series ah
theorem basis : SiegelFamily.StBasis := SiegelFamily.basis ah series
theorem noBase : SiegelFamily.StNoBase := SiegelFamily.noBase ah series basis
theorem rigid : SiegelFamily.StRigid := SiegelFamily.rigid ah series basis noBase

variable {g d : ℕ} {τ : sym g}

theorem bij (hτ : τ ∈ siegel g) : Function.Bijective (pos τ) := (((series g).2.2 1 0 one_pos).2 τ hτ).1

theorem cl (hd : 0 < d) (hτ : τ ∈ siegel g) (c : Fin g → Fin d) : IsClassicalThetaFunction d τ 0 (classicalThetaSeries d c τ) := by
  simpa only [add_zero] using (((series g).2.2 d c hd).2 τ hτ).2 0

theorem span (hd : 0 < d) (hτ : τ ∈ siegel g) {f : (Fin g → ℂ) → ℂ} (hf : IsClassicalThetaFunction d τ 0 f) :
    ∃ k : (Fin g → Fin d) → ℂ, ∀ z, f z = ∑ c, k c * classicalThetaSeries d c τ z := by
  simpa only [add_zero] using (basis g d τ 0 hd hτ).2 f hf

theorem frame (g : ℕ) (hd : 0 < d) : ∃ (n : ℕ) (e : Fin (n + 1) → Fin g → Fin d) (γ : Fin (n + 1) → (Fin g → Fin d) → ℂ),
    n + 1 = d ^ g ∧ LinearIndependent ℂ γ ∧ ∀ (τ : sym g) z i, ProjectiveMapComplex ((τ, 0, γ) : Par g n d) z i = classicalThetaSeries d (e i) τ z := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = d ^ g := ⟨d ^ g - 1, Nat.sub_add_cancel (pow_pos hd g)⟩
  let e : Fin (n + 1) ≃ (Fin g → Fin d) := Fintype.equivOfCardEq (by simp [hn])
  refine ⟨n, e, fun i => Pi.basisFun ℂ _ (e i), hn, (Pi.basisFun ℂ _).linearIndependent.comp e e.injective, fun τ z i => ?_⟩
  simp [ProjectiveMapComplex, Pi.single_apply]

theorem exists_ne (hd : 2 ≤ d) (hτ : τ ∈ siegel g) (z : Fin g → ℂ) : ∃ c, classicalThetaSeries d c τ z ≠ 0 := by
  obtain ⟨n, e, γ, hn, hγ, h⟩ := frame (d := d) g (by omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (noBase g n d (τ, 0, γ) hd hn ⟨hτ, hγ⟩ z)
  exact ⟨e i, by rwa [h] at hi⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂.Move1
