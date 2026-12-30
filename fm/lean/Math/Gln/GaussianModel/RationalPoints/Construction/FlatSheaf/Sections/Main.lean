import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Untwisted
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.TwistRules
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RoundedCentres
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.CofinalGenericPoints

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {W : Stages c U I} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {B : ℝ≥0∞}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K}

theorem Master.exists_sections (M : Master W) (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (flat : W.IsFlat 𝒰 B) (r : W.Rounds 𝒰 M.round)
    (centred : ∀ n j, M.round n j = (W n j).form) (sw : c.C.HasSwaps) (g : Λ.Gives F) :
    ∃ G : F.AllSections M.x N, ∀ A p, Nonempty (M.Realises Λ (G.on A p).toValues A) := by
  choose G e using fun A p => M.exists_untwisted N (A := A) flat r centred sw g p
  exact ⟨⟨fun A p => (e A p).some.sections g flat r, fun p p' => Realises.ht_eq flat r g (e _ p).some (e _ p').some⟩, e⟩

theorem Stages.IsFlat.nonempty_sections (flat : W.IsFlat 𝒰 B) (sw : c.C.HasSwaps) (g : Λ.Gives F) (x : U) (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] :
    Nonempty (F.AllSections x N) := by
  obtain ⟨f, r, flat', r'⟩ := flat.exists_recentre
  obtain ⟨τ⟩ := nonempty_polesAndGrids_of_countable c W.countable
  exact ((⟨τ, x, f⟩ : Master (W.recentre f)).exists_sections N flat' r' (fun _ _ => rfl) sw (g.recentre r)).nonempty

end GaussianFoundations.Points.Construction.Flat
