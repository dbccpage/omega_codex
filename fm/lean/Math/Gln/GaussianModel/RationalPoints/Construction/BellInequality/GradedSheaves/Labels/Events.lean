import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.Basic
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Filter Topology MeasureTheory Galois
variable {k : Type} [Field k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

theorem LPoint.preserves_of_inv [Ground k] [Uncountable k] {X T : Type} [Variety k X] [MeasurableSpace T] (P : LPoint X K) [P.Full] {l : Label K T}
    (h : ∀ j, l.Inv (P.lines j)) (B) : P.Preserves (l B) := by
  by_cases m : MeasurableSet B; swap; · exact l.junk m ▸ .bot
  intro j
  have le (G : K.Sub Unit) : rk (P.lines j ⊓ G.pow _) ≤ rk G := by
    obtain ⟨r, l⟩ := (P.point (Variety.proj · j)).coords.line.rk_inf_le G
    simpa only [P.point_line (.proj j)] using r.ge.trans (rk_mono l)
  have one : rk (P.lines j) = 1 := by simpa using Preserves.top (P := P) j
  linarith [le (l B), le (l Bᶜ), rk_mono (Label.inv_iff.1 (h j) B m), rk_sup_le (P.lines j ⊓ (l B).pow _) (P.lines j ⊓ (l Bᶜ).pow _), l.rk_eq m, l.rk_eq m.compl,
    probReal_add_probReal_compl (μ := l.law) m]

namespace Construction.Flat.Stages
open Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Module k L.M] [Scalars k L] {W : Stages c U I} {𝒰 : Ultrafilter I}

theorem ht_select_le (s n x) : (W n).ht x (W.select s n) ≤ (W n).defect x := (W n).sum_le fun j => by
  unfold select; split_ifs
  · simpa using (W n j).ht_top_le (ι := Unit) x
  · exact le_of_eq_of_le (by simpa only [Piece.bot, pow_unit] using (W n j).ht_bot (ι := Unit) x) ((W n j).defect_nonneg x)

namespace Limit

theorem Gives.neutral_select {Λ : W.Limit 𝒰 k K} {F s Y} (G : Λ.Gives F) (h : Λ.To (W.select s) Y) (x) : F.Neutral x Y :=
  G.neutral_of_tendsto h (W.fin_select s) (.of_forall fun n => ht_select_le s n x) (G.neutral.tendsto_defect x)

protected theorem Labels.neutral {Λ : W.Limit 𝒰 k K} {F g l} (h : Λ.Labels g l) (G : Λ.Gives F) (x) : l.In (F.Neutral x) :=
  l.in_of_generators (Label.generate_cells l.law) F.closed_neutral fun B b =>
    ⟨G.neutral_select (h B b.1 b.2) x, G.neutral_select (h Bᶜ b.1.compl (by simpa using b.2)) x⟩

protected theorem Labels.invariant [Ground k] [Uncountable k] {σ : Type} [Fintype σ] {W : Stages c (_root_.Fin 2 → U) I} {Λ : W.Limit 𝒰 k K} {F g l}
    (h : Λ.Labels g l) (G : Λ.Gives F) (y : FlatSheafReading σ F) (B) : y.Invariant (l B) :=
  ⟨fun x => h.neutral G x B, fun H => (y.div H).preserves_of_inv (fun _ => h.inv _) B⟩

end Limit
end Construction.Flat.Stages
end GaussianFoundations.Points
