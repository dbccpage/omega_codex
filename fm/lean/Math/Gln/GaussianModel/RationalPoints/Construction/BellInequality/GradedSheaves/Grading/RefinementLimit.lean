import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Grading.LabelsAndReadings
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Grading.Reindex
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Stage
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology MeasureTheory Galois Poincare
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] {W W' : Stages c U I} {𝒰 : Ultrafilter I}

@[reducible] def Refinement.ofChains {M : Type} (C : M → W.Chain) (N : M → ℕ) (h : ∀ m n j, (C m).step 0 n j = (W n j).lo ∧ (C m).step (N m) n j = (W n j).hi) :
    Refinement (W.repeated _root_.Prod.snd) (W.graded C N) :=
  ⟨fun _ p => p.1, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => one_mul _, fun ⟨m, n⟩ j => by
    have f := Fills.chain ((C m).step · n j) (N m)
    rw [(h m n j).1, (h m n j).2] at f
    exact f.congr ⟨fun l => ⟨(j, l), rfl⟩, (·.1.2), fun _ => rfl, by rintro ⟨_, rfl⟩; rfl⟩ (fun _ => rfl) fun _ => rfl⟩

namespace Refinement
variable (R : Refinement W W') {X : W.Family ι}

theorem between (n j) : (W n (R.over₁ n j)).lo ≤ (W' n j).lo ∧ (W' n j).hi ≤ (W n (R.over₁ n j)).hi :=
  ((R.fills n _).le fun j => (W' n j).lo_le_hi).2 ⟨j, rfl⟩

private theorem has (h : W.Has X) : W'.Has (R.gr X) := W'.has_induced (fun n j => R.vars n j ▸ (h.has n _).sh) fun n _ => R.sites ▸ h.on n _

private theorem rank (h : W.Has X) (n) : (W' n).rk (R.gr X n) = (W n).rk (X n) := by
  classical
  refine (Fintype.sum_fiberwise (R.over₁ n) _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have e := (R.fills n i).sum_sub fun A => rk (X n i ⊓ A.pow ι)
  rw [inf_of_le_left (h.has n i).le_top, inf_of_le_right (h.has n i).bot_le] at e
  simp only [Piece.rk]
  rw [← e, Finset.mul_sum]; refine Finset.sum_congr rfl ?_
  rintro ⟨j, rfl⟩ -
  have r := rk_sup_add_inf (X n (R.over₁ n j) ⊓ (W' n j).top) (W' n j).bot
  rw [inf_assoc, inf_of_le_right ((W' n j).bot_le_top (ι := ι))] at r
  rw [R.weight, gr]; congr 1; linarith

private theorem gr_select (s n j) : R.gr (W.select s) n j = W'.select (fun n => R.over₁ n ⁻¹' s n) n j := by
  by_cases m : R.over₁ n j ∈ s n <;> simp [gr, select, m, (R.between n j).2, (W' n j).lo_le_hi, inf_le_of_left_le (R.between n j).1]

theorem exists_regrading [FiniteDimensional ℝ U] [c.Equipped k] [Unbounded (𝒰 : Filter I)] (Q : W.Marked k 𝒰) {B} (flat : W'.IsFlat 𝒰 (.ofReal B)) :
    ∃ (Q' : W'.Marked k 𝒰) (G : Regrading Q Q'), G.toRefinement = R ∧ G.spec.KeepsScalars k := by
  obtain ⟨K, _, _, _, _, Λ, F, g⟩ := flat.isWeaklyFlat_of_isFlat.exists_sheaf k (Curve.Equipped.swaps k)
  obtain ⟨ψ, s, e⟩ := Q.limit.exists_spec Λ (fun X => R.gr X) R.has
    (fun f _ _ h n j => sup_le ((inf_le_inf (h n _) (pow_le_scalarComap f _)).trans ((scalarComap_inf ..).ge.trans (scalarComap_mono f le_sup_left)))
      ((pow_le_scalarComap f _).trans (scalarComap_mono f le_sup_right))) fun h t => t.congr fun n => (R.rank h n).symm
  have t B m z := (e (Q.labels B m z)).of_eq (R.gr_select _)
  obtain ⟨l, law, event⟩ := Carry.exists_label Q.label ψ fun B m z =>
    (((t B m z).inf (t Bᶜ m.compl (by simpa))).of_eq fun n j => by
      by_cases b : Q.chern n (R.over₁ n j) ∈ B <;> simp [select, b, (W' n j).lo_le_hi]).unique Λ.to_lo
  exact ⟨⟨K, Λ, F, g, fun n j => Q.chern n (R.over₁ n j), l, fun B m z => event B ▸ t B m (law ▸ z)⟩, ⟨R, ⟨B, flat⟩, fun _ _ => rfl, law, ψ, e⟩, rfl, s⟩

end Refinement
end GaussianFoundations.Points.Construction.Flat.Stages
