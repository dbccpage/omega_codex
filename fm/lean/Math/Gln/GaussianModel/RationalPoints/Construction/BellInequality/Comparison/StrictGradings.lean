import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.SumsAndGradings
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Refinement
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
open scoped Classical
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {V W₀ W : Stages c U I}

theorem Fills.telescopes {α T M : Type} [Lattice α] [Fintype T] {π : T → M} {m} {lo hi : T → α} {A B}
    (h : Fills (fun j : {j // π j = m} => lo j ⊓ B) (fun j => hi j ⊓ B) A B) : Regrading.Telescopes {j | π j = m} lo hi A B := fun f => by
  rw [← h.sum_sub f, Finset.sum_subtype (F := inferInstance) (p := (π · = m)) _ (by simp)]; simp only [inf_comm]

namespace Stages

structure CommonGrading.Strict (D : CommonGrading V W₀ W) : Prop where
  same₀ : W₀.sites = V.sites ∧ ∀ n j, (W₀ n j).probe = (V n (D.over₀ n j)).probe
  same : W.sites = V.sites ∧ ∀ n j, (W n j).probe = (V n (D.over₁ n j)).probe
  lo_le (n j) : (V n (D.over₁ n j)).lo ≤ (W n j).lo
  hi_le (n j) : (W n j).hi ≤ (V n (D.over₁ n j)).hi
  spans (n) : D.Spans n

namespace Degeneration
variable (D : Degeneration W₀ W)

@[reducible] def whole : Stages c U I := ⟨fun n => ⟨D.M n, D.V n, fun m => |D.weight n m|, fun _ => abs_nonneg _⟩, W.sites, W.countable, D.subset, D.on_lo, D.on_hi⟩

@[reducible] def commonGrading₂ : CommonGrading D.whole W₀ W :=
  ⟨D.over₀, D.over₁, D.part, D.sites.le, subset_rfl, D.on_part, D.vars₀, D.vars, fun n j => by rw [D.probe_over_base], fun n j => by rw [D.probe],
    fun n j => (abs_of_nonneg ((W₀ n).nonneg j)).symm.trans (congrArg _ (D.weight₀ n j)),
    fun n j => (abs_of_nonneg ((W n).nonneg j)).symm.trans (congrArg _ (D.weight_eq n j)), D.fin_part, fun n =>
      ⟨fun _ => Piece.lo_le_hi _, fun j => (D.fin_part n j).le_top.trans (pow_unit _).le, fun j => le_sup_left.trans (D.part_sup n j).le, D.part_inf n,
        fun _ => Piece.lo_le_hi _, fun _ => Piece.lo_le_hi _, fun m => (D.fills₀ n m).telescopes, fun m => (D.fills n m).telescopes⟩⟩

theorem strict : D.commonGrading₂.Strict :=
  ⟨⟨D.sites, D.probe_over_base⟩, ⟨rfl, D.probe⟩, fun n j => (((D.fills n _).le fun _ => inf_le_inf_right _ (Piece.lo_le_hi _)).2 ⟨j, rfl⟩).1.trans inf_le_left, D.hi_le,
    fun n => ⟨D.part_sup n, fun j x => by simpa only [D.vars₀, D.probe_over_base] using D.part_deg n j x⟩⟩

theorem commonGrading₂_gr (X : W₀.Family ι) : D.commonGrading₂.gr X = D.gr X := rfl

end Degeneration

namespace Refinement
variable (R : Refinement V W)

theorem filter_eq {T : Type} [Fintype T] (m : T) {d} : @Finset.filter T (· = m) d .univ = {m} := by ext; simp

theorem inside_over (n j) : (V n (R.over₁ n j)).lo ≤ (W n j).lo ∧ (W n j).hi ≤ (V n (R.over₁ n j)).hi := ((R.fills n _).le fun _ => Piece.lo_le_hi _).2 ⟨j, rfl⟩

@[reducible] def commonGrading₂ : CommonGrading V V W :=
  ⟨fun _ j => j, R.over₁, fun n j => (V n j).hi, R.sites.ge, R.sites.ge, fun n j => R.sites ▸ V.on_hi n j, fun _ _ => rfl, R.vars, fun _ _ => rfl, fun n j => by rw [R.probe],
    fun _ _ => rfl, R.weight, fun _ _ => Piece.fin_hi _, fun n =>
      ⟨fun _ => Piece.lo_le_hi _, fun _ => le_rfl, fun _ => le_rfl, fun _ => inf_eq_right.2 (Piece.lo_le_hi _), fun _ => Piece.lo_le_hi _, fun _ => Piece.lo_le_hi _,
        fun m f => by simp [filter_eq, inf_eq_right.2 (V n m).lo_le_hi], fun m => Fills.telescopes <| (R.fills n m).congr (.refl _)
          (by rintro ⟨j, rfl⟩; exact inf_eq_left.2 ((W n j).lo_le_hi.trans (R.inside_over n j).2)) (by rintro ⟨j, rfl⟩; exact inf_eq_left.2 (R.inside_over n j).2)⟩⟩

theorem strict : R.commonGrading₂.Strict :=
  ⟨⟨rfl, fun _ _ => rfl⟩, ⟨R.sites, R.probe⟩, fun n j => (R.inside_over n j).1, fun n j => (R.inside_over n j).2, fun _ => ⟨fun _ => sup_eq_left.2 (Piece.lo_le_hi _), fun _ _ => le_rfl⟩⟩

theorem commonGrading₂_gr {X : V.Family ι} (h : V.Has X) : R.commonGrading₂.gr X = R.gr X := by
  funext n j; simp [CommonGrading.gr, Regrading.gr, Regrading.sum, filter_eq, gr, inf_eq_left.2 (h.has n _).le_top, sup_eq_left.2 (h.has n _).bot_le]

end Refinement
end Stages
end GaussianFoundations.Points.Construction.Flat
