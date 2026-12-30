import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.NeutralBundle

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Compare
open Lin.Sub Filter Topology Stages
open scoped Classical
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {Λ : W.Limit 𝒰 k K} {X : W.Family ι} {Y : K.Sub ι} {E E' : K.Sub Unit} {s : ∀ n, Set (W n).J}
set_option linter.unusedSectionVars false

def keep (s : ∀ n, Set (W n).J) (X : W.Family ι) : W.Family ι := fun n j => if j ∈ s n then X n j else (W n j).bot

theorem fin_keep (h : W.Fin X) (s) : W.Fin (keep s X) :=
  .of (fun n j => by unfold keep; split; exacts [h.piece n j, Piece.fin_bot _]) fun n j => by unfold keep; split; exacts [h.on n j, W.has_bot.on n j]

theorem to_keep (h : Λ.To X Y) (e : Λ.To (W.select s) E) : Λ.To (keep s X) (Y ⊓ E.pow ι) :=
  (h.inf e.pow).of_eq fun n j => by unfold keep select; split; exacts [inf_eq_left.2 (h.has.has n j).le_top, inf_eq_right.2 (h.has.has n j).bot_le]

structure Null (W : Stages c U I) (𝒰 : Ultrafilter I) (f : ∀ n, (W n).J → ℝ) : Prop where
  nonneg (n j) : 0 ≤ f n j
  mean : Tendsto (fun n => (W n).sum fun j => (W n j).size * f n j) 𝒰 (𝓝 0)

namespace Null
variable {f g : ∀ n, (W n).J → ℝ} (h : Null W 𝒰 f)
include h

theorem add (h' : Null W 𝒰 g) : Null W 𝒰 fun n j => f n j + g n j :=
  ⟨fun n j => add_nonneg (h.1 n j) (h'.1 n j), by simpa only [mul_add, Stage.sum_add, add_zero] using h.2.add h'.2⟩

theorem mono (C : ℝ) (p : ∀ n j, 0 ≤ g n j) (l : ∀ n j, g n j ≤ C * f n j) : Null W 𝒰 g := by
  refine ⟨p, squeeze_zero (fun n => Stage.sum_nonneg _ fun j => mul_nonneg (Piece.size_nonneg _) (p n j)) (fun n => ?_) (mul_zero C ▸ h.2.const_mul C)⟩
  rw [← Stage.sum_const_mul]; exact Stage.sum_le _ fun j => by nlinarith [l n j, (W n j).size_nonneg]

theorem to_select (e : Λ.To (W.select s) E) {ε} (p : 0 < ε) : Λ.To (W.select fun n => {j ∈ s n | f n j ≤ ε}) E := by
  refine e.congr ⟨fun n j => ?_, fun n j => ?_⟩ (squeeze_zero (fun n => Stage.dist_nonneg ..) (fun n => ?_) (mul_zero ε⁻¹ ▸ h.2.const_mul ε⁻¹))
  · unfold select; split; exacts [(Piece.fin_hi _).toHas, (Piece.fin_lo _).toHas]
  · unfold select; split; exacts [W.on_hi n j, W.on_lo n j]
  rw [← Stage.sum_const_mul]; refine Stage.sum_le _ fun j => ?_
  have := (W n j).size_nonneg; have := h.1 n j
  by_cases a : j ∈ s n <;> by_cases b : f n j ≤ ε <;> simp only [select, Set.mem_ofPred, a, b, and_self, and_false, false_and, ite_true, ite_false, dist_self] <;>
    try positivity
  rw [dist_of_le (W n j).lo_le_hi, ← Piece.size, le_inv_mul_iff₀ p]; nlinarith

end Null

variable [FiniteDimensional ℝ U] {F : FlatSheaf k U K}

theorem best_keep {x} (N : W.Neutral 𝒰) (h : W.Fin X) (b : W.Best 𝒰 X x) (s) : W.Best 𝒰 (keep s X) x := fun ε p => by
  obtain ⟨t, a⟩ := b _ (half_pos p)
  obtain ⟨t', a'⟩ := N.best_bot (ι := ι) (x := x) _ (half_pos p)
  refine ⟨max t t', (a.and a').mono fun n a => ?_⟩
  rw [← add_halves ε]
  refine le_trans ?_ (add_le_add ((h.price_stageDegreeExcess_antitone n x (le_max_left t t')).trans a.1) ((W.fin_bot.price_stageDegreeExcess_antitone n x (le_max_right t t')).trans a.2))
  refine (Stage.sum_le _ fun j => ?_).trans (Stage.sum_add ..).le
  unfold keep; split; exacts [le_add_of_nonneg_right ((Piece.fin_bot _).price_pieceDegreeExcess_nonneg ..), le_add_of_nonneg_left ((h.piece n j).price_pieceDegreeExcess_nonneg ..)]

theorem whole (g : Λ.Gives F) (e : Λ.To (W.select s) E) (e' : Λ.To (W.select fun n => (s n)ᶜ) E') : F.Whole E E' where
  neutral x := by
    have t := to_keep (Λ.to_top (ι := Unit)) e
    rw [top_inf_eq, pow_unit] at t
    refine g.neutral_of_tendsto t (fin_keep W.fin_top s) (a := fun n => (W n).defect x) (.of_forall fun n => Stage.sum_le _ fun j => ?_) (g.neutral.tendsto_defect x)
    unfold keep; split
    · exact ((W n j).ht_top_le x).trans (by simp [Piece.defect])
    · exact (Piece.ht_bot ..).trans_le ((W n j).defect_nonneg x)
  split Y := by
    obtain ⟨X, h⟩ := Λ.exists_to Y
    refine (((to_keep h e).sup (to_keep h e')).of_eq fun n j => ?_).unique h
    by_cases a : j ∈ s n <;> simp [keep, a, (h.has.has n j).bot_le]

theorem to_select_Φ {M : Master W} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {G : F.Values N} {A} (R : M.Realises Λ G A) (e : Λ.To (W.select s) E) :
    R.limit.To ((M.stages N (M.first A)).select fun i => s i.1) (G.Φ E) :=
  (R.to_Φ e).of_eq fun i j => by by_cases a : j ∈ s i.1 <;> simp only [Master.Φ, select, a, ite_true, ite_false]

end GaussianFoundations.Points.Construction.Flat.Compare
