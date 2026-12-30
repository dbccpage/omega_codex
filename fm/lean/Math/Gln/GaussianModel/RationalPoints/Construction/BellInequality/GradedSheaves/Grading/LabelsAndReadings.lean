import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FactorTests
import Gln.GaussianModel.RationalPoints.Construction.Reading.SubquotientDescent
import Gln.GaussianModel.Foundations.Galois.Label.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Filter Topology MeasureTheory Galois Poincare

namespace Carry
variable {K K' : Lin} [Ranked K] [Ranked K'] {T : Type} [MeasurableSpace T] (g : Label K T) (ψ : Spec K K')

open Classical in
variable (K) in
def const (t : T) : Label K T where
  event B := if MeasurableSet B ∧ t ∈ B then ⊤ else ⊥
  law := .dirac t
  prob := inferInstance
  union {A B} a b := by by_cases t ∈ A <;> simp [*]
  rk_eq {A} a := by by_cases t ∈ A <;> simp [*, Measure.real]
  junk a := by simp [a]

theorem exists_label_of_disjoint (h : ∀ B, MeasurableSet B → ψ (g B) ⊓ ψ (g Bᶜ) = ⊥) : ∃ g' : Label K' T, g'.law = g.law ∧ ∀ B, g' B = ψ (g B) := by
  refine ⟨⟨fun B => ψ (g B), g.law, g.prob, fun {A B} a b => ?_, fun a => by simp [g.rk_eq a], fun a => by simp [g.junk a]⟩, rfl, fun _ => rfl⟩
  refine (eq_of_le_of_rk_le (g.union a b ▸ ψ.sup_le ..) (le_trans ?_ (rk_mono (sup_le_sup_left (ψ.mono (g.mono b (Set.sdiff_subset (t := A)))) _)))).symm
  have z : ψ (g A) ⊓ ψ (g (B \ A)) = ⊥ := le_bot_iff.1 (h A a ▸ inf_le_inf_left _ (ψ.mono (g.mono a.compl fun _ => And.right)))
  have r := rk_sup_add_inf (ψ (g A)) (ψ (g (B \ A)))
  simp only [z, rk_bot, add_zero, Spec.rk_eq] at r ⊢
  rw [r, g.rk_eq a, g.rk_eq (b.diff a), g.rk_eq (a.union b), ← Set.union_sdiff_self]; exact measureReal_union_le ..

theorem exists_label [MetricSpace T] [BorelSpace T] (h : ∀ B, MeasurableSet B → g.law (frontier B) = 0 → ψ (g B) ⊓ ψ (g Bᶜ) = ⊥) :
    ∃ g' : Label K' T, g'.law = g.law ∧ ∀ B, g' B = ψ (g B) := by
  have lim {A : ℕ → Set T} {B} (a : ∀ n, MeasurableSet (A n)) (b : MeasurableSet B) (t : Tendsto (fun n => g (A n)) atTop (𝓝 (g B)))
      (h : ∀ n, ψ (g (A n)) ⊓ ψ (g (A n)ᶜ) = ⊥) : ψ (g B) ⊓ ψ (g Bᶜ) = ⊥ := by
    have t' : Tendsto (fun n => g (A n)ᶜ) atTop (𝓝 (g Bᶜ)) := by
      rw [tendsto_iff_dist_tendsto_zero] at t ⊢
      simpa only [g.dist_eq (a _).compl b.compl, g.dist_eq (a _) b, compl_symmDiff_compl] using t
    exact tendsto_nhds_unique (((ψ.continuous.tendsto _).comp t).inf_nhds ((ψ.continuous.tendsto _).comp t')) (by simp [h])
  refine exists_label_of_disjoint g ψ fun B b => ?_
  choose F sub closed small using fun n : ℕ => b.exists_isClosed_sdiff_lt (measure_ne_top g.law B) (ε := .ofReal (1 / (n + 1))) (by positivity)
  refine lim (fun n => (closed n).measurableSet) b (tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat) fun n => ?_
  · rw [g.dist_eq (closed n).measurableSet b, symmDiff_of_le (sub n)]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (small n).le
  obtain ⟨r, t, p⟩ := exists_null_frontiers_thickening g.law (F n)
  have m i : MeasurableSet (Metric.thickening (r i) (F n)) := Metric.isOpen_thickening.measurableSet
  refine lim m (closed n).measurableSet (g.tendsto m (closed n).measurableSet fun x => ?_) fun i => h _ (m i) (p i).2
  by_cases i : x ∈ F n
  · exact .of_forall fun j => iff_of_true (Metric.self_subset_thickening (p j).1 _ i) i
  · exact (t.eventually (Metric.eventually_notMem_thickening_of_infEDist_pos ((closed n).closure_eq.symm ▸ i))).mono fun _ k => iff_of_false k i

end Carry

namespace FlatSheafReading
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] {ι E : Type} [Finite ι] [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  {K K₀ K' K₀' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] [Ranked K'] [Module k K'.M] [Linear k K']
  [Ranked K₀'] [Module k K₀'.M] [Linear k K₀'] {F : FlatSheaf k (Fin 2 → E) K} {F₀ : FlatSheaf k (Fin 2 → E) K₀} {F' : FlatSheaf k (Fin 2 → E) K'}
  {F₀' : FlatSheaf k (Fin 2 → E) K₀'} {y : FlatSheafReading Unit F} {y₀ : FlatSheafReading Unit F₀} {y' : FlatSheafReading Unit F'} {y₀' : FlatSheafReading Unit F₀'} {φ : Emb K K'}
  {φ₀ : Emb K₀ K₀'}

theorem _root_.GaussianFoundations.Points.Construction.Descends.of_emb {X : Type} [Variety k X] (φ : Emb K K') [φ.KeepsScalars k] (P : LPoint X K) : Descends φ.toLax P :=
  ⟨fun _ => φ.rk_eq _, fun f _ _ a b e => by rw [P.image f a b e]; exact φ.map_scalarMap ..⟩

theorem Rounded.induces {V} {Y : Fin 2 → K.Sub ι} {t w c δ} (h : y.Rounded V Y t w c δ) (i : y.Induces φ.toLax y')
    (n : ∀ x {ι : Type} [Finite ι] {X : K.Sub ι}, F.Neutral x X → F'.Neutral x (φ X)) : y'.Rounded (φ V) (fun i => φ (Y i)) t w c δ := by
  obtain ⟨P, H, θ, b, bij, neutral, r, s, h⟩ := h
  refine ⟨P, H, φ.onMap θ, b, φ.onMap_bijective bij, fun x => φ.map_graph (f := θ) ▸ n x (neutral x), r, s, fun j => ?_⟩
  simpa only [pull, i H, ← Lax.map_pow, ← Hom.map_inf, ← Hom.map_image, Emb.le_iff, Emb.rk_eq] using h j

theorem Testable.induces {γ g gr m} {gr' : Spec K₀' K'} (h : y₀.Testable y γ g gr m) (i₀ : y₀.Induces φ₀.toLax y₀') (i : y.Induces φ.toLax y')
    (n₀ : ∀ x {ι : Type} [Finite ι] {X : K₀.Sub ι}, F₀.Neutral x X → F₀'.Neutral x (φ₀ X))
    (n : ∀ x {ι : Type} [Finite ι] {X : K.Sub ι}, F.Neutral x X → F'.Neutral x (φ X))
    (e : ∀ {ι : Type} [Finite ι] (Y : K₀.Sub ι), gr' (φ₀ Y) = φ (gr Y)) : y₀'.Testable y' (γ.image φ₀) (g.image φ) gr' m := fun v =>
  (h v).imp fun _ h => h.mono fun _ h => h.mono fun _ h δ p =>
    let ⟨ι, _, w, ρ, Y₀, Y, a, b, c, d, h⟩ := h δ p
    ⟨ι, ‹_›, w, ρ, fun i => φ₀ (Y₀ i), fun i => φ (Y i), a, b, c, by simpa only [e, Emb.excess_hom_eq] using d, fun x l => (h x l).imp fun _ h =>
      ⟨h.1, fun C ψ B s m => ⟨fun z => ((h.2 C ψ B s m).1 z).induces i₀ n₀, fun z => ((h.2 C ψ B s m).2 z).induces i n⟩⟩⟩

private theorem isStep_of_neutral {x A s} (n : F.Neutral x A) : F.IsStep x A s (if 0 ≤ s then ⊤ else ⊥) := by
  have f := F.fin_of_neutral n
  split_ifs with p
  · constructor <;> simp [F.h0_self f, F.h1_of_nonneg (F.isBundleQuotientAlong_bot f) n p, F.h0_of_nonpos (F.isBundleQuotientAlong_top f) n (neg_nonpos.2 p)]
  · have p := le_of_not_ge p
    constructor <;> simp [F.h1_of_nonneg (F.isBundleQuotientAlong_top f) (Class.top _) (neg_nonneg.2 p), F.h0_of_nonpos (F.isBundleQuotientAlong_bot f) (Class.bot _) p]

open scoped ComplexOrder in
theorem labelled_zero [Uncountable k] (n : ∀ H j x, F.Neutral x (y.div H fun p => line (p j))) (u : E) : y.Labelled u (Carry.const K 0) := by
  refine ⟨fun B => ?_, by simp [Carry.const, Matrix.PosSemidef.zero], fun H i a s => ?_⟩
  · dsimp only [Carry.const]; split
    exacts [⟨by simp, fun _ => .top⟩, ⟨by simp, fun _ => .bot⟩]
  have A : (y.div H).In (F.Neutral (Pi.single i u)) := ⟨by simp, fun j => n H j _⟩
  have m : MeasurableSet {m : Matrix Unit Unit ℂ | rowHeight a m ≤ (H : ℝ) ^ 2 * s} := measurableSet_le (by unfold rowHeight; fun_prop) (by fun_prop)
  have e : Carry.const K 0 {m | rowHeight a m ≤ (H : ℝ) ^ 2 * s} = if 0 ≤ s then ⊤ else ⊥ := by simp only [Carry.const, m]; simp [rowHeight]
  rw [e]; exact isStep_of_neutral (A.point _ _)

end FlatSheafReading
end GaussianFoundations.Points.Construction
