import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Potentials
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Bernstein
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.ThreeCircles
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.IntegralTranslates
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SizedFibres
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.TubeCovering

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Cells (apart)
open Chow (HasFlatMinorants analyticOn)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O}

open Levels in
theorem Levels.Orders.poles [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {Z : Levels C 𝒰 out} (V : ValuedPow 𝒰 1 K) [IsScaled V]
    [(m + 1).AtLeastTwo] {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (R : Z.Orders) (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) :
    Atom.Poles ((R.twigs centre).filled V) (stdCharts R.back) := by
  refine ⟨fun _ => stdCharts_mem R.back, ?_⟩
  rintro D _ ⟨τ, a, reg, rfl⟩ int
  let T : Z.stages.Twigs := (R.twigs centre).toTwigs
  have wt (x : I → G × Pt (m + 1)) : ((R.twigs centre).filled V).weight x D = Z.stages.weight (1, 0) x D := by
    change Finsupp.linearCombination ℝ (limOrd 𝒰 x) D = _; simp [RegularFormGerms.weight, limMetric_gauss]
  obtain ⟨_, sub, -, on⟩ := Z.stages.exists_on reg
  have deep : Deep (-Z.stages.height (1, 0) D) (Z.stages.value V (1, 0) a) := by
    obtain ⟨_, k, -, e, d⟩ := T.exists_rep V (v := (1, 0)) ⟨Z.stages.isForm V reg, int.le.mono fun x h => le_of_eq_of_le (by simp [limFun_perm]; rfl)
      (h.trans_eq (congrArg _ (wt x)))⟩ Z.stages.countable le_rfl (Stages.Twigs.off V fun i x => (on i x).mono sub)
    rwa [← Z.stages.val_eq V k e, Z.stages.val_eq V reg .rfl] at d
  obtain ⟨p, unit, s⟩ := T.exists_unit V (A := Unit) (fun _ => reg) fun _ => deep
  obtain ⟨s, frac, eq⟩ := s ()
  obtain ⟨⟨W, c, Q⟩, ⟨A, bd⟩, B, lim⟩ := And.intro ((Z.tower centre).mem_proper.1 eq) (And.intro (T.deep frac) (Z.stages.fine (T.mem frac)).limited)
  refine ⟨τ • p, ⟨⟨τ, p, unit.1, rfl⟩, ((R.twigs centre).mem_units V unit.1).2 unit⟩, τ • s, ⟨τ, s, T.mem frac, rfl⟩, R.hasLengths V centre frac (c := 0) (by simp),
    ⟨A, fun x h => ?_⟩, ⟨B, fun x h => (lim x h).perm τ⟩, W, c, fun x h k => ?_⟩ <;> simp only [limFun_perm, Pi.smul_apply, ← smul_mul']
  exacts [((deep_limitBoundedOperator V (bd _ h)).perm τ).trans_eq (congrArg _ ((neg_neg _).trans (wt x).symm)), congrArg _ (Q x h k)]

theorem Levels.Orders.rules [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] {Z : Levels C 𝒰 out} (V : ValuedPow 𝒰 1 K) [IsScaled V]
    [(m + 1).AtLeastTwo] {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (R : Z.Orders) (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o))
    (M : Atom.SpectralGapData (L.toG.prod L.toSL).range) : let Y := (R.twigs centre).filled V; Atom.Circles Y ∧ Atom.Bernstein Y ∧ Atom.Tubular Y ∧ Atom.Level Y :=
  have : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_quality⟩
  have : LocallyCompactSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))
  have := (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin (m + 1)) (R := ℚ_[ℓ])).locallyCompactSpace
  have : LocallyCompactSpace SL(m + 1, ℚ_[ℓ]) := this
  have : NeZero m := .of_gt C.two
  have S := (R.twigs centre).stationary V; have P := R.potentials V centre; have T := R.sized V centre
  ⟨P.circles S T, Atom.bernstein M T (e := (Z.outline · |>.slack)) (fun _ => Outline.slack_pos _) Z.slack_arbitrarily_small P.disc (R.poles V centre) S, Atom.tubular S T.off, T.level S⟩

variable (L) in
theorem exists_rules {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (two : 2 ≤ m) (dense : DenseRange L.toSL) (M : Atom.SpectralGapData (L.toG.prod L.toSL).range) (F : Sheets.Fibre P) :
    ∃ X : Over (L.toG.prod L.toSL).range F, X.filled.Stationary ∧ X.filled.Irreducible ∧
      Atom.Circles X.filled ∧ Atom.Bernstein X.filled ∧ Atom.Tubular X.filled ∧ Atom.Level X.filled := by
  have := L.topGroup; have := L.locallyCompact; have := L.second; have : (m + 1).AtLeastTwo := ⟨two.step⟩
  obtain ⟨_, _, h⟩ := exists_common two le_rfl L.isOpen_window L.nonempty_window
  obtain ⟨X, Z, R, _, e⟩ := h.exists_orders Classical.ofNonempty F
  exact ⟨⟨X, (R.twigs e).filled _⟩, (R.twigs e).stationary _, R.irreducible e _ dense, R.rules _ e M⟩

end SteinbergForms.Filling.Limit
