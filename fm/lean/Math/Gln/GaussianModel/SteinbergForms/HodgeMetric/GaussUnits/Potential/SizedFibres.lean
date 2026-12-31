import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.GaussBall
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SequenceSections

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O}
  [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {Z : Levels C 𝒰 out} (V : ValuedPow 𝒰 1 K) [IsScaled V] [(m + 1).AtLeastTwo]
  {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (R : Z.Orders) (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o))

theorem Levels.Orders.sized : Atom.Sized ((R.twigs centre).filled V) := ⟨Z.based, Z.off.imp fun _ => .imp_right (·.mono fun i h y m => h y (Z.disc_subset i m)), fun l => by
  change (ℓ : ℝ) ^ (-Z.cross (1, 0) (1, 0) (.single l 1)) = ‖l.form‖ ^ sideSize Z.slope l.side
  have e := Z.cross_single (1, 0) l; rw [one_smul] at e
  rw [e, neg_neg, Real.rpow_logb pos one_lt.ne' (NNReal.coe_pos.2 (Z.ratio_pos _ l)), ← coe_nnnorm, ← NNReal.coe_rpow, Pi.nnnorm_def,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ (NNReal.monotone_rpow_of_nonneg (Z.side_pos l.side).le) (NNReal.zero_rpow (Z.side_pos _).ne')]
  simp [Levels.ratio, Function.comp_def]⟩

end SteinbergForms.Filling.Limit
