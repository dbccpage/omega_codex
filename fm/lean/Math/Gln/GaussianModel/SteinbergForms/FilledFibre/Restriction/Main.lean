import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Ring
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.AnnulusUnits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Units
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] [m.AtLeastTwo]
  {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦}

variable (L) in
structure Shared extends Common L where
  back : Stage.Back L
  unit_eq : unit = listUnit L
  leaves_eq : leaves = back.home
  full : toCommon.Full

instance : Nonempty (Shared L) := have b : Stage.Back L := Classical.ofNonempty
  let ⟨C, u, l, f⟩ := Limit.exists_common_unit Nat.AtLeastTwo.prop b.subset b.isOpen b.nonempty; ⟨C, b, u, l, f⟩

variable (𝒦) in
structure Built (S : Shared L) where
  {I O : Type}
  {𝒰 : Ultrafilter I}
  {out : I → O}
  V : ValuedPow 𝒰 1 K
  [isScaled : IsScaled V]
  levels : Levels S.toCommon 𝒰 out
  orders : levels.Orders
  depth : ∃ t, ∀ o, (levels.outline o).area.depth = t
  back : orders.back = S.back
  pt : O → Leaf.Roots SteinbergRankThree.Half.Cl
  centre (o : O) : (levels.outline o).area.centre = Leaf.Roots.up (pt o)
  index : O → ℕ
  trace : ℕ → Ultrafilter (Leaf.Roots ℂ_[ℓ])
  eventually_iff {p : ℕ → _ → Prop} : (∀ᶠ i in 𝒰, p (index (out i)) (levels.plan i).area.centre) ↔ ∀ᶠ k in 𝒦, ∀ᶠ y in trace k, p k y

attribute [instance] Built.isScaled

variable {S : Shared L} {F : Sheets.Fibre P}

abbrev Built.of (X : Indexed F) (Z : Levels S.toCommon (uiter 𝒦 X.power.inner) X.outer) (R : Z.Orders) (d : ∃ t, ∀ o, (Z.outline o).area.depth = t) (b : R.back = S.back)
    (c : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (X.pt o)) : Built 𝒦 S :=
  ⟨X.power.V, Z, R, d, b, X.pt, c, (X.index · |>.1), fun k => (P.inner k).map fun j => Leaf.Roots.up (F.pt (k, j)), fun {p} => by
    refine (eventually_congr (q := fun i => p i.1 (Leaf.Roots.up (F.pt (i.1, X.out i.2))))
      (X.pt_outer.mono fun i e => by rw [c, e, X.base_pt, X.index_outer])).trans (eventually_uiter.trans (eventually_congr (.of_forall fun k => ?_)))
    rw [Ultrafilter.coe_map, ← (P.inner k).unique (X.tendsto_out k)]; rfl⟩

namespace Built
variable (B : Built 𝒦 S)

instance : Unbounded B.𝒰.1 := B.levels.stages.unbounded

def IsGeneric (c : Leaf.Rim) : Prop := ∀ k x, ∀ᶠ y in B.trace k, ‖y - x‖₊ = c.size x

abbrev twigs := B.orders.twigs B.centre
abbrev fibre := B.twigs.fibre B.V
abbrev filled := B.twigs.filled B.V

theorem filled_fibre : B.filled.toFibre = B.fibre := rfl
theorem stationary : B.filled.Stationary := B.twigs.stationary _
theorem bumps : B.filled.Bumps := B.orders.bumps _ B.centre

def place (x : B.fibre.Pt) : Ultrafilter (G × Pt (m + 1)) := B.𝒰.map (B.orders.back.rep <| x ·)

theorem tendsto_wall (k) : ∀ᶠ x in B.fibre.gauss.mean.ae, Tendsto (·.2.wall k (Pi.single 0 1)) (B.place x).1 (𝓝 1) := B.levels.stages.ae_mean _ fun j => by
  have t := (Limit.continuous_power₂.tendsto _).comp (B.levels.tendsto_weight (1, 0) (1, 0) (B.levels.point_pieces _ j) (.single (.coord k 0) 1))
  rw [show B.levels.cross _ _ _ = 0 from (B.levels.tower B.centre).height_coord 0 k 0, Leaf.negPower_zero] at t
  obtain ⟨⟨-, -, b⟩, a⟩ := B.levels.point_mem (1, 0) j ∅
  obtain ⟨δ, p, a⟩ := a (.coord k 0) (.inr ⟨(k, 0), rfl⟩)
  refine tendsto_map'_iff.2 (t.congr' ?_)
  filter_upwards [a, b] with i a b
  have o := log_ne_of_mem (B.levels.disc_subset i b) le_rfl
  simp only [Function.comp, Outline.weight_gauss _ o, Stage.Back.rep, Leaf.Shtuka.wall_sl_smul o, Limit.ordAt, Finsupp.linearCombination_single, one_smul]
  exact Limit.pw_neg_logb_of_pos (p.trans_le a)

end Built

variable (B : Fin 2 → Built 𝒦 S)

structure Passage (X : Region L) where
  ruled : X.Z.Ruled S.back
  holds (i) : X.Holds (B i).levels
  index_eq (i) : (holds i).index = (B i).index
  res (i) : X.Restriction (B i).fibre
  isLimit (i) : (holds i).IsLimit (B i).orders (B i).centre (B i).V (res i)
  stokes : (X.annulus res).Stokes
  deepStokes : (X.annulus res).DeepStokes

namespace Passage
variable {B} {X : Region L} (p : Passage B X)

abbrev annulus : Annulus (B · |>.fibre) := X.annulus p.res

theorem bounds (i) : (p.res i).Bounds (B i).place := have r := (B i).back ▸ p.ruled
  ⟨(p.isLimit i).mem_sec r, (p.isLimit i).mem_germs, fun h => ((p.isLimit i).deep r h).filter_mono ((B i).levels.stages.ae_le_large _ _), (B i).tendsto_wall⟩

theorem fibre_pair_annulus_rich : p.annulus.Rich := Region.annulus_rich p.bounds

theorem cuts {j lab} (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (kind : ∀ y ∈ X.A.set 0, Cover.Points.HasKind j y) (col : Colouring L lab) :
    p.annulus.Cuts (fun i y => sideOf j lab ((B i).place y)) (ℓ ^ j) := Region.cuts p.bounds big kind col fun _ => .of_forall fun _ => side_mem _

end Passage

variable (S) in
abbrev Shared.region {A} (Z : AnnulusStageData L A) (𝒦 : Ultrafilter ℕ) (free : (𝒦 : Filter ℕ) ≤ atTop) : Region L :=
  have := Grows.mk ⟨id, free⟩; ⟨A, Z, 𝒦, S.room 4, S.countable 4⟩

theorem nonempty_passage {A c} (g : Geometry A c) (free : (𝒦 : Filter ℕ) ≤ atTop) (generic : ∀ i, (B i).IsGeneric (c i)) {Z : AnnulusStageData L A} (ruled : Z.Ruled S.back) :
    Nonempty (Passage B (S.region Z 𝒦 free)) := by
  let X := S.region Z 𝒦 free
  have room : (X.sites \ L.sites).Infinite := (S.infinite 3).mono (sdiff_subset_sdiff_right (S.sites_subset 3))
  let H (i) : X.Holds (B i).levels := ⟨(B i).index, fun s h => ((B i).eventually_iff (p := fun k _ => k ∈ s)).2 (by simpa using h), .rfl,
    (S.leaves_eq.trans ruled.home.symm).le, _, g.pos, ((B i).eventually_iff (p := fun _ => (· ∈ A.set g.margin))).2 <| .of_forall fun k =>
      (g.special.eventually_all.2 fun x _ => generic i k x).mono fun _ h => (g.general h).1⟩
  have r (i) : X.Z.Ruled (B i).orders.back := (B i).back ▸ ruled
  have follows (i) : (H i).Follows ((B i).trace ·) := fun _ => (B i).eventually_iff.1
  choose ρ lim using fun i => (H i).exists_restriction (B i).orders (B i).centre (B i).V (r i) fun p u =>
    have h : p = 0 ∨ ∃ E ∈ poles (coords m), E ≤ 0 ∧ X.AnnulusValuationGe p.1 (low ·.2 E) := .inr ⟨0, zero_mem _, le_rfl, u.2.1.mono fun _ => by simp⟩
    Region.Staged.length_eq (X := X) g room generic u ((H i).integral _ _ _ (r i) (W := coords m) (zero_mem _) h) ((H i).off_sites _ p)
      ((H i).staged _ _ _ (r i) (follows i) S.unit_eq (B i).depth.choose_spec (fun _ => border_mem) (fun _ => border_mem) fun _ _ => by rwa [sub_self])
  have h := stokes (X := X) g room generic (ρ := ρ) fun i => Region.Restriction.Staged.alike fun a q e h W _ d => by
    have ps (j) := (d (a.source j) (by simp [Ring.Matrix.divisors])).2; have pt (j) := (d (a.target j) (by simp [Ring.Matrix.divisors])).2
    convert (H i).staged (B i).orders (B i).centre (B i).V (r i) (follows i) S.unit_eq (B i).depth.choose_spec ps pt h using 2
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.map_apply, (B i).fibre.gauss.act_congr ((ρ i).acts' (a.source_primitive v) (a.target_primitive u) (a.mem u v)).1
      (.of_mem ((H i).integral _ _ _ (r i) (sub_mem (pt u) (ps v)) (h u v)).mem ((H i).off_sites _ _)) (e u v ▸ (lim i).incl _)]
    rfl
  exact ⟨ruled, H, fun _ => rfl, ρ, lim, h.1, h.2⟩

end SteinbergForms.Filling.Stokes
