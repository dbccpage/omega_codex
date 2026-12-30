import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OneStage
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SectionBounds

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Shtuka)
open Divisor (deg Ample)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O} {D E : Divisor (m + 1)}
  {W : Finset (Wall (m + 1))} {x : I → G × Pt (m + 1)} {Y : I → Set (Pt (m + 1))} {z : I → Pt (m + 1)}

theorem uniform {X : Type} [Nonempty X] {Y : I → Set X} {p : I → X → Prop} (h : ∀ z : I → X, (∀ᶠ i in 𝒰, z i ∈ Y i) → ∀ᶠ i in 𝒰, p i (z i)) :
    ∀ᶠ i in 𝒰, ∀ z ∈ Y i, p i z := Weight.eventually_forall (P := fun _ => X) fun z => Ultrafilter.eventually_imp.2 (h z)

scoped instance : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩

theorem continuous_power₂ : Continuous Leaf.pw := continuous_induced_rng.2 <|
  (continuous_const.rpow continuous_neg fun _ => .inl pos.ne').congr fun t => (coe_power₂ t).symm

theorem tendsto_close {B} {y : I → Pt (m + 1)} (h : ∀ᶠ i in 𝒰, y i ∈ B) (d : Tendsto (fun i => dist (y i).entry (z i).entry) 𝒰 (𝓝 0)) :
    Tendsto (fun i => (y i, z i)) 𝒰 (Leaf.Potential.close B) := fun _ k =>
  h.mp ((d.eventually (Stokes.eventually_blob k)).mono fun _ k h => k _ h _ (dist_eq_norm' ..).ge)

theorem Outline.generic_abs (P : Outline) (v : Norm m) (q) (l : Wall (m + 1)) : ∀ᶠ z in ((P.vertex v).over (P.frameCircle q)).generic, l.abs z =
    (P.vertex v).metric l.side z * Finset.univ.sup fun j => ‖(v.1⁻¹ • l).form j‖₊ ^ (z.side l.side).size * Leaf.pw (P.round (v.2 l.side j)) := by
  have e := P.vecMul_basis v (v.1⁻¹ • l)
  rw [smul_inv_smul, Wall.side_smul] at e
  have h := ((P.vertex v).over (P.frameCircle q)).generic_wall l.side (v.1⁻¹ • l).form
  rw [Leaf.Vertex.over_basis, e] at h; exact h

theorem Outline.weight_gauss (P : Outline) {z : Pt (m + 1)} (o : Roots.log z.base ≠ 0) (D) : P.weight (1, 0) z D = ordAt z D := by
  have : P.vertex (1, 0) = Stokes.gauss m := by simp [vertex, Stokes.gauss, funext_iff, Units.ext_iff, P.round_zero]
  simp [weight, this, Stokes.metric_gauss o]

variable (C 𝒰 out) in
structure Levels where
  outline : O → Outline
  level (i) : Level C (outline (out i))
  fine {p : ∀ o, Level C (outline o) → Prop} : (∀ o, Level.Eventually C _ (p o)) → ∀ᶠ i in 𝒰, p _ (level i)
  slack_arbitrarily_small : Tendsto (fun i => (outline (out i)).slack) 𝒰 (𝓝 0)
  slope : ℝ
  slope_pos : 0 < slope
  tendsto_size : Tendsto (fun i => (outline (out i)).area.centre.size) 𝒰 (𝓝 slope)
  off : ∃ c > 0, ∀ᶠ i in 𝒰, ∀ y ∈ (outline (out i)).area.set 0, c ≤ ‖Roots.log y‖
  bounded (v) : ∃ R < 1, ∀ᶠ i in 𝒰, ∀ j, ∀ z ∈ ((level i).list v).piece j, ‖z.entry‖ ≤ R

namespace Levels
variable (Z : Levels C 𝒰 out) (v w : Norm m)

abbrev plan (i : I) := Z.outline (out i)
def disc (i : I) := (Z.plan i).disc (Z.level i).depth

theorem disc_subset (i) : Z.disc i ⊆ (Z.plan i).area.set 0 := Stokes.set_anti _ (by positivity)

theorem based : Based 𝒰 Z.disc Z.slope := ⟨Z.slope_pos, .of_forall fun i _ h => Stokes.log_ne_of_mem (Z.disc_subset i h) le_rfl,
  fun h => Z.tendsto_size.congr' (h.mono fun i h => by simp only [Roots.size, (Z.plan i).norm_eq (Z.disc_subset i h)])⟩

theorem le_quality (f : O → ℕ) : ∀ᶠ i in 𝒰, f (out i) ≤ (Z.level i).quality :=
  Z.fine (p := fun o N => f o ≤ N.quality) fun o => .of_forall fun _ => .of_forall fun _ => (eventually_ge_atTop (f o)).mono fun _ h _ _ => h

theorem tendsto_quality : Tendsto (fun i => (Z.level i).quality) 𝒰 atTop := tendsto_atTop.2 fun k => Z.le_quality fun _ => k

theorem small {U : O → Set G} {r : O → ℝ} (p : ∀ o, U o ∈ 𝓝 1 ∧ 0 < r o) : ∀ᶠ i in 𝒰, let X := (Z.level i).list v
    ∀ j, ∀ x ∈ X.leaves j ×ˢ X.piece j, (X.point j).1⁻¹ * x.1 ∈ U (out i) ∧ dist (X.point j).2.entry x.2.entry < r (out i) :=
  Z.fine (p := fun o N => let X := N.list v; ∀ j, ∀ x ∈ X.leaves j ×ˢ X.piece j, (X.point j).1⁻¹ * x.1 ∈ U o ∧ dist (X.point j).2.entry x.2.entry < r o)
    fun o => .of_forall fun _ => mem_of_superset (mem_pi_of_mem v (mem_inf_of_left (mem_inf_of_right (mem_lift' (prod_mem_prod (p o).1 (Iio_mem_nhds (p o).2))))))
      fun _ h => Eventually.of_forall fun _ _ _ => h

theorem tendsto_round (r) : Tendsto (fun i => ((Z.plan i).round r : ℝ)) 𝒰 (𝓝 r) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (Z.plan i).round_near r) Z.slack_arbitrarily_small)

theorem mem_zone {N : I → ℕ} (t : Tendsto N 𝒰 atTop) (h : x ∈ points 𝒰 Z.disc W) : ∀ᶠ i in 𝒰, (x i).2 ∈ (Z.plan i).zone W (N i) ∧ (x i).2.base ∈ Z.disc i := by
  obtain ⟨r, l, e⟩ := h.1.entry
  filter_upwards [h.1.base, e, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const (sub_pos.2 l),
    (W.finite_toSet.union (finite_range _)).eventually_all.2 fun l k => (h.2 l k).elim fun _ h =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const h.1).mp (h.2.mono fun _ => ge_trans)] with i b e l a
  exact ⟨Outline.mem_zone.2 ⟨Stokes.set_anti _ (le_add_of_le_of_nonneg one_le_two (by simp)) b, a, e.trans (le_sub_comm.1 l)⟩, b⟩

theorem tendsto_metric (h : x ∈ points 𝒰 Z.disc W) (k) (l : ∀ j : Fin (m + 1), v.1 • Wall.coord k j ∈ (W ∪ range (Function.uncurry Wall.coord) : Set _)) :
    Tendsto (fun i => Real.logb ℓ (((Z.plan i).vertex v).metric k (x i).2)) 𝒰 (𝓝 (limMetric 𝒰 v k x)) := by
  rw [limMetric, ← Finset.sup'_univ_eq_ciSup]
  refine (Tendsto.finset_sup'_nhds_apply _ fun j _ => (Z.tendsto_round _).sub (Z.based.tendsto_ord h.1 h.2 (l j))).congr' ?_
  filter_upwards [eventually_all.2 fun j => h.2.pos (l j), Z.based.off h.1] with i p o
  refine eq_of_forall_ge_iff fun c => ?_
  rw [← neg_le_neg_iff (b := Real.logb ..), ← Leaf.negPower_le_negPower (v := -c), pw_neg_logb_of_pos (Leaf.Grids.metric_pos _ o k), Leaf.Vertex.metric, Finset.sup_le_iff, Finset.sup'_le_iff]
  refine forall₂_congr fun j _ => ?_
  rw [Outline.wall_basis, ← pw_neg_logb_of_pos (NNReal.coe_pos.1 (p j)), div_le_iff₀ (by simp), ← Leaf.pw_add, Leaf.negPower_le_negPower, neg_add_le_iff_le_add, sub_le_iff_le_add]; rfl

theorem tendsto_ordAt (h : x ∈ points 𝒰 Z.disc W) (l : D.support ⊆ W) :
    Tendsto (fun i => ordAt (x i).2 D) 𝒰 (𝓝 (Finsupp.linearCombination ℝ (limOrd 𝒰 x) D)) :=
  tendsto_finsetSum _ fun _ k => (Z.based.tendsto_ord h.1 h.2 (.inl (l k))).const_mul _

def pieces (i : I) : Set (Pt (m + 1)) := ⋃ j, ((Z.level i).list v).piece j

theorem generic {p : Outline → Pt (m + 1) → Prop} (h : ∀ (P : Outline) q, ∀ᶠ z in ((P.vertex v).over (P.frameCircle q)).generic, p P z)
    (k : ∀ᶠ i in 𝒰, z i ∈ Z.pieces v i) : ∀ᶠ i in 𝒰, p (Z.plan i) (z i) := by
  filter_upwards [k, Z.fine (p := fun o N => ∀ j, ∀ z ∈ (N.list v).piece j, p (Z.outline o) z) fun o => .of_forall fun q =>
    (eventually_long (Setting.eventually_generic (p := fun _ => p _) (by simpa using h _ q))).mono fun _ h => .of_forall fun _ _ _ => h] with i k h
  exact (mem_iUnion.1 k).elim (h · _)

theorem base_mem (k : ∀ᶠ i in 𝒰, z i ∈ Z.pieces v i) : ∀ᶠ i in 𝒰, (z i).base ∈ Z.disc i := by
  filter_upwards [k, Z.fine (p := fun o N => ∀ j, ∀ z ∈ (N.list v).piece j, z.base ∈ (Z.outline o).disc N.depth) fun o => .of_forall fun q =>
    (eventually_long ((Z.outline o).eventually_pos v q ∅)).mono fun _ h => .of_forall fun _ _ _ j z m => (h j z m).1] with i k h
  exact (mem_iUnion.1 k).elim (h · _)

def ratio (r : Fin 2 → Fin (m + 1) → ℝ) (l : Wall (m + 1)) : ℝ≥0 := Finset.univ.sup fun j => ‖l.form j‖₊ ^ sideSize Z.slope l.side * Leaf.pw (r l.side j)

theorem ratio_pos (r) (l : Wall (m + 1)) : 0 < Z.ratio r l :=
  let ⟨j, n⟩ := Function.ne_iff.1 l.ne_zero; Finset.lt_sup_iff.2 ⟨j, by simp, mul_pos (NNReal.rpow_pos (nnnorm_pos.2 n)) (by simp)⟩

theorem side_pos (k) : 0 < sideSize Z.slope k := by unfold sideSize; split; exacts [one_pos, Z.slope_pos]

theorem tendsto_ratio (k : ∀ᶠ i in 𝒰, z i ∈ Z.pieces v i) (l : Wall (m + 1)) :
    Tendsto (fun i => l.abs (z i) / ((Z.plan i).vertex v).metric l.side (z i)) 𝒰 (𝓝 (Z.ratio v.2 (v.1⁻¹ • l))) := by
  have s : Tendsto (fun i => ((z i).side l.side).size) 𝒰 (𝓝 (sideSize Z.slope l.side)) := by
    unfold Shtuka.side sideSize; split; exacts [by simp [Roots.size_unity], Z.based.size (Z.base_mem v k)]
  have T (j : Fin (m + 1)) := ((tendsto_const_nhds (x := ‖(v.1⁻¹ • l).form j‖₊)).nnrpow s (.inr (Z.side_pos _))).mul
    ((continuous_power₂.tendsto _).comp (Z.tendsto_round (v.2 l.side j)))
  refine (Tendsto.finset_sup_nhds_apply (s := .univ) fun j _ => T j).congr' ?_
  filter_upwards [Z.generic v (fun P q => P.generic_abs v q l) k, Z.base_mem v k, Z.based.log_ne] with i e b o
  rw [e, mul_div_cancel_left₀ _ (Leaf.Grids.metric_pos _ (o _ b) _).ne']; rfl

theorem exists_abs (l : Wall (m + 1)) : ∃ c > 0, ∀ z : I → _, (∀ᶠ i in 𝒰, z i ∈ Z.pieces v i) → Tendsto (fun i => l.abs (z i)) 𝒰 (𝓝 c) := by
  have p : 0 < Finset.univ.sup fun j : Fin (m + 1) => Z.ratio v.2 (v.1⁻¹ • Wall.coord l.side j) := Finset.lt_sup_iff.2 ⟨0, by simp, Z.ratio_pos ..⟩
  refine ⟨_, div_pos (Z.ratio_pos v.2 (v.1⁻¹ • l)) p, fun z k =>
    ((Z.tendsto_ratio v k l).div (Tendsto.finset_sup_nhds_apply fun j _ => Z.tendsto_ratio v k _) p.ne').congr' ?_⟩
  filter_upwards [Z.base_mem v k, Z.based.log_ne] with i b o
  obtain ⟨⟨j, e⟩, h⟩ := Wall.isGreatest_abs (o _ b) l.side
  change _ / (Finset.univ.sup fun j => _ / ((Z.plan i).vertex v).metric l.side (z i)) = _
  rw [← NNReal.finset_sup_div, div_div_div_cancel_right₀ (Leaf.Grids.metric_pos _ (o _ b) _).ne',
    (Finset.sup_le fun j _ => h ⟨j, rfl⟩).antisymm (Finset.le_sup_of_le (Finset.mem_univ j) e.ge), div_one]

theorem mem_points (c : ∃ C, IsCompact C ∧ ∀ᶠ i in 𝒰, (x i).1 ∈ C) (k : ∀ᶠ i in 𝒰, (x i).2 ∈ Z.pieces v i) (W) : x ∈ points 𝒰 Z.disc W :=
  ⟨⟨c, (Z.bounded v).imp fun _ h => ⟨h.1, by filter_upwards [h.2, k] with i h k using (mem_iUnion.1 k).elim (h · _)⟩, Z.base_mem v k⟩, fun l _ =>
    let ⟨_, p, h⟩ := Z.exists_abs v l; ⟨_, half_pos p, (h _ k).eventually_const_le (half_lt_self p)⟩⟩

abbrev point (j : ∀ i, ((Z.level i).list v).J) (i : I) := ((Z.level i).list v).point (j i)

theorem point_pieces (j) : ∀ᶠ i in 𝒰, (Z.point v j i).2 ∈ Z.pieces v i := .of_forall fun i => mem_iUnion.2 ⟨j i, (Setting.Listing.point_mem ..).2⟩

theorem point_mem (j W) : Z.point v j ∈ points 𝒰 Z.disc W := Z.mem_points v ⟨_, L.isCompact_window, .of_forall fun i =>
  subset_closure (((Z.level i).list v).leaves_subset _ (Setting.Listing.point_mem ..).1)⟩ (Z.point_pieces v j) W

def cross : Divisor (m + 1) →ₗ[ℝ] ℝ := let x := Z.point w fun _ => Classical.ofNonempty
  Finsupp.linearCombination ℝ (limOrd 𝒰 x) + ∑ k, (LinearMap.proj k ∘ₗ deg).smulRight (limMetric 𝒰 v k x)

theorem cross_eq (k : ∀ᶠ i in 𝒰, (x i).2 ∈ Z.pieces w i) (D) :
    Finsupp.linearCombination ℝ (limOrd 𝒰 x) D + ∑ k, deg D k * limMetric 𝒰 v k x = Z.cross v w D := by
  have : limOrd 𝒰 x = limOrd 𝒰 (Z.point w fun _ => Classical.ofNonempty) := funext fun l => by
    obtain ⟨c, p, h⟩ := Z.exists_abs w l
    have e {x : I → G × _} (k : ∀ᶠ i in 𝒰, (x i).2 ∈ Z.pieces w i) : limOrd 𝒰 x l = _ :=
      limOrd_eq ((Z.base_mem w k).mp (Z.based.log_ne.mono fun _ h => h _)) ((NNReal.tendsto_coe.2 (h _ k)).logb (b := ℓ) (NNReal.coe_pos.2 p).ne').neg
    rw [e k, e (Z.point_pieces w _)]
  simp [cross, limMetric, this]

def Tight (W : Finset (Wall (m + 1))) (Y : I → Set (Pt (m + 1))) : Prop :=
  ∀ z : I → _, (∀ᶠ i in 𝒰, z i ∈ Y i) → (fun i => ((1 : G), z i)) ∈ points 𝒰 Z.disc W

variable {Z} in
theorem Tight.subset {N : I → ℕ} (h : Z.Tight W Y) (t : Tendsto N 𝒰 atTop) : ∀ᶠ i in 𝒰, ∀ z ∈ Y i, z ∈ (Z.plan i).zone W (N i) ∧ z.base ∈ Z.disc i :=
  uniform (p := fun i z => z ∈ (Z.plan i).zone W (N i) ∧ z.base ∈ Z.disc i) fun z k => by simpa only using Z.mem_zone t (h z k)

theorem tight_pieces (W) : Z.Tight W (Z.pieces v) := fun _ k => Z.mem_points v ⟨{1}, by simp⟩ k W

theorem tight_ball (h : x ∈ points 𝒰 Z.disc W) : Z.Tight W fun i => {z | dist (x i).2.entry z.entry < (Z.plan i).slack ∧ z.base ∈ Z.disc i} := by
  intro z k
  obtain ⟨⟨r, l, e⟩, c, p, o⟩ := And.intro h.1.entry Z.off
  have d := squeeze_zero' (.of_forall fun _ => dist_nonneg) (k.mono fun _ k => k.1.le) Z.slack_arbitrarily_small
  refine ⟨⟨⟨{1}, by simp⟩, ⟨r + (1 - r) / 2, by linarith, ?_⟩, k.mono fun _ => And.right⟩, fun u w => ?_⟩
  · filter_upwards [e, d.eventually_le_const (half_pos (sub_pos.2 l))] with i e d
    exact (norm_le_norm_add_const_of_dist_le (dist_comm (x i).2.entry _ ▸ d)).trans (add_le_add_left e _)
  have B : Leaf.Bounded {z : Pt (m + 1) | ‖z.entry‖ ≤ r ∧ c ≤ ‖Roots.log z.base‖} := ⟨r, l, c, p, fun _ => id⟩
  have t := tendsto_close (B := {z : Pt (m + 1) | ‖z.entry‖ ≤ r ∧ c ≤ ‖Roots.log z.base‖})
    (by filter_upwards [e, o, h.1.base] with i e o b using ⟨e, o _ (Z.disc_subset i b)⟩) d
  obtain ⟨⟨a, s, t⟩, δ, p, b⟩ := And.intro (Leaf.Potential.slow_wall B u.side u.form (𝒰.map _) t) (h.2 u w)
  exact ⟨_, half_pos p, t.eventually_const_le ((half_lt_self p).trans_le (ge_of_tendsto s b))⟩

theorem tendsto_weight (k : ∀ᶠ i in 𝒰, z i ∈ Z.pieces w i) (D) : Tendsto (fun i => (Z.plan i).weight v (z i) D) 𝒰 (𝓝 (Z.cross v w D)) := by
  classical
  rw [← Z.cross_eq v w (x := fun i => (1, z i)) k]
  exact (Z.tendsto_ordAt (Z.tight_pieces w _ z k) le_rfl).add (tendsto_finsetSum _ fun s _ =>
    (Z.tendsto_metric v (Z.tight_pieces w (Finset.univ.image fun j : Fin (m + 1) => v.1 • Wall.coord s j) z k) s (by simp)).const_mul _)

theorem tendsto_height (D) : Tendsto (fun i => (Z.level i).height v D) 𝒰 (𝓝 (Z.cross v v D)) := Z.tendsto_weight v v (Z.point_pieces v _) D

theorem cross_single (l) : Z.cross v v (.single (v.1 • l) 1) = -Real.logb ℓ (Z.ratio v.2 l) := by
  have k := Z.point_pieces v fun _ => Classical.ofNonempty
  have h := Z.point_mem v (fun _ => Classical.ofNonempty) {v.1 • l}
  have := ((NNReal.tendsto_coe.2 (Z.tendsto_ratio v k (v.1 • l))).logb (b := ℓ) (NNReal.coe_pos.2 (Z.ratio_pos ..)).ne').neg
  rw [inv_smul_smul] at this
  refine tendsto_nhds_unique_of_eventuallyEq (Z.tendsto_weight v v k _) this ?_
  filter_upwards [Z.based.off h.1, h.2.pos (l := v.1 • l) (by simp)] with i o p
  rw [NNReal.coe_div, Real.logb_div p.ne' (NNReal.coe_pos.2 (Leaf.Grids.metric_pos _ o _)).ne']
  simp [Outline.weight, ordAt, Wall.ord, -Fin.sum_univ_two, Pi.single_apply, neg_add_eq_sub]

theorem deep_read (D E F) {t} (l : t < -Z.cross v w D) : ∀ᶠ i in 𝒰, Deep t ((Z.level i).read w F ((Z.level i).sec v D E).fn) := by
  filter_upwards [(Z.tight_pieces w D.support).subset Z.tendsto_quality,
    uniform (p := fun i z => t ≤ -(Z.plan i).slack - (Z.plan i).weight v z D) fun z k =>
      (Z.slack_arbitrarily_small.neg.sub (Z.tendsto_weight v w k D)).eventually_const_le (by simpa)] with i a b
  rw [Level.read, LinearMap.sum_apply]
  exact .sum fun j _ => Level.Jets.deep _ j (((Z.level i).sec v D E).le.mono (by simp) (fun z k => (a z (mem_iUnion.2 ⟨j, k⟩)).1) fun z k => by
    simpa [(Z.plan i).rise_eq (a z (mem_iUnion.2 ⟨j, k⟩)).2] using b z (mem_iUnion.2 ⟨j, k⟩))

end Levels
end SteinbergForms.Filling.Limit
