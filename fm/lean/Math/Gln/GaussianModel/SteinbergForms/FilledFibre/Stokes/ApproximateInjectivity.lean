import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FormAction
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GenericPointHeights

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))} {μ ε δ : ℝ}

theorem generic_dist (v : Vertex m) (c : Rim) (y) : ∀ᶠ z in (v.over c).generic, ‖z.base - y‖₊ = c.size y := (Grids.same_base (v.over c) y).2.2

theorem generic_zone {c : Rim} (h : A.Holds μ c) : ∀ᶠ z in ((gauss m).over c).generic, z ∈ A.zone μ (coords m) 1 := by
  filter_upwards [generic_dist _ c A.centre, A.holes.eventually_all.2 fun h _ => generic_dist (gauss m) c h.1, Grids.generic_le (Grids.margin_log _),
    eventually_all.2 fun k => eventually_all.2 (Vertex.generic_basis ((gauss m).over c) k)] with z a b o w
  refine ⟨⟨a.trans_le h.1, fun x i => (h.2 x i).trans (b x i).ge⟩, fun l i => ?_⟩
  obtain ⟨j, e⟩ : ∃ j, Pi.single j 1 = l.2 := by simpa [coords, Prod.ext_iff] using i
  convert (w l.1 j).ge
  · simpa [gauss] using! (metric_gauss o l.1).symm
  · ext; simp [← e, gauss, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem exists_left_inverse {a : Bop K} {S : Set Site} (c : S.Countable) (o : a.On Sᶜ) (t) :
    ∃ b : Bop K, b.On Sᶜ ∧ Deep (-t) b ∧ (1 - b * a).rank ≤ 1 - a.count t := by
  obtain ⟨b, x, y, -, z⟩ := Stage.exists_near_inverse .one (one_mul a) c o (by simp) t
  refine ⟨b, x, y, le_trans ?_ (z.trans (by simp))⟩
  have h : (Bop.val (1 - a * b)).ker ≤ (Bop.val a).image (Bop.val (1 - b * a)).ker := fun v k => by
    have : v = Bop.val a (Bop.val b v) := by simpa [sub_eq_zero] using k
    exact Lin.Map.mem_image.2 ⟨Bop.val b v, by simp [← this], this.symm⟩
  unfold Bop.rank
  linarith [(rk_mono h).trans (Lin.Map.rk_image_le ..), (Bop.val (1 - a * b)).rk_ker_add_range, (Bop.val (1 - b * a)).rk_ker_add_range]

theorem Weak.read {ι : Type} [Fintype ι] {P ρ} {d : ι → ℝ} {η B Z T f π} (R : L.Jet P ρ d η B Z T f π) {S e} {t : ℝ} (n : Nearly T ε e) (o : π.On T)
    (h : (L.left e S).IsBoundedByPow Z P fun _ => pw t) : Small t (ε * π.rank) (R.read S) := by
  refine ⟨(1 - e) * π * R.read S, ?_, ?_⟩
  · simpa [mul_assoc, R.mul_read, sub_mul, R.read_left _ n.off] using deep_iff_nnnorm_le_power.2 (R.le (h.onto fun _ => And.left))
  · have := π.rank_nonneg; grw [Bop.rank_mul_le_left, (Bop.On.sub (by simp) n.off : (1 - e).On _).rank_mul o disjoint_compl_left, n.rank]

theorem exists_room_off {α : Type} [Countable α] {ε : α → ℝ} {e : α → Bop K} (h : ∀ j, Nearly L.sites (ε j) (e j)) :
    ∃ S : Set Site, S.Countable ∧ L.sites ⊆ S ∧ ∀ T ⊆ Sᶜ, ∀ j, Nearly (L.sites ∪ T) (ε j) (e j) := by
  choose R c o using fun j => (e j).exists_on
  exact ⟨_, L.countable.union (countable_iUnion c), subset_union_left, fun T l j => ⟨((h j).off.inter (o j)).mono fun x u v =>
    v.elim u.1 fun v => l v (.inr (mem_iUnion.2 ⟨j, u.2⟩)), (h j).deep, (h j).rank⟩⟩

theorem gauss_divisorWeight_smul_border_le_powNeg {z} (o : 0 ≤ μ) (h : z ∈ A.zone μ (coords m) 1) {t θ : ℝ} (p : 0 ≤ t) : denominatorBound (t • border m) (-θ) z ≤ pw θ := by
  rw [denominatorBound, bound_eq (log_ne_of_mem h.1 o) (fun l i => one_pos.trans_le (h.2 l i)) (Submodule.smul_mem _ _ border_mem)]
  simpa using! mul_nonneg p (Finset.sum_nonneg fun l n => mul_nonneg (border_nonneg l)
    (by simpa using Potential.neg_le_log₂ (t := 0) (by simpa using h.2 (l.side, l.form) (border_mem (W := coords m) n))) : 0 ≤ low z (border m))

def margin (k : ℕ) : ℚ≥0 := (k.unpair.1 + 1) / (k.unpair.2 + 1)
def gap (k : ℕ) : ℚ := 1 / (k.unpair.2 + 1)

theorem margin_pos (k) : (0 : ℝ) < margin k := by unfold margin; positivity
theorem gap_pos (k) : (0 : ℝ) < gap k := by unfold gap; positivity

theorem exists_level {a b : ℝ} (p : 0 ≤ a) (l : a < b) : ∃ k, a ≤ margin k ∧ 2 * gap k + margin k ≤ b := by
  obtain ⟨j, h⟩ := exists_nat_one_div_lt (show 0 < (b - a) / 3 by linarith)
  refine ⟨Nat.pair ⌊a * (j + 1)⌋₊ j, ?_⟩
  have := Nat.floor_le (show 0 ≤ a * (j + 1) by positivity); have := Nat.lt_floor_add_one (a * (j + 1))
  simp only [margin, gap, Nat.unpair_pair]; push_cast
  generalize (⌊a * (j + 1)⌋₊ : ℝ) = x at *
  constructor <;> field_simp at h ⊢ <;> linarith

variable [m.AtLeastTwo]

variable (L A) in
def edgeCircles (k : ℕ) : Finset Rim := (L.exists_edges Nat.AtLeastTwo.prop (shrink A (margin k)) (gap_pos k)).choose

theorem rims_pairwise_apart_and_holds_margin (k) : (edgeCircles L A k : Set Rim).Pairwise Rim.Apart ∧ ∀ c ∈ edgeCircles L A k, A.Holds (margin k) c := by
  classical
  obtain ⟨a, b, -⟩ := (L.exists_edges Nat.AtLeastTwo.prop (shrink A (margin k)) (gap_pos k)).choose_spec
  have := gap_pos k
  exact ⟨a, fun c i => ⟨(b c i).1.trans (negPower_anti (by simp only [shrink]; push_cast; linarith)),
    fun h j => ((b c i).2 _ (Finset.mem_image_of_mem _ j)).trans' (negPower_anti (by push_cast; linarith))⟩⟩

namespace AnnulusStageData
variable (Z : AnnulusStageData L A)

def core (k : ℕ) : Set (Pt (m + 1)) := Z.reach (edgeCircles L A k) ∩ A.zone (margin k) (coords m) 1

theorem inner_core (k) : A.Inner (margin k) (coords m) (Z.core k) := ⟨(Z.bounded_reach _).subset inter_subset_left, 1, one_pos, inter_subset_right⟩
theorem interior_core (k) : Interior A (coords m) (Z.core k) := ⟨_, margin_pos k, Z.inner_core k⟩

def Passes {V} (X : L.Listing (gauss m) V) (δ : ℝ) (a : G × Pt (m + 1) → Bop K) (p : Set G × ℝ) : Prop :=
  Fine X Z.O p ∧ X.unit = Z.unit ∧ (∀ j, X.piece j ⊆ Z.reach V) ∧ ∑ j, X.share (X.leaves j) * (1 - (a (X.point j)).count δ) ≤ δ

structure Test (k N θ e : ℕ) where
  δ : ℝ
  pos : 0 < δ
  lists : Set (L.Listing (gauss m) (edgeCircles L A k))
  mem : lists ∈ L.long _ _
  out {X a p} : X ∈ lists → Z.Passes X δ a p → (∀ x, (a x).On L.sitesᶜ) → ∀ Y, A.Inner (2 * gap k + margin k) (coords m) Y →
    ∃ r : Request A (coords m), A.Inner (margin k) (coords m) r.set ∧ ∀ S : L.Fun, Good r ((N : ℝ) • border m) 0 S →
      (∀ y ∈ Z.O ×ˢ Z.core k, Weak (y.1 • p.1) (blob y.2 p.2 ∩ Z.core k) δ (pw θ) (L.left (a y) S)) →
        ∃ x : Bop K, Shrinks x (1 / (e + 1)) ∧ (op x • S).IsBoundedByPow univ Y (denominatorBound ((N : ℝ) • border m) (-θ))

theorem nonempty_test (k N θ e) : Nonempty (Z.Test k N θ e) := by
  have pole : (N : ℝ) • border m ∈ poles (coords m) := Submodule.smul_mem _ _ border_mem
  obtain ⟨d, d0, into⟩ := (L.exists_edges Nat.AtLeastTwo.prop (shrink A (margin k)) (gap_pos k)).choose_spec.2.2 (gauss m) _ _ (hasPoles pole)
    (deg_nonneg (smul_nonneg N.cast_nonneg border_nonneg)) θ
  obtain ⟨C, C0, big⟩ := ((eventually_gt_atTop 0).and ((edgeCircles L A k).eventually_all.2 fun c _ => eventually_ge_atTop (Z.unit * c.volume m d))).exists
  let δ : ℝ := 1 / (e + 1) / (θ * C * (1 + (edgeCircles L A k).card) + 2)
  have δ0 : 0 < δ := by positivity
  refine ⟨δ, δ0, _, (into δ δ0).and ((eventually_generic fun c i => generic_zone ((rims_pairwise_apart_and_holds_margin (L := L) k).2 c i)).and
    (eventually_share (ε := 1 / (2 * C)) (by positivity))), fun {X a p} ⟨into, zone, share⟩ ⟨fine, unit, reach, mean⟩ off Y y => ?_⟩
  obtain ⟨Y', θ', y', into⟩ := into Y (by simpa using y)
  rw [inner_shrink, zero_add] at y'
  have inner : A.Inner (margin k) (coords m) (Y' ∪ Z.core k) := let ⟨b, c, p, l⟩ := y'
    ⟨b.union (Z.inner_core k).1, min c 1, by positivity, union_subset (l.trans (A.zone_mono le_rfl inf_le_left))
      (inter_subset_right.trans (A.zone_mono (by linarith [margin_pos k]) inf_le_right))⟩
  refine ⟨⟨_, ⟨_, margin_pos k, inner⟩, θ', 1, one_pos⟩, inner, fun S g weak => ?_⟩
  have sub (j) : X.piece j ⊆ Z.core k := subset_inter (reach j) (zone j)
  have sδ := Shrinks.power (K := K) δ0.le
  have this (j) : Weak (X.leaves j) (X.piece j) (1 - (a (X.point j)).count δ + δ) (pw θ) (op (Bop.power K δ).1 • S) := by
    obtain ⟨b, o, db, r⟩ := exists_left_inverse L.countable (off (X.point j)) δ
    obtain ⟨M, le⟩ := (op (Bop.power K δ).1 • S).exists_le
    obtain ⟨t, l⟩ := exists_nat_negPower_le (c := pw θ / (M + 1)) (div_pos (negPower_pos _) (by positivity))
    have u := (((weak _ ⟨((fine j).1 (X.point_mem j).1).1, sub j (X.point_mem j).2⟩).onto ((fine j).1.trans inter_subset_right)
      (subset_inter (fine j).2 (sub j))).left o db).smul (.power δ)
    simpa [left_sub (by simp : (1 : Bop K).On _) (o.mul (off _)), left_mul o (off _), smul_sub] using
      ((Weak.of_small (le.onto (subset_univ (X.piece j)) (subset_univ (X.leaves j))) (.sub (by simp) (o.mul (off _))) (Bop.small_of_rank (θ := t) r)).mono le_rfl
        (r' := pw θ) (by grw [← (le_div_iff₀ (by positivity)).1 l, ← le_self_add])).add (u.mono le_rfl (by simp [← pw_add]))
  choose f near small using this
  obtain ⟨R, cR, lR, room⟩ := exists_room_off near
  have rank (j) : X.unit * X.share (X.leaves j) * (X.rim j).volume m d ∈ Icc 0 (C * X.share (X.leaves j)) := by
    have := X.unit_pos j; have := (share j).1; have := d0 (.inl 0); have := d0 (.inl 1); have := d0 (.inr (X.rim j))
    exact ⟨by unfold Rim.volume; positivity, by grw [mul_right_comm, unit, big (X.rim j) (X.node j).1.2]⟩
  have one (j) := (rank j).2.trans_lt (show _ < (1 : ℝ) by grw [(share j).2]; field_simp; simp)
  choose π oπ proj rπ using fun j => Bop.exists_proj_rank (K := K) cR (rank j).1 (one j).le
  choose Q cQ oQ using fun j => (π j).exists_on
  have cS := L.countable.union ((countable_iUnion cQ).mono (inter_subset_right (s := Rᶜ)))
  replace oπ (j) : (π j).On (L.sites ∪ Rᶜ ∩ ⋃ j, Q j) := ((oπ j).inter ((oQ j).mono (subset_iUnion Q j))).mono subset_union_right
  obtain ⟨T, cT, iT, dT⟩ := Stage.exists_room (cR.union cS)
  have jets (j) := (X.nonempty_jet (d := d) (p := d0) j 1 (X.measurable j) (X.leaves_subset j) cS subset_union_left (subset_union_left (t := T))
    (iT.mono (by grind)) .one (proj j) (by simp) (oπ j) (by simp [rπ]) (one j)).some
  have g' := Good.stable.smul g sδ.norm_le
  have len (j) : ((jets j).read (op (Bop.power K δ).1 • S)).len θ ≤ θ * C * (X.share (X.leaves j) * (1 - (a (X.point j)).count δ + δ)) := by
    have := (Bop.rank_nonneg _).trans (near j).rank
    refine ((Weak.read (jets j) (ε := 1 - (a (X.point j)).count δ + δ)
      (by rw [union_assoc L.sites]; exact room _ (union_subset inter_subset_left (disjoint_union_left.1 dT).1.subset_compl_left) j) ((oπ j).mono subset_union_left) (small j)).len_le (s := 0)
      (deep_iff_nnnorm_le_power.2 ((jets j).le ((g'.2.onto fun _ i => .inr (sub j i.1)).weaken fun z i => ?_))) θ.cast_nonneg).trans (by grw [sub_zero, rπ, (rank j).2]; linarith)
    simpa using gauss_divisorWeight_smul_border_le_powNeg (θ := 0) (margin_pos k).le (sub j i.1).2 N.cast_nonneg
  obtain ⟨x, sx, deep⟩ := shrinks_sum .univ (P := fun j x => Deep θ ((jets j).read (op (Bop.power K δ).1 • S) * x))
    (fun _ _ _ d l => (d.mul (deep_zero_iff.2 l) (by simp)).of_eq (mul_assoc ..)) fun j _ => (exists_shrinks_deep _ θ).imp fun _ => .imp_left (·.mono (len j))
  replace g' := Good.stable.smul g' sx.norm_le
  refine ⟨_, ((sδ.mul sx).mul sδ).mono ?_, ?_⟩
  · simp only [← Finset.mul_sum, mul_add (X.share _), Finset.sum_add_distrib]
    grw [mean, X.sum_share fun _ => δ]; simp [δ]; field_simp; linarith
  simp only [op_mul, mul_smul]
  exact ((into jets _ (g'.1.mono subset_union_left le_rfl) (coarseBound_zero_eq_gauss_bound ▸ g'.2.onto subset_union_left) fun j => by
    rw [map_smul, ← coarseBound_zero_eq_gauss_bound, (Z.interior_core k).divisorWeight_eq_powNeg_of_interior pole (sub j (X.point_mem j).2)]
    exact (deep_iff_nnnorm_le_power.1 (deep j (by simp))).trans (by simpa [← pw_add] using low_anti ((Z.interior_core k).log_ne (sub j (X.point_mem j).2)) (zero_mem _) pole (smul_nonneg N.cast_nonneg border_nonneg))).smul _).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (.power _)]; simp [denominatorBound, ← mul_assoc, ← pw_add]

end AnnulusStageData
end SteinbergForms.Filling.Stokes
