import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.FrameProducts

noncomputable section
namespace SteinbergForms.Filling.Stokes.DiscJoinLifting
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open SteinbergForms.Leaf.Potential (lg Slow)
open Stage (Back SectionFractionData Blocks Swap mix)
open Cells (apart CellParameters Shape)
open Limit (Common Outline Level)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {Y : Set (Pt (m + 1))}
  {T Z : Set Site} {e u : Bop K} {φ : L.Fun} {c : Rim} {z : Pt (m + 1)} {x r t δ ε μ : ℝ} {Q : ℕ}

open Cells in
theorem eventually_lift (h : Leaf.Bounded Y) (p : 0 < δ) :
    ∀ᶠ i in 𝓝[>] 0, ∀ z ∈ Y, ∀ y, ‖z.base - y‖ ≤ i → ∀ r > 0, ∃ w, apart z w ≤ δ ∧ ‖w.base - y‖ ≤ r := by
  obtain ⟨𝒜, f, -, cov, k⟩ := exists_atlas h
  have := f.to_subtype
  obtain ⟨a, C, small⟩ := ((eventually_all.2 fun j : 𝒜 => (k j j.2).2.2).and (shell_small h.tame p)).exists
  obtain ⟨η, H, q⟩ := ((eventually_all.2 fun j => (C j).some.eventually_depths 0 one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨M, H, l⟩ := ((eventually_all.2 H).and (eventually_all.2 fun j => eventually_ge_atTop (C j).some.M)).exists
  filter_upwards [Ioc_mem_nhdsGT (Local.p_rpow_pos (-M))] with _ o z m y d r pr
  replace d := d.trans o.2; replace pr := lt_min pr (Local.p_rpow_pos (-M))
  obtain ⟨j, i, u⟩ := cov z m
  replace u := Leaf.Potential.subset_of_around (k j i).1 u
  obtain ⟨ε, H, e⟩ := ((H ⟨j, i⟩ _ pr).and self_mem_nhdsWithin).exists
  have X := ((C ⟨j, i⟩).some.pieces (Z := (univ : Set Unit)) (v := Empty.elim) (z := fun _ => z) (l _)
    ⟨⟨nofun, fun _ _ _ => ⟨∅, by simp⟩⟩, fun _ _ => .const _, h.tame.mono (by simpa)⟩ (fun _ _ => u) (.const y)
    fun _ _ => d.trans (Local.p_rpow_le.2 (by simpa using l ⟨j, i⟩))).hasMass (y := ()) trivial
  obtain ⟨Z, ag, deg⟩ := X ε e
  obtain ⟨n, b, ⟨ν, _, β, c, B, s⟩, eq⟩ := deg.exists
  replace H := H z u y Z d ag 0 le_rfl
  have pos := X.pos ⟨z, ((H _ ⟨min_le_right .., le_rfl⟩).2 le_rfl ⟨self_mem_shell h.tame m _ _, d⟩).1⟩
  obtain ⟨𝕜, ⟨S⟩⟩ := s.eventually.exists
  obtain ⟨κ, cauchy⟩ := (S.eventually_cauchy (Shape.equationValuation_nonneg (S := ⟨a, η, _⟩) q le_rfl pr (min_le_right ..))).exists
  by_contra none
  have zero (v) : S.c v 0 (S.β v) = 0 := norm_le_zero_iff.1 <| le_of_forall_gt_imp_ge_of_dense fun t p =>
    (cauchy (t := κ - Real.logb ℓ t) (.of_polys (S.β_mem v)) (fun w i => have i := (H _ ⟨le_rfl, min_le_right ..⟩).1 i
      (none ⟨w, small z m _ w i.1, i.2.trans (min_le_left ..)⟩).elim) v 0).trans_eq (by simp [wt, Real.rpow_logb Leaf.ell_gt_zero Leaf.ell_gt.ne' p])
  obtain rfl : b = 0 := by simpa [zero] using S.split.trace.symm
  exact eq.not_lt (mul_pos pos (pow_pos (mod_cast NeZero.pos ℓ) _))

variable (L) in
theorem exists_back {O N : Set G} (o : IsOpen O) (n : O.Nonempty) (p : N ∈ 𝓝 1) (s : O * N ⊆ L.window) : ∃ b : Back L, b.home = O := by
  classical
  obtain ⟨C, c, h⟩ := L.cocompact o n
  choose γ h k using (h · 1)
  exact ⟨⟨O, N, o, p, s, _, c.insert 1, fun g => if g ∈ O then 1 else γ g, fun g => by split <;> simp [*],
    fun g => by split; simp; simpa using .inr (mul_one (L.toSL (γ g)) ▸ k g), by simp +contextual⟩, rfl⟩

variable (A μ) in
theorem eventually_inside : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ A.set μ, ∀ x, ‖x - y‖ ≤ r → x ∈ A.set μ := by
  filter_upwards [Ioc_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos (A.depth + μ))),
    A.holes.eventually_all.2 fun h _ => Ioo_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos (h.2 - μ)))] with r a b y i x l
  exact ⟨by simpa using Leaf.nn_add_le (l.trans a.2) i.1, fun h j => le_of_not_gt fun k =>
    (i.2 h j).not_gt (by simpa using Leaf.nn_sub_lt k (show ‖x - y‖₊ < _ from l.trans_lt (b h j).2))⟩

theorem vertex_gauss (P : Outline) : P.vertex (1, 0) = gauss m := by
  simp only [Outline.vertex, gauss, Leaf.Vertex.mk.injEq, funext_iff, Units.ext_iff]; simp [P.round_zero]

theorem weight_gauss (P : Outline) (o : Roots.log z.base ≠ 0) (D) : P.weight (1, 0) z D = -low z D := by
  simp [P.weight_gauss o, Limit.ordAt, low, Finsupp.linearCombination_apply, Wall.ord]; rfl

theorem fence_subset [F : Fence W] (d : D ∈ poles W) : Limit.fence D.support ⊆ W := by
  classical exact Finset.union_subset (Finset.image_subset_iff.2 fun _ i => d i) F.subset

theorem count_le_of_kernel {a b : Bop K} (p : 0 < δ) (h : ∀ y : Bop K, Deep 0 y → Deep (t + δ) (a * y) → Deep (t + δ / 2) (b * y)) :
    b.count t ≤ a.count (t + δ) := by
  obtain ⟨e, i, r, d⟩ := (Bop.small_count (t + δ) a).exists_right
  exact Bop.Small.count_le (θ := t + δ / 2) ⟨b * e, mul_one_sub b e ▸ h _ (Deep.one.sub i.deep) d, (Bop.rank_mul_le_right ..).trans r⟩

variable (L) in
theorem eventually_fills [Fence W] (a : D.Ample) (d : D ∈ poles W) (p : 0 < ε) : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (C : Common L) (P : Outline), P.slack ≤ s →
    Level.Eventually C P fun N => ∃ (π : _) (R : (N.list (1, 0)).Jets ((1 + s) • Sum.elim D.deg 1) (C.room 2) N.cut π), Blocks (C.room 1) π ∧
      (∑ j, π j).rank ≤ 2 * (N.sec (1, 0) D D).top.rank ∧
      (∑ j, π j).rank - (∑ j, (R j).read (N.frame D)).count (-N.height (1, 0) D + s) ≤ ε * (N.sec (1, 0) D D).top.rank := by
  have v : 0 < D.volume := Limit.Levels.volume_eq a ▸ pow_pos (mul_pos (a 0) (a 1)) m
  have lim {f g : ℝ → ℝ} (l : f 0 < g 0) (a : Continuous f) (b : Continuous g) : ∀ᶠ s in 𝓝[>] 0, f s < g s :=
    nhdsWithin_le_nhds ((a.tendsto 0).eventually_lt (b.tendsto 0) l)
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    lim (f := fun s => (1 + s) ^ (2 * m + 1) * D.volume) (g := fun s => 2 * ((1 - s) ^ (2 * m + 1) * D.volume)) (by simp [v]) (by fun_prop) (by fun_prop),
    lim (f := fun s => (1 + s) ^ (2 * m + 1) * D.volume + s) (g := fun s => (1 + ε) * ((1 - s) ^ (2 * m + 1) * D.volume)) (by simp [v, p]) (by fun_prop) (by fun_prop)]
    with s ⟨s₀, s₁⟩ two near C P l
  let P' : Outline := { P with slack := s, slack_pos := s₀, margin_lt_one := s₁, round_near r := (P.round_near r).trans l }
  obtain ⟨B, nice⟩ := (Level.eventually_nice C P (1, 0) (le_refl D) subset_rfl).exists
  filter_upwards [Level.eventually_ready (C := C) (P := P) (1, 0) a, Level.eventually_ready (C := C) (P := P') (1, 0) a,
    Level.eventually_full (C := C) (P := P) (1, 0) a a, P'.schwarz (L := L) (1, 0) C.two a subset_rfl (B - 0) s (half_pos s₀)] with q r r' full sch
  filter_upwards [r, r', full, Limit.eventually_long (P := P) sch, (tendsto_eval_pi _ (1, 0)).eventually (P.eventually_level L (1, 0) q D),
    Limit.eventually_long (Setting.eventually_generic (L := L) (v := P.vertex (1, 0)) (V := {P.frameCircle q}) (p := fun _ z => ∀ l ∈ W, z.wall l.1 l.2 = 1)
      fun c _ => vertex_gauss (m := m) P ▸ generic_walls W c)] with X r r' full sch lev walls
  obtain ⟨Q₀, zone⟩ := (eventually_all.2 fun j => P.eventually_zone (W := D.support) ⟨((X (1, 0)).affinoid j).bounded, 1, one_pos, fun z i =>
    ⟨set_anti _ (by linarith [q.cast_nonneg (α := ℝ)]) (lev j j z i).1, fun l k => (walls j z i l (fence_subset d k)).ge⟩⟩).exists
  filter_upwards [r, r', full, sch Q₀] with Q r r' full sch x y
  replace r := r x y; replace r' := r' x y; replace full := full x y r
  let N : Level C P := ⟨q, X, Q, x, y⟩; let N' : Level C P' := ⟨q, X, Q, x, y⟩
  obtain ⟨R, -⟩ := (N'.jets (1, 0) D).out r'
  have all : N.copies * (N'.all (1, 0) D).rank = (1 + s) ^ (2 * m + 1) * D.volume := N'.rank_all (1, 0) r'
  have top : (1 - s) ^ (2 * m + 1) * D.volume ≤ N.copies * (N.sec (1, 0) D D).top.rank :=
    le_of_le_of_eq (by rw [min_self, min_self, ← Limit.Levels.volume_eq a]; have := sub_pos.2 s₁; gcongr) full.symm
  have thick : (N.read (1, 0) D (N.frame D)).count (-N.height (1, 0) D) ≤ (∑ j, (R j).read (N.frame D)).count (-N.height (1, 0) D + s) := by
    refine count_le_of_kernel s₀ fun u du h => ?_
    have e (j) : P'.weight (1, 0) ((X (1, 0)).point j).2 D = N.height (1, 0) D := (lev _ j _ ((X (1, 0)).point_mem j).2).2
    have n := (nice N D).smul du
    have low := sch R _ ⟨n.1, n.2, n.3⟩ fun j => (((N'.jets (1, 0) D).blocks.proj j).deep.mul h (by erw [e j]; linarith)).of_eq <| by
      rw [← mul_assoc, Finset.mul_sum, Fintype.sum_eq_single j fun k n => by rw [← (R k).mul_read, ← mul_assoc, (N'.jets (1, 0) D).blocks.mul n.symm, zero_mul],
        (R j).mul_read, _root_.map_smul]; rfl
    rw [← op_smul_eq_mul, ← _root_.map_smul, Level.read, LinearMap.sum_apply]
    exact .sum fun j _ => (N.jets (1, 0) D).deep j (low.mono (subset_univ _) (fun z i => ⟨zone j i, (lev j j z i).1⟩) fun z i =>
      Leaf.negPower_anti (by linarith [show P'.weight (1, 0) z D = N.height (1, 0) D from (lev _ j z i).2]))
  have thin := Bop.count_le_add (-N.height (1, 0) D) ((N.sec (1, 0) D D).top * (power K (-N.height (1, 0) D)).1) ((N.sec (1, 0) D D).top * N.read (1, 0) D (N.frame D))
  grw [Limit.count_mul_power, sub_self, (N.sec (1, 0) D D).proj.count le_rfl, ← neg_sub (_ * N.read _ _ _), Bop.count_neg, Bop.count_le_rank _ (_ - _),
    (N.sec (1, 0) D D).proj.deep.count_mul_left (θ := -N.height (1, 0) D) (t := -N.height (1, 0) D), thick] at thin
  refine ⟨_, R, (N'.jets (1, 0) D).blocks, le_of_mul_le_mul_left (all.trans_le (by linarith)) N.copies_pos,
    show (N'.all (1, 0) D).rank - (∑ j, (R j).read (N.frame D)).count (-N.height (1, 0) D + s) ≤ ε * (N.sec (1, 0) D D).top.rank from le_of_mul_le_mul_left ?_ N.copies_pos⟩
  linarith [mul_le_mul_of_nonneg_left thin N.copies_pos.le, (N.sec (1, 0) D D).near, mul_le_mul_of_nonneg_left top p.le]

theorem exists_stem {b : Back L} {P S} {E : Cells.Discs S} {g} (M : SectionFractionData b P E T Z g e Y r δ ε) : ∃ U u : Bop K, IsProj U ∧ U.On (T ∪ Z) ∧ U.rank = e.rank * M.rank ∧
    u.On (T ∪ Z) ∧ Deep 0 u ∧ u * U = u ∧ ∀ x, (1 - 2 * ε) * U.rank ≤ ((M.cell x).core * ((M.cell x).read M.narrow * u)).count δ := by
  let τ := M.fractionConstruction.plain
  have o {a : Bop K} (h : a.On M.fractionConstruction.sites) : (g • a).On (T ∪ Z) := (h.perm g).mono <| forall_mem_image.2 fun s i =>
    or_iff_not_imp_left.2 fun n => (M.fractionConstruction.fix s (M.fractionConstruction.disjoint.notMem_of_mem_right (M.fractionConstruction.subset i)) n).symm ▸ M.fractionConstruction.subset i
  refine ⟨_, _, τ.proj.perm g, o τ.on_unit, by simpa using M.fractionConstruction.rank_unit, o τ.on_gen, τ.deep_gen.perm g, by rw [← smul_mul', τ.gen_mul], fun x => ?_⟩
  have a := Bop.count_le_add 0 M.fractionConstruction.unit (τ.inv x * (g • (M.cell x).read M.narrow * τ.gen))
  grw [τ.proj.count le_rfl, Bop.count_le_rank _ (_ - _), τ.left x, (τ.deep_inv x).count_mul_left (θ := 0) (t := δ), ← Bop.count_perm g δ, smul_mul', M.fractionConstruction.copy_copy] at a
  have j : e * (M.cell x).jets * ((M.cell x).read M.narrow * g • τ.gen) = (M.cell x).read M.narrow * g • τ.gen := by rw [← mul_assoc, M.jets_read M.cut_narrow]
  generalize (M.cell x).read M.narrow * g • τ.gen = y at a j
  have r := (Bop.rank_mul_le_left _ y).trans (M.rank_margin x)
  rw [sub_mul, mul_assoc (M.cell x).core, j] at r
  have := M.fractionConstruction.rank_unit
  rw [Bop.rank_perm]; linarith [Bop.count_le_add δ y ((M.cell x).core * y), Bop.count_le_rank δ (y - (M.cell x).core * y), congr(ε * $this)]

end SteinbergForms.Filling.Stokes.DiscJoinLifting
