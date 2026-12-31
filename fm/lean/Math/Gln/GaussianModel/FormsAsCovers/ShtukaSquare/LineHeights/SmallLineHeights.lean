import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.PolytopeDomination
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.GenericFibre
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.CubeEdges

namespace FormsAsCovers.Blur.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact Rep vol)
open Grand.Toric (points seg)
open Grand.Chow (of)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n m : ℕ} [HasField n] [NeZero n] (𝓔 : True.Ground L n) (𝓖 : Setting L n) {S : Finset (FarHeightComposite L n)} {δ : ℝ}

def basic : Submonoid (Sys (Sht (matrices L) n)) where
  carrier := {X | X.Over 𝓔.k ⊤ ∧ Sys.Covers 𝓔.k 0 1 X}
  one_mem' := ⟨.one, Sys.Covers.refl 𝓔.k 1⟩
  mul_mem' x y := ⟨x.1.mul y.1, by simpa using x.2.mul y.2 (Sys.Over.one (F := ⊤)) x.1⟩

variable {𝓔} in
theorem flow_basic {X} {t : ℝ} (p : 0 < t) (x : X ∈ basic 𝓔) : (Sht.scaling _ n).flow t X ∈ basic 𝓔 :=
  ⟨𝓔.scaling.over_flow p x.1, by have := 𝓔.scaling.covers_flow p x.2; rwa [map_one] at this⟩

theorem within_of_gap {s : FarHeightComposite L n} {l : Filter ℕ} {v : ℕ → InvertibleMatrixClass (Sht (matrices L) n)} {ψ} (h : Tendsto (fun i => s.gap (v i) ψ) l (𝓝 0)) (z : (s.ρ ψ).Size 0 0) : s.height.matrixSizes.Within l v 0 :=
  (s.height.within_matrixSizes fun _ => trivial).2 <| (agree_iff.2 (by simpa only [s.disc_map] using h)).within (Y := fun _ => s.ρ ψ)
    (.of_tendsto (.of_forall fun _ => z) tendsto_const_nhds tendsto_const_nhds)

set_option maxHeartbeats 800000 in
theorem exists_leg {ζ : Exponent n} {v : ℕ → _} (h : Sht.IsUnitOf atTop v ζ) (c : ∀ i, InvertibleMatrixClass.Over (v i) 𝓔.k) (flat : ∀ s ∈ S, (s.ρ ζ).Size 0 0) :
    ∃ B, IsFull (𝓕 := 𝓖.factor) B (seg ζ) ∧ (heights S).Negligible late B ∧ ∀ i, B i ∈ basic 𝓔 := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have span (i) := spans_pairSys r (v i)
  have agree : ∀ b : Fin 2, 𝓖.isUnits.Agrees (![0, ζ] b) fun i => (v i).rep ^ b.1 :=
    Fin.forall_fin_two.2 ⟨𝓖.isUnits.agrees_one, True.agrees_of_gap fun s _ => by simpa using h s.isFar⟩
  have fill := 𝓖.isUnits.fills_row 𝓖.stable (o := 0) agree rfl fun i => .of_spans (span i)
  rw [Matrix.range_cons_cons_empty] at fill
  have neg : (heights S).Negligible late fun i => pairSys (Sht.consts _ n) (v i) := fun ε p => by
    have := within_cubeSys (H := heights S) (𝒰 := late) (v := fun _ : Unit => v) (b := 0) (s := ε / 2) (fun _ => forall_heights.2 fun s m =>
      within_of_gap (Tendsto.mono_left (h s.isFar) Nat.hyperfilter_le_atTop) (flat s m)) zero_le_one (by simpa)
    unfold cubeSys at this; simpa [mul_div_cancel₀] using this
  have box (l : ℕ) : (heights S).Negligible late fun i => (Sht.scaling _ n).box (pairSys (Sht.consts _ n) (v i)) (-l) 0 := by
    simpa only [Scaling.box, Finset.prod_fn] using Sizes.Negligible.prod (A := Finset.Ico (-l : ℤ) 0) fun a _ => neg.flow scales_heights (zpow_pos two_pos a)
  obtain ⟨l, ⟨full, -⟩, lim, small⟩ := ((fill.box (𝓖.isUnits.bounded_row agree 0 span) (Toric.isPolytope_seg ζ) (Toric.seg_nonneg ζ) (Grand.Volume.digits_seg ζ)).and
    (slow_tendsto.and (slow_of_eventually (.of_forall fun l => box l _ (Nat.one_div_pos_of_nat (n := l)))))).exists
  refine ⟨_, ⟨Toric.isPolytope_seg ζ, full⟩, fun ε p => ?_, fun i => prod_mem fun a _ => flow_basic (zpow_pos two_pos a) ?_⟩
  · filter_upwards [small, (tendsto_one_div_add_atTop_nhds_zero_nat.comp lim).eventually_le_const p] with i a b using ⟨a.1, a.2.trans b⟩
  have span : Spans 𝓔.k (pairSys (Sht.consts _ n) (v i)) fun b : Fin 2 => ((v i).rep ^ b.1).1 :=
    let ⟨f, p, e, e', a, b, x, y, z⟩ := span i; ⟨f, p, e, e', 𝓔.const a, b, x, y, fun b => ⟨(z b).1, 𝓔.const (z b).2.1, 𝓔.const (z b).2.2.1, (z b).2.2.2⟩⟩
  have o := (span.cost_over_top_and_sys_eq_rels (Exact.rich _) (b := 0) isUnit_one).1
  refine ⟨o, fun M m Λ z => ?_⟩
  rw [hull_mul_eq (Exact.rich _) z o m, span.cost_sys_eq_graph_of_spans_pair (Exact.rich _), Cost.const _ (A := (v i).rep.1.graph) (c i), one_mul, zero_mul]

local notation "ζ" => Graph.anomalyExponent (Graph.JointVariety.two n)

theorem exists_pos (dim : 2 * frank n = m + 2) :
    ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < 𝓖.numbers.num (of (seg ζ) * (of (seg (ζ).exponentFieldMirror) * of Q ^ m)) := by
  obtain ⟨e, ⟨i, a⟩, ⟨j, b⟩, pos⟩ := Graph.JointVariety.exists_cube 𝓖
  have ne : i ≠ j := fun same => by
    obtain ⟨H, c, x, -⟩ := exists_small (matrices L) n
    obtain ⟨D, p, h⟩ := (Graph.JointVariety.size_two H).2.2 c x
    rw [← b, ← same, a] at h
    have := h 1 D p.le
    rw [one_smul] at this
    exact p.not_ge (by simpa using this.ge.trans (InvertibleMatrixClass.size_iff_tilt.1 (Graph.JointVariety.size_two H).1 D p.le))
  rw [← b, ← a]; exact Blur.Volume.exists_pos 𝓖.numbers dim ne pos

variable [NeZero m] (F : FarData L n m) (rank : frank n = m + 1) (μ : Mirror (matrices L) n)
include rank

theorem exists_stable {u : Exponent n → ℕ → _} (tracks : ∀ ψ, Tracks (F.lines μ) (hyperfilter ℕ) (u ψ) fun _ => ψ) :
    ∃ (𝓢 : Count.Stable (Sht.scaling _ n) (heights (F.lines μ)) late (m + m)) (e : Fin (m + m) → _), vol ((Lower.isUnits tracks).numbers 𝓢) (Lower.cube e) = 1 := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have D := Sht.tameData L n
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  obtain ⟨M, legs⟩ := F.exists_legs μ e
  generalize ![second A, first μ A] = a at legs
  obtain ⟨e, -, -, gains⟩ := (F.low rank μ D legs).boxes
  refine (exists_stable_vol (d := m + m) (Lower.isUnits tracks) e ?_).imp fun _ h => ⟨e, h⟩
  exact
    { rich := r, scales := scales_heights, bounded := bounded_cube (Lower.isUnits tracks) e
      size_le := .of_forall fun i => (size_cubeSys r _ i).trans_eq (by simp)
      gains := (gains _ fun j => tracks _).imp fun _ h => (eventually_gt_atTop 0).mono h
      upLow := ⟨Lower.IsFinite, .mul, fun ne e => let ⟨B, near, x⟩ := D.exists_isFinite ne e; ⟨B, _, near, x, (x _).choose_spec⟩,
        Scaling.DimLe.up_hidden (𝒯 := Lower.IsFinite) (fun _ => ⟨_, .one⟩) .mul (fun _ p x => x.flow p) (by convert D.dim; simp [rank]; ring) r scales_heights legs.leg legs.finite
          legs.zero legs.apart fun N x _ i => by simpa [FarHeightComposite.heights] using x {a i}, (F.gains_tame μ rank D).imp fun _ h => ((eventually_ge_atTop 1).mono h).frequently⟩ }

theorem exists_ruler (le : F.lines μ ⊆ 𝓖.sights) (p : 0 < δ) : ∃ (𝓢 : Count.Stable (Sht.scaling _ n) (heights (F.lines μ)) late (m + m)) (R : 𝓖.factor.Ruler),
    (heights 𝓖.sights).Within late R.X 1 δ ∧ (∃ v > 0, ∀ Λ ≥ 0, 𝓢.hull R.X Λ = min v Λ) ∧ 0 < 𝓖.numbers.num (of (seg ζ) * (of (seg (ζ).exponentFieldMirror) * of R.Q ^ (m + m))) := by
  have tracks (ψ : Exponent n) : Tracks (F.lines μ) (hyperfilter ℕ) (𝓖.u ψ) fun _ => ψ := fun s m t p => (𝓖.tracks ψ s (le m) t p).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨𝓢, e, one⟩ := exists_stable F rank μ tracks
  have U := Lower.isUnits tracks
  obtain ⟨Q, q, z, line, total, fibre⟩ : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < vol (U.numbers 𝓢) Q ∧ 0 < vol 𝓖.numbers Q ∧
      0 < 𝓖.numbers.num (of (seg ζ) * (of (seg (ζ).exponentFieldMirror) * of Q ^ (m + m))) := by
    obtain ⟨P, p, z, pos⟩ := exists_pos 𝓖 (m := m + m) (by omega)
    have q := p.sup ((isPolytope_cube e).sup (isPolytope_cube 𝓖.edge))
    exact ⟨_, q, le_sup_of_le_left z, (one_pos.trans_eq one.symm).trans_le (Lower.vol_mono _ (isPolytope_cube _) q (le_sup_of_le_right le_sup_left)),
      (one_pos.trans_eq 𝓖.vol_cube.symm).trans_le (Lower.vol_mono _ (isPolytope_cube _) q (le_sup_of_le_right le_sup_right)),
      pos.trans_le (Blur.Volume.pow_mul_mono _ p q (Toric.isPolytope_seg _) (Toric.isPolytope_seg _) le_sup_left)⟩
  obtain ⟨s, o, e⟩ := Grand.Volume.exists_digits q z
  have (ψ : s) : ∃ a, U.Agrees ψ.1 a ∧ 𝓖.isUnits.Agrees ψ.1 a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0
    exacts [⟨1, e ▸ U.agrees_one, e ▸ 𝓖.isUnits.agrees_one, fun _ => rfl⟩, ⟨_, U.agrees_rep ψ.1, 𝓖.isUnits.agrees_rep ψ.1, (absurd · e)⟩]
  choose a left right one using this
  have : Nonempty s := ⟨0, o⟩
  choose X r using fun i => exists_spans 𝓖.stable.rich fun b => (a b i).1
  obtain ⟨l, ⟨x, -⟩, y, w⟩ := ((fills_push U 𝓢 (.id _) q z e left (one ⟨0, o⟩ rfl) r).and (fills_push 𝓖.isUnits 𝓖.stable (.id _) q z e right (one ⟨0, o⟩ rfl) r)).exists
  obtain ⟨b, b0, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (w.eventually_flow 𝓖.stable.scales one_pos p)
  obtain ⟨t, t0, lt⟩ := exists_pos_rat_lt (Set.mem_Ioi.1 b0)
  have pos : (0 : ℝ) < t := Rat.cast_pos.2 t0
  replace x := x.flow t0; replace y := y.flow t0
  rw [← Grand.Volume.points_smul t0] at x y
  refine ⟨𝓢, ⟨(t : ℝ) • Q, q.ratCast_smul t0.le, smul_nonneg pos.le z, (mul_pos (pow_pos pos _) total).trans_eq (Vol.vol_smul _ q t).symm, _, y, w.flow 𝓖.stable.scales pos⟩,
    small ⟨pos, lt⟩, ⟨_, (mul_pos (pow_pos pos _) line).trans_eq (Vol.vol_smul _ q t).symm, fun _ => x.hull_eq (q.ratCast_smul t0.le)⟩, ?_⟩
  simp only [Chow.of_ratCast_smul q.toric, smul_pow, mul_smul_comm, map_smul, smul_eq_mul]; positivity

set_option maxHeartbeats 800000 in
theorem exists_tiny (p : 0 < δ) : ∃ η > 0, ∀ X A, Rep (Sht.consts _ n) X A → 1 ∈ A → (heights (F.lines μ)).tilt X 1 ≤ η → (𝓔.fibre 𝓖).smallness.TinySet δ A := by
  classical
  obtain ⟨𝓗, le⟩ := Setting.exists_large (by have := NeZero.pos m; omega) (𝓖.sights ∪ F.lines μ)
  rw [Finset.union_subset_iff] at le
  obtain ⟨𝓢, R, w, ⟨v, v0, e⟩, pos⟩ := exists_ruler 𝓗 F rank μ le.2 (div_pos p three_pos)
  have flat : ∀ s ∈ F.lines μ, (s.ρ ζ).Size 0 0 ∧ (s.ρ (ζ).exponentFieldMirror).Size 0 0 := by
    have h := Graph.JointVariety.size_two (L := L) (n := n)
    have back : Test.realPartFourierTransform (ζ).exponentFieldMirror.val = ζ := congrArg Exponent.val Graph.JointVariety.even_two
    exact F.forall_lines μ (fun i => ⟨(h _).1, (h _).2.1 (F.excess ..)⟩)
      fun i => ⟨(h _).2.1 (F.excess ..), by simpa only [Scalars.comp_apply, Operator.fmirror_apply, back] using! (h _).1⟩
  obtain ⟨x, i⟩ := Graph.exists_imitates L (a := Graph.JointVariety.two n) fun _ _ => by simp [Graph.JointVariety.two, map_ofNat]
  obtain ⟨B, full, neg, base⟩ := exists_leg 𝓔 𝓗 i.isUnitOf_first (fun j => InvertibleMatrixClass.Over.map _ (i.mem j) (𝓔.legs (i.mem j)).1) fun s m => (flat s m).1
  obtain ⟨B', full', neg', base'⟩ := exists_leg 𝓔 𝓗 i.isUnitOf_second (fun j => InvertibleMatrixClass.Over.map _ (i.mem j) (𝓔.legs (i.mem j)).2) fun s m => (flat s m).2
  have const {ι : Type} [Finite ι] {A : (Sht (matrices L) n).Sub ι} (m : Sht.consts _ n A) : 𝓔.k (SitedFieldEmbedding.id _ A) := 𝓔.const m
  obtain ⟨η, q, h⟩ := exists_covers (𝓕 := 𝓗.factor) (k := 𝓔.k) (σ := .id _) 𝓢 (heights_mono le.2) (by simpa using NeZero.ne m) R v0 e (full.mul full') (neg.mul neg')
    (div_pos pos (Nat.cast_pos.2 (m + m).factorial_pos)) (fun s => by
      have := Blur.Volume.tendsto_vol 𝓗.numbers ζ (ζ).exponentFieldMirror (m := m + m) (by omega) (R.polytope.ratCast_smul (Nat.cast_nonneg s))
      simp only [Chow.of_ratCast_smul R.polytope.toric, smul_pow, mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc] at this
      simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, Lower.cube, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using this) const
    (fun T z i => by rw [sysMap_id]; exact (flow_basic (Nat.cast_pos.2 z) (mul_mem (base i) (base' i))).2) p w
  refine ⟨η, q, fun X A rep one small => ?_⟩
  obtain ⟨Y, y, cov⟩ := h X A rep one small
  refine ⟨_, _, rep_emb const rep, Finset.mem_image.2 ⟨1, one, map_one _⟩, fun a m => Finset.mem_image.2 ⟨a, m, Op.graph_inj.1 (by simp)⟩,
    over_emb const (rep.over one), fun _ => Y, fun _ => ⟨y.1, le_trans ?_ y.2⟩, by rwa [𝓔.prod_eq, ← sysMap_id Y]⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (heights_mono le.1) fun h _ _ => (sys_tiltedCostHeight h zero_le_one rfl Y) ▸ Cost.sys_nonneg ..

end FormsAsCovers.Blur.Lines
