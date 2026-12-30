import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.Divisors
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Defs

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.Limit Set Filter Topology Tube Tests Matrix
open Tests.Flat (std Label IsUnits IsDepth Spans comb Near FlatAt)
noncomputable section
variable {n k d : ℕ} {B : Blocks n k} {i : Fin k} {P : Type} [Meets d P] {c : P → Chain n} {b N : P → ℝ}

theorem flatOn {S : Set P} : FlatAt S b → FlatOn S b | ⟨⟨_, a, x⟩, _, b, y⟩ => ⟨_, _, a, b, fun _ m => ⟨x m, neg_eq_iff_eq_neg.1 (y m)⟩⟩

theorem cols_frame {h : Label n} (d : n * dist h std ≤ 8⁻¹) : cols (Flat.frame h).1 = h := by rw [Flat.val_frame d]; rfl

theorem tendsto_dual : Tendsto (fun h : Label n => cols (dual (Flat.frame h)).1) (𝓝 std) (𝓝 std) := by
  have := (cols.continuous.continuousAt.comp (continuousAt_dual (n := n) (T := 1) (by simp))).tendsto.comp (cols.symm.continuous.tendsto' _ _ cols_std)
  rw [Function.comp_apply, inv_one, transpose_one, cols_one] at this
  exact this.congr' ((eventually_small n).mono fun h d => by simp only [dual, coe_units_inv, Flat.val_frame d.1]; rfl)

variable (B i) in
theorem eventually_flat (U : IsUnits c) : ∀ᶠ ε in 𝓝[>] 0, ∀ S g, Near c ε S g → (∀ p ∈ S, Plain B i (Flat.seen (c p) (g p)) ∧ Plain B.dual i (Flat.seen (c p) (g p)).mirror) →
    (∀ K w, LipschitzWith K w → FlatOn S fun p => w (g p) * duration (Flat.seen (c p) (g p))) ∧ ∀ j, (FlatOn S fun p => age (Flat.seen (c p) (g p)) (axis B j)) ∧
      FlatOn S fun p => age (move (c p).mirror (dual (Flat.frame (g p)))) (axis B.dual j) := by
  obtain ⟨δ, right, pos⟩ := ((eventually_all.2 fun j => U.mirror.flat_age (axis_ne_zero (B := B.dual) (i := j)) (axis_ne_zero (B := B.dual) (i := i))).and eventually_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 fun j => U.flat_age (axis_ne_zero (B := B) (i := j)) (axis_ne_zero (B := B) (i := i)), U.flat_weight,
    U.flat_link (axis_ne_zero (B := B) (i := i)) (axis_ne_zero (B := B.dual) (i := i)), eventually_twice (tendsto_dual.eventually_mem (Metric.closedBall_mem_nhds _ pos))]
    with ε left weight link small S g near plain
  refine ⟨fun K w L => flatOn (weight S g near _ 1 K w ((link S g near 0 ?_).congr ?_) (fun p m => by simp [abs_of_pos (near.stays m).duration_pos]) L),
    fun j => ⟨flatOn ((left j S g near).congr ?_), flatOn ((right j S (fun p => cols (dual (Flat.frame (g p))).1)
      ⟨fun m => small.2 (by linarith [near.dist_le m, small.1]), fun m => seen_cols ▸ stays_dual (near.stays m)⟩).congr ?_)⟩⟩
  all_goals intro p m; simp [(plain p m).1.age_axis, (plain p m).2.age_axis, ((plain p m).2.dual (near.stays m)).age_axis]

theorem exists_weighted (U : IsUnits c) {A : P → ℝ} {g ε K} {w : Label n → ℝ} (div : IsDivisor A) (near : Near c ε {p | (c p).z = 0 ∧ 0 < A p} g)
    (small : ∀ {h : Label n}, dist h std ≤ ε → n * dist h std ≤ 8⁻¹ ∧ dist h std ≤ 16⁻¹) (le : ∀ p, (c p).z = 0 → 0 < A p → A p ≤ duration (Flat.seen (c p) (g p)))
    (L : LipschitzWith K w) (l : ∀ h, w h ∈ Icc 0 1) : ∃ u, IsDivisor u ∧ 0 ≤ u ∧ ∀ p, (c p).z = 0 → u p = w (g p) * max (A p) 0 := by
  obtain ⟨_, dom⟩ := div.max .zero
  obtain ⟨H, a, h⟩ := Flat.exists_weighs (Z := {p | (c p).z = 0}) (fun _ => U) (x := std) (g := g) (C := 1) (by simp) dom (fun _ z _ => z) fun p z ne => by
    have m : (c p).z = 0 ∧ 0 < A p := ⟨z, by simpa using ne⟩
    obtain ⟨d, d'⟩ := small (near.dist_le m)
    obtain ⟨a, S, -⟩ := Flat.exists_spans (near.stays m) d
    refine ⟨d', fun i => ?_⟩
    obtain ⟨lone, early⟩ := (S 1).lone z le_rfl d (Finset.mem_univ i)
    exact ⟨_, lone, by rw [max_eq_left m.2.le, abs_of_pos m.2]; linarith [le p z m.2]⟩
  obtain ⟨v, b, e⟩ := h K w L fun h => (abs_of_nonneg (l h).1).trans_le (l h).2
  exact ⟨_, (b.isDivisor.sub a.isDivisor).max .zero, fun _ => le_max_right .., fun p z => by simpa [← e z] using mul_nonneg (l _).1 (le_max_right ..)⟩

set_option maxHeartbeats 400000 in
theorem eventually_le (U : IsUnits c) (ne : ∃ j, j ≠ i) (card : 2 * k - 1 ≤ d) (flat : FlatOn {p | IsFinite (c p)} b) (hN : IsDivisor N) (below : ∀ p, IsFinite (c p) → b p ≤ N p)
    (mixed : ∀ p, (c p).z = 0 ∨ (c p).mirror.z = 0 → 0 < N p → IsFinite (c p)) (mod : ∀ p, IsFinite (c p) → Modular B (c p) ∧ Modular B.dual (c p).mirror)
    (band : ∀ᶠ p in almost P, IsFinite (c p) → 0 < b p → OnBand B i (c p) (b p)) (affine : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Near c ε Z g → IsAffine Z) :
    ∃ V ∈ 𝓝 std, ∀ᶠ p in almost P, ∀ h ∈ V, Plain B i (Flat.seen (c p) h) → Plain B.dual i (Flat.seen (c p) h).mirror → b p ≤ duration (Flat.seen (c p) h) := by
  have fin {p} : (c p).z + (c p).mirror.z = 0 ↔ IsFinite (c p) := add_eq_zero_iff_of_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)
  obtain ⟨δ, ⟨A, g, div, near, le, central⟩, ⟨zδ, small⟩, ⟨-, cosmall⟩, flats, affine⟩ := (U.exists_patch.and <| (eventually_twice (eventually_small n)).and <|
    (eventually_twice (tendsto_dual.eventually (eventually_small n))).and ((eventually_flat B i U).and affine)).exists
  obtain ⟨K, compact, det, η, zη, cases⟩ := exists_cases B i (cols.continuous.tendsto' _ _ cols_one (Metric.closedBall_mem_nhds _ zδ))
  obtain ⟨R, cases, two⟩ := (cases.and (eventually_ge_atTop 2)).exists
  obtain ⟨A', div', nonneg, tube, cover⟩ := exists_cover U compact det
  have bump := Entry.isBump_round (E := Euc (Fin n)) zη
  obtain ⟨_, L⟩ : ∃ K, LipschitzWith K fun h : Label n => Flat.β η (comb h (B.gen i) - B.gen i) :=
    let ⟨_, L⟩ := Flat.lipschitz_β n zη
    ⟨_, by simpa [Function.comp_def, Flat.comb_apply] using! L.comp ((∑ a, B.gen i a • (.proj a : Label n →L[ℝ] _)).lipschitzWith.sub (.const (B.gen i)))⟩
  obtain ⟨u, hu, u0, eu⟩ := exists_weighted U div near small le L fun _ => ⟨bump.nonneg _, bump.le_one _⟩
  let S := {p | dist (g p) std ≤ δ ∧ Plain B i (Flat.seen (c p) (g p)) ∧ Plain B.dual i (Flat.seen (c p) (g p)).mirror}
  have nearS : Near c δ S g := ⟨(·.1), (·.2.1.stays)⟩
  have finS {p} (m : p ∈ S) : IsFinite (c p) := ⟨(Chain.smul_z ..).symm.trans m.2.1.stays.sharp, (mirror_sharp _).1 m.2.2.stays.sharp⟩
  have top {p} (m : p ∈ S) : max (A' p) (A p) = duration (Flat.seen (c p) (g p)) := by
    rw [(central p _ m.1 m.2.1.stays).2]
    refine max_eq_right (le_of_not_gt fun l => ?_)
    obtain ⟨h, t, k⟩ := tube p (finS m).1 (m.2.1.stays.duration_pos.trans l)
    obtain ⟨⟨_, x⟩, _, y⟩ := And.intro (stays_move.1 t) (stays_move.1 m.2.1.stays)
    exact l.not_ge (k.trans (duration_le t (HoroballChainCondition.lat_eq (by simpa [HoroballChainCondition, Flat.seen] using m.2.1.idle) x y)))
  obtain ⟨weight, ages⟩ := flats S g nearS fun _ m => m.2
  have J : (outside B i).Nonempty := let ⟨j, z⟩ := ne; let ⟨a, e⟩ := B.exists_mem j; ⟨a, mem_outside.2 (e ▸ z)⟩
  have labels : Tendsto (fun x : Label n × Label n => (cols.symm x.1, cols.symm x.2)) (𝓝 (std, std)) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, ⟨X, Y, G, E⟩, ⟨X', Y', G', E'⟩, ⟨zε, small'⟩, -, cases⟩ := ((U.exists_depth J (one_le_two.trans two)).and <| (U.mirror.exists_depth J (one_le_two.trans two)).and <|
    (eventually_twice (eventually_small n)).and (eventually_twice (labels.eventually (cases.and ((eventually_isNear B).prod_inr_nhds 1))))).exists
  obtain ⟨H, _, convex, -, eH⟩ := id flat
  let D (p) := max (min (min (X p - Y p) (X' p - Y' p)) (min (N p) (H p - max (A' p) (A p)))) 0
  have hD : IsDivisor D := (((E.concave.isDivisor.neg.sub E.dominated).min (E'.concave.isDivisor.neg.sub E'.dominated)).min
    (hN.min (convex.isDivisor.sub (div'.max div)))).max .zero |>.congr fun p => by simp only [neg_neg, D]
  have eD {p} (f : IsFinite (c p)) : D p = max (min (min (X p - Y p) (X' p - Y' p)) (b p - max (A' p) (A p))) 0 := by
    simp only [D, ← (eH p f).1, min_eq_right ((sub_le_self _ (le_max_of_le_left (nonneg p))).trans (below p f))]
  have key : ∀ᶠ p in almost P, IsFinite (c p) → 0 < D p → ((c p).zp 3 = 0 ∧ (c p).mirror.zp 3 = 0) ∧ u p = unit B i (c p) η (combinedFrame B i (cols.symm (G p), cols.symm (G' p))) ∧
      (0 < u p → p ∈ S ∧ ∀ a, B.blk a ≠ i → cols (Flat.frame (g p)).1 a = G p a ∧ cols (dual (Flat.frame (g p))).1 a = G' p a) := by
    filter_upwards [band] with p band f l
    obtain ⟨⟨x, y⟩, l, -⟩ : (Y p < X p ∧ Y' p < X' p) ∧ A' p < b p ∧ A p < b p := by simpa [eD f] using l
    obtain ⟨s, r, lt, T, T'⟩ := (mod p f).1.exists_short (E.spans f.1 x)
    obtain ⟨s', _, -, T'', -⟩ := (mod p f).2.exists_short (i := i) (E'.spans f.2 y)
    refine ((cases (x := (G p, G' p)) (max_le (E.near p) (E'.near p))).1 T T' lt T'' (band f ((nonneg p).trans_lt l)) fun h m t => (cover p h m t).trans_lt l).imp_right ?_
    rintro (⟨e, zero⟩ | ⟨h, m, x, y, e, col⟩)
    · have : u p = 0 := (eu p f.1).trans <| mul_eq_zero.2 <| (lt_or_ge 0 (A p)).imp
        (fun l => Flat.frame_mulVec (small (near.dist_le ⟨f.1, l⟩)).1 ▸ zero _ (near.stays ⟨f.1, l⟩)) max_eq_right
      exact ⟨this.trans e.symm, fun l => (l.ne' this).elim⟩
    obtain ⟨q, a⟩ := central p (cols h.1) m (seen_cols ▸ x.stays)
    refine ⟨.trans ?_ e.symm, fun _ => ⟨by simpa [S, q] using ⟨m, x, y⟩, fun a z => ?_⟩⟩
    · rw [eu p f.1, a, q, seen_cols, max_eq_left x.stays.duration_pos.le, comb_eq, cols.symm_apply_apply]
    · simpa only [q, frame_cols, ← cols_apply, cols.apply_symm_apply] using col a z
  have depth {p} (m : p ∈ S) := m.2.1.depth E two ne (by have := (small (m.1.trans (by linarith))).1; rwa [cols_frame this]) zε.le
  have depth' {p} (m : p ∈ S) := (m.2.2.dual m.2.1.stays).depth (c := fun p => (c p).mirror) E' two ne (cosmall (m.1.trans (by linarith))).1 zε.le
  have main := (isVertical_of_three U hD (fun _ => le_max_right ..) (key.mono fun p k z l => (k (mixed p z (by simp [D] at l; exact l.2.1)) l).1)).minimum
    (isLabel_pair U E E' (one_le_two.trans two) small') (C := 1) (o := (std, std)) (r := ε) (S := S) (ι := Option ({j // j ≠ i} ⊕ {j // j ≠ i}))
    (f := fun x p => x.elim (b p - duration (Flat.seen (c p) (g p)))
      (Sum.elim (fun j => age (Flat.seen (c p) (g p)) (axis B j)) fun j => age (move (c p).mirror (dual (Flat.frame (g p)))) (axis B.dual j)))
    (fun p => (max_le_max_right _ (min_le_left ..)).trans (one_mul _).ge) hu u0 ?near (affine S g nearS) (by have := i.pos; simp; omega) ?flat
    ((weight _ _ L).congr fun p m => by rw [eu p (finS m).1, (central p _ m.1 m.2.1.stays).2, max_eq_left m.2.1.stays.duration_pos.le]) ?least
  case flat =>
    rintro (_ | j | j)
    exacts [by simpa using (flat.mono fun _ => finS).sub (weight _ _ (.const 1)), (ages j).1, (ages j).2]
  case near =>
    intro x l θ zθ
    obtain ⟨⟨F, cont, cvx, e⟩, F', -, cvx', e'⟩ := U.fam_T η univ
    have T (v) : FlatOn univ fun p => Flat.T (c p) η v := flatOn ⟨⟨_, cvx v, e v⟩, _, cvx' v, e' v⟩
    have : ContinuousAt (fun x : Label n × Label n => F (B.gen i - combinedFrame B i (cols.symm x.1, cols.symm x.2) *ᵥ (2⁻¹ : ℝ) • B.gen i)) x :=
      (show Continuous fun T : Matrix _ _ ℝ => F (B.gen i - T *ᵥ (2⁻¹ : ℝ) • B.gen i) by fun_prop).continuousAt.comp
        ((continuousAt_combinedFrame B i (cases (l.trans (by linarith))).2.det).comp (f := fun x : Label n × Label n => (cols.symm x.1, cols.symm x.2)) (by fun_prop))
    obtain ⟨ρ, zρ, close⟩ := Metric.continuousAt_iff.1 this θ zθ
    refine ⟨ρ, zρ, univ, fun p => unit B i (c p) η (combinedFrame B i (cols.symm x.1, cols.symm x.2)), (T _).sub (T _), key.mono fun p k z _ d l => ⟨trivial, ?_⟩⟩
    simp only [(k (fin.1 z) l).2.1, unit, sub_sub_sub_cancel_right, e _ p trivial, ← map_sub]
    exact ((Flat.sizeLE_ev _).mono ((dist_eq_norm ..).ge.trans (close d).le)).abs_le p
  case least =>
    filter_upwards [key] with p k z d l pos
    obtain ⟨m, col⟩ := (k (fin.1 z) l).2.2 pos
    obtain ⟨-, -, x⟩ := depth m fun a e => (col a e).1 ▸ (dist_le_pi_dist _ _ a).trans (max_lt_iff.1 d).1.le
    obtain ⟨-, -, y⟩ := depth' m fun a e => (col a e).2 ▸ (dist_le_pi_dist _ _ a).trans (max_lt_iff.1 d).2.le
    rw [eD (fin.1 z), top m] at l ⊢
    rw [max_eq_left ((lt_max_iff.1 l).resolve_right (lt_irrefl _)).le, min_comm, Option.range_eq, Sum.range_eq]
    exact ⟨m, (x.union y).insert _⟩
  have nhd : ∀ᶠ h in 𝓝 std, dist h std ≤ δ ∧ dist h std < ε ∧ dist (cols (dual (Flat.frame h)).1) std < ε ∧ 0 < Flat.β η (comb h (B.gen i) - B.gen i) :=
    Eventually.and (Metric.closedBall_mem_nhds _ zδ) <| Eventually.and (Metric.ball_mem_nhds _ zε) <| (Metric.tendsto_nhds.1 tendsto_dual _ zε).and <|
      (L.continuous.tendsto' std 1 (by rw [Flat.comb_std, sub_self]; exact bump.zero)).eventually_const_lt one_pos
  refine ⟨_, nhd, main.mono fun p main h ⟨l, d, d', pos⟩ x y => ?_⟩
  obtain ⟨rfl, a⟩ := central p h l x.stays
  have m : p ∈ S := ⟨l, x, y⟩
  rw [← cols_frame (small (l.trans (by linarith))).1] at d
  obtain ⟨lt, e, -⟩ := depth m fun a _ => (dist_le_pi_dist _ _ a).trans d.le
  obtain ⟨lt', e', -⟩ := depth' m fun a _ => (dist_le_pi_dist _ _ a).trans d'.le
  have piece {J : Finset (Fin n)} {h : Label n} (d : dist h std < ε) : dist (J.piecewise h std) std < ε := (dist_pi_lt_iff zε).2 fun a => by
    by_cases m : a ∈ J <;> simp [m, zε, (dist_le_pi_dist _ _ a).trans_lt d]
  simpa [eD (finS m), top m, lt.not_ge, lt'.not_ge] using (main (fin.2 (finS m)) (max_lt (e ▸ piece d) (e' ▸ piece d'))).resolve_right
    (by simp [eu p (finS m).1, pos.ne', a, x.stays.duration_pos])

end
end FormsAsCovers.Graph.Horoball
