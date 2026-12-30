import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.UniformFraction

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ w N : ℝ}
open Limit (Common Outline Level Levels)
variable {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {C : Common L} {Z : Levels C 𝒰 out}

theorem lists_le_lists {V} : Limit.lists L (gauss m) V ≤ lists L V := fun _ ⟨_, u, _, p, h⟩ => by
  filter_upwards [h.filter_mono (inf_le_left.trans inf_le_left : Limit.lists L (gauss m) V ≤ _), Limit.eventually_fine u p] with X h k
  exact h fun j => ⟨subset_inter (subset_univ _) (k j).1, (k j).2⟩

theorem level_imp {P : Outline} {p : Prop} {q : Level C P → Prop} (h : p → Level.Eventually C P q) : Level.Eventually C P fun N => p → q N := by
  by_cases k : p <;> simp [k, h]; simp [Level.Eventually]

section
variable (t : Tendsto (fun i => (Z.plan i).area.centre) 𝒰 (generic c))
include t

theorem disc_subset {U} (h : U ∈ generic c) : ∀ᶠ i in 𝒰, Z.disc i ⊆ U := Limit.uniform (p := fun _ y => y ∈ U) fun y k => by
  refine (tendsto_iInf.2 fun x => tendsto_principal.2 ?_ : Tendsto y 𝒰 (generic c)) h
  filter_upwards [k, t.eventually (generic_mem c x), Z.fine (p := fun o N => (Leaf.pw ((Z.outline o).frameCircle N.depth).depth : ℝ) < Leaf.pw c.depth) fun o =>
    ((Z.outline o).tendsto_pw_rim_depth.eventually (Ioo_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos c.depth)))).mono fun _ h => .of_forall fun _ => .of_forall fun _ _ _ => h.2] with i k e l
  have : ‖y i - (Z.plan i).area.centre‖₊ < ‖(Z.plan i).area.centre - x‖₊ := e ▸ lt_sup_of_lt_right ((Outline.mem_disc.1 k).trans_lt l)
  rw [← sub_add_sub_cancel _ (Z.plan i).area.centre, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne, max_eq_right this.le, e]

theorem Long.level {l} {a : G × Pt (m + 1) → Bop K} (h : Long b Y c θ l a) (home : C.leaves ⊆ b.home) (sub : ∀ᶠ i in 𝒰, Z.pieces (1, 0) i ⊆ Y) :
    ∀ᶠ i in 𝒰, l ≤ (Z.level i).mass (1, 0) fun j => (a (b.rep (((Z.level i).list (1, 0)).point j))).len θ := by
  let p {v V} (X : L.Listing v V) := (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y) → l ≤ ∑ j, X.share (X.leaves j) * (a (X.point j)).len θ
  have H := Z.fine (p := fun o N => (∀ᶠ r in 𝓝[>] 0, ∀ c : Rim, c.size (Z.outline o).area.centre ≤ r → ∀ᶠ X in lists L {c}, p X) → p (N.list (1, 0))) fun o => by
    refine Classical.byCases (fun h => ?_) fun n => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ h => (n h).elim
    obtain ⟨r, h, q⟩ := (h.and self_mem_nhdsWithin).exists
    filter_upwards [(Z.outline o).tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT (NNReal.coe_pos.2 q))] with q k
    have : ∀ᶠ X in Limit.lists L ((Z.outline o).vertex (1, 0)) {(Z.outline o).frameCircle q}, p X := by
      rw [vertex_gauss]; exact lists_le_lists (h _ (max_le (by simp [Outline.frameCircle]) k.2))
    exact ((tendsto_eval_pi (fun v => Limit.lists L ((Z.outline o).vertex v) {(Z.outline o).frameCircle q}) (1, 0)).eventually this).mono fun _ h => .of_forall fun _ _ _ _ => h
  filter_upwards [H, t.eventually h, sub] with i H h sub
  have k (j) := ((Z.level i).leaves_subset (1, 0) j).trans home
  simpa [Level.mass, fun j => b.rep_eq (k j (((Z.level i).list (1, 0)).point_mem j).1)] using H h fun j => ⟨k j, (subset_iUnion _ j).trans sub⟩

end

variable (Z) in
theorem pieces_walls : ∀ᶠ i in 𝒰, ∀ z ∈ Z.pieces (1, 0) i, ∀ l ∈ coords m, z.wall l.1 l.2 = 1 :=
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  Limit.uniform fun _ => Z.generic (1, 0) (p := fun _ z => ∀ l ∈ coords m, z.wall l.1 l.2 = 1) fun P _ => vertex_gauss (m := m) P ▸ generic_walls ..

theorem pieces_region (p : 0 < μ) (h : ∀ᶠ i in 𝒰, Z.disc i ⊆ A.set μ) : ∀ᶠ n in atTop, ∀ᶠ i in 𝒰, ∀ z ∈ Z.pieces (1, 0) i, z ∈ region A (coords m) n ∧ z.base ∈ Z.disc i := by
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  obtain ⟨r, l, b⟩ := Z.bounded (1, 0)
  have d := Limit.uniform (𝒰 := 𝒰) (Y := Z.pieces (1, 0)) (p := fun i z => z.base ∈ Z.disc i) fun z k => Z.base_mem (z := z) (1, 0) k
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (lt_min p (sub_pos.2 l))] with n k
  filter_upwards [h, b, pieces_walls Z, d] with i h b w d z j
  obtain ⟨⟨a, e⟩, k₁, k₂⟩ := And.intro (mem_iUnion.1 j) (le_min_iff.1 k)
  refine ⟨⟨⟨set_anti A k₁ (h (d z j)), fun l e => ?_⟩, (b a z e).trans (le_sub_comm.1 k₂)⟩, d z j⟩
  rw [w z j l e]; exact div_le_one_of_le₀ le_add_self zero_le

variable (m) in
theorem exists_divisors (p : 0 < w) : ∃ 𝒟 : ℕ → Finset (Divisor (m + 1)), (∀ n, ∀ D ∈ 𝒟 n, D ∈ poles (coords m) ∧ D.Ample) ∧
    ∀ D ∈ poles (coords m), D.Ample → ∃ E ∈ Icc D (D + w • border m), ∀ᶠ n in atTop, E ∈ 𝒟 n := by
  classical
  obtain ⟨f, onto⟩ := exists_surjective_nat (wallsOf (coords m) → ℤ)
  let E (n) : Divisor (m + 1) := Finsupp.indicator (wallsOf (coords m)) fun l i => f n ⟨l, i⟩ * w
  refine ⟨fun n => {D ∈ (Finset.range n).image E | D ∈ poles (coords m) ∧ D.Ample}, fun _ _ i => (Finset.mem_filter.1 i).2, fun D d a => ?_⟩
  obtain ⟨n, e⟩ := onto fun l => ⌈D l / w⌉
  have z {l} (h : l ∉ wallsOf (coords m)) : D l = 0 := Finsupp.notMem_support_iff.1 (h <| support_wallsOf.2 d ·)
  have le : D ≤ E n := fun l => by simp only [E, Finsupp.indicator_apply, e]; split; exacts [(div_le_iff₀ p).1 (Int.le_ceil _), (z ‹_›).le]
  refine ⟨_, ⟨le, fun l => ?_⟩, (eventually_gt_atTop n).mono fun _ l => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (by simpa),
    support_wallsOf.1 (Finsupp.support_indicator_subset ..), fun k => (a k).trans_le (by simpa using deg_nonneg (sub_nonneg.2 le) k)⟩⟩
  simp only [E, Finsupp.indicator_apply, e, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; split
  · grw [← border_apply (mem_wallsOf.1 ‹_›), (Int.ceil_lt_add_one _).le]; simp [field]
  · simpa [z ‹_›, p] using border_nonneg l

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

variable (Q Z 𝒰 α κ ε w N) in
structure Rounds (a : I → G × Pt (m + 1) → Bop K) : Prop where
  clear : Z.stages.Clear (wallsOf (coords m)) (w • border m) a
  deep (j) : ∀ t < 0, ∀ᶠ i in 𝒰, Deep t (a i (Z.point (1, 0) j i))
  long : ∀ᶠ i in 𝒰, α - ε ≤ (Z.level i).mass (1, 0) fun j => (a i (((Z.level i).list (1, 0)).point j)).len 1
  cheap : ∀ x ∈ points 𝒰 Z.disc (wallsOf (coords m)), ∃ (u : I → Bop K) (t : ℝ), Q.AddsSmallColength 𝒰 N κ ε x u ∧ Limited 𝒰 u ∧
    (∀ i, Q.new * u i = u i ∧ ‖u i‖ ≤ 1 ∧ (u i).On Q.freeᶜ) ∧ ∀ᶠ i in 𝒰, u i = a i (x i) * (power K t).1

set_option maxHeartbeats 600000 in
theorem Uniform.exists_rounds {𝒬} (h : Uniform L.toG L.toSL univ 𝒬) (R : Z.Orders) (home : C.leaves ⊆ b.home) (pμ : 0 < μ) (holds : A.Holds μ c)
    (t : Tendsto (fun i => (Z.plan i).area.centre) 𝒰 (generic c)) (pε : 0 < ε) : ∃ N ≥ 1, N = overshoot m (ε / 2) ∧ ∃ w₀ > 0, ∀ Q ∈ 𝒬, ∀ {α κ}, Q.Fills univ α κ → 0 ≤ κ →
      Disjoint Q.sites (C.room 4) → ∃ a, Rounds Q α κ ε (w₀ * Q.scale) N 𝒰 Z a := by
  classical
  obtain ⟨ν, pν, lν⟩ := exists_margin (half_pos pμ)
  replace holds : (shrink A ν).Holds (μ / 2) c := holds_shrink holds (by linarith)
  obtain ⟨U, mU, N, pN, eN, w₀, pw, H⟩ := h.exists_round C (nonempty_stock C.two b).some pν (half_pos pμ) holds pε
  generalize shrink A ν = A at *
  refine ⟨N, pN, eN, 2 * w₀, by positivity, fun Q q α κ fills pκ dj => ?_⟩; clear eN
  obtain ⟨T, cT, iT, dT⟩ := Stage.exists_room ((C.countable 4).union Q.countable)
  obtain ⟨F, H⟩ := H Q q fills pκ dj iT dT
  replace pw := mul_pos pw Q.scale_pos
  rw [mul_assoc]; generalize w₀ * Q.scale = w at *
  obtain ⟨𝒟, amp, dense⟩ := exists_divisors m pw
  choose a p H using fun n => H (𝒟 n) n (amp n)
  obtain ⟨n₀, inn⟩ := eventually_atTop.1 (pieces_region (half_pos pμ) (disc_subset t (generic_holds holds)))
  obtain ⟨f, top, ev⟩ := R.diag fun n => (Eventually.and ((𝒟 n).eventually_all.2 fun D d => (t.eventually mU).mp (Z.fine fun o =>
    level_imp ((H n).acts D d (Z.outline o)))) (eventually_imp_distrib_left.2 fun l : n₀ ≤ n => (H n).long.level t home (by
      filter_upwards [inn n l, disc_subset t mU] with i x y z j using (x z j).imp_right (y ·))))
  replace ev := ev.mono fun _ h => h _ le_rfl
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top; have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp top
  let X : Stokes.Under A ℕ Z := ⟨f, fun n => 1 / (n + 1), fun _ => by positivity, tendsto_nhdsWithin_iff.2 ⟨zero, .of_forall fun _ => Nat.one_div_pos_of_nat (α := ℝ)⟩,
    _, half_pos pμ, t (generic_holds holds)⟩
  rw [disjoint_union_left] at dT
  have bound {x} : x ∈ pts G 𝒰 A (coords m) → ∃ s, ∀ᶠ i in 𝒰, 1 - s ≤ low (x i).2 (pole m w) ∧ Deep (-s) (a (f (out i)) (x i)) := fun ⟨Y, y, k⟩ =>
    let ⟨s, l⟩ := (Outline.eventually_le ((mild_low (A := A) (pole_mem (w := w)) 0).slow y)).exists
    ⟨s + 1, by
      filter_upwards [k, zero.eventually_le_const one_pos] with i k (z : 1 / (f (out i) + 1 : ℝ) ≤ 1)
      have := neg_le_of_abs_le (l _ k); exact ⟨by linarith, ((H _).deep _).mono⟩⟩
  have kept : Kept C 𝒰 A fun i => a (f (out i)) := have c := (Q.countable.mono (sdiff_subset (t := Q.free))).union cT
    ⟨⟨_, c, fun _ => (H _).on⟩, fun _ x => ((H _).on x).mono (union_subset (sdiff_subset.trans dj.subset_compl_right) dT.1.subset_compl_left),
      fun x k => ⟨⟨_, c, fun _ => (H _).on _⟩, _, (bound k).choose_spec.mono fun _ => And.right⟩⟩
  have kept' : Kept C 𝒰 A fun i x => a (f (out i)) (b.rep x) := ⟨kept.1.imp fun _ h => ⟨h.1, fun _ _ => h.2 ..⟩, fun _ _ => kept.2 .., fun _ k => kept.3 _ (rep_pts b k)⟩
  have bo (w : ℝ) := (poles (coords m)).smul_mem w border_mem
  refine ⟨_, X.clear kept' (fun D d => ?_) ⟨{x | (x.2.1.1)⁻¹ * x.2.2.1 ∈ (p (f (out x.1))).1 ∧ dist x.2.1.2.entry x.2.2.2.entry < (p (f (out x.1))).2},
    ⟨fun o => (p (f o)).1, fun o => (p (f o)).2, fun _ => (H _).pos, .of_forall fun _ _ _ => id⟩, fun x j y k γ e => ?_⟩, fun j s l => ?_, ?_, fun x k => ?_⟩
  · by_cases n : D.Ample; swap; · exact X.sends_zero n
    obtain ⟨E, ⟨x, y⟩, k⟩ := dense D d n
    obtain ⟨e, n⟩ := amp _ E k.exists.choose_spec
    have := X.sends_of_product b kept (B := w + 4) (H · |>.pos) e (add_mem e (bo w)) (fun k => by
      simpa using add_pos_of_pos_of_nonneg (n k) (mul_nonneg pw.le (deg_nonneg (border_nonneg (m := m)) k))) <| .of_forall fun n => by
        filter_upwards [ev, top.eventually k, top.eventually_ge_atTop n] with i h k l using ⟨_, le_rfl, product_mono (h.1 E k) l (prod_mono_right (region_mono l))⟩
    simpa only [mul_one] using (this.mul kept' (X.incl x d e)).mono (F := D + (2 * w) • border m) (by rw [two_mul, add_smul, ← add_assoc]; exact add_le_add y le_rfl)
      (add_mem e (bo w)) (add_mem d (bo _))
  · have near {x y : I → G × Pt (m + 1)} (γ : I → Γ) (e : ∀ᶠ i in 𝒰, (L.toG (γ i) * (x i).1)⁻¹ * (y i).1 ∈ (p (f (out i))).1 ∧
        Cells.apart (y i).2 (L.toSL (γ i) • (x i).2) ≤ (p (f (out i))).2) : x ∈ pts G 𝒰 A (coords m) → y ∈ pts G 𝒰 A (coords m) →
        (fun i => a (f (out i)) (y i) - a (f (out i)) (x i)) ∈ Limit.null K 𝒰 := fun ⟨_, u, j⟩ ⟨_, v, k⟩ θ δ o => by
      filter_upwards [j, k, e, top.eventually u.eventually, top.eventually v.eventually, big.eventually_ge_atTop θ, zero.eventually_le_const o] with i j k e u v x y
      exact ((H _).near _ _ _ (u j) (v k) e.1 e.2).mono x y
    have rep {x} (k : x ∈ pts G 𝒰 A (coords m)) := near (y := fun i => b.rep (x i)) (fun i => b.elem (x i).1)
      (.of_forall fun _ => by simp [Stage.Back.rep, mul_assoc, mem_of_mem_nhds (H _).pos.1, (H _).pos.2.le]) k (rep_pts b k)
    convert sub_mem (add_mem (rep k) (near (fun _ => γ) (e.mono fun _ e => ⟨e.1, (dist_eq_norm ..).symm.trans_le e.2.le⟩) j k)) (rep j) using 1
    ext1; simp
  · filter_upwards [pieces_walls Z, Z.point_pieces (1, 0) j, zero.eventually_le_const (neg_pos.2 l)] with i x y z
    exact ((H _).deep _).mono (by
      rw [b.rep_eq (home ((Z.level i).leaves_subset _ _ (Setting.Listing.point_mem ..).1)), low_eq_zero (x _ y) pole_mem, zero_sub]; exact le_neg.1 z)
  · filter_upwards [ev, top.eventually_ge_atTop n₀] with i h using h.2
  obtain ⟨⟨s, bd⟩, ⟨Y, y, mem⟩, Y', y', mem'⟩ := And.intro (bound (rep_pts b (X.points_subset k))) (And.intro (X.points_subset k) (rep_pts b (X.points_subset k)))
  let u (i) := a (f (out i)) (b.rep (x i)) * (power K s).1
  have on (i) : (if Deep 0 (u i) then u i else 0).On (Q.sites \ Q.free ∪ T) := by split; exacts [((H _).on _).mul (Bop.on_power ..), .zero]
  have deep (i) : Deep 0 (if Deep 0 (u i) then u i else 0) := by split; exacts [‹_›, .zero]
  have off (i) := (on i).mono (union_subset (fun _ => And.right) (dT.2.mono_left Q.subset).subset_compl_left)
  have eq : ∀ᶠ i in 𝒰, (if Deep 0 (u i) then u i else 0) = u i := bd.mono fun _ h => ite_eq_left (h.2.mul (.power s))
  refine ⟨_, s, h.jet_bound_of_representatives (b := b) q k.1.compact y.choose_spec.2.1 mem (fun i => ⟨deep i, off i⟩) (by linarith) fun B => ?_,
    ⟨⟨_, (Q.countable.mono sdiff_subset).union cT, on⟩, _, .of_forall deep⟩, fun i => ⟨by split <;> simp [u, ← mul_assoc, (H _).new], Bop.deep_zero_iff.1 (deep i), off i⟩, eq⟩
  obtain ⟨j, sub, l⟩ := (y'.eventually.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop B)).exists
  refine ⟨F j, fun θ o => ?_⟩
  filter_upwards [eq, bd, mem', top.eventually_ge_atTop j, big.eventually_ge_atTop θ, k.1.base, disc_subset t mU] with i eq bd mem lj lθ base disc Λ inst
  refine le_trans (len_mono_left (sup_le_sup_left ?_ _) _ (cost_bounded_by_twist_of_ball_le (Q.ball_le inst) (pair_within ..) _))
    ((H _).affords j lj θ ⟨o, lθ⟩ (b.rep (x i)) ⟨b.mem_baseRegion _, sub mem⟩ (disc ((base_move ..).symm ▸ base)) Λ (Q.mono l inst))
  rw [eq, Limit.lattice_mul_power, twist_twist]; exact twist_le_twist (by linarith [bd.1]) le_rfl

end SteinbergForms.Filling.Chow
