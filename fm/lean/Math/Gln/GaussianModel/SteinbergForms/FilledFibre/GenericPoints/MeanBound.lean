import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.SheetMean
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.FractionLengths

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory SteinbergForms.Leaf.Potential
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting)
open Cells (apart)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Λ G : Type} [Group Λ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Λ G} {Y : Set (Pt (m + 1))} {ε : ℝ}

variable (L) in
theorem exists_spread (v : Leaf.Vertex m) (A : Leaf.Annulus) (y : Leaf.Bounded Y) : ∃ B ⊇ Y, Leaf.Bounded B ∧ ∀ 𝒜 ∈ fine B, ∃ C, ∀ c : Leaf.Rim,
    (∀ y, ‖y - c.centre‖₊ ≤ Leaf.pw c.depth → y ∈ A.set 0) → ∀ ε > (0 : ℝ), ∀ r > 0, ∀ᶠ X in L.long v {c}, (∀ j, X.piece j ⊆ Y) → ∀ f : Pt (m + 1) → ℝ,
      (∀ (γ : SL(m + 1, ℚ_[ℓ])) z, f (γ • z) = f z) → (∀ z, f z ∈ Icc 0 1) → (∀ V ∈ 𝒜, Touched V ε f) → ∀ S : Finset X.J, ε ≤ ∑ j ∈ S, X.share (X.leaves j) →
      ∀ a ≥ 0, (∀ j ∈ S, ∀ w ∈ X.piece j, ∀ z ∈ B, ∀ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ r → f z ≤ a) →
      ∀ z ∈ Y, ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth → f z ≤ a + C * ε := by
  classical
  obtain ⟨B, b, max⟩ := v.uniform A y
  obtain ⟨W, near, w⟩ := around_bounded b
  have big := y.union w.bounded
  refine ⟨Y ∪ W, subset_union_left, big, fun 𝒜 charts => ?_⟩
  replace charts := (Chow.fine_around (fine_mono ((subset_of_around near).trans subset_union_right) charts)).and (fine_subset near)
  obtain ⟨C, -, max⟩ := max _ charts
  refine ⟨2 + 2 * C, fun c sub ε e r r0 => ?_⟩
  obtain ⟨s, s0, orbit⟩ := ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually ((eventually_gt_atTop 0).and (Leaf.Grid.Node.eventually_orbit v {c} big r0))).exists
  obtain ⟨T, gen, N, dense⟩ := Irreducible.eventually_dense (V := {c}) v c b charts s0 e e
  filter_upwards [Setting.eventually_class (p := fun _ z => z ∈ T) fun _ m => Finset.mem_singleton.1 m ▸ gen,
    Setting.tendsto_depth.eventually_le_const (Nat.one_div_pos_of_nat (n := N))] with X cls count inY f inv mem touch S share a a0 low z i d
  obtain ⟨π, many⟩ := Filling.Limit.exists_pattern X S
  replace dense := dense X.toGrid (by simp) (by
      have := X.count_pos
      grw [← Nat.le_add_left 1, Nat.cast_one, one_div_le_one_div (by positivity) (by positivity)] at count; exact Nat.le_of_succ_le (mod_cast count))
    (fun z ⟨u, _, h⟩ => cls u z h) π _ (le_trans (by gcongr) many)
  obtain ⟨F, prim, inT⟩ := (generic_basis _).mem_iff.1 gen
  let D : Leaf.Annulus := ⟨c.centre, c.depth, ∅, c.pos, A.off.imp fun _ h => ⟨h.1, fun y l _ => h.2 y (by simpa using (sub y l).1) (by simpa using (sub y l).2)⟩⟩
  refine (max D D.edges F f (2 * ε) (a + 2 * ε) (fun y l => sub y (by simpa using l.1)) subset_rfl prim (by positivity) inv ⟨1, forall_mem_image.2 fun z _ => (mem z).2⟩
    (fun V ⟨⟨U, o, u⟩, _⟩ _ l => ⟨∅, 1, one_pos, fun z i => ⟨(l i).2, by simp⟩, 0, zero_mem _, fun x i ι _ P t h => ?_⟩) (fun x ⟨i, _, k, _, p⟩ _ => ?_) z i
    ⟨by simpa, by simp [D]⟩).trans_eq (by ring)
  · obtain ⟨ψ, psh, top, le⟩ := touch U u x (subset_of_around o i)
    obtain ⟨g, an, k, k0, lo, hi⟩ := psh.psh o x i ε e ι P t fun j => ⟨(h j).1, (h j).2.1, fun z i =>
      (le z (subset_of_around o ((h j).2.1 i))).trans (by simpa using (h j).2.2 z i)⟩
    refine ⟨g, an, k, k0, ?_, fun j z i => ?_⟩ <;> rw [← NNReal.coe_le_coe, Filling.Limit.coe_power₂, neg_neg]
    exacts [lo.trans' (Real.rpow_le_rpow_of_exponent_le Leaf.ell_gt.le (by simp only [Pi.zero_apply]; nlinarith)),
      (hi j z i).trans (Real.rpow_le_rpow_of_exponent_le Leaf.ell_gt.le (by nlinarith))]
  obtain rfl := Finset.mem_singleton.1 (by simpa [Leaf.Annulus.edges, D] using k : _ ∈ {(c.centre, c.depth)})
  obtain ⟨V, ⟨⟨U, o, u⟩, inW⟩, -, xV, dense⟩ := dense x ⟨i, inT p⟩
  obtain ⟨ψ, psh, top, le⟩ := touch U u x (subset_of_around o xV)
  have := dense ψ a (a + 1) (psh.psh o) (by simp) (fun z i => by linarith [le z (subset_of_around o i), (mem z).2]) fun u m z ⟨i, tube⟩ => by
    obtain ⟨j, m, e⟩ := (Finset.mem_filter.1 m).2
    obtain ⟨w, k, t⟩ := exists_mem_tube X j s0.le
    obtain ⟨γ, l⟩ := orbit _ z ⟨.inr (inW i), tube⟩ w ⟨.inl (inY j k), e ▸ t⟩
    exact (le z (subset_of_around o i)).trans (low j m w k z (.inr (inW i)) γ l)
  linarith

variable [MeasurableSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] (μ : Measure SL(m + 1, ℚ_[ℓ])) [μ.IsHaarMeasure]

theorem sum_nodes {v R} (X : L.Listing v R) (f : X.J → ℝ) :
    ∑ j, X.share (X.leaves j) * (nodeTiling X j).mean (volume.prod μ) (f ·.1) = ∑ j, X.share (X.leaves j) * f j := by
  classical
  have e (j) : (nodeTiling X j).mean (volume.prod μ) (f ·.1) = ∑ k with X.node k = X.node j, volume.real (X.leaves k) / X.covolume * f k := by
    simp only [Tiling.mean, weight_node]; exact (Finset.sum_subtype _ (by simp) fun k => volume.real (X.leaves k) / X.covolume * f k).symm
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := .univ) (s' := fun k => {j | X.node j = X.node k}) (by simp [eq_comm])]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := X.sum_volume (X.node k); have p := X.covolume_pos
  rw [Finset.sum_indicator_eq_sum_filter] at this; simp only [mem_ofPred] at this
  simp only [← Finset.sum_mul, Setting.Listing.share, ← Finset.sum_div, this]; field_simp

theorem exists_mean_le (T : Tiling (L.toG.prod L.toSL).range) (v : Leaf.Vertex m) (A : Leaf.Annulus) (y : Leaf.Bounded Y) : ∃ C ⊇ L.window, ∃ B ⊇ Y, IsCompact C ∧
    Leaf.Bounded B ∧ (∀ x ∈ T.hull, x.1 ∈ C ∧ x.2 • Y ⊆ B) ∧ ∀ 𝒜 ∈ fine B, ∃ E, ∀ ε > 0, ∀ f, Gauge (L.toG.prod L.toSL).range 𝒜 C B ε f → ∀ c : Leaf.Rim,
      ∀ᶠ X in Filling.Limit.lists L v {c}, (∀ y, ‖y - c.centre‖₊ ≤ Leaf.pw c.depth → y ∈ A.set 0) → (∀ j, X.piece j ⊆ Y) → ∀ z ∈ Y,
        ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth → sheetMean μ (L.toG.prod L.toSL).range f z ≤ ∑ j, X.share (X.leaves j) * f (X.point j) + E * ε := by
  classical
  obtain ⟨B, YB, b, spread⟩ := exists_spread L v A y
  obtain ⟨W, near, w⟩ := around_bounded b
  have BW := subset_of_around near
  have c := (T.compact.image continuous_snd).insert 1
  have WB : W ⊆ insert 1 (Prod.snd '' T.hull) • W := fun z i => ⟨1, .inl rfl, z, i, one_smul ..⟩
  have hull {V} (l : V ⊆ W) (x) (i : x ∈ T.hull) : x.1 ∈ closure L.window ∪ Prod.fst '' T.hull ∧ x.2 • V ⊆ insert 1 (Prod.snd '' T.hull) • W :=
    ⟨.inr ⟨x, i, rfl⟩, (smul_set_mono l).trans (smul_set_subset_smul (.inr ⟨x, i, rfl⟩))⟩
  refine ⟨_, subset_closure.trans subset_union_left, _, (YB.trans BW).trans WB, L.isCompact_window.union (T.compact.image continuous_fst), w.bounded.compact_smul c,
    hull (YB.trans BW), fun 𝒜 charts => ?_⟩
  obtain ⟨E, spread⟩ := spread _ ((Filling.Limit.fine_smul b c (p := (· ∈ 𝒜)) (fine_mono (smul_subset_smul_left BW) charts)).and (fine_subset near))
  refine ⟨3 * |E| + 6, fun ε e f h c => eventually_imp_distrib_left.2 fun sub => ?_⟩
  obtain ⟨r, same, ball, r0⟩ := ((h.near_mean μ T (hull .rfl)).and ((Stage.Making.ball_around near).and self_mem_nhdsWithin)).exists
  filter_upwards [(spread c sub (3 * ε) (by positivity) r r0).filter_mono (inf_le_left.trans inf_le_left), h.eventually_node μ (subset_closure.trans subset_union_left)]
    with X spread node inY z i d
  replace node := node fun j => (inY j).trans ((YB.trans BW).trans WB)
  have pos (j) : 0 ≤ (nodeTiling X j).mean (volume.prod μ) (fun k => f (X.point k)) := (Tiling.mean_const ..).ge.trans (Tiling.mean_mono _ _ fun _ => (h.mem _).1)
  rw [← sum_nodes μ X]
  obtain ⟨M, eq⟩ : ∃ M : X.J → ℝ, ∀ j, (nodeTiling X j).mean (volume.prod μ) (fun k => f (X.point k)) = M j := ⟨_, fun _ => rfl⟩
  simp only [eq] at node pos ⊢
  obtain ⟨a, ea⟩ : ∃ a, sheetMean μ (L.toG.prod L.toSL).range f z = a + (3 * |E| + 3) * ε := ⟨_, (sub_add_cancel ..).symm⟩
  have a1 : a ≤ 1 := by linarith [(h.mean_mem μ T z).2, show 0 ≤ (3 * |E| + 3) * ε by positivity]
  have few : ∑ j with M j ≤ a, X.share (X.leaves j) ≤ 3 * ε := le_of_not_ge fun l => by
    obtain ⟨j, k⟩ := Finset.nonempty_of_sum_ne_zero (l.trans_lt' (c := 0) (by positivity)).ne'
    have := spread inY _ (sheetMean_smul μ f) (h.mean_mem μ T) (fun V k => h.touched_mean μ T (w.bounded.compact_smul ‹_›) fun x i =>
      ⟨(hull k.2 x i).1, k.1 _ (.inr ⟨x, i, rfl⟩), (hull k.2 x i).2⟩) _ l (a + 2 * ε) (by linarith [pos j, (Finset.mem_filter.1 k).2]) (fun j k w m z i γ l => by
        have := same z (BW i) _ (ball z i _ l) l
        rw [sheetMean_smul] at this; linarith [node j w m, (Finset.mem_filter.1 k).2]) z i d
    nlinarith [le_abs_self E]
  have one : ∑ j, X.share (X.leaves j) = 1 := by simpa using X.sum_share 1
  have := Finset.sum_le_sum (s := .univ) fun j _ => mul_le_mul_of_nonneg_left (show a ≤ M j + if M j ≤ a then 1 else 0 by split <;> linarith [pos j])
    (show 0 ≤ X.share (X.leaves j) by have := X.covolume_pos; unfold Setting.Listing.share; positivity)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this; linarith

theorem exists_anchor {I : Type} {l : Filter I} {Γ} [Countable (Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ])))] (T : Tiling Γ) {𝒜 C B} {f : ℕ → _} {z : I → Pt (m + 1)} {t : ℝ}
    (h : ∀ k, Gauge Γ 𝒜 C B ε (f k)) (b : Leaf.Bounded B) (e : 0 < ε) (mem : ∀ᶠ i in l, ∀ x ∈ T.hull, (x.1, x.2 • z i) ∈ C ×ˢ B)
    (most : ∀ᵐ s ∂μ, ∀ g, (g, s) ∈ T.hull → ∀ᶠ k in atTop, ∀ᶠ i in l, t ≤ f k (g, s • z i)) : ∃ k, ∀ᶠ i in l, t - ε - ε ≤ sheetMean μ Γ (f k) (z i) := by
  obtain ⟨k, large⟩ := T.exists_large (volume.prod μ) (S := fun k => {x ∈ T.hull | ∀ j ≥ k, ∀ᶠ i in l, t ≤ f j (x.1, x.2 • z i)})
    (fun _ _ a _ h => ⟨h.1, fun j b => h.2 j (a.trans b)⟩)
    ((Measure.quasiMeasurePreserving_snd.ae most).mono fun x h i => (eventually_atTop.1 (h x.1 i)).imp fun _ => And.intro i) e (t - ε)
  refine ⟨k, Eventually.mono ((T.compact.inter_right isClosed_closure).induction_on (p := fun S => ∀ᶠ i in l, ∀ x ∈ S, t - ε ≤ f k (x.1, x.2 • z i)) (by simp)
    (fun _ _ a h => h.mono fun _ h x i => h x (a i)) (fun _ _ a b => (a.and b).mono fun _ h x i => i.elim (h.1 x) (h.2 x)) fun x i => ?_) fun i => large _ fun _ => (h k).mem _⟩
  obtain ⟨O, o, near⟩ := mem_prod_self_iff.1 ((h k).eventually_le b x)
  obtain ⟨y, a, c, d⟩ := mem_closure_iff_nhds.1 i.2 O o
  refine ⟨_, inter_mem_nhdsWithin _ o, ?_⟩
  filter_upwards [d k le_rfl, mem] with i d mem x j
  linarith [near (mk_mem_prod a j.2) (z i) (mem y c) (mem x j.1.1)]

end SteinbergForms.Filling.Typical
