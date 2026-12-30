import Gln.GaussianModel.SteinbergForms.Leaf.Lists.OrbitTubes
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin

namespace SteinbergForms.Leaf.Grids

open Filter Topology Matrix Set Potential
open Filling.Cells (apart Cuts)
open scoped NNReal

variable [SteinbergRankThree.Datum] {m : ℕ} {Y : Set (Pt (m + 1))} (v : Vertex m) (V : Finset Rim)

theorem ball_subset (y : Affinoid Y) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, {w | apart z w ≤ δ} ⊆ Y := (exists_apart (tight_mem y)).mono fun _ h z i w l => (h z w l).2 i

theorem ball_flat (b : Bounded Y) {f} (h : Vertical f) (q : ℚ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, pw q ≤ f z → Modulus {w | apart z w ≤ δ} f ∧ ∀ w, apart z w ≤ δ → pw q ≤ f w := by
  obtain ⟨t, c, k⟩ := ((Vertical.pw q).special h).exists_patches (fun _ l a => (h.flat a).and (a.patch.mono fun _ s => s.2.trans l)) (b.subset inter_subset_left) inter_subset_right
  filter_upwards [t.eventually_all.2 fun U i => ball_subset (k U i).1] with δ s z i l
  obtain ⟨U, j, i⟩ := c ⟨i, l⟩
  obtain ⟨-, ⟨g, a, e⟩, l⟩ := k U j
  exact ⟨.subset ⟨_, .of_analytic a, fun w i => (nnnorm_toC _).trans (e w i).symm⟩ (s U j z i), fun _ d => l (s U j z i d)⟩

theorem ball_dist (y : Affinoid Y) (k) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ (X : Grid v V) a, Modulus {w | apart z w ≤ δ} (X.dist k a) := by
  have b := y.bounded
  obtain k | c := k; swap
  · filter_upwards [ball_subset y, ball_flat b (.of_leading (fun _ a => a.bounded.leading_coord c.centre) c.depth) c.depth] with δ s h z i X a
    convert ((Modulus.of_leading (b.leading_coord (X.spot c a))).subset (s z i)).div (h z i le_sup_left).1 ⟨_, negPower_pos _, fun _ _ => le_sup_left⟩ using 1
    ext1; simp [Grid.dist, Rim.size, max_comm]
  obtain ⟨U, st, sub⟩ := b.exists_steady
  obtain ⟨⟨c, p, F⟩, d, o, M⟩ := And.intro (b.le_factor k) (above_metric v st k)
  obtain ⟨q, l⟩ := exists_nat_negPower_le (mul_pos o p)
  have this (i) : Vertical fun z => max (pw (q + 1 : ℚ)) (v.metric k z * z.factor k i) := .of_gens fun Y y =>
    ⟨(Gens.pw _).sup ((Gens.finsetSup (s := .univ) fun j _ => .single (y.bounded.leading_column k i (v.row k j))).congr fun z h => by
      simp [Shtuka.leg_column (y.bounded.log_ne h), metric_eq v (y.bounded.log_ne h), NNReal.finset_sup_mul]), _, negPower_pos _, fun _ _ => le_sup_left⟩
  filter_upwards [ball_subset y, eventually_all.2 fun i => ball_flat b (this i) q] with δ s h z j X a
  obtain ⟨i, F⟩ := F z j
  obtain ⟨h, big⟩ := h i z j (le_sup_of_le_right (l.trans (mul_le_mul' (M z (sub j)) F)))
  refine (((Modulus.of_leading (b.leading_column k i (v.plane k (X.root k a)))).subset (s z j)).div h ⟨_, negPower_pos _, big⟩).imp fun f => .imp_right fun e w d => ?_
  replace big : pw q ≤ v.metric k w * w.factor k i := by simpa [one_pos.not_ge] using big w d
  rw [e w d, Pi.div_apply, max_eq_right (le_trans (by simp) big), Roots.nnnorm_sharp, Shtuka.leg_column (b.log_ne (s z j d)),
    mul_div_mul_right _ _ (right_ne_zero_of_mul ((negPower_pos _).trans_le big).ne'), Grid.dist]

theorem exists_agree {ρ} (h : Modulus Y ρ) {ε : ℝ} (p : 0 < ε) : ∃ g, Analytic Y g ∧ ∀ z ∈ Y, max ‖g z‖ ε = max (ρ z : ℝ) ε := by
  obtain ⟨f, ⟨q, l, h⟩, e⟩ := h
  lift ε to ℝ≥0 using p.le
  refine (h ε p).imp fun g => .imp_right fun h z i => ?_
  have := max_eq_of_near l (h z i)
  rw [nnnorm_toC, e z i] at this; simpa [max_comm] using NNReal.coe_inj.2 this

open Filling.Cells in
theorem ball_cuts (b : Bounded Y) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ a in atTop, ∀ᶠ C in atTop, ∀ z ∈ Y, ∃ (U : _) (c : Cuts U a), Affinoid U ∧ z ∈ U ∧ {w | apart z w ≤ δ} ⊆ U ∧
    ∀ x ∈ U, ∀ w ∈ shell a x C, ‖w.base - x.base‖₊ ≤ pw C → w ∈ piece a c.M x.base (c.ρ x) x ∧ ∀ i, sizes c.M x.base (c.ρ x) i w < 1 := by
  obtain ⟨t, f, -, c, h⟩ := exists_atlas b
  filter_upwards [f.eventually_all.2 fun p i => ball_subset (h p i).2.1] with δ s
  filter_upwards [f.eventually_all.2 fun p i => (h p i).2.2] with a k
  have := f.to_subtype
  replace k (p : t) := (k p p.2).some
  filter_upwards [eventually_all.2 fun p => (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually ((k p).eventually_piece.and (eventually_ge_atTop ((k p).M : ℝ)))] with C H z i
  obtain ⟨p, j, i⟩ := c z i
  replace i := subset_of_around (h p j).1 i
  refine ⟨p.2, k ⟨p, j⟩, (h p j).2.1, i, s p j z i, fun x i w l d => ?_⟩
  obtain ⟨H, big⟩ := H ⟨p, j⟩
  obtain ⟨u, v⟩ := H x i 1 zero_le_one w (by simpa)
  rw [← NNReal.coe_le_coe, power_coe] at d; dsimp at big
  exact ⟨v _ _ (d.trans (Local.p_rpow_le.2 (by linarith))), fun i => lt_of_le_of_lt (b := (SteinbergRankThree.Datum.ℓ : ℝ) ^ (-1 : ℝ))
    (i.casesOn (mul_pow_le.2 (d.trans (Local.p_rpow_le.2 (by linarith)))) u) (Real.rpow_lt_one_of_one_lt_of_neg Local.one_lt_p (by simp))⟩

theorem ball_smooth (b : Bounded Y) : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∃ j, ∃ c > 0, ∀ w, apart z w ≤ δ → c ≤ ‖Local.form (.of w.log) j‖ := (ball_cuts b).mono fun δ h z i => by
  obtain ⟨a, h⟩ := h.exists
  obtain ⟨C, h⟩ := h.exists
  obtain ⟨U, c, u, -, s, k⟩ := h z i
  obtain ⟨j, r, p, l⟩ := (c.family u le_rfl).smooth
  exact ⟨j, r, p, fun w d => l w (s d) w (k w (s d) w (Filling.Cells.self_mem_shell u.bounded.tame (s d) _ _) (by simp)).1⟩

end SteinbergForms.Leaf.Grids
