import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.VerticesOverVertex

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open Roots (log unity)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m n : ℕ}

variable (m) in
theorem exists_pt (y : Roots ℂ_[ℓ]) {ε : ℝ} (p : 0 < ε) : ∃ z : Pt (m + 1), log z.base ≠ 0 ∧ ‖z.base - y‖ ≤ ε := by
  obtain ⟨w, e⟩ := Roots.log_surjective (1 : Cl)
  obtain ⟨k, small, l⟩ := ((Local.eventually_small ℂ_[ℓ] p).and (Local.eventually_smul_le Cl w.norm_lt_one p)).exists
  obtain ⟨c, near⟩ := (InC.dense (K := Cl)).exists_dist_lt (y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) (inv_pos.2 ell_gt_zero)
  rw [dist_eq_norm'] at near
  obtain ⟨x, rfl⟩ := Roots.exists_apply_one (c := c) (by
    rw [← norm_toC, map_sub, map_one, ← sub_add_sub_cancel]; exact nn_add_lt (r := 1) (near.trans ell_inv_lt) (y.norm_apply_sub_one_lt _))
  replace small := small (Roots.up ((ℓ : ℚ_[ℓ]) ^ k • x) - y) (by rw [Roots.norm_sub_apply]; simpa using near.le)
  generalize (ℓ : ℚ_[ℓ]) ^ k • x = x at small
  by_cases o : log x = 0
  · refine ⟨.diag 0 ((ℓ : ℚ_[ℓ]) ^ k • w + x), by simp [e, o], ?_⟩
    rw [Shtuka.base_diag, map_add, add_sub_assoc]; exact norm_add_le' ((Roots.norm_up _).trans_le (l w le_rfl)) small
  · exact ⟨.diag 0 x, by simpa, by simpa⟩

theorem exists_annulus (v : Vertex m) {c : ℝ≥0} (p : 0 < c) : ∃ A : Annulus, A.centre = v.centre ∧ A.depth = v.depth ∧ ∀ e ∈ A.holes, ∀ y, ‖y - e.1‖₊ ≤ pw e.2 → ‖log y‖₊ < c := by
  classical
  obtain ⟨r, p, small⟩ := Roots.exists_le_norm ℂ_[ℓ] p
  obtain ⟨q, -, l⟩ := exists_btwn (lt_min (show (0 : ℝ≥0) < ⟨r, p.le⟩ from p) (negPower_pos v.depth))
  replace l := lt_min_iff.1 l
  obtain ⟨C, -, bound⟩ := Roots.exists_height_le ℂ_[ℓ] (max_lt (show (pw v.depth : ℝ) < 1 from powNeg_lt_one_iff.2 (mod_cast v.pos)) v.centre.norm_lt_one)
  obtain ⟨s, sub, f, cover⟩ := ((isCompact_closedBall (0 : ℚ_[ℓ]) (C / (unity : Roots ℂ_[ℓ]).height : ℝ≥0)).image (unity : Roots ℂ_[ℓ]).continuous_smul).finite_cover_balls
    (NNReal.coe_pos.2 (negPower_pos q))
  obtain ⟨d, pos, lo⟩ := Roots.exists_le_height ℂ_[ℓ] (NNReal.coe_pos.2 (negPower_pos q))
  refine ⟨⟨v.centre, v.depth, f.toFinset.image (·, q), v.pos, d, pos, fun y a b => ?_⟩, rfl, rfl, Finset.forall_mem_image.2 fun x m y k => lt_of_not_ge fun o => ?_⟩
  · obtain ⟨t, e⟩ := Roots.exists_leg_eq Roots.unity_ne y
    rw [Roots.leg_unity, Roots.size_unity] at e
    refine NNReal.coe_le_coe.2 ((lo _ (le_of_not_gt fun k => ?_)).trans e.ge)
    have := bound (y - v.centre - (y - t • unity) + v.centre) (norm_add_le' (le_max_of_le_left (norm_sub_le' a (k.trans l.2).le)) (le_max_right ..))
    rw [sub_sub_sub_cancel_left, sub_add_cancel, Roots.height_smul, ← le_div_iff₀ Roots.height_unity_pos] at this
    obtain ⟨x, m, near⟩ := mem_iUnion₂.1 (cover ⟨t, mem_closedBall_zero_iff.2 this, rfl⟩)
    exact (b (x, q) (by simpa)).not_gt (by simpa using nn_add_lt (r := pw q) k (mem_ball_iff_norm.1 near))
  · obtain ⟨t, -, rfl⟩ := sub (f.mem_toFinset.1 m)
    exact (small (y - t • unity) (o.trans ((y - t • unity).nnnorm_log_le.trans' (by simp)))).not_gt (k.trans_lt l.1)

theorem reach_top (v : Vertex m) {K} (b : Bounded K) (h : ∀ z ∈ (K : Set (Pt (m + 1))), ‖z.base - v.centre‖₊ ≤ pw v.depth) : ∃ B ⊇ K, Bounded B ∧ ∀ Q : Set (Pt (m + 1)),
    (∀ (γ : SL(m + 1, ℚ_[ℓ])) z, γ • z ∈ Q ↔ z ∈ Q) → (∀ᶠ p in close B, p.1 ∈ Q ↔ p.2 ∈ Q) → ∀ x ∈ K ∩ Q, ∃ᶠ z in v.generic, z ∈ B ∩ Q := by
  classical
  have ⟨_, _, c, p, lo⟩ := b
  lift c to ℝ≥0 using p.le
  obtain ⟨q, -, l⟩ := exists_btwn (NNReal.coe_pos.1 p)
  replace lo (z) (m : z ∈ K) : pw q < ‖log z.base‖₊ := l.trans_le (lo z m).2
  obtain ⟨A, e₁, e₂, holes⟩ := exists_annulus v (negPower_pos q)
  obtain ⟨B, b', H⟩ := v.uniform A b
  refine ⟨_, subset_union_left, b.union b', fun Q inv loc x hx => (generic_basis v).frequently_iff.2 fun F f => by_contra fun no => ?_⟩
  obtain ⟨C, -, H⟩ := H _ (fine_of (close_mono subset_union_right loc))
  obtain ⟨E, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 (Real.logb_lt_logb ell_gt (negPower_pos q) (lo x hx.1) : lg (pw q) < lg _)) C
  obtain ⟨R, -, bound⟩ := (Local.limits.log b'.family_base).1
  have := H A _ F (fun z => if z ∈ Q then lg ‖log z.base‖₊ else lg (pw q)) E (lg (pw q)) .rfl subset_rfl f pos (by simp [inv])
    ⟨max (Real.logb ℓ R) (lg (pw q)), forall_mem_image.2 fun z m => ?_⟩ (fun V ⟨y, _, e⟩ a sub => ⟨∅, 1, one_pos, fun z m => ⟨(sub m).2, by simp⟩, 0, zero_mem _, ?_⟩)
    (fun z ⟨m, e, edge, p, k⟩ _ => ?_) x hx.1 ⟨by simpa [e₁, e₂] using h x hx.1, fun e m => le_of_not_ge fun k => (holes e m _ (by simpa using k)).not_gt (lo x hx.1)⟩
  · simp only [hx.2, ite_true] at this; exact this.not_gt (lt_sub_iff_add_lt'.1 small)
  · split; exacts [le_max_of_le_left (Real.logb_le_logb_of_le ell_gt (norm_pos_iff.2 (b'.log_ne m.1)) (bound z m.1)), le_max_right ..]
  · have ⟨_, _, c, p, lo⟩ := a.bounded
    have L := Harmonic.of_leading (.of_near fun ε p => ((Local.limits.log a.bounded.family_base).2 ε p).imp fun _ => .imp_right fun h z m => (nnnorm_sub_rev' ..).trans_le (h z m))
      ⟨⟨c, p.le⟩, p, fun z m => (lo z m).2⟩
    refine ((Rough.zero (half_pos pos)).add (G := fun z => if y ∈ Q then lg ‖log z.base‖₊ else lg (pw q)) (by split; exacts [L, .const _]) (half_lt_self pos)).congr fun z m => ?_
    simp only [show y ∈ Q ↔ z ∈ Q from e z m, zero_add, Pi.zero_apply, add_zero]
  split; swap; · rfl
  obtain rfl | edge := Finset.mem_insert.1 edge
  · exact (no ⟨z, by simpa only [e₁, e₂] using k, .inr m, ‹_›⟩).elim
  · exact log_le_log₂ (nnnorm_pos.2 k.1) (holes e edge _ (by simpa [Vertex.coord, div_le_one] using (k.2.1 none).2)).le

theorem _root_.SteinbergForms.Leaf.Vertex.exists_affinoid (v : Vertex m) : ∃ K, Affinoid K ∧ ∃ᶠ z in v.generic, z ∈ K := by
  obtain ⟨z, o, h⟩ := exists_pt m v.centre (NNReal.coe_pos.2 (negPower_pos v.depth))
  obtain ⟨B, -, b, H⟩ := reach_top v (bounded_single o) fun _ e => e ▸ h
  exact b.exists_affinoid.imp fun _ => .imp_right fun l => (H univ (by simp) (by simp) z ⟨rfl, trivial⟩).mono fun _ m => l m.1

variable [NeZero n] {U : Set (Pt n)}

theorem exists_connected (h : Bounded U) : ∃ B ⊇ U, Bounded B ∧ ∀ (α : Type) (μ : Pt n → α), (∀ (γ : SL(n, ℚ_[ℓ])) z, Roots.log z.base ≠ 0 → μ (γ • z) = μ z) →
    (∀ᶠ p in close B, μ p.1 = μ p.2) → ∀ x ∈ U, ∀ y ∈ U, μ x = μ y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  obtain ⟨r, l, bound⟩ := h.family_base.bdd
  obtain ⟨q, l, p⟩ := exists_btwn (Real.toNNReal_lt_one.2 l)
  obtain ⟨v, e⟩ : ∃ v : Vertex m, ∀ z ∈ U, ‖z.base - v.centre‖₊ ≤ pw v.depth :=
    ⟨⟨1, 0, 0, q, by simpa using p⟩, fun z m => by simpa using (NNReal.le_toNNReal_of_coe_le (x := ‖z.base‖₊) (bound z m)).trans l.le⟩
  obtain ⟨B, sub, b, H⟩ := reach_top v h e
  refine ⟨B, sub, b, fun α μ inv loc => ?_⟩
  obtain ⟨T, f, const, cover, -⟩ := exists_cover b (fine_of loc)
  have key (x) (hx : x ∈ U) : ∃ᶠ z in v.generic, z ∈ B ∧ log z.base ≠ 0 ∧ μ z = μ x := by
    refine H {z | log z.base ≠ 0 ∧ μ z = μ x} (by simp +contextual [inv]) ?_ x ⟨hx, h.log_ne hx, rfl⟩
    filter_upwards [loc, close_mem, mem_map.1 cover] with p e i ⟨V, t, k⟩
    simp [e, b.log_ne i, (const V t).1.1.log_ne k]
  intro x hx y hy
  obtain ⟨V, t, k⟩ := f.frequently_exists.1 ((key x hx).mono fun z h => (subset_of_around cover h.1).imp fun V k => And.intro k.1 (And.intro k.2 h.2.2))
  obtain ⟨a, _, -, e⟩ := const V t
  obtain ⟨z, ⟨-, o, hz⟩, γ, i⟩ := ((key y hy).and_eventually (v.transitive a (k.mono fun _ => And.left))).exists
  obtain ⟨w, j, hw⟩ := k.exists
  rw [← hz, ← hw, ← inv γ z o]; exact (e w j).symm.trans (e _ i)

end SteinbergForms.Leaf.Potential
