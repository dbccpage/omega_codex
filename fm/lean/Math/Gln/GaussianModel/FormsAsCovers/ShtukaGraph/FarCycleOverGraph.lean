import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Chamber
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.LiouvilleGenericFibre

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField Tube Filter Topology Module
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {P : Type} [PairPlaces n P]

theorem Pair.graph_apart (p : Pair n) {a b} (i : graph p.det a ≠ 0) (j : graph p.det b ≠ 0) (l : |a - b| < 2⁻¹) : a = b := by
  obtain ⟨v, x, y⟩ | h := graph_cases p.det_fixed j
  exacts [(isProgression p.det_fixed x y).apart (half_le_step v) i j l, not_not.1 (mt (h.2 a) i)]

variable (P) in
theorem exists_window (σ : ℝ) {ρ : ℝ} (z : 0 < ρ) (l : ρ ≤ 8⁻¹) : ∃ B : P → ℝ, FlatOn {p | IsFinite (pair p).chain} B ∧ (∀ p, 0 ≤ B p) ∧
    (∀ p a, |a - σ| < ρ → graph (pair p).det a ≠ 0 → B p = graph (pair p).det a) ∧ ∀ p, B p ≠ 0 → ∃ a, |a - σ| < 2 * ρ ∧ graph (pair p).det a ≠ 0 := by
  let b : ContDiffBump σ := ⟨ρ, 2 * ρ, z, by linarith⟩
  have supp {a} (h : b a ≠ 0) : |a - σ| < 2 * ρ := b.support_eq.le h
  refine ⟨_, ((PairPlaces.dets P).flatOn_finite_band b.contDiff b.hasCompactSupport).mono fun p => (pair p).isFinite_det.2, fun p => band_nonneg _ b.nonneg',
    fun p a m ne => (tsum_eq_single a fun t k => ?_).trans (by rw [b.one_of_mem_closedBall m.le, mul_one]), fun p ne => ?_⟩
  · contrapose! k
    exact (pair p).graph_apart (left_ne_zero_of_mul k) ne (by have := supp (right_ne_zero_of_mul k); clear * - this m l; grind)
  · obtain ⟨a, k⟩ : ∃ a, graph (pair p).det a * b a ≠ 0 := by contrapose! ne; simp only [band, ne, tsum_zero]
    exact ⟨a, supp (right_ne_zero_of_mul k), left_ne_zero_of_mul k⟩

noncomputable abbrev order (p : P) (h : linearGL n) : ℝ := graph (pair p).det (position h.1)

theorem duration_le_flat {B : P → ℝ} {I : Set ℝ} (op : IsOpen I) (flat : FlatOn {p | IsFinite (pair p).chain} B)
    (le : ∀ p, ∀ a ∈ I, graph (pair p).det a ≤ B p) (pos : ∀ p, 0 ≤ B p) :
    ∀ᶠ p in almost P, ∀ h : linearGL n, position h.1 ∈ I → Stays (seen p h) → duration (seen p h) ≤ B p := by
  refine (chamber (fun i : _ × _ => entry i.1 i.2 - last) I flat (fun C one σ m => ?_) fun _ _ =>
    ⟨cone fun _ : Unit => -last, isOpen_cone _, ⟨pack 1 0 (-1), by simp⟩, _, univ_mem, by simp [pos]⟩).mono fun p k h m s => ?_
  · have z : 0 < C⁻¹ := by positivity
    obtain ⟨ε, zε, vertical⟩ := isVertical_of_graph P σ z
    obtain ⟨δ, zδ, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.mem_nhds m)
    obtain ⟨H, _, c, -, e⟩ := flat
    refine ⟨_, lt_min zε zδ, fun D div D0 tube => (vertical _ _ (div.const_mul (C⁻¹ ^ 2)) (fun p => mul_nonneg (sq_nonneg _) (D0 p))
      ((c.isDivisor.const_mul (1 + C⁻¹)).add (div.const_mul (C⁻¹ ^ 2))) fun p sharp l => ?_).of_under ⟨div, C ^ 2, fun p => ?_⟩ D0⟩
    · obtain ⟨h, s, near, a, b⟩ := tube p sharp (pos_of_mul_pos_right l (sq_nonneg _))
      obtain ⟨⟨i, x⟩, j, y⟩ := s.exists_left (pair p).fixed h.2, s.exists_right (pair p).fixed h.2
      replace b : C⁻¹ * duration (seen p h) ≤ duration (seen p h) - B p := (inv_mul_le_iff₀ (by positivity)).2 (by simpa [x, y] using b (i, j))
      rw [← (e p (isFinite_of_stays s)).1]
      exact ⟨h, s, (le_min_iff.1 near).1, by grw [le p _ (sub (le_min_iff.1 near).2), mul_comm (B p)],
        by linarith [mul_le_mul_of_nonneg_left b z.le, mul_le_mul_of_nonneg_left a (sq_nonneg C⁻¹)]⟩
    · rw [abs_of_nonneg (D0 p), inv_pow, mul_inv_cancel_left₀ (by positivity)]
  · obtain ⟨i, l⟩ := k h m s
    simp only [LinearMap.sub_apply, entry_pack, last_pack, left, right] at l
    grw [← s.age_nonneg, ← s.mirror.age_nonneg] at l
    linarith

variable (P) in
theorem duration_le_order : ∀ᶠ p in almost P, ∀ h, Stays (seen p h) → duration (seen p h) ≤ order p h := by
  have (σ ρ : ℚ) : ∀ᶠ p in almost P, 0 < (ρ : ℝ) ∧ (ρ : ℝ) ≤ 8⁻¹ → ∀ h : linearGL n, |position h.1 - σ| < ρ → Stays (seen p h) →
      (order p h ≠ 0 → duration (seen p h) ≤ order p h) ∧ ∃ a : ℝ, |a - σ| < 2 * ρ ∧ graph (pair p).det a ≠ 0 := by
    refine eventually_imp_distrib_left.2 fun m => ?_
    obtain ⟨B, flat, pos, eq, ne⟩ := exists_window P σ m.1 m.2
    filter_upwards [duration_le_flat (Metric.isOpen_ball (x := (σ : ℝ)) (ε := ρ)) flat
      (fun p a m => (eq_or_ne _ 0).elim (·.trans_le (pos p)) (eq p a m · |>.ge)) pos] with p k h m s
    exact ⟨fun z => (k h m s).trans_eq (eq p _ m z), ne p (s.duration_pos.trans_le (k h m s)).ne'⟩
  filter_upwards [eventually_countable_forall.2 fun σ => eventually_countable_forall.2 (this σ)] with p k h s
  replace k (ε : ℝ) (z : 0 < ε) : (order p h ≠ 0 → duration (seen p h) ≤ order p h) ∧ ∃ a, |a - position h.1| < ε ∧ graph (pair p).det a ≠ 0 := by
    obtain ⟨ρ, a, b⟩ := exists_rat_btwn (show 0 < min (ε / 3) 8⁻¹ by positivity)
    obtain ⟨σ, near⟩ := exists_rat_near (position h.1) a
    exact (k σ ρ ⟨a, (lt_min_iff.1 b).2.le⟩ h near s).imp_right <| .imp fun a => .imp_left fun l => by
      linarith [abs_sub_le a σ (position h.1), abs_sub_comm (position h.1) σ, (lt_min_iff.1 b).1]
  obtain ⟨le, a, near, i⟩ := k 4⁻¹ (by simp)
  refine le fun e => ?_
  obtain ⟨-, b, l, j⟩ := k _ (abs_sub_pos.2 fun q : a = position h.1 => i (q ▸ e))
  obtain rfl := (pair p).graph_apart i j (by clear * - near l; grind)
  exact l.false

variable (P) in
theorem exists_order (σ : ℝ) : ∃ B : P → ℝ, FlatOn {p | IsFinite (pair p).chain} B ∧
    ∀ᶠ p in almost P, ∀ h : linearGL n, |position h.1 - σ| < 8⁻¹ → Stays (seen p h) → B p = order p h :=
  (exists_window P σ (by simp) le_rfl).imp fun _ k => ⟨k.1, (duration_le_order P).mono fun p l h m s => k.2.2.1 p _ m (s.duration_pos.trans_le (l h s)).ne'⟩

theorem chamber_order {ι κ : Type} [Finite ι] [Finite κ] (L : ι → Dual ℝ (Coord (frank n))) (L' : κ → Dual ℝ (Coord (frank n)))
    (meets : ∃ y ∈ cone L', (∀ i, 0 < L i y) ∧ ∀ i j, 0 < entry i j y)
    (generic : ∀ᶠ p in almost P, ∀ h, Stays (seen p h) → 0 < (pair p).chain.zp 2 → (pair p).chain.zp 2 < duration (seen p h) →
      ∃ i, L i (point (seen p h) (order p h)) ≤ 2 * (pair p).chain.zp 2)
    (empty : ∀ᶠ p in almost P, ∀ h, Stays (seen p h) → point (seen p h) (order p h) ∉ cone L') :
    ∀ᶠ p in almost P, ∀ h, Stays (seen p h) → ∃ i, L i (point (seen p h) (order p h)) ≤ 0 := by
  suffices ∀ σ : ℚ, ∀ᶠ p in almost P, ∀ h : linearGL n, |position h.1 - σ| < 8⁻¹ → Stays (seen p h) → ∃ i, L i (point (seen p h) (order p h)) ≤ 0 from
    (eventually_countable_forall.2 this).mono fun p k h => (exists_rat_near (position h.1) (by simp)).elim (k · h)
  intro σ
  obtain ⟨B, flat, e⟩ := exists_order P σ
  refine ((chamber L (Metric.ball σ 8⁻¹) flat (fun C one a m => ?_) fun h m => ⟨_, isOpen_cone L', meets, _,
    continuous_position.tendsto h (Metric.isOpen_ball.mem_nhds m), ?_⟩).and e).mono fun p k h m s => k.2 h m s ▸ k.1 h m s
  · obtain ⟨δ, z, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Metric.isOpen_ball.mem_nhds m)
    refine ⟨δ, z, fun D div D0 tube => isVertical_of_two (C := 2 * C) div D0 ?_⟩
    filter_upwards [generic, e] with p k e z l
    by_contra! big
    obtain ⟨h, s, near, a, b⟩ := tube p z (big.trans' (by positivity))
    obtain ⟨i, k⟩ := k h s l (by nlinarith)
    nlinarith [e h (sub near) s ▸ b i]
  · filter_upwards [empty, e] with p k e h m s using e h m s ▸ k h s

end FormsAsCovers.Graph
