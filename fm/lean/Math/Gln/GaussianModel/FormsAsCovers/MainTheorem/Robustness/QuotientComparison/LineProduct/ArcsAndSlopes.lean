import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

namespace FormsAsCovers.Summit.Robustness.Link

open Grand.Limit Filter Topology Set

noncomputable section

def arc (L : ℕ+) (w : ℝ × ℝ) : Set ℚ := {q | ∃ n : ℤ, (q + n * L : ℝ) ∈ Ico (-w.1) w.2}

def width (L : ℕ+) (w : ℝ × ℝ) : ℝ := max 0 (min 1 ((w.1 + w.2) / L))

variable {L : ℕ+} {v w : ℝ × ℝ} {A B : Set ℚ} {μ : Set ℚ → ℝ}

theorem arc_mono : Monotone (arc L) := fun _ _ l _ => .imp fun _ m => Ico_subset_Ico (neg_le_neg l.1) l.2 m

theorem arc_shift (t : ℚ) : (· - t) ⁻¹' arc L w = arc L (w + (-(t : ℝ), (t : ℝ))) := Set.ext fun q => exists_congr fun n => by
  simp only [mem_Ico, Rat.cast_sub, Prod.fst_add, Prod.snd_add]; grind

theorem width_mem : width L w ∈ Icc 0 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem width_le : width L v ≤ width L w + |v.1 + v.2 - (w.1 + w.2)| / L := by
  have := le_abs_self ((v.1 + v.2 - (w.1 + w.2)) / L)
  rw [abs_div, Nat.abs_cast, sub_div] at this
  have : 0 ≤ |v.1 + v.2 - (w.1 + w.2)| / L := by positivity
  unfold width; grind

structure IsMean (μ : Set ℚ → ℝ) : Prop where
  nonneg (A : Set ℚ) : 0 ≤ μ A
  add {A B : Set ℚ} : Disjoint A B → μ (A ∪ B) = μ A + μ B
  shift (t : ℚ) (A : Set ℚ) : μ ((· - t) ⁻¹' A) = μ A

namespace IsMean

variable (h : IsMean μ)
include h

theorem mono (l : A ⊆ B) : μ A ≤ μ B := by rw [← union_sdiff_cancel l, h.add disjoint_sdiff_right]; linarith [h.nonneg (B \ A)]

theorem union_le : μ (A ∪ B) ≤ μ A + μ B := by grw [← union_sdiff_self, h.add disjoint_sdiff_right, h.mono sdiff_subset]

theorem empty : μ ∅ = 0 := by simpa using h.add (disjoint_empty ∅)

theorem arc_le (p : 0 ≤ w.1 + w.2) : μ (arc L w) ≤ μ univ * ((w.1 + w.2) / L) := by
  refine ge_of_tendsto (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add ((w.1 + w.2) / L)).const_mul (μ univ))
    ((eventually_gt_atTop 0).mono fun k z => ?_)
  let S (j : ℤ) : Set ℚ := {q | (k : ℤ) ∣ ⌊q * k / L⌋ - j}
  have same j : μ (S j) = μ (S 0) := .trans (congrArg μ (Set.ext fun q => by
    simp only [S, mem_preimage, mem_ofPred, show (q - j * L / k) * k / L = q * k / L - j by field_simp, Int.floor_sub_intCast, sub_zero])) (h.shift (j * L / k) _)
  have low (n : ℕ) : n ≤ k → μ (⋃ j < n, S j) = n * μ (S 0) := by
    induction n with
    | zero => simp [h.empty]
    | succ n ih =>
      intro l
      rw [biUnion_lt_succ, h.add, ih (by omega), same n]; push_cast; ring
      exact disjoint_iUnion₂_left.2 fun j lt => disjoint_left.2 fun q a b => by have := Int.le_of_dvd (by omega) (dvd_sub a b); omega
  have high (a : ℤ) (n : ℕ) : μ (⋃ j < n, S (a + j)) ≤ n * μ (S 0) := by
    induction n with
    | zero => simp [h.empty]
    | succ n ih => grw [biUnion_lt_succ, h.union_le, ih, same (a + n)]; push_cast; linarith
  have pos : (0 : ℝ) < k / L := by positivity
  have sub : arc L w ⊆ ⋃ j < ⌊(w.1 + w.2) * (k / L)⌋₊ + 2, S (⌊-w.1 * (k / L)⌋ + j) := fun q ⟨n, a, b⟩ => by
    have e : ⌊(q + n * L : ℝ) * (k / L)⌋ = ⌊q * k / L⌋ + n * k := by
      rw [← Int.floor_add_intCast, ← Rat.floor_cast (α := ℝ)]; congr 1; push_cast; field_simp
    obtain ⟨j, x⟩ := Int.le.dest (Int.floor_mono (mul_le_mul_of_nonneg_right a pos.le))
    refine mem_iUnion₂.2 ⟨j, ?_, -n, by rw [x, e]; ring⟩
    rify at x ⊢
    linarith [Int.floor_le ((q + n * L : ℝ) * (k / L)), Int.lt_floor_add_one (-w.1 * (k / L)), Nat.lt_floor_add_one ((w.1 + w.2) * (k / L)), mul_lt_mul_of_pos_right b pos]
  have := h.nonneg (S 0)
  grw [h.mono sub, high, Nat.cast_add, Nat.floor_le (by positivity), ← h.mono (subset_univ (⋃ j < k, S j)), low k le_rfl]
  apply le_of_eq; push_cast; field_simp

theorem arc_eq : μ (arc L w) = μ univ * width L w := by
  have pos : (0 : ℝ) < L := by positivity
  have cover (b : ℝ) : univ ⊆ arc L (w.1, b) ∪ arc L (-b, L - w.1) := fun q _ => by
    obtain ⟨n, m, -⟩ := existsUnique_add_zsmul_mem_Ico pos (q : ℝ) (-w.1)
    rw [zsmul_eq_mul] at m
    exact (lt_or_ge (q + n * L : ℝ) b).imp (⟨n, m.1, ·⟩) fun l => ⟨n, by simpa using l, by dsimp; linarith [m.2]⟩
  have key (b : ℝ) (x : 0 ≤ w.1 + b) (y : w.1 + b ≤ L) : μ (arc L (w.1, b)) = μ univ * ((w.1 + b) / L) := (h.arc_le x).antisymm <| by
    have := h.arc_le (L := L) (w := (-b, L - w.1)) (by dsimp; linarith)
    rw [show (-b + (L - w.1)) / L = 1 - (w.1 + b) / L by field_simp; ring] at this
    linarith [(h.mono (cover b)).trans h.union_le]
  obtain x | x := le_total (w.1 + w.2) 0
  · rw [width, max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg x pos.le)), mul_zero, ← h.empty]
    exact congrArg μ (eq_empty_of_forall_notMem fun q ⟨_, a, b⟩ => by linarith)
  obtain y | y := le_total (w.1 + w.2) L
  · rw [width, min_eq_right ((div_le_one pos).2 y), max_eq_right (by positivity)]; exact key _ x y
  rw [width, min_eq_left ((one_le_div pos).2 y), max_eq_right zero_le_one, mul_one]
  exact (h.mono (subset_univ _)).antisymm (le_trans (by simp [key (L - w.1) (by simp) (by simp)]) (h.mono (arc_mono (a := (w.1, L - w.1)) ⟨le_rfl, by dsimp; linarith⟩)))

end IsMean

variable {P : Type} [Divisors P] {u u' : P × ℝ → ℝ} {δ c : ℝ}

attribute [local instance] Divisors.nonempty

def HasSlopes (u : P × ℝ → ℝ) (w : ℝ × ℝ) : Prop := Tendsto (fun υ : ℝ => υ⁻¹ • (u (Classical.arbitrary P, -υ), u (Classical.arbitrary P, υ))) atTop (𝓝 w)

namespace HasSlopes

theorem add (h : HasSlopes u v) (k : HasSlopes u' w) : HasSlopes (u + u') (v + w) := (Tendsto.add h k).congr fun _ => (smul_add ..).symm

theorem smul (h : HasSlopes u v) (c : ℝ) : HasSlopes (c • u) (c • v) := (h.const_smul c).congr fun _ => smul_comm ..

theorem le (h : HasSlopes u v) (k : HasSlopes u' w) (l : u ≤ u') : v ≤ w :=
  le_of_tendsto_of_tendsto h k ((eventually_ge_atTop 0).mono fun _ p => smul_le_smul_of_nonneg_left (Prod.mk_le_mk.2 ⟨l _, l _⟩) (inv_nonneg.2 p))

theorem of_eq (A : P → ℝ) (e : ∀ p, ∀ υ > 0, u (p, -υ) = A p + υ * w.1 ∧ u (p, υ) = A p + υ * w.2) : HasSlopes u w := by
  have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (A (Classical.arbitrary P), A (Classical.arbitrary P)) |>.add_const w
  rw [zero_smul, zero_add] at this
  exact this.congr' ((eventually_gt_atTop 0).mono fun υ p => by ext <;> simp [e _ υ p, mul_add, p.ne'])

end HasSlopes

variable {H : (convex (P × ℝ)).Convex}

theorem hasSlopes_of_convex (h : IsConvex u) : HasSlopes u (-Line.lo u, Line.hi u) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
  obtain ⟨l, k⟩ := Line.hasEnds h
  obtain ⟨M, k⟩ := k _ (half_pos p)
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (half_pos p)).eventually_ge_atTop (M * majorant (Classical.arbitrary P))] with υ z big
  have a := k (Classical.arbitrary P, υ); have b := k (Classical.arbitrary P, -υ)
  rw [max_eq_right (by dsimp; nlinarith), abs_of_pos (a := υ) z] at a
  rw [max_eq_left (by dsimp; nlinarith), abs_neg υ, abs_of_pos (a := υ) z] at b
  have key {x y : ℝ} (l : |x - y * υ| ≤ ε * υ) : dist (υ⁻¹ * x) y ≤ ε := by
    rwa [Real.dist_eq, show υ⁻¹ * x - y = (x - y * υ) / υ by field_simp, abs_div, abs_of_pos z, div_le_iff₀ z]
  dsimp at a b big
  exact max_le (key (by rw [neg_mul_comm]; linarith)) (key (by linarith))

theorem exists_slopes (g : Deg H) : ∃ w, HasSlopes g.1 w := by
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex g).exists
  exact ⟨_, by convert (hasSlopes_of_convex c).add ((hasSlopes_of_convex H.2).smul (-n)) using 1; change _ = n • H.1 + g.1 + _; module⟩

def slopes : Deg H →ₗ[ℝ] ℝ × ℝ where
  toFun g := (exists_slopes g).choose
  map_add' a b := tendsto_nhds_unique (exists_slopes (a + b)).choose_spec ((exists_slopes a).choose_spec.add (exists_slopes b).choose_spec)
  map_smul' c a := tendsto_nhds_unique (exists_slopes (c • a)).choose_spec ((exists_slopes a).choose_spec.smul c)

theorem hasSlopes (g : Deg H) : HasSlopes g.1 (slopes g) := (exists_slopes g).choose_spec

theorem HasSlopes.eq {g : Deg H} (h : HasSlopes g.1 w) : slopes g = w := tendsto_nhds_unique (hasSlopes g) h

end

end FormsAsCovers.Summit.Robustness.Link
