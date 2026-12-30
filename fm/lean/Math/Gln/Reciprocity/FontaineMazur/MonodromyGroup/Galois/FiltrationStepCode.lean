import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.UntwistingFamilies
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Filtration.Grid
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.ConstantSubspaces

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

open CompleteMetricLattice
open scoped NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {N : ℕ} {Z : ℕ → G.Sub} {s R r e h : ℝ} {δ : Λ} {x y : RealFiltration G.Sub}

structure IsCells (N : ℕ) (Z : ℕ → G.Sub) : Prop where
  pos : 0 < N
  degGE : ∀ k, (Z k).DegGE 0
  val_eq : ∀ k, val (Z k) = (N : ℝ)⁻¹
  sup_eq : (Finset.range N).sup Z = ⊤

variable (G) in
theorem exists_isCells (pos : 0 < N) : ∃ Z : ℕ → G.Sub, IsCells N Z := by
  obtain ⟨c⟩ := G.nonempty_cells (w := fun _ : Fin N => (N : ℝ)⁻¹) (fun _ => by positivity) (by simp [pos.ne'])
  refine ⟨fun k => c.cell ⟨k % N, k.mod_lt pos⟩, pos, fun _ => c.degGE _, fun _ => c.val_cell _,
    top_unique (c.iSup_eq.ge.trans (iSup_le fun i => Finset.le_sup_of_le (Finset.mem_range.2 i.2) ?_))⟩
  simp [Nat.mod_eq_of_lt i.2]

def code (N : ℕ) (Z : ℕ → G.Sub) (s R : ℝ) (x : RealFiltration G.Sub) : G.Sub := dirSum (.range N) Z (Grid.steps s R x)

theorem sum_drop_le (x : RealFiltration G.Sub) (N m : ℕ) (s R : ℝ) :
    ∑ k ∈ Finset.range N, (val (x.step (-R + (k + 1) * s - m * s)) - val (Grid.steps s R x k)) ≤ m := by
  induction m with
  | zero => simp [Grid.steps]
  | succ m ih =>
    have tele := Finset.sum_range_sub' (fun k : ℕ => val (x.step (-R + k * s - m * s))) N
    have eq (k : ℕ) : -R + (k + 1) * s - (m + 1) * s = -R + k * s - m * s := by ring
    simp only [Finset.sum_sub_distrib, Nat.cast_succ, eq] at ih tele ⊢
    linarith [val_le_one' (x.step (-R + (0 : ℕ) * s - m * s)), val_nonneg (x.step (-R + N * s - m * s))]

theorem sqrt_le_add {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < t) : √(a * (2 * b)) ≤ t * a + b / t :=
  sqrt_le_iff.2 ⟨by positivity, by
    linarith [sq_nonneg (t * a), sq_nonneg (b / t), show t * a * (b / t) = a * b by field_simp]⟩

namespace IsCells

variable (c : IsCells N Z)
include c

theorem sum_val : ∑ k ∈ Finset.range N, val (Z k) = 1 := by simp [c.val_eq, c.pos.ne']

theorem overlap_eq : overlap (.range N) Z = 0 := by rw [overlap, c.sum_val, c.sup_eq, val_top, mass_one, sub_self]

theorem dist_gridFilt_le {A B : ℕ → G.Sub} (s : ℝ≥0) (a : ℝ) (pos : 0 < r)
    (le : ∑ k ∈ Finset.range N, val (Z k) * dist (A k) (B k) ≤ r ^ 2) :
    dist (gridFilt s a N A) (gridFilt s a N B) ≤ N * s * (2 * r) := by
  have hN := c.pos
  simp only [c.val_eq, ← Finset.mul_sum] at le
  rw [inv_mul_le_iff₀ (by positivity), sq, ← mul_assoc, ← div_le_iff₀ pos] at le
  rw [gridFilt, gridFilt, RealFiltration.dist_translate_translate, EuclideanCone.dist_smul_smul, mul_comm (N : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((dist_runningSum_le ..).trans ?_) s.2
  simp only [RealFiltration.dist_indicator_indicator]
  refine (Finset.sum_le_sum fun k _ => (sqrt_le_sqrt (by linarith [dist_nonneg (x := A k) (y := B k)])).trans
    (sqrt_le_add zero_le_one (dist_nonneg (x := A k) (y := B k)) pos)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

variable (long : 1 ≤ N * s) (pos : 0 < r) (fine : (N : ℝ)⁻¹ ≤ r)
include long pos fine

theorem mean_le {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (le : ∀ k, f k ≤ e + a * relVal (x.step (-R + (k + 1) * s - r)) (Grid.steps s R x k)) :
    ∑ k ∈ Finset.range N, val (Z k) * f k ≤ e + a * (2 * r) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 c.pos
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right (zero_le_one.trans long) hN
  have far : r ≤ ⌈r * N⌉₊ * s := by
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (r * N)) hs, mul_le_mul_of_nonneg_left long pos.le]
  have sum : ∑ k ∈ Finset.range N, relVal (x.step (-R + (k + 1) * s - r)) (Grid.steps s R x k) ≤ N * (2 * r) := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) ((sum_drop_le x N ⌈r * N⌉₊ s R).trans ?_)
    · rw [Grid.steps, relVal_of_ge (x.antitone_step (by linarith))]
      exact sub_le_sub_right (val_mono (x.antitone_step (by linarith))) _
    · linarith [Nat.ceil_lt_add_one (mul_pos pos hN).le, (inv_le_iff_one_le_mul₀ hN).1 fine]
  simp only [c.val_eq, ← Finset.mul_sum]
  refine (inv_mul_le_iff₀ hN).2 ((Finset.sum_le_sum fun k _ => le k).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left sum ha]

theorem dist_code_le (near : dist x y ≤ √(r * r ^ 2)) : dist (code N Z s R x) (code N Z s R y) ≤ 8 * r := by
  have key {x y : RealFiltration G.Sub} (near : dist x y ≤ √(r * r ^ 2)) : relVal (code N Z s R x) (code N Z s R y) ≤ r + 1 * (2 * r) := by
    refine (relVal_dirSum_le_sum ..).trans (c.mean_le (x := y) (R := R) long pos fine zero_le_one fun k => ?_)
    have := le_of_mul_le_mul_right ((RealFiltration.relVal_mul_sq_le x y (-R + (k + 1) * s - r) pos.le).trans
      ((le_sqrt dist_nonneg (by positivity)).1 near)) (by positivity)
    rw [sub_add_cancel] at this
    exact (relVal_triangle ..).trans (add_le_add this (one_mul _).ge)
  rw [dist_eq_relVal_add_relVal]
  linarith [key near, key ((dist_comm y x).trans_le near)]

theorem nearHeight_code (hx : HtLE x h) : NearHeight (code N Z s R x) (8 * r) (N / r * h) := by
  choose t mem deg using fun k : ℕ => hx.exists_step (sub_lt_self (-R + (k + 1) * s) pos)
  simp only [sub_sub_cancel] at deg
  refine .mono ⟨dirSum (.range N) Z fun k => x.step (t k), ?_, degGE_dirSum (h := 0) (fun k _ => by simpa using c.degGE k) fun k _ => deg k⟩
    le_rfl (le_of_eq (by rw [Finset.card_range]; ring))
  have a := (relVal_dirSum_le_sum (.range N) Z (fun k => x.step (t k)) (Grid.steps s R x)).trans
    (c.mean_le (x := x) (R := R) (e := 0) long pos fine zero_le_one fun k => by
      rw [zero_add, one_mul]; exact relVal_mono (x.antitone_step (mem k).1.le) le_rfl)
  have b : code N Z s R x ≤ dirSum (.range N) Z fun k => x.step (t k) := by
    simp only [code, dirSum, Grid.steps]
    exact Finset.sup_mono_fun fun k _ => inf_le_inf_left _ (G.tensor.right_mono (x.antitone_step (mem k).2.le))
  rw [dist_eq_relVal_add_relVal, relVal_eq_zero_iff.2 b, code]
  linarith

theorem lengthMod_code_le (hδ : 0 ≤ δ) (le : ∀ t, lengthMod δ (x.step t) (y.step (t - r)) ≤ e) :
    lengthMod δ (code N Z s R x) (code N Z s R y) ≤ e + size δ * (2 * r) := by
  have a := overlapMod_le_of_degGE (h := 0) hδ (fun k _ => by simpa using c.degGE k) c.overlap_eq.le
  refine (lengthMod_dirSum_le _ _ _ _ _ hδ).trans (add_le_of_le_of_nonpos ?_ (by simpa using a))
  simp only [lengthMod_self, mul_zero, zero_add]
  exact c.mean_le (x := y) (R := R) long pos fine (size_nonneg hδ) fun k =>
    (lengthMod_triangle ..).trans (add_le_add (le _) (lengthMod_le hδ ..))

theorem gap_code_le (hδ : 0 ≤ δ) (x y : RealFiltration G.Sub) :
    gap (r • δ) (code N Z s R x) (code N Z s R y) ≤ 6 * r ^ 2 * size δ + 2 * (defect δ x y / r ^ 2) := by
  have a := c.lengthMod_code_le (R := R) long pos fine (smul_nonneg pos.le hδ) fun t => lengthMod_step_le_defect hδ x y t pos.le
  have b := c.lengthMod_code_le (R := R) long pos fine (smul_nonneg pos.le hδ) fun t => lengthMod_step_le_defect' hδ x y t pos.le
  rw [G.dim_eq, one_mul, size_smul] at a b
  rw [gap]
  linarith [sqrt_le_add (size_nonneg hδ) (defect_nonneg hδ x y) (pow_pos pos 2)]

end IsCells

theorem dist_truncate_le_two_mul {R R' : ℝ≥0} (le : R ≤ R') (x : RealFiltration G.Sub) :
    dist x (x.truncate R') ≤ 2 * dist x (x.truncate R) := by
  have key (y : RealFiltration G.Sub) : dist (y.truncate R') (x.truncate R') ≤ dist y x := by
    grw [RealFiltration.truncate, RealFiltration.truncate, IsSortingLattice.dist_sup_le, IsSortingLattice.dist_inf_le]
    simp
  have := key (x.truncate R)
  rw [Pairing.truncate_eq_self ((x.isBounded_truncate R).mono (NNReal.coe_le_coe.2 le)), dist_comm _ x] at this
  linarith [dist_triangle x (x.truncate R) (x.truncate R')]

theorem IsCells.dist_inl_le (c : IsCells N Z) {s R : ℝ≥0} {A : ℕ → G.Sub} (hs : 0 < s) (eq : (N : ℝ) * s = 2 * R) (pos : 0 < r)
    (le : ∑ k ∈ Finset.range N, val (Z k) * dist (A k) (G.tensor.left (Grid.steps s R x k)) ≤ r ^ 2) :
    dist (gridFilt s (-R) N A) (G.tensor.inl x) ≤ 4 * R * r + s + dist x (x.truncate R) := by
  have inl : G.tensor.inl x = (G.rename IndexRelabelling.even).filt x := by ext; simp [G.left_eq]
  have trunc : (G.tensor.inl x).truncate R = (G.rename IndexRelabelling.even).filt (x.truncate R) := by
    ext; simp [RealFiltration.step_truncate, G.left_eq, apply_ite (G.rename IndexRelabelling.even).sub]
  have a := c.dist_gridFilt_le (A := A) (B := Grid.steps s R ((G.tensor.inl x).truncate R)) s (-R) pos <|
    le_of_eq_of_le (Finset.sum_congr rfl fun k hk => by
      have : ((k : ℝ) + 1) * s ≤ N * s := by gcongr; exact_mod_cast Finset.mem_range.1 hk
      rw [Grid.steps, RealFiltration.step_truncate, if_neg (not_le.2 (lt_add_of_pos_right _ (by positivity))), if_pos (by linarith)]
      rfl) le
  have b := Grid.dist_steps_le (mass_one G) ((G.tensor.inl x).isBounded_truncate R) hs eq.ge
  have d : dist ((G.tensor.inl x).truncate R) (G.tensor.inl x) = dist x (x.truncate R) := by
    rw [trunc, inl, Embedding.dist_filt, dist_comm]
  exact ((dist_triangle4 ..).trans (add_le_add (add_le_add a b) d.le)).trans_eq (by rw [eq]; ring)

end Galois

end FontaineMazurTheory.Monodromy
