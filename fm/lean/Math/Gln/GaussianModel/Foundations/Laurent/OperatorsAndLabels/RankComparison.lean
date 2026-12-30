import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.OperatorField

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology
variable {R : Type} [OpField R] {x y e f : R} {r : ℝ}

theorem rank_mul_quasi (h : x * y * x = x) : ‖x * y‖ = ‖x‖ := (rank_mul_le_left ..).antisymm (by simpa [h] using rank_mul_le_left (x * y) x)

theorem rank_quasi_mul (h : x * y * x = x) : ‖y * x‖ = ‖x‖ :=
  (rank_mul_le_right ..).antisymm (by simpa [← mul_assoc, h] using rank_mul_le_right x (y * x))

theorem rank_add_of_blocks (a : e * x = x) (b : e * y = 0) (c : x * f = x) (d : y * f = 0) : ‖x + y‖ = ‖x‖ + ‖y‖ := by
  obtain ⟨p, hp⟩ := OpField.regular x; obtain ⟨q, hq⟩ := OpField.regular y
  have h1 : x * (p * e) * x = x := by rw [mul_assoc, mul_assoc, a, ← mul_assoc, hp]
  have h2 : y * (q * (1 - e)) * y = y := by rw [mul_assoc, mul_assoc, sub_mul, b]; simpa [← mul_assoc]
  have h3 : x * (p * e) * y = 0 := by simp [mul_assoc, b]
  have h4 : y * (q * (1 - e)) * x = 0 := by simp [mul_assoc, sub_mul, a]
  refine (norm_add_le ..).antisymm ?_
  rw [← rank_mul_quasi h1, ← rank_mul_quasi h2, ← rank_add (by rw [← mul_assoc, h1]) (by rw [← mul_assoc, h2])
    (by rw [← mul_assoc, h3, zero_mul]) (by rw [← mul_assoc, h4, zero_mul])]
  convert rank_mul_le_left (x + y) (f * (p * e) + (1 - f) * (q * (1 - e))) using 2
  rw [mul_add, ← mul_assoc (x + y), ← mul_assoc (x + y), mul_one_sub (x + y), add_mul, c, d]; simp

theorem rank_one_sub_mul (i : e * e = e) (h : x * y = e) : ‖(1 - e) * x‖ = ‖x‖ - ‖e‖ := by
  have k (a : R) : a * x * (y * x) = a * e * x := by simp [← h, mul_assoc]
  have := rank_add_of_blocks (e := e) (f := y * x) (x := e * x) (y := (1 - e) * x) (by rw [← mul_assoc, i])
    (by simp [← mul_assoc, mul_sub, i]) (by rw [k, i]) (by rw [k]; simp [sub_mul, i])
  have l : ‖e * x‖ = ‖e‖ := (rank_mul_le_left ..).antisymm (by simpa [mul_assoc, h, i] using rank_mul_le_left (e * x) y)
  rw [← add_mul, add_sub_cancel, one_mul] at this; linarith

theorem rank_frobenius (x y z : R) : ‖x * y‖ + ‖y * z‖ ≤ ‖y‖ + ‖x * y * z‖ := by
  obtain ⟨q, h⟩ := OpField.regular (y * z)
  have a := rank_one_sub_mul (e := y * z * q) (by rw [← mul_assoc, h]) (mul_assoc y z q).symm
  have b := norm_add_le_of_le (rank_mul_le_left (x * y * z) (q * y)) (rank_mul_le_right x ((1 - y * z * q) * y))
  rw [show x * y * z * (q * y) + x * ((1 - y * z * q) * y) = x * y by noncomm_ring, a, rank_mul_quasi h] at b; linarith

theorem rank_sylvester (x y : R) : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖ := by simpa using rank_frobenius x 1 y

theorem exists_rank_mul (x y : R) : ∃ θ, ‖x * θ * y‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨g, a⟩ := exists_apart_copy y x
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (fun _ => y) countable_empty (by simp)
  exact ⟨θ, by rw [mul_assoc, e 0, ← mul_assoc, rank_mul_unit u, a.symm.rank_mul, rank_smul]⟩

theorem exists_of_corrections {A : Set R} {c : ℝ} (cl : IsClosed A) (o : 0 ∈ A) (p : 0 < c)
    (h : ∀ z ∈ A, ∃ w, z + w ∈ A ∧ ‖z + w‖ = ‖z‖ + ‖w‖ ∧ c * (r - ‖z‖) ^ 2 ≤ ‖w‖) : ∃ z ∈ A, ‖z‖ = r := by
  choose! w m e l using h
  let z : ℕ → R := Nat.rec 0 fun _ z => z + w z
  have mem n : z n ∈ A := by induction n with | zero => exact o | succ n h => exact m _ h
  have s : Summable fun n => ‖w (z n)‖ := summable_of_sum_range_le (c := 1) (by simp) fun n => by
    refine le_trans (le_of_eq ?_) (rank_le_one (z n))
    induction n with
    | zero => simp [z]
    | succ n h => rw [Finset.sum_range_succ, h, ← e _ (mem n)]
  obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := z) (s.congr fun n => by simp [z]))
  have := le_of_tendsto_of_tendsto' (((t.norm.const_sub r).pow 2).const_mul c) s.tendsto_atTop_zero fun n => l _ (mem n)
  exact ⟨y, cl.mem_of_tendsto t (.of_forall mem), by nlinarith [nonpos_of_mul_nonpos_right this p]⟩

theorem exists_factor (l : ‖x‖ ≤ ‖y‖) : ∃ a b, a * y * b = x := by
  obtain ⟨p, hp⟩ := OpField.regular x; obtain ⟨q, hq⟩ := OpField.regular y
  have cl : IsClosed (range (x * · * y)) := by
    convert isClosed_eq (f := fun z => x * (p * z * q) * y) (by fun_prop) continuous_id
    refine Set.ext fun z => ⟨?_, fun h => ⟨_, h⟩⟩
    rintro ⟨w, rfl⟩
    exact (by simp only [mul_assoc] : _ = x * p * x * w * (y * q * y)).trans (by rw [hp, hq]; rfl)
  have quot {w k : R} (h : x * w * y * k * (x * w * y) = x * w * y) : ‖(1 - x * w * y * k) * x‖ = ‖x‖ - ‖x * w * y‖ := by
    rw [rank_one_sub_mul (y := w * y * k) (by rw [← mul_assoc, h]) (by simp only [mul_assoc]), rank_mul_quasi h]
  obtain ⟨_, ⟨w, rfl⟩, e⟩ := exists_of_corrections (r := ‖x‖) cl ⟨0, by simp⟩ one_pos <| forall_mem_range.2 fun w => by
    obtain ⟨k, h⟩ := OpField.regular (x * w * y)
    have a := quot h
    generalize hz : x * w * y = z at h a
    obtain ⟨θ, t⟩ := exists_rank_mul ((1 - z * k) * x) (y * (1 - k * z))
    refine ⟨(1 - z * k) * x * θ * (y * (1 - k * z)), ⟨w + (1 - w * y * k * x) * θ * (1 - y * k * x * w), by subst z; dsimp only; noncomm_ring⟩,
      rank_add_of_blocks (e := z * k) (f := k * z) h ?_ (by rw [← mul_assoc, h]) ?_, ?_⟩
    · simp only [← mul_assoc, show z * k * (1 - z * k) = 0 by simp [mul_sub, ← mul_assoc, h], zero_mul]
    · simp only [mul_assoc, show (1 - k * z) * (k * z) = 0 by simp [sub_mul, mul_assoc k, ← mul_assoc z, h], mul_zero]
    · have b := norm_sub_norm_le y (y * k * z)
      rw [t, a, mul_one_sub, ← mul_assoc]
      nlinarith [norm_nonneg ((1 - z * k) * x), rank_mul_le_right (y * k) z]
  obtain ⟨k, h⟩ := OpField.regular (x * w * y)
  have := quot h
  rw [e, sub_self, norm_eq_zero, one_sub_mul, sub_eq_zero] at this
  exact ⟨x * w, k * x, by rw [← mul_assoc, ← this]⟩

theorem exists_subequivalent (i : e * e = e) (j : f * f = f) (l : ‖e‖ ≤ ‖f‖) :
    ∃ a b, a * b = e ∧ e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b := by
  obtain ⟨a, b, h⟩ := exists_factor l
  refine ⟨e * a * f, f * b * e, (by simp only [mul_assoc] : _ = e * (a * (f * f) * b) * e).trans (by rw [j, h, i, i]), ?_⟩
  exact ⟨by simp [← mul_assoc, i], by simp [mul_assoc, j], by simp [← mul_assoc, j], by simp [mul_assoc, i]⟩

theorem exists_equivalent (i : e * e = e) (j : f * f = f) (l : ‖e‖ = ‖f‖) :
    ∃ a b, a * b = e ∧ b * a = f ∧ e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b := by
  obtain ⟨a, b, h, ea, af, fb, be⟩ := exists_subequivalent i j l.le
  have := rank_one_sub_mul (e := b * a) (x := f) (y := b * a) (by rw [mul_assoc, ← mul_assoc a, h, ea]) (by rw [← mul_assoc, fb])
  have q : a * b * a = a := by rw [h, ea]
  rw [rank_quasi_mul q, ← rank_mul_quasi q, h, l, sub_self, norm_eq_zero, one_sub_mul, mul_assoc, af, sub_eq_zero] at this
  exact ⟨a, b, h, this.symm, ea, af, fb, be⟩

theorem exists_part_rank (j : f * f = f) (l : ‖x‖ ≤ ‖f‖) : ∃ e, e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = ‖x‖ := by
  obtain ⟨p, hp⟩ := OpField.regular x
  obtain ⟨a, b, h, ea, af, fb, -⟩ := exists_subequivalent (e := x * p) (by rw [← mul_assoc, hp]) j (by rwa [rank_mul_quasi hp])
  have q : a * b * a = a := by rw [h, ea]
  exact ⟨b * a, by rw [mul_assoc, ← mul_assoc a, q], by rw [← mul_assoc, fb], by rw [mul_assoc, af],
    by rw [rank_quasi_mul q, ← rank_mul_quasi q, h, rank_mul_quasi hp]⟩

variable (R) in
theorem exists_idempotent (p : 0 ≤ r) (l : r ≤ 1) : ∃ e : R, e * e = e ∧ ‖e‖ = r := by
  obtain ⟨x, x0, x1⟩ := OpField.exists_fraction (R := R)
  have pow n : ∃ y : R, ‖y‖ = ‖x‖ ^ n := by
    induction n using Nat.rec with
    | zero => exact ⟨1, by simp⟩
    | succ n h => obtain ⟨y, h⟩ := h; obtain ⟨θ, t⟩ := exists_rank_mul y x; exact ⟨_, t.trans (by rw [h, pow_succ])⟩
  refine (exists_of_corrections (r := r) (A := {e : R | e * e = e ∧ ‖e‖ ≤ r})
    ((isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_le (by fun_prop) (by fun_prop))) (by simpa) x0 ?_).imp fun _ h => ⟨h.1.1, h.2⟩
  rintro e ⟨i, le⟩
  obtain q | lt := le.eq_or_lt
  · exact ⟨0, by simp [i, q]⟩
  obtain ⟨n, a, b⟩ := exists_nat_pow_near_of_lt_one (sub_pos.2 lt) (by linarith [norm_nonneg e]) x0 x1
  obtain ⟨y, h⟩ := pow (n + 1)
  obtain ⟨f, j, ef, fe, k⟩ := exists_part_rank (x := y) (f := 1 - e) (by simp [mul_sub, sub_mul, i]) (by rw [rank_one_sub i]; linarith)
  simp only [one_sub_mul, mul_one_sub, sub_eq_self] at ef fe
  have s := rank_add i j ef fe
  refine ⟨f, ⟨by simp [mul_add, add_mul, *], by linarith⟩, s, ?_⟩
  rw [k, h, pow_succ' _ n]; gcongr; nlinarith [norm_nonneg e]

theorem exists_part (j : f * f = f) (p : 0 ≤ r) (l : r ≤ ‖f‖) : ∃ e, e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = r := by
  obtain ⟨x, -, rfl⟩ := exists_idempotent R p (l.trans (rank_le_one f)); exact exists_part_rank j l

theorem exists_conjugate (i : e * e = e) (j : f * f = f) (l : ‖e‖ = ‖f‖) : ∃ u : R, IsUnit u ∧ e * u = u * f := by
  obtain ⟨a, b, h, -, ea, af, -, -⟩ := exists_equivalent i j l
  obtain ⟨a', b', h', -, ea', af', -, -⟩ := exists_equivalent (e := 1 - e) (f := 1 - f) (by simp [mul_sub, sub_mul, i])
    (by simp [mul_sub, sub_mul, j]) (by rw [rank_one_sub i, rank_one_sub j, l])
  have r := rank_mul_quasi (x := a) (y := b) (by rw [h, ea]); have r' := rank_mul_quasi (x := a') (y := b') (by rw [h', ea'])
  simp only [one_sub_mul, mul_one_sub, sub_eq_self] at ea' af'
  exact ⟨a + a', by rw [isUnit_iff_rank, rank_add_of_blocks ea ea' af af', ← r, ← r', h, h', rank_one_sub i]; ring, by simp [mul_add, add_mul, *]⟩

theorem exists_unit_regular (x : R) : ∃ u, IsUnit u ∧ x * u * x = x := by
  obtain ⟨y, h⟩ := OpField.regular x
  have h' : x * (y * x) = x := by rw [← mul_assoc, h]
  have i : y * x * (y * x) = y * x := by rw [mul_assoc, h']
  have j : x * y * (x * y) = x * y := by rw [← mul_assoc, h]
  obtain ⟨u, un, c⟩ := exists_conjugate i j (by rw [rank_mul_quasi h, rank_quasi_mul h])
  have k : (1 - x * y) * x = 0 := by simp [sub_mul, h]
  refine ⟨y * x * y + u * (1 - x * y), isUnit_iff_rank.2 ((rank_le_one _).antisymm ?_), by simp [mul_add, add_mul, mul_assoc, k, h']⟩
  rw [rank_add_of_blocks (e := y * x) (f := x * y) (by rw [← mul_assoc, i]) (by rw [← mul_assoc, c, mul_assoc, mul_one_sub, j]; simp)
    (by rw [mul_assoc y, mul_assoc y, j]) (by rw [mul_assoc, ← mul_assoc _ x, k]; simp), rank_unit_mul un, rank_one_sub j, rank_mul_quasi h]
  have := rank_mul_le_mid x (y * x * y) x
  simp only [← mul_assoc, h] at this; linarith

variable (R) in
theorem exists_orthogonal (n : ℕ) (p : 0 ≤ r) (l : n * r ≤ 1) : ∃ e : Fin n → R, OrthogonalIdempotents e ∧ (∀ i, ‖e i‖ = r) ∧ ‖∑ i, e i‖ = n * r := by
  induction n with
  | zero => exact ⟨0, ⟨by simp, Subsingleton.pairwise⟩, by simp⟩
  | succ n h =>
    push_cast at l ⊢
    obtain ⟨e, o, k, s⟩ := h (by linarith)
    have i := o.isIdempotentElem_sum (s := .univ)
    obtain ⟨f, j, ef, fe, rf⟩ := exists_part i.one_sub p (by rw [rank_one_sub i]; linarith)
    simp only [one_sub_mul, mul_one_sub, sub_eq_self] at ef fe
    have a m : e m * f = 0 := by simpa [← mul_assoc, Finset.mul_sum, o.mul_eq] using congrArg (e m * ·) ef
    have b m : f * e m = 0 := by simpa [mul_assoc, Finset.sum_mul, o.mul_eq] using congrArg (· * e m) fe
    refine ⟨Fin.cons f e, OrthogonalIdempotents.iff_mul_eq.2 ?_, by simp [Fin.forall_fin_succ, *], ?_⟩
    · simp [Fin.forall_fin_succ, a, b, j, o.mul_eq, (Fin.succ_ne_zero _).symm]
    · rw [Fin.sum_cons, rank_add j i fe ef]; linarith

variable (R) in
theorem exists_matrix_units (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ E : ι → ι → R,
    (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 ∧ ∀ i j, ‖E i j‖ = (Fintype.card ι : ℝ)⁻¹ := by
  obtain ⟨e, o, k, s⟩ : ∃ e : ι → R, OrthogonalIdempotents e ∧ (∀ i, ‖e i‖ = (Fintype.card ι : ℝ)⁻¹) ∧ ∑ i, e i = 1 := by
    obtain ⟨e, o, k, s⟩ := exists_orthogonal R (r := (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι) (by simp) (by simp)
    refine ⟨_, o.embedding (Fintype.equivFin ι).toEmbedding, fun _ => k _, ((Fintype.equivFin ι).sum_comp e).trans ?_⟩
    exact (sub_eq_zero.1 (norm_eq_zero.1 (by rw [rank_one_sub o.isIdempotentElem_sum, s]; simp))).symm
  obtain ⟨z⟩ := ‹Nonempty ι›
  choose a b ab ba ea af fb be using fun i => exists_equivalent (o.idem i) (o.idem z) (by rw [k, k])
  have mul i j k l : a i * b j * (a k * b l) = if j = k then a i * b l else 0 := by
    rw [← mul_assoc, mul_assoc (a i)]; split_ifs with h
    · rw [h, ba, af]
    · rw [← be j, ← ea k, mul_assoc (b j), ← mul_assoc (e j), o.ortho h]; simp
  refine ⟨fun i j => a i * b j, mul, by simpa [ab], fun i j => ?_⟩
  rw [← rank_mul_quasi (y := a j * b i) (by simp [mul])]; simp [mul, ab, k]

theorem exists_compression {n : ℕ} (l : 1 ≤ n * ‖x‖) : ∃ a b : Fin n → R, ∑ i, a i * x * b i = 1 := by
  have : NeZero n := ⟨by rintro rfl; norm_num at l⟩
  obtain ⟨E, -, s, r⟩ := exists_matrix_units R (Fin n)
  choose a b h using fun i => exists_factor (x := E i i) (y := x) (by rwa [r, Fintype.card_fin, inv_le_iff_one_le_mul₀' (by simp [NeZero.pos n])])
  exact ⟨a, b, by simpa [h]⟩

end GaussianFoundations.Laurent
