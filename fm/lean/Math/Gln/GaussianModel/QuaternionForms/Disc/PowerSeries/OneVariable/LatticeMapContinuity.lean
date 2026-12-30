import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.KernelGenerator
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace QuaternionForms.DiscSeries
open GaussianFoundations.Laurent Set Function Filter Topology
open PowerSeries (X C coeff)
open scoped PowerSeries Matrix

variable {E κ : Type} [VField E] [Fintype κ] {s ε : ℝ}

class Bounded (R : Type) [Ring R] [TopologicalSpace R] : Prop where
  mul {α : Type} {l : Filter α} {a : α → R} : Tendsto a l (𝓝 0) → ∀ b : α → R, Tendsto (fun i => a i * b i) l (𝓝 0)

theorem dist_mul_right (a b c : 𝒪 E) : dist (a * c) (b * c) ≤ dist a b := by
  simp only [𝒪.dist_eq, 𝒪.coe_mul, ← sub_mul]; exact distInMeasureFromZero_le_of_rks fun _ _ => rks_mul_int_le c.v_nonneg ..

theorem dist_mul_left (a b c : 𝒪 E) : dist (c * a) (c * b) ≤ dist a b := by
  simp only [𝒪.dist_eq, 𝒪.coe_mul, ← mul_sub]; exact distInMeasureFromZero_le_of_rks fun _ _ => rks_int_mul_le c.v_nonneg ..

instance : Bounded (𝒪 E) := ⟨fun h b => tendsto_iff_dist_tendsto_zero.2 <|
  squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa using dist_mul_right _ 0 (b i)) (tendsto_iff_dist_tendsto_zero.1 h)⟩

instance : Bounded (Const E) := ⟨fun h _ => squeeze_zero_norm (fun _ => rank_mul_le_left ..) (tendsto_zero_iff_norm_tendsto_zero.1 h)⟩

theorem exists_near_multiple (c d : 𝒪 E) (p : 0 ≤ s) : ∃ q : 𝒪 E, rks s (c - (c * d * q : 𝒪 E) : E) + rks 0 (c * d : E) ≤ rks s (c : E) := by
  obtain ⟨b, h⟩ := exists_splits 0 (c * d : E)
  lift b to 𝒪 E using by simpa using h.inv
  have i := h.idem_left
  have l := rks_mul_int_le (d * b).v_nonneg s (c * d * b * c : E)
  have q (x : E) : b * (c * (d * (b * x))) = b * x := by simpa only [mul_assoc] using congrArg (· * x) h.quasi
  have k := rks_add_of_blocks (a := (c * d * b * c : E)) (b := c - c * d * b * c) h.left (d * b * c).v_nonneg
    (by simp [mul_assoc, q]) (by simp [mul_sub, mul_assoc, q]) (by simp [mul_assoc, q]) (by simp [sub_mul, mul_assoc, q]) s
  rw [show (c * d * b * c * (d * b : 𝒪 E) : E) = c * d * b by simpa [mul_assoc] using i, rks_idem i p, h.rank_left] at l
  refine ⟨b * c, ?_⟩
  simp only [add_sub_cancel, 𝒪.coe_mul, ← mul_assoc] at k ⊢
  linarith

theorem exists_rks_pow (a : 𝒪 E) (p : 0 ≤ s) (h : 0 < ε) : ∃ M, ∀ L, rks s ((a : E) ^ M) < rks 0 ((a : E) ^ L) + ε := by
  obtain ⟨m, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n : ℕ, rks 0 ((a : E) ^ n)) (half_pos h))
  obtain ⟨t, l, o⟩ := ((((tendsto_rks_right 0 _).eventually_lt_const l).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and self_mem_nhdsWithin).exists
  have k (n : ℕ) : n * lenTo t ((a : E) ^ m) ≤ lenTo (n * t) (((a : E) ^ m) ^ n) := by
    induction n with
    | zero => simp
    | succ n k =>
      have := add_le_lenTo_mul ((a ^ m) ^ n).v_nonneg (a ^ m).v_nonneg (s := n * t) (by positivity) (le_of_lt o)
      simp only [𝒪.coe_pow, Nat.cast_succ, add_mul, one_mul, pow_succ] at *; linarith
  obtain ⟨n, b⟩ := exists_nat_gt (max s (s / (ε / 2)) / t)
  rw [div_lt_iff₀ o, max_lt_iff, div_lt_iff₀ (half_pos h)] at b
  refine ⟨m * n, fun L => lt_of_mul_lt_mul_left (a := n * t) ?_ (by positivity)⟩
  have i := ciInf_le (f := fun n : ℕ => rks 0 ((a : E) ^ n)) ⟨0, forall_mem_range.2 fun _ => rks_nonneg ..⟩ L
  rw [pow_mul]
  nlinarith [k n, lenTo_sub_le p b.1.le (((a : E) ^ m) ^ n), lenTo_le p (((a : E) ^ m) ^ n), rks_le_one s (((a : E) ^ m) ^ n),
    mul_le_mul_of_nonneg_left (mul_le_lenTo t ((a : E) ^ m)) n.cast_nonneg,
    mul_le_mul_of_nonneg_left (show rks t ((a : E) ^ m) ≤ rks 0 ((a : E) ^ L) + ε / 2 by linarith) (p.trans b.1.le)]

theorem exists_steady_pow (a : 𝒪 E) (h : 0 < ε) : ∃ M, ∀ L, ∃ q, dist (a ^ M) (a ^ (M + L) * q) ≤ ε := by
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (half_pos h) (two_inv_lt_one (α := ℝ))
  refine (exists_rks_pow a n.cast_nonneg (half_pos h)).imp fun M k L => (exists_near_multiple (a ^ M) (a ^ L) n.cast_nonneg).imp fun q e => ?_
  have := k (M + L)
  grw [𝒪.dist_eq, distInMeasureFromZero_le_rks n]
  simp only [𝒪.coe_pow, 𝒪.coe_mul, pow_add] at *; linarith

theorem tendsto_pow [VComplete E] {a : 𝒪 E} (h : ∀ x : ℕ → 𝒪 E, (∀ n, a * x (n + 1) = x n) → x 0 = 0) : Tendsto (a ^ ·) atTop (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  choose M q d using fun k : ℕ => exists_steady_pow a (ε := ε / 2 / 2 ^ k) (by positivity)
  let N (k : ℕ) := ∑ i ∈ .range (k + 1), M i + k
  let y (k : ℕ) : 𝒪 E := k.rec 1 fun k y => q k (M (k + 1) + 1) * y
  have l (k) : M k + k ≤ N k := by simp [N, Finset.sum_range_succ]
  have step (n k) : dist (a ^ (N (n + k) - n) * y (n + k)) (a ^ (N (n + k + 1) - n) * y (n + k + 1)) ≤ ε / 2 / 2 ^ k := by
    obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' (show M (n + k) ≤ N (n + k) - n by have := l (n + k); omega)
    have f : N (n + k + 1) - n = r + (M (n + k) + (M (n + k + 1) + 1)) := by simp only [N, Finset.sum_range_succ] at e ⊢; omega
    rw [e, f, pow_add, pow_add a r, show y (n + k + 1) = q _ _ * y (n + k) from rfl, ← mul_assoc]
    grw [dist_mul_right, mul_assoc, dist_mul_left, d]
    gcongr <;> simp
  choose x t using fun n => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := fun k => a ^ (N (n + k) - n) * y (n + k)) (step n))
  have z := h x fun n => tendsto_nhds_unique ((t (n + 1)).const_mul a) <| ((t n).comp (tendsto_add_atTop_nat 1)).congr fun k => by
    have := l (n + 1 + k)
    simp only [comp_apply, ← mul_assoc, ← pow_succ', show n + (k + 1) = n + 1 + k by omega]; congr 2; omega
  have b := dist_le_of_le_geometric_two_of_tendsto₀ (f := fun k => a ^ (N (0 + k) - 0) * y (0 + k)) (step 0) (t 0)
  filter_upwards [eventually_ge_atTop (N 0)] with n g
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le g
  simpa [pow_add] using (dist_mul_right (a ^ N 0) 0 (a ^ n)).trans (by simpa [z, y] using b : _ ≤ ε)

theorem rem_X_pow {B : Type} [Ring B] [DecidableEq κ] {K : RIdeal B⟦X⟧} {p : κ → B} {b} (h : IsBasisMod C K p b) (n : ℕ) (f) :
    h.rem (X ^ n * f) = h.matrix X ^ n *ᵥ h.rem f := by
  induction n with
  | zero => simp
  | succ n k => simp [pow_succ', mul_assoc, rem_X_mul, k]

theorem tendsto_rem [VComplete E] {K : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b} (h : IsBasisMod C K p b) {α : Type} {l : Filter α} {n : α → ℕ}
    (t : Tendsto n l atTop) (f : α → (𝒪 E)⟦X⟧) (m) : Tendsto (fun i => h.rem (X ^ n i * f i) m) l (𝓝 0) := by
  classical
  obtain ⟨S, a, i, e⟩ := Mx.exists_scalar (𝒪.ofConst E) fun _ : Unit => h.matrix X
  replace i : S.map (𝒪.ofConst E) * S.map (𝒪.ofConst E) = 1 := by rw [← Matrix.map_mul (f := 𝒪.ofConst E), i]; simp
  generalize S.map (𝒪.ofConst E) = S at *
  have k (x : κ → 𝒪 E) : h.matrix X *ᵥ S *ᵥ x = S *ᵥ (a () * x ·) := by
    rw [← funext (Matrix.mulVec_diagonal (fun _ => a ()) x), ← e]; simp [← mul_assoc, i]
  have o := tendsto_pow (a := a ()) fun x z => by
    have := orbit_eq_zero h (x := fun n => S *ᵥ fun _ => x n) fun n => by rw [k]; simp only [z]
    simpa [i] using congrFun (congrArg S.mulVec this) m
  have r (n : ℕ) (f) : h.rem (X ^ n * f) = S *ᵥ (a () ^ n * (S *ᵥ h.rem f) ·) := by
    induction n with
    | zero => simp [i]
    | succ n r => simp only [pow_succ', mul_assoc, rem_X_mul, r, k]
  simp only [r]
  simpa [Matrix.mulVec, dotProduct] using tendsto_finsetSum .univ fun j _ => (Bounded.mul (o.comp t) fun i => (S *ᵥ h.rem (f i)) j).const_mul (S m j)

theorem _root_.QuaternionForms.IsBasisMod.eventually_rem [VComplete E] {K : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b : κ → (𝒪 E)⟦X⟧} (B : IsBasisMod C K p b) (s : ℝ)
    (h : 0 < ε) : ∀ᶠ n in atTop, ∀ f m, rks s (B.rem (X ^ n * f) m : E) < ε := by
  have := eventually_all.2 fun m => (𝒪.tendsto_iff.1 (tendsto_rem B (tendsto_comap (f := Prod.fst)) Prod.snd m) s).eventually_lt_const h
  exact (eventually_comap.1 this).mono fun n k f => by simpa using k (n, f) rfl

end QuaternionForms.DiscSeries
