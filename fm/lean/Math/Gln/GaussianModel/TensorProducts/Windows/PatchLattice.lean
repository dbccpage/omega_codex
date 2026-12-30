import Gln.GaussianModel.TensorProducts.Windows.Frame
import Gln.GaussianModel.TensorProducts.Windows.Covectors

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Finset Filter Topology FormsAsCovers.Boundary
open Chain (box)
open Chain.Blocks (perp)
open FormsAsCovers.Boundary.Bars (bumpMass slack)
open scoped RealInnerProductSpace

variable {n j r : ℕ} {c : Chain n} {δ ε x s a b top : ℝ} {v l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {k : Fin n} {ξ u : Fin n → 𝔸}

theorem Over.sharp (o : Over c top) : c.z = 0 ∧ c.mirror.z = 0 :=
  let ⟨q, _, _, _, a, b, _⟩ := o.out; ⟨(mul_eq_zero.1 (c.z_mul_fibreWeight q)).resolve_right a.ne', (mul_eq_zero.1 (c.mirror.z_mul_fibreWeight q)).resolve_right b.ne'⟩

theorem Over.leg_odd (o : Over c top) : ¬c.leg ∣ 2 := fun d => by
  obtain ⟨q, _, _, p, a, -⟩ := o.out
  rw [← (Nat.prime_dvd_prime_iff_eq c.leg_prime p).1 (not_not.1 (mt c.fibreWeight_eq_zero a.ne')), (Nat.prime_dvd_prime_iff_eq c.leg_prime Nat.prime_two).1 d] at a
  exact a.ne' o.odd

theorem IsNear.row (h : IsNear ε k u) (e : ε ≤ 1) : Row ε k (real u) :=
  ⟨fun i => by have := h.high i; have := h.low i; grind, by simpa using h.high k le_rfl, fun l => by simpa [l.ne'] using h.high _ l.le⟩

theorem dot_residue {m : ℤ} (h : psi (ξ ⬝ᵥ (2 : ℚ)⁻¹ • u) = 1) (e : ⟪real ξ, real u⟫ = m) : finite ξ ⬝ᵥ finite u - m ∈ multiples 2 := by
  have a : psi (algebraMap ℚ 𝔸 (2⁻¹ * m)) = 1 := by rw [psi_eq (q := 2⁻¹ * m) (by simp)]; simp
  rw [mem_multiples_iff two_ne_zero, ← psi_finite_eq_one, ← mul_one (psi _), ← a, ← AddChar.map_add_eq_mul, a, ← h, dotProduct_smul, 𝔸.dotProduct_eq, e]
  congr 1
  exact Prod.ext (by simp [Rat.smul_def]) (by simp [Algebra.smul_def]; ring)

namespace Patch
variable (h : Patch c x ε j t)
include h

theorem rows (m : Small n δ ε) : Rows ε j (real <| t ·) := fun i l => (h i l).1.row (by linarith [m.lt, Bars.slack_le' n])

theorem born (cut : IsCut c x) (R : IsRadius c x s) : ∃ a < s, ∀ i : Fin n, i < j → t i ∈ c.fwd.stab a := by
  refine Eventually.exists_lt (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun l => ?_)
  obtain ⟨y, lt, m⟩ := (h i l).2
  obtain ⟨a, early, A, rfl⟩ := R.exists_lt cut lt
  exact (eventually_ge_nhds early).mono fun _ l => c.stab_mono l (A.group_time 1 ▸ m)

theorem residue (odd : Over c top) (A : c.Atomic a) (born : ∀ i : Fin n, i < j → t i ∈ c.fwd.stab a) (m : ξ ∈ perp (c.fwd.stab a)) (int : ξ ∈ integralVectors₃ n)
    (lt : k < j) (z : ∀ i < k, ⟪real ξ, real (t i)⟫ = 0) {d : ℤ} (e : ⟪real ξ, real (t k)⟫ = d) : finite ξ k - d ∈ multiples 2 := by
  induction k using WellFoundedLT.induction generalizing d with | _ k ih
  have mem (i) : finite ξ i * (finite (t k) i - if i = k then 1 else 0) ∈ multiples 2 := by
    obtain l | l := lt_or_ge i k
    · simpa [l.ne] using mul_mem_multiples (ih i l (by omega) (fun m b => z m (b.trans l)) (d := 0) (by simpa using z i l)) (mem_lattice.1 (h k lt).1.int i)
    simpa only [one_mul] using mul_mem_multiples (mem_lattice.1 (Bars.mem_integers_iff₂.1 int) i) ((h k lt).1.residue i l)
  have half := (A.group_time 1).le (c.inv_smul_mem_group (M := 1) odd.sharp.1 odd.leg_odd ((A.group_time 1).ge (born k lt)))
  convert sub_mem (dot_residue (m _ half) e) (sum_mem (t := univ) fun i _ => mem i) using 1
  simp [mul_sub, dotProduct]

theorem beyond_χ (B : Bumps n δ) (m : Small n δ ε) (odd : Over c top) (A : c.Atomic a) (born : ∀ i : Fin n, i < j → t i ∈ c.fwd.stab a) (lt : k < j)
    (le : a ≤ b) : beyond c b (B.χ k) = 0 := beyond_eq_zero fun ξ p => not_not.1 fun z => by
  have p : ξ ∈ perp (c.fwd.stab a) := fun u k => p u (c.stab_mono le k)
  obtain ⟨⟨int, bound⟩, low, i, l, no⟩ := (B.χ_spec k).2.2 ξ z
  have key (i) (l : i ≤ k) := solve_int (A := fun i => real (t i)) (w := real ξ) (r := i) (fun _ _ => h.rows m _ (by omega)) bound
    (by linarith [m.solve, m.δ_lt, Bars.slack_le' n]) fun e b => ⟨low e (b.trans l), by
      rw [← inner_eq_dot, real_inner_comm]; exact exists_inner int (h e (by omega)).1.int (p _ (born e (by omega)))⟩
  simp only [← inner_eq_dot, real_inner_comm (real ξ)] at key
  exact no.elim (key i l).2.not_ge fun no => no <| by
    simpa using h.residue (k := i) odd A born p int (by omega) (fun e b => (key e (by omega)).1) (d := 0) (by simpa using (key i l).1)

end Patch

theorem Clean.exists_vector (h : Clean c (k + 1) a) (sharp : Sharp c a) (small : δ ≤ slack n) (row : ∀ i ≥ k, CoRow δ i (l i))
    (alive : ∀ i ≥ k, l i ∈ dual (trace c a)) : ∃ w ∈ trace c a, ∀ i ≥ k, ⟪l i, w⟫ = if k = i then 1 else 0 := by
  obtain ⟨w, m, gen⟩ := exists_generator (T := trace c a ⊓ kills l (Ioi k)) (dual_anti inf_le_left (alive k le_rfl))
  obtain ⟨d, e⟩ := alive k le_rfl w m.1
  suffices d * d = 1 from ⟨d • w, (trace c a).zsmul_mem m.1 d, fun i le => by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
    split_ifs with z; exacts [by rw [← z, e]; exact_mod_cast this, by rw [m.2 i (mem_Ioi.2 (lt_of_le_of_ne le z)), mul_zero]]⟩
  by_contra ne
  obtain ⟨θ, lo, hi, z, int⟩ : ∃ θ : ℝ, 1 / 3 ≤ θ ∧ θ ≤ 1 / 2 ∧ ∃ z : ℤ, θ * d = z := by
    obtain ⟨b, rfl | rfl⟩ := d.even_or_odd'
    · exact ⟨1 / 2, by norm_num, le_rfl, b, by simp⟩
    obtain l | l : 1 ≤ b ∨ b ≤ -2 := by by_contra!; obtain rfl | rfl : b = 0 ∨ b = -1 := (by omega) <;> exact ne rfl
    · have l : (1 : ℝ) ≤ b := mod_cast l
      have p : (0 : ℝ) < 2 * b + 1 := by linarith
      exact ⟨b / (2 * b + 1), (le_div_iff₀ p).2 (by linarith), (div_le_iff₀ p).2 (by linarith), b, by simp [p.ne']⟩
    have l : (b : ℝ) ≤ -2 := mod_cast l
    have p : (2 * b + 1 : ℝ) < 0 := by linarith
    exact ⟨(b + 1) / (2 * b + 1), (le_div_iff_of_neg p).2 (by linarith), (div_le_iff_of_neg p).2 (by linarith), b + 1, by simp [p.ne]⟩
  obtain ⟨η, le, mem⟩ := exists_extension (f := θ • l k) (s := Ioi k) (fun i m => alive i (mem_Ioi.1 m).le) fun y my =>
    let ⟨b, k⟩ := gen y my; ⟨b * z, by rw [real_inner_smul_left, k, e, Int.cast_mul, ← int]; ring⟩
  obtain ⟨ξ, p, int, val⟩ := exists_character mem
  have sum {i R} (p : 0 ≤ R) (b : ∀ e > k, |l e i| ≤ R) : |θ * l k i - real ξ i| ≤ n * (1 / 2 * R) := by
    simpa [val, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi] using abs_sum_le (a := fun e => if k < e then η e * l e i else 0) (R := 1 / 2 * R) fun e => by
      split; exacts [(abs_mul ..).trans_le (mul_le_mul (le e) (b e ‹_›) (abs_nonneg _) (by simp)), by simpa]
  have pos := (row k le_rfl).nonneg
  have low (i) (le : i ≤ k) : |real ξ i - θ * if i = k then 1 else 0| ≤ 1 / 100 := by
    have := abs_le.1 (sum (i := i) pos fun e lt => (row e lt.le).high (k := OrderDual.toDual i) (le.trans_lt lt))
    have := abs_le.1 ((row k le_rfl).near le)
    have := (mul_le_mul_of_nonneg_right small (by positivity)).trans (Bars.slack_le n)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have one : (1 : ℝ) ≤ n := mod_cast k.pos
  have := le_of_abs_le (h.le (sharp.mem_stab p) ⟨int, fun i => by
    have := abs_le.1 (sum (i := i) two_pos.le fun e lt => (row e lt.le).le (OrderDual.toDual i))
    have := abs_le.1 (show |l k i| ≤ 2 from (row k le_rfl).le (OrderDual.toDual i))
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩ fun i le => by have := abs_le.1 (low i le); split at this <;> exact abs_lt.2 ⟨by linarith, by linarith⟩)
  have b := (abs_le.1 (low k le_rfl)).1
  simp only [ite_true] at b; linarith

namespace Frame
variable (f : Frame δ ε j v l)
include f

theorem cell_subset (r) : cell v r ⊆ box (∑ i, ‖v i‖) 1 := fun x m =>
  let ⟨i, b, _⟩ := f.mem_cell.1 m
  ⟨f.sum_co (real x) ▸ norm_sum_le_of_le _ fun i _ => (norm_smul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg (b i).1).trans_le (b i).2.le)), i⟩

theorem cell_ne_top (a b r) : c.fwd.green a b (cell v r) ≠ ⊤ := measure_ne_top_of_subset (f.cell_subset r) (Chain.isCompact_box ..).measure_ne_top

theorem before (cut : IsCut c x) (R : IsRadius c x s) (born : ∃ a < s, ∀ i : Fin n, i < j → v i ∈ trace c a) (lt : b < s) : Integral c v j k b := fun y z m => by
  obtain ⟨a, l, born⟩ := born
  obtain ⟨A, l⟩ := R.lt_iff.1 (max_lt l lt)
  obtain ⟨w, ⟨m, z, d, e⟩, small⟩ := f.small.reduce (X := {w ∈ trace c (max a b) | (∀ i : Fin n, j ≤ i → f.co w i = 0) ∧ ∃ d : ℤ, y k = f.co w k + d})
    ⟨_, trace_monotone c le_sup_right m, by rwa [f.co_sum], 0, by rw [f.co_sum]; simp⟩ f.rows fun i lt w ⟨m, z, d, e⟩ g =>
      ⟨sub_mem m (zsmul_mem (trace_monotone c le_sup_left (born i lt)) g), fun e le => by simp [z e le, f.co_self, show e ≠ i by omega],
        d + if k = i then g else 0, by simp [e, f.co_self, Pi.single_apply]⟩
  have p := norm_nonneg w.ofLp
  have : ‖w.ofLp‖ ≤ max (3 / 5) (‖w.ofLp‖ / 20) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_max_iff.2 <| (lt_or_ge i.1 j).imp (small i) fun le => by
    simpa only [f.sum_co, z i le, sub_zero, Real.norm_eq_abs] using
      f.rows.near' (k := i) (R := ‖w.ofLp‖) f.small z (fun e _ => z e (by omega)) fun e => (f.sum_co w).symm ▸ norm_le_pi_norm w.ofLp e
  obtain rfl := cut.clean l ((points_time A).ge m) fun i => (norm_le_pi_norm w.ofLp i).trans (by obtain h | h := le_max_iff.1 this <;> linarith)
  exact ⟨d, by simpa using e⟩

end Frame

variable (n) in
theorem exists_le_cell : ∃ C > 0, ∀ {δ ε j r a b} {v l : Fin n → Euc (Fin n)} {c : Chain n}, Frame δ ε j v l → j ≤ r → a ≤ b → Sharp c b →
    (∀ i : Fin n, i < r → v i ∈ trace c a) → (∀ k : Fin n, r ≤ k → l k ∈ dual (trace c b)) → C * (bumpMass c b - bumpMass c a) ≤ (c.fwd.green a b).real (cell v r) := by
  obtain ⟨τ, p, small⟩ := exists_pos_mul_lt (a := 4⁻¹) (by simp) (n + 1 : ℝ)
  obtain ⟨C, C0, h⟩ := Bars.exists_le_measure (Chain.box_mem_nhds (ι := Fin n) p one_ne_zero)
  refine ⟨C, C0, fun {δ ε j r a b v l c} f jr le sharp born alive => (ENNReal.ofReal_le_iff_le_toReal (f.cell_ne_top a b r)).1 ((h c le).trans ?_)⟩
  have zero {k : Fin n} {w : Euc (Fin n)} {m : ℤ} (le : j ≤ k) (b : ‖w‖ ≤ 2 * τ) (e : ⟪l k, w⟫ = m) : m = 0 := by
    have : |⟪l k, w⟫| ≤ n * (2 * (2 * τ)) := inner_eq_dot (l k) w ▸ abs_sum_le fun i =>
      (abs_mul ..).trans_le (mul_le_mul ((f.row k le).le (OrderDual.toDual i)) ((abs_le_norm w i).trans b) (abs_nonneg _) two_pos.le)
    exact Int.abs_lt_one_iff.1 (mod_cast (e ▸ this.trans_lt (by linarith) : |(m : ℝ)| < 1))
  have (m : {m : Fin n → ℤ // ∀ i : Fin n, r ≤ i → m i = 0}) : ∑ i, (m.1 i : ℝ) • v i ∈ trace c a := sum_mem fun i _ =>
    (le_or_gt r i).elim (fun l => by simp [m.2 i l]) fun l => Int.cast_smul_eq_zsmul ℝ (m.1 i) (v i) ▸ zsmul_mem (born i l) _
  choose γ stab int val using fun m => mem_trace.1 (this m)
  refine Bars.packing γ (Chain.isCompact_box ..).measurableSet (f.measurableSet_cell r) (fun m => stab m a b le_rfl) ((sharp a).mono fun x m k => ?_)
    fun x mx y my m m' e => ?_
  · have z := f.zero (a := f.co (real x)) jr fun i le => by
      obtain ⟨d, e⟩ := alive i le _ (mem_trace.2 ⟨x, m, k.2, rfl⟩)
      rw [f.sum_co, e, zero (jr.trans le) (by linarith [k.1]) e, Int.cast_zero]
    refine ⟨⟨fun i => -⌊f.co (real x) i⌋, fun i l => by simp [z i l]⟩, f.mem_cell.2 ⟨add_mem (int _) k.2, ?_⟩⟩
    simp only [map_add, val, f.co_sum, Pi.add_apply, Int.cast_neg, neg_add_eq_sub]
    exact ⟨fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun i l => by simp [z i l]⟩
  have short : ‖∑ i, ((m.1 i - m'.1 i : ℤ) : ℝ) • v i‖ ≤ 2 * τ := by
    simp only [Int.cast_sub, sub_smul, sum_sub_distrib, ← val]
    rw [← map_sub, show γ m - γ m' = y - x by linear_combination e, map_sub, two_mul]
    exact norm_sub_le_of_le my.1 mx.1
  refine Subtype.ext (funext fun k => sub_eq_zero.1 (Int.cast_eq_zero.1 (f.rows.eq_zero f.small (fun k le => ?_) (fun _ _ => ⟨_, rfl⟩)
    (fun i => (abs_le_norm _ i).trans (short.trans (by nlinarith [n.cast_nonneg (α := ℝ)]))) k)))
  induction k using WellFoundedGT.induction with | _ k ih
  exact Int.cast_eq_zero.2 (zero le short (f.top le fun i l => ih i l (by omega)))

end GaussianTensorProducts.Window
