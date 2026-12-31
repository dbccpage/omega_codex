import Gln.GaussianModel.TensorProducts.Base.Infinity.PointMass
import Gln.GaussianModel.TensorProducts.Base.Defs

noncomputable section
namespace GaussianTensorProducts.Base.Infinity
open Grand Grand.Limit Real Finset
open FormsAsCovers.Graph.GraphBandOrders (IsPair theta node Nested Narrow Decays moved)
open scoped SchwartzMap OverRat

local notation "V" => Euc (Fin 1)

variable {F G : 𝓢(V, ℝ)} {c : Chain 1} {σ s M N : ℝ} {τ ψ θ : ℝ → ℝ} {l : ℕ} {φ : Exponent 1} {A : Type*}

theorem nested_log {q : ℕ} (z : q ≠ 0) (k : ℤ) : Nested (k * log q) (.refl ℝ V) := by
  have (k : ℕ) (v) : node (-(k * log q)) (.refl ℝ V) v ∈ FormsAsCovers.Tube.grid 1 :=
    ⟨q ^ k • v, by ext; simp [node, FormsAsCovers.Tube.ι, exp_nat_mul, exp_log (show (0 : ℝ) < q by positivity)]⟩
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [.inr (by simpa using this k), .inl (by simpa using this k)]

theorem nested_zero : Nested 0 (.refl ℝ V) := by simpa using nested_log one_ne_zero 0

namespace IsOrder
variable (o : IsOrder c τ)
include o

theorem nonneg (σ) : 0 ≤ τ σ := by
  obtain rfl | ⟨-, -, m, z, s, rfl⟩ := o.cases
  exacts [FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg .., Pi.single_nonneg (α := fun _ => ℝ) |>.2 z σ]

theorem eq_dwell (h : c.z = 0 ∨ c.mirror.z = 0) : τ = densityTime c := o.cases.resolve_right fun ⟨a, b, _⟩ => h.elim a.ne' b.ne'

theorem of_two (a : τ σ ≠ 0) (b : τ s ≠ 0) (ne : s ≠ σ) : τ = densityTime c := o.cases.resolve_right <| by
  rintro ⟨-, -, m, -, r, rfl⟩; simp_all [Pi.single_apply]

theorem apart (a : τ σ ≠ 0) (b : τ s ≠ 0) (l : |σ - s| < 1 / 2) : σ = s := by_contra fun ne => by
  obtain rfl := o.of_two b a ne; exact ne (dwell_apart a b l)

theorem nested (a : τ σ ≠ 0) (b : τ s ≠ 0) : Nested (σ - s) (.refl ℝ V) := by
  obtain rfl | ne := eq_or_ne s σ
  · simpa using nested_zero
  obtain rfl := o.of_two a b ne
  obtain ⟨q, pr, x, y⟩ := (dwell_cases a).resolve_right fun e => b (e.2 s ne)
  obtain ⟨r, e⟩ := (isProgression_dwell pr x y).support
  obtain ⟨j, rfl⟩ := (e σ).1 a; obtain ⟨k, rfl⟩ := (e s).1 b
  simpa [sub_mul] using nested_log pr.ne_zero (j - k)

theorem summable {K} (d : Decays (K + 1) M ψ) : Summable fun σ => τ σ * ψ σ := by
  obtain rfl | ⟨-, -, m, z, s, rfl⟩ := o.cases
  · have := d.nonneg
    exact summable_dwell (C := M) fun σ => (d.abs_le σ).trans (by gcongr; push_cast; nlinarith [abs_nonneg σ, neg_abs_le σ, K.cast_nonneg (α := ℝ)])
  · exact (hasSum_single s fun _ n => by simp [n]).summable

end IsOrder

theorem exists_sum_le : ∃ C ≥ 0, ∀ c τ, IsOrder c τ → ∀ t (s : Finset ℝ), (∀ h ∈ s, τ h ≠ 0) → ∑ h ∈ s, exp (-|h - t|) ≤ C := by
  have geo := (summable_exp_nat_mul_iff (a := -1 / 2)).2 (by norm_num)
  have sum : Summable fun j : ℤ => exp 1 * exp (|(j : ℝ)| * (-1 / 2)) := .mul_left _ (.of_nat_of_neg (by simpa using geo) (by simpa using geo))
  refine ⟨_, tsum_nonneg fun _ => by positivity, fun c τ o t s m => le_trans ?_ (sum.sum_le_tsum (s.image fun h => ⌊2 * (h - t)⌋) fun _ _ => by positivity)⟩
  rw [sum_image fun a i b j e => o.apart (m a i) (m b j) (by have := Int.abs_sub_lt_one_of_floor_eq_floor e; grind)]
  refine sum_le_sum fun h _ => ?_
  have := Int.floor_le (2 * (h - t)); have := Int.lt_floor_add_one (2 * (h - t))
  rw [← exp_add, exp_le_exp]; grind

structure Has (l : ℕ) (M : ℝ) (φ : Exponent 1) (θ : ℝ → ℝ) : Prop where
  level : φ.val.level ∣ 1
  size : φ.val.seminorm l ≤ M
  eq {c : Chain 1} {τ : ℝ → ℝ} : IsOrder c τ → ∃ u, HasSum (fun σ => τ σ * θ σ) u ∧ |c.val φ - u| ≤ M * (c.z + c.mirror.z)

theorem Has.gauge (h : Has l M φ θ) : φ.gauge l ≤ M := by simpa [Test.gauge, Nat.dvd_one.1 h.level] using h.size

theorem Has.sum (s : Finset A) {M w : A → ℝ} {φ : A → Exponent 1} {θ : A → ℝ → ℝ} (h : ∀ i, Has l (M i) (φ i) (θ i)) (le : ∑ i ∈ s, |w i| * M i ≤ N) :
    Has l N (∑ i ∈ s, w i • φ i) fun σ => ∑ i ∈ s, w i * θ i σ where
  level := by simpa only [Exponent.val_sum, Exponent.val_smul] using Test.level_sum_dvd fun i _ => (Test.level_smul_dvd ..).trans (h i).1
  size := by
    simp only [Exponent.val_sum, Exponent.val_smul]
    refine (Test.seminorm_sum_le ..).trans (.trans (sum_le_sum fun i _ => ?_) le)
    grw [Test.seminorm_smul, (h i).2]; rfl
  eq {c τ} o := by
    choose u a b using fun i => (h i).eq o
    refine ⟨∑ i ∈ s, w i * u i, by simpa only [mul_sum, mul_left_comm] using hasSum_sum fun i _ => (a i).mul_left (w i), ?_⟩
    have := add_nonneg c.z_nonneg c.mirror.z_nonneg
    grw [← le, map_sum, ← sum_sub_distrib, abs_sum_le_sum_abs, sum_mul]
    gcongr with i
    grw [mul_assoc, ← b, ← abs_mul]; simp [mul_sub]

theorem exists_has (p : IsPair F G) (f0 : F 0 = 0) (g0 : G 0 = 0) (l : ℕ) :
    ∃ C ≥ 0, ∀ t, ∃ φ, Has l (C * exp ((2 * l + 15) * |t|)) φ fun σ => theta F (σ - t) (.refl ..) := by
  have S := Schwartz.size_nonneg l F; have f := Schwartz.size_nonneg 7 F; have g := Schwartz.size_nonneg 7 G; have := slack_nonneg
  have le (F : 𝓢(V, ℝ)) (t k) : Schwartz.size k (moved F t (.refl ..)) ≤ exp (2 * k * |t|) * Schwartz.size k F := by
    have one := one_le_exp (abs_nonneg t)
    have := (Schwartz.decays F k).linear (exp t • ContinuousLinearMap.id ℝ V) one one
      (fun u => by grw [← le_abs_self t]; simp [norm_smul]) fun u => by grw [← neg_le_abs t]; simp [norm_smul, exp_neg]
    rw [← exp_add, ← exp_nat_mul, ← two_mul, mul_left_comm, ← mul_assoc] at this
    exact Schwartz.decays_iff.1 (by convert this using 2; simp; rfl)
  refine ⟨Schwartz.size l F + slack * (Schwartz.size 7 F + Schwartz.size 7 G), by positivity, fun t => ?_⟩
  have q := p.moved t (.refl ..)
  have pos : 0 ≤ l * |t| := by positivity
  refine ⟨⟨Test.cell (moved F t (.refl ..)) 0 1, by simpa, by simpa [q.integral_cell]⟩, by simp, ?_, fun {c τ} o => ?_⟩
  · refine (Test.seminorm_cell_le ..).trans ((le F t l).trans ?_)
    rw [mul_comm]; gcongr ?_ * exp (?_ * _) <;> exact le_add_of_nonneg_right (by positivity)
  obtain ⟨u, a, b⟩ := o.eq q (by simpa) (by simpa)
  refine ⟨u, by simpa only [FormsAsCovers.Graph.GraphBandOrders.theta_moved, theta_eq p _ (.trans ..)] using a, b.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg c.z_nonneg c.mirror.z_nonneg))⟩
  grw [← S, Schwartz.size_smul, le, le, norm_eq_abs, abs_exp, ← mul_assoc (exp _), ← exp_add, zero_add, mul_assoc slack, mul_comm (_ + _) (exp _), mul_add (exp _), abs_neg]
  gcongr _ * (exp ?_ * _ + exp ?_ * _) <;> push_cast <;> linarith [abs_nonneg t, neg_le_abs t]

theorem exists_local (l : ℕ) : ∃ C ≥ 0, ∀ M ψ, Decays (2 * l + 15 + 1) M ψ → 0 ≤ ψ → ∀ h, ∃ φ θ, Has l (C * M * exp (-|h|)) φ θ ∧ θ h = ψ h ∧
    (∀ σ, Nested (σ - h) (.refl ℝ V) → 1 / 8 ≤ |σ - h| → θ σ = 0) ∧ ∀ σ, θ σ ≤ if |σ - h| < 1 / 8 then ψ σ else 0 := by
  let cut : ContDiffBump (0 : ℝ) := ⟨1 / 9, 1 / 8, by simp, by norm_num⟩
  have zero {s : ℝ} (h : 1 / 8 ≤ |s|) : cut s = 0 := cut.zero_of_le_dist (by simpa [cut] using h)
  have N (i : Fin 4) : Narrow fun s => cut s * ![1, s, -s, -s ^ 2] i :=
    ⟨cut.contDiff.mul (by fin_cases i <;> dsimp <;> fun_prop), fun h => by rw [zero h, zero_mul]⟩
  choose f g p f0 g0 minor using fun i => (N i).exists_minorant (d := 1) one_le_two
  choose F eF using fun i => (p i).schwartz
  choose G eG using fun i => (p i).symm.schwartz
  obtain rfl := funext eF; obtain rfl := funext eG
  choose C pos φ k using fun i => exists_has (p i) (f0 i) (g0 i) l
  refine ⟨∑ i, exp (2 * l + 16) * C i, sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (pos i), fun M ψ d nn h => ?_⟩
  obtain ⟨a, bound, taylor⟩ := d.taylor h
  set B := M * exp (↑(2 * l + 15 + 1) - ↑(2 * l + 15 + 1) * |h|) with e
  let w := ![ψ h, max a 0, max (-a) 0, B]
  have W (i) : 0 ≤ w i ∧ |w i| ≤ B := by have : 0 ≤ ψ h := nn h; clear_value B; fin_cases i <;> dsimp [w] <;> grind only [= abs.eq_1, = max_def]
  refine ⟨_, _, .sum (w := w) univ (k · h) ?_, ?_, fun σ n far => by simp [(minor _ _ _).2 n, zero far], fun σ => ?_⟩
  · rw [sum_mul, sum_mul]; refine sum_le_sum fun i _ => ?_
    have := pos i
    grw [(W i).2, e, mul_mul_mul_comm, ← exp_add, mul_assoc (exp _), mul_rotate (exp _), mul_assoc (C i * M), ← exp_add]
    push_cast; ring_nf; rfl
  · simp [(minor _ _ _).2 nested_zero, Fin.sum_univ_four, w, cut.eventuallyEq_one.self_of_nhds]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (minor i _ _).1 (W i).1).trans ?_
  simp only [mul_left_comm (w _), ← mul_sum]
  split_ifs with m
  · refine (mul_le_mul_of_nonneg_left ?_ cut.nonneg).trans (mul_le_of_le_one_left (nn σ) cut.le_one)
    have := taylor (σ - h) (by linarith)
    rw [add_sub_cancel, ← max_zero_sub_eq_self a] at this
    rw [Fin.sum_univ_four]; dsimp [w]; linarith
  · rw [zero (not_lt.1 m), zero_mul]

theorem exists_finite (l : ℕ) : ∃ C > 0, ∀ M ψ, Decays (2 * l + 15 + 1) M ψ → 0 ≤ ψ → ∀ c τ, IsOrder c τ → ∀ s : Finset ℝ,
    ∃ φ θ, Has l (C * M) φ θ ∧ θ ≤ ψ ∧ HasSum (fun σ => τ σ * θ σ) (∑ σ ∈ s, τ σ * ψ σ) := by
  obtain ⟨A, A0, loc⟩ := exists_local l
  obtain ⟨B, B0, sum⟩ := exists_sum_le
  refine ⟨A * B + 1, by positivity, fun M ψ d nn c τ o s => ?_⟩
  choose φ θ has eq zero le using loc M ψ d nn
  have M0 := d.nonneg
  rw [← sum_filter_of_ne (p := (τ · ≠ 0)) fun _ _ => left_ne_zero_of_mul]
  have mem : ∀ h ∈ {h ∈ s | τ h ≠ 0}, τ h ≠ 0 := by simp
  generalize {h ∈ s | τ h ≠ 0} = s at mem
  refine ⟨_, _, .sum (w := 1) s has ?_, fun σ => ?_, ?_⟩ <;> simp only [Pi.one_apply, abs_one, one_mul]
  · grw [← mul_sum, show ∑ h ∈ s, exp (-|h|) ≤ B by simpa using sum c τ o 0 s mem]; linarith
  · grw [sum_le_sum fun h _ => le h σ, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (nn σ) (mod_cast card_le_one.2 fun a i b j => o.apart (mem a (mem_filter.1 i).1) (mem b (mem_filter.1 j).1) (by
      linarith [(mem_filter.1 i).2, (mem_filter.1 j).2, abs_sub_le a σ b, abs_sub_comm σ a]))
  simp only [mul_sum, ← eq]
  exact hasSum_sum fun h m => hasSum_single h fun σ ne => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z =>
    zero h σ (o.nested z (mem h m)) (le_of_not_gt fun l => ne (o.apart z (mem h m) (by linarith))))

variable {I P : Type} {n : I → ℕ} [Factors I n P] {H K : P → ℝ}

structure Tracks (M : ℝ) (ψ : ℝ → ℝ) (H : P → ℝ) : Prop where
  size : SizeLE H M
  eq {p : P} {τ : ℝ → ℝ} : IsOrder (det p) τ → ∃ u, HasSum (fun σ => τ σ * ψ σ) u ∧ |H p - u| ≤ M * (z p + z' p)

theorem legs_nonneg (p : P) : 0 ≤ z p + z' p := add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)

namespace Tracks

theorem mono (h : Tracks M ψ H) (l : M ≤ N) : Tracks N ψ H :=
  ⟨h.size.mono l, fun o => (h.eq o).imp fun _ => .imp_right (·.trans (mul_le_mul_of_nonneg_right l (legs_nonneg _)))⟩

theorem add (h : Tracks M ψ H) (k : Tracks N θ K) : Tracks (M + N) (fun σ => ψ σ + θ σ) fun p => H p + K p :=
  ⟨h.size.add k.size, fun o => let ⟨u, a, x⟩ := h.eq o; let ⟨v, b, y⟩ := k.eq o
    ⟨u + v, by simpa only [mul_add] using a.add b, by grw [add_sub_add_comm, abs_add_le, x, y, add_mul]⟩⟩

theorem mul (h : Tracks M ψ H) (c : ℝ) : Tracks (|c| * M) (fun σ => c * ψ σ) fun p => c * H p :=
  ⟨h.size.mul_left c, fun o => let ⟨u, a, x⟩ := h.eq o; ⟨c * u, by simpa only [mul_left_comm] using a.mul_left c, by grw [← mul_sub, abs_mul, x, mul_assoc]⟩⟩

theorem sum {s : Finset A} {ψ : A → ℝ → ℝ} {H : A → P → ℝ} (h : ∀ a ∈ s, Tracks M (ψ a) (H a)) :
    Tracks (#s * M) (fun σ => ∑ a ∈ s, ψ a σ) fun p => ∑ a ∈ s, H a p := by
  induction s using cons_induction with
  | empty => exact ⟨by simpa using SizeLE.zero le_rfl, fun _ => ⟨0, by simp⟩⟩
  | cons a s m k => simpa [add_mul, add_comm M] using (h a (by simp)).add (k fun a m => h a (by simp [m]))

end Tracks

variable (P) in
theorem exists_unit (p : IsPair F G) (f0 : F 0 = 0) (g0 : G 0 = 0) :
    ∃ K : ℕ, ∃ C ≥ 0, ∀ t, ∃ u ∈ units P, Tracks (C * exp |t| ^ K) (fun σ => theta F (σ - t) (.refl ..)) u := by
  obtain ⟨l, D, le⟩ := (dets P).bound
  obtain ⟨C, C0, h⟩ := exists_has p f0 g0 l
  refine ⟨2 * l + 15, max D 1 * C, by positivity, fun t => ?_⟩
  obtain ⟨φ, h⟩ := h t
  rw [← exp_nat_mul, mul_assoc]; push_cast
  refine ⟨_, (dets P).unit φ.val, fun p => (le _ p).trans ?_, fun o => (h.eq o).imp fun _ => .imp_right (·.trans ?_)⟩
  · have := majorant_pos p; have := φ.val.gauge_nonneg l
    gcongr; exacts [le_max_left .., h.gauge]
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (le_max_right ..)) (legs_nonneg _)

variable (P) in
theorem exists_convex : ∃ K, ∃ C > 0, ∀ M > 0, ∀ ψ, Decays K M ψ → 0 ≤ ψ → ∃ H : P → ℝ, IsConvex H ∧ Tracks (C * M) ψ H := by
  obtain ⟨l, C, sup⟩ := (dets P).toForm.exists_sup
  obtain ⟨A, A0, fin⟩ := exists_finite l
  refine ⟨2 * l + 15 + 1, max C 1 * A, by positivity, fun M M0 ψ d nn => ?_⟩
  obtain ⟨H, convex, size, lub⟩ := sup (A * M) (by positivity) {φ | ∃ θ ≤ ψ, Has l (A * M) φ θ}
    ⟨0, nn, by simp, by simp; positivity, fun {c _} _ => ⟨0, by simp, by have := c.z_nonneg; have := c.mirror.z_nonneg; simp; positivity⟩⟩ fun φ ⟨_, _, h⟩ => h.gauge
  refine ⟨H, convex, size.mono (by grw [mul_assoc, ← le_max_left]), fun {p τ} o => ⟨_, (o.summable d).hasSum, ?_⟩⟩
  have := legs_nonneg p
  grw [← le_max_right, one_mul, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  refine ⟨(lub p).2 (Set.forall_mem_image.2 fun φ ⟨θ, le, h⟩ => ?_), (o.summable d).tsum_le_of_sum_le fun s => ?_⟩
  · obtain ⟨u, a, b⟩ := h.eq o
    linarith [hasSum_le (fun σ => mul_le_mul_of_nonneg_left (le σ) (o.nonneg σ)) a (o.summable d).hasSum, abs_le.1 b]
  obtain ⟨φ, θ, h, le, e⟩ := fin M ψ d nn _ τ o s
  obtain ⟨u, a, b⟩ := h.eq o
  linarith [(lub p).1 ⟨φ, ⟨θ, le, h⟩, rfl⟩, a.unique e, abs_le.1 b]

end GaussianTensorProducts.Base.Infinity
