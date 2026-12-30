import Gln.GaussianModel.MaassForms.Variety.Degree.Family
import Gln.GaussianModel.MaassForms.Variety.Degree.HighPowers

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Degree
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z K : ∀ n, Sys (Ω n)} {a b : ι → ℝ} {i : ι} {σ ε : ℝ}

theorem Even.block (x : 𝓕.Even X a) (i) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Block (X n) (a i * 𝓕.unit n) (ε * 𝓕.unit n) (ε * 𝓕.unit n) ε := by
  filter_upwards [x.over, x.even i ε e] with _ o e using e.block o

theorem Even.tilt_le (x : 𝓕.Even X a) (i) (Λ : ℕ) : 𝓕.tilt X i Λ ≤ a i :=
  le_of_small (fun δ => a i + δ + (|a i| + Λ) * δ) fun δ p => x.over.tilt_le Λ.cast_nonneg <| (x.block i p).mono fun n b =>
    (b.tilt_le (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).trans_eq (by rw [abs_mul, abs_of_pos (𝓕.unit_pos n)]; ring)

theorem Even.nonneg (x : 𝓕.Even X a) (i) : 0 ≤ a i := nonneg_of_tilt_le (x.tilt_le i)
theorem Even.rational (x : 𝓕.Even X a) : 𝓕.Rational X := (x.over.rational x.tilt_le).1

theorem Even.deg_eq (x : 𝓕.Even X a) : 𝓕.deg X = a := funext fun i => (deg_le_of_tilt (x.tilt_le i)).antisymm <|
  le_of_small (fun δ => 𝓕.deg X i + (δ + (2 * a i + δ) * δ)) fun δ p => by
    have l := add_nonneg (x.nonneg i) p.le
    refine sub_le_iff_le_add.1 (le_trans (x.over.le_tilt l ?_) (x.over.tilt_le_of_nat (x.rational.tilt_le i) l))
    filter_upwards [x.block i p] with n b
    have u := 𝓕.mul_unit_nonneg_for_price (x.nonneg i) n
    exact le_trans (by linarith) (b.le_tilt u (by linarith [b.nonneg]) (by linarith))

theorem Even.congr (x : 𝓕.Even X a) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.Even Y a :=
  ⟨(x.rational.congr e).over, fun i ε p => by filter_upwards [x.even i ε p, e] with _ x e using e ▸ x⟩

theorem Even.one : 𝓕.Even 1 0 := ⟨.one, fun _ _ e => .of_forall fun n => by simpa using Height.even_one _ (𝓕.mul_unit_nonneg_for_price e.le n) e.le⟩

theorem Even.mul (x : 𝓕.Even X a) (y : 𝓕.Even Y b) : 𝓕.Even (X * Y) (a + b) := by
  refine ⟨x.over.mul y.over, fun i ε e => ?_⟩
  obtain ⟨δ, p, l⟩ := exists_small (fun δ => 2 * δ * (1 + δ)) (b := ε) (by simpa)
  filter_upwards [x.block i p, y.block i p] with n x y
  have u := 𝓕.unit_pos n
  have := mul_pos p p
  rw [Pi.add_apply, add_mul]
  exact (x.mul y).even (by linarith [mul_lt_mul_of_pos_right l u]) (by gcongr; linarith) (by linarith)

theorem Even.prod {α : Type*} {s : Finset α} {X : α → ∀ n, Sys (Ω n)} {a : α → ι → ℝ} (h : ∀ j ∈ s, 𝓕.Even (X j) (a j)) :
    𝓕.Even (∏ j ∈ s, X j) (∑ j ∈ s, a j) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons j s _ r => rw [Finset.prod_cons, Finset.sum_cons]; exact (h j (by simp)).mul (r fun j m => h j (by simp [m]))

theorem Even.pow (x : 𝓕.Even X a) (m : ℕ) : 𝓕.Even (X ^ m) (m • a) := by
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range] using Even.prod (s := .range m) fun _ _ => x

theorem Rational.even_zero (x : 𝓕.Rational X) (z : ∀ i, 𝓕.deg X i = 0) : 𝓕.Even X 0 := by
  refine ⟨x.over, fun i ε e => ?_⟩
  have l := (x.over.tilt_le_of_nat (x.tilt_le i) e.le).trans_eq (z i)
  filter_upwards [x.over, x.over.eventually_tilt_le e.le (l.trans_lt e), x.over.eventually_tilt_le e.le (l.trans_lt (mul_pos e e))] with n o a b
  simpa using (Height.block_of_tilt (η := ε) o (mul_pos e (𝓕.unit_pos n)) le_rfl (b.trans_eq (by ring))).even a le_rfl le_rfl

theorem Over.even_of_tendsto {d : I → ι → ℝ} (x : 𝓕.Over X) (t : ∀ i, Tendsto (d · i) 𝓕.𝒰 (𝓝 (a i)))
    (h : ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).Even (X n) (d n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) : 𝓕.Even X a := by
  refine ⟨x, fun i ε e => ?_⟩
  obtain ⟨δ, p, l⟩ := exists_small (fun δ => δ + δ * (1 + δ)) (b := ε) (by simpa)
  filter_upwards [x, h i δ p, Metric.tendsto_nhds.1 (t i) δ p] with n x h t
  have u := 𝓕.unit_pos n
  have := mul_pos p p
  refine ((h.block x).shift _).even ?_ (by gcongr; linarith) (by linarith)
  rw [← sub_mul, abs_mul, abs_of_pos u, mul_right_comm, ← add_mul, ← Real.dist_eq]
  gcongr; nlinarith

theorem Even.sub_mul (x : 𝓕.Even X a) (z : 𝓕.Rational Z) (s : 0 < σ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) ((X * Z) n) ∧ σ * ((X * Z) n).rank ≤ (K n).rank) :
    𝓕.Rational K ∧ ∀ i, 𝓕.deg K i ≤ a i + 𝓕.deg Z i / σ := by
  have o := (x.over.mul z.over).of_share s k
  refine o.rational fun i Λ => le_of_small (fun δ => a i + ((𝓕.deg Z i + 2 * δ) * (1 + δ) + (|a i| + Λ) * (2 * δ + δ * δ)) / σ)
    fun δ p => o.tilt_le Λ.cast_nonneg ?_
  obtain ⟨t, l, b⟩ := z.over.exists_block (z.tilt_le i) p
  filter_upwards [x.block i p, b, k, o] with n x z k o
  have u := 𝓕.unit_pos n
  have d := deg_nonneg (𝓕 := 𝓕) Z i
  have h := ((x.mono le_rfl (by gcongr) le_rfl).mul z).tilt_sub k.1 (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)
  set c := (𝓕.deg Z i + 2 * δ) * (1 + δ) + (|a i| + Λ) * (2 * δ + δ * δ) with e
  have r := mul_le_mul_of_nonneg_left k.2 (show 0 ≤ 𝓕.unit n * (c / σ) by positivity)
  rw [← mul_assoc, mul_assoc _ _ σ, div_mul_cancel₀ _ s.ne', Pi.mul_apply] at r
  nth_rw 1 [e] at r
  rw [add_zero, abs_mul, abs_of_pos u] at h
  exact le_of_mul_le_mul_left (by linarith) o.pos

theorem Even.sub (x : 𝓕.Even X a) (s : 0 < σ) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (K n).rank) :
    𝓕.Rational K ∧ ∀ i, 𝓕.deg K i ≤ a i := by
  simpa using x.sub_mul (K := K) .one s (by rwa [mul_one])

theorem Rational.eventually_even (x : 𝓕.Rational X) (i) {C : ℝ} (c0 : 0 < C) (e : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ m : ℕ, m ≤ C * k →
    ((𝓕.term n).height i).Even (X n ^ m) (m * (𝓕.deg X i * 𝓕.unit n)) (ε * (𝓕.unit n * k)) ε := by
  have d := deg_nonneg (𝓕 := 𝓕) X i
  obtain ⟨c, p, l⟩ := exists_small (fun c => max (c - ε / 5) (max (c - 1) (C * c * (𝓕.deg X i + 9 * (c * c / (8 * C))) - (ε / 5) ^ 2))) (b := 0)
    (by simp [e])
  simp only [max_lt_iff, sub_neg] at l
  have q : 0 < c * c / (8 * C) := by positivity
  filter_upwards [eventually_gt_atTop 0, ((x.tendsto_deg i).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos p))).eventually_const_lt
    (sub_lt_self _ q)] with k k0 lo
  filter_upwards [x.over, x.over.eventually_le_tilt (Λ := c / 2 * k) (by positivity) lo,
    x.over.eventually_tilt_le (Λ := c * k) (by positivity) (lt_add_of_le_of_pos (x.over.tilt_le_of_nat (x.tilt_le i) (by positivity)) q)] with n o lo hi m le
  have u := 𝓕.unit_pos n
  refine (Height.even_pow (δ := c * c / (8 * C) * 𝓕.unit n) (s := ε / 5 * k * 𝓕.unit n) o (by positivity) (hi.trans_eq (add_mul ..))
    (by convert lo using 1 <;> ring_nf) l.2.1.le ?_ (by gcongr; exact l.1.le) ?_).mono (by linarith) (by linarith)
  · grw [le]; apply le_of_eq; field_simp
  · grw [le]; linarith [mul_le_mul_of_nonneg_right l.2.2.le (sq_nonneg (k * 𝓕.unit n))]

theorem Rational.slow_ray (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ (m : I → ℕ) (t : ℝ), Tendsto (fun n => (m n / k n : ℝ)) 𝓕.𝒰 (𝓝 t) →
    (𝓕.scale k).Even (fun n => X n ^ m n) (t • 𝓕.deg X) := by
  filter_upwards [slow_pos, eventually_countable_forall.2 fun p : ι × ℕ × ℕ =>
    slow_of_eventually (x.eventually_even p.1 (C := p.2.1 + 1) (ε := 1 / (p.2.2 + 1)) (by positivity) (by positivity))] with k p h m t lim
  refine Over.even_of_tendsto (d := fun n i => m n / k n * 𝓕.deg X i) (x.over.pows m) (fun _ => lim.mul_const _) fun i ε e => ?_
  obtain ⟨C, c⟩ := exists_nat_gt t
  obtain ⟨j, l⟩ := exists_nat_one_div_lt e
  filter_upwards [h (i, C, j), lim.eventually_le_const (c.trans (lt_add_one _))] with n h c
  have q : (0 : ℝ) < k n := by exact_mod_cast p n
  have u := 𝓕.unit_pos n
  rw [𝓕.unit_scale p, show m n / k n * 𝓕.deg X i * (𝓕.unit n * k n) = m n * (𝓕.deg X i * 𝓕.unit n) by field_simp]
  exact (h _ ((div_le_iff₀ q).1 c)).mono (by gcongr) l.le

theorem Rational.slow (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).Even (fun n => X n ^ k n) (𝓕.deg X) := by
  filter_upwards [slow_pos, x.slow_ray] with k p h
  simpa using h k 1 (by simp [(p _).ne'])

theorem deg_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (i) : 𝓕.deg (X * Y) i = 𝓕.deg X i + 𝓕.deg Y i := by
  obtain ⟨k, a, b, c⟩ := (x.slow.and (y.slow.and (x.mul y).slow)).exists
  exact congrFun (c.deg_eq.symm.trans ((a.mul b).congr (.of_forall fun _ => (mul_pow ..).symm)).deg_eq) i

theorem deg_pow (x : 𝓕.Rational X) (m : ℕ) (i) : 𝓕.deg (X ^ m) i = m * 𝓕.deg X i := by
  induction m with
  | zero => simp
  | succ m h => rw [pow_succ, deg_mul (x.pow m) x, h]; push_cast; ring

end
end Maass.Varieties
