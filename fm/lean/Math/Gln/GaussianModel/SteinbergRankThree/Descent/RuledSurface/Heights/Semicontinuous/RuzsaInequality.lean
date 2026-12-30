import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

open Finset in
theorem Ruzsa.exists_weights {d : ℝ} (d0 : 0 < d) (n : ℕ) : ∃ (s : Finset (Option ℕ)) (c Λ : _ → ℝ), 0 ≤ c ∧ 0 ≤ Λ ∧
    (∀ u ≥ 0, ∑ a ∈ s, c a * min (u ^ 2) (Λ a) ≤ u) ∧ ∀ f, f 0 = 0 → radius f d 0 n = d + ∑ a ∈ s, c a * f (Λ a) := by
  let w (i : ℕ) := ((2 * i + 1) * d)⁻¹
  have abel (f : ℝ → ℝ) (z : f 0 = 0) : ∑ a ∈ insertNone (range n), a.elim (w n) (fun i => w i - w (i + 1)) * f ((a.elim n (· + 1) * d) ^ 2) =
      ∑ i ∈ range n, (f (((i + 1) * d) ^ 2) - f ((i * d) ^ 2)) / ((2 * i + 1) * d) := by
    simp only [sum_insertNone, Option.elim, w]
    induction n with
    | zero => simp [z]
    | succ n i => rw [sum_range_succ, sum_range_succ, ← i]; push_cast; ring
  refine ⟨_, _, _, ?_, ?_, fun s s0 => ?_, fun f z => Eq.trans (by simp [radius]) (congrArg _ (abel f z).symm)⟩
  · rintro (_ | i) <;> simp only [Option.elim, w, Pi.zero_apply, sub_nonneg]
    · positivity
    · gcongr; simp
  · exact fun _ => sq_nonneg _
  rw [abel (min (s ^ 2)) (min_eq_right (sq_nonneg s))]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub (fun i : ℕ => min s (i * d)) n).trans_le (by simp [s0.le]))
  have z : 0 ≤ i * d := by positivity
  rw [div_le_iff₀ (by positivity), Nat.cast_succ, add_one_mul, add_one_mul, mul_assoc 2]
  generalize i * d = x at z
  have sq {y : ℝ} (h : 0 ≤ y) : min (s ^ 2) (y ^ 2) = min s y ^ 2 := (pow_left_monotoneOn.map_min s0 h).symm
  rw [sq z, sq (by positivity)]
  obtain h | h := le_total s x
  · simp [h, le_add_of_le_of_nonneg h d0.le]
  rw [min_eq_right h]
  nlinarith [min_le_right s (x + d), le_min h (le_add_of_nonneg_right d0.le)]

theorem Ruzsa.radius_eq (f d ε n) : radius f d ε n = radius f d 0 n + ε * (radius 0 d 1 n - d) := by
  induction n with
  | zero => simp [radius]; ring
  | succ n i => simp only [radius, Finset.sum_range_succ, Pi.zero_apply] at i ⊢; linear_combination i

namespace Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {H : V.Cl} {X : Sys Ω} {η r v δ : ℝ}

variable (V) in
def Attains (δ : ℝ) (X : Sys Ω) (v : ℝ) (p : Sys Ω × ℝ) : Prop := 1 - δ ≤ (p.1 * X).hull V.const (p.2 * v) / (p.2 * v)

variable (sharp : V.IsSharp) (t : ∀ η > (0 : ℝ), Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)))
include sharp t

theorem IsSharp.sum_hull_le_of_lt (x : V.Finite X) (n : 0 < η) (v0 : 0 < v) (r0 : 0 < r) {α : Type} {s : Finset α} {c Λ : α → ℝ} (c0 : 0 ≤ c) (l : 0 ≤ Λ)
    (root : ∀ u ≥ 0, ∑ a ∈ s, c a * min (u ^ 2) (Λ a) ≤ u) (lt : (η • H + V.cls X) ⬝ (η • H + V.cls X) < r ^ 2 * v) :
    ∀ᶠ p in V.pads η, ∑ a ∈ s, c a * ((p.1 * X).hull V.const (p.2 * v * Λ a) / (p.2 * v)) ≤ r := by
  obtain ⟨ρ, ρ0, rfl⟩ : ∃ ρ > 0, ρ ^ 2 = v := ⟨_, Real.sqrt_pos.2 v0, Real.sq_sqrt v0.le⟩
  rw [← mul_pow, ← Real.sqrt_lt' (mul_pos r0 ρ0)] at lt
  obtain ⟨b, lo, hi⟩ := exists_between lt
  obtain ⟨_, width⟩ := V.pad_width
  filter_upwards [sharp.sum_hull_le x n (sub_pos.2 hi) (s := s) (c := fun a => c a / ρ) (Λ := fun a => ρ ^ 2 * Λ a) (fun a _ => div_nonneg (c0 a) ρ0.le)
    (fun a _ => mul_nonneg (sq_nonneg _) (l a)) fun u u0 => by
      refine ((le_div_iff₀ ρ0).1 (root (√u / ρ) (by positivity))).trans_eq' ?_
      rw [Finset.sum_mul, div_pow, Real.sq_sqrt u0]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [← mul_div_cancel₀ u v0.ne', ← mul_min_of_nonneg _ _ v0.le]
      field,
    width η n, (((continuous_id.hodgeDot continuous_id).sqrt.tendsto _).comp ((t η n).add_const _)).eventually_le_const lo] with p h ⟨w, _⟩ k
  dsimp only [Function.comp, id] at k
  grw [cls_mul (.of_width w) x, k, add_sub_cancel, ← div_le_iff₀ ρ0, Finset.sum_div] at h
  exact h.trans_eq' (Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; field)

theorem IsSharp.exists_ruzsa (r0 : 0 < r) (r1 : r < 1) : ∃ δ > 0, ∀ {X Y F Z : Sys Ω} {κ m θ c : ℝ}, X.Over V.const ⊤ → V.Finite Y → F.Over V.const ⊤ →
    V.Finite Z → 0 < κ → 0 < m → 0 < θ → 0 < c → Sys.Covers V.const δ Y X → 1 - δ ≤ X.hull V.const κ / κ →
      (X * F).hull V.const (2 * (κ * m)) ≤ (X * F).hull V.const (κ * m) + δ * (κ * m) → (∃ᶠ q in V.pads θ, V.Attains δ (F * Z) c q) →
        r ^ 2 * (c / m) ≤ (θ • H + V.cls (Y * Z)) ⬝ (θ • H + V.cls (Y * Z)) := by
  obtain ⟨d, d0, rfl⟩ : ∃ d > 0, 1 - 4 * d = r := ⟨(1 - r) / 4, by linarith, by ring⟩
  obtain ⟨n, long⟩ := exists_nat_one_div_lt (mul_pos d0 d0)
  rw [← div_lt_iff₀ d0, div_div] at long
  obtain ⟨s, w, Λ, w0, l, root, eq⟩ := Ruzsa.exists_weights d0 n
  obtain ⟨δ, δ0, δ1, small⟩ := ((eventually_le_nhds d0).and (((continuous_mul_const (∑ a ∈ s, w a * Λ a + (Ruzsa.radius 0 d 1 n - d))).tendsto 0).eventually_le_const
    (u := d) (by simpa))).exists_gt
  refine ⟨δ, δ0, fun {X Y F Z κ m θ c} x y f z κ0 m0 θ0 c0 cov lo hi full => not_lt.1 fun bad => ?_⟩
  obtain ⟨q, full, ⟨o, q0⟩, sum⟩ := (full.and_eventually ((V.pad_over θ0).and (sharp.sum_hull_le_of_lt t (y.mul z) θ0 (by positivity) r0 w0 l root bad))).exists
  have k0 : 0 < q.2 * (c / m) := by positivity
  have h := Ruzsa.hull_le_radius V.polarised_const_rich x f (o.mul z.over).top κ0 k0 m0 δ0.le hi
    (by rwa [mul_assoc q.2, div_mul_cancel₀ _ m0.ne', mul_assoc q.1, mul_comm Z, ← le_div_iff₀' (by positivity)]) one_pos d0 n
  generalize q.2 * (c / m) = u at *
  have k : Ruzsa.radius (fun t => (q.1 * Z * X).hull V.const (u * t) / u) d δ n ≤ 1 - 2 * d := by
    have : ∑ a ∈ s, w a * ((q.1 * Z * X).hull V.const (u * Λ a) / u) ≤ ∑ a ∈ s, (w a * ((q.1 * (Y * Z)).hull V.const (u * Λ a) / u) + δ * (w a * Λ a)) :=
      Finset.sum_le_sum fun a _ => by
        have : 0 ≤ w a := w0 a
        grw [mul_assoc q.1, mul_comm Z, ((cov.mul_right z.over).mul_left o).hull_le (mul_nonneg k0.le (l a))]
        exact le_of_eq (by field)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [Ruzsa.radius_eq, eq _ (by simp)]
    linarith
  have : 0 < 1 - 2 * d := by linarith
  grw [k, long, one_pow, mul_one] at h
  linarith [mul_pos d0 d0]

open Family in
theorem IsSharp.exists_ruzsa_vol (r0 : 0 < r) (r1 : r < 1) : ∃ δ > 0, ∀ {𝓕 : Family V} {X Y F : ℕ → Sys Ω}, 𝓕.Rational X → (∀ᶠ n in 𝓕.𝒰, V.Finite (Y n)) →
    𝓕.Rational F → 0 < 𝓕.vol X → 𝓕.Covers Y X → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in 𝓕.𝒰, ∀ {Z θ c}, V.Finite Z → 0 < θ → 0 < c →
      (∀ k : ℕ, 0 < k → ∃ᶠ q in V.pads (θ * k), V.Attains δ ((F n * Z) ^ k) (k ^ 2 * c) q) →
        letI ξ := (θ + η * 𝓕.unit n) • H + V.cls (Y n) + V.cls Z; r ^ 2 * c * 𝓕.vol X / 𝓕.vol (X * F) ≤ ξ ⬝ ξ := by
  obtain ⟨δ, d, ruzsa⟩ := sharp.exists_ruzsa t r0 r1
  refine ⟨δ, d, fun {𝓕 X Y F} x y f a0 cov => ?_⟩
  have b0 := a0.trans_le ((covers_mul x.over f.over).vol_le (x.mul f) x.over)
  obtain ⟨k, k0, cov, ⟨px, ea⟩, pf, eb⟩ := (slow_pos.and ((cov.slow (y.mono fun _ y => y.over) x.over).and (x.slow_pure.and (x.mul f).slow_pure))).exists
  generalize 𝓕.vol X = a, 𝓕.vol (X * F) = b at *
  have lo := (tendsto_term px.rational.over.sourced a0.le).eventually_const_le (u := (1 - δ) * a)
    (by rw [px.hull_eq a0.le, ea, min_self]; linarith [mul_pos d a0])
  have b2 := (mul_pos two_pos b0).le
  have hi := ((tendsto_term pf.rational.over.sourced b2).sub (tendsto_term pf.rational.over.sourced b0.le)).eventually_le_const (u := δ * b)
    (by grw [pf.hull_eq b0.le, pf.hull_eq b2, eb, min_self, min_le_left, sub_self]; positivity)
  filter_upwards [(𝓕.scale k).eventually_iff_eventually_pads.1 (lo.and hi), self_mem_nhdsWithin] with η h (η0 : 0 < η)
  filter_upwards [h, x.over, y, f.over, cov δ d] with n h x y f cov Z θ c z θ0 c0 full
  simp only [term, 𝓕.unit_scale k0, Pi.mul_apply, mul_pow (X n), ← mul_assoc _ (X n ^ _)] at h
  replace k0 := k0 n
  generalize k n = j at *
  have := 𝓕.unit_pos n
  have w0 : 0 < η * (𝓕.unit n * j) := by positivity
  have := V.pads_neBot w0
  obtain ⟨_, width⟩ := V.pad_width
  have lim := (((t _ w0).add_const (V.cls (Y n ^ j))).add_const (V.cls (Z ^ j))).const_add ((θ * j) • H)
  rw [show (θ * j) • H + _ = (j : ℝ) • ((θ + η * 𝓕.unit n) • H + V.cls (Y n) + V.cls Z) from ?_] at lim
  swap; · rw [cls_pow y, cls_pow z]; module
  have le := ge_of_tendsto (b := r ^ 2 * (j ^ 2 * c / (b / a))) (((continuous_id.hodgeDot continuous_id).tendsto _).comp lim) (by
    filter_upwards [h, width _ w0] with p ⟨lo, hi⟩ ⟨w, p0⟩
    replace w : V.Finite p.1 := .of_width w
    rw [Function.comp, ← cls_mul w (y.pow j), ← cls_mul (w.mul (y.pow j)) (z.pow j)]
    have κ0 : 0 < p.2 * (𝓕.unit n * j) ^ 2 := by positivity
    generalize p.2 * (𝓕.unit n * j) ^ 2 = κ at lo hi κ0
    refine ruzsa (w.over.mul (x.pow j)).top (w.mul (y.pow j)) (f.pow j).top (z.pow j) (mul_pos κ0 a0) (div_pos b0 a0) (by positivity) (by positivity)
      (cov.mul_left w.over) (by rwa [← div_div, le_div_iff₀ a0]) ?_ (mul_pow (F n) Z j ▸ full j k0)
    rw [mul_assoc κ, mul_div_cancel₀ _ a0.ne', mul_left_comm 2]
    rw [← sub_div, div_le_iff₀ κ0] at hi
    linarith)
  rw [id, smul_dot, dot_smul] at le
  linear_combination (norm := (apply le_of_eq; field)) le / (j : ℝ) ^ 2

end Variety
end SteinbergRankThree.Hodge
