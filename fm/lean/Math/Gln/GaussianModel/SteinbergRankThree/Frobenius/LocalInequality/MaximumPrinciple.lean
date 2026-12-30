import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.ConstantWeightLattices

namespace SteinbergRankThree.Frobenius.CalculusWithRadius
open Filter Topology Unif

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H ξ : C} (𝒦 : CalculusWithRadius ϖ M H)
  {R : Multiset ϖ.group} {Z : M} {r s a e : ℝ}

def values : Set (C × ℝ) := {x | ∃ Z, Stable ϖ.K Z ∧ ∃ s > (0 : ℝ), s • 𝒦.cls Z = x.1 ∧ x.2 ≤ s * 𝒦.τ Z}

theorem exists_margin : ∃ X Y w a b, 𝒦.Pair X Y w ∧ a < b ∧ (∀ k ∈ ϖ.B, w k ≤ a) ∧ ∀ k ∈ ϖ.K, k ∉ ϖ.B → b ≤ w k := by
  obtain ⟨X, Y, w, g, pair, n⟩ := 𝒦.exists_moved
  obtain ⟨T, a, b, h⟩ := (𝒦.pair_weight pair).exists_margin n
  exact ⟨_, _, _, a, b, 𝒦.pair_ap pair T, h⟩

theorem pair_pow {X Y w} (h : 𝒦.Pair X Y w) (n : ℕ) : 𝒦.Pair (X ^ n) (Y ^ n) fun k => n * w k := by
  induction n with
  | zero => simp; exact 𝒦.pair_refl 1
  | succ n ih => simpa [Pi.add_def, pow_succ, add_mul] using 𝒦.pair_mul ih h

variable {𝒦}

theorem smul_mem_values {x} (h : x ∈ closure 𝒦.values) (p : 0 < s) : s • x ∈ closure 𝒦.values :=
  map_mem_closure (continuous_const_smul s) h fun _ ⟨Z, z, t, q, a, b⟩ =>
    ⟨Z, z, s * t, by positivity, by simp [mul_smul, a], by simpa [mul_assoc, p]⟩

theorem mem_closure_values (h : ∀ e > (0 : ℝ), ∃ ζ ∈ Set.Icc ξ (ξ + e • H), (ζ, r - e) ∈ 𝒦.values) : (ξ, r) ∈ closure 𝒦.values := by
  choose! ζ a b using h
  obtain ⟨c, n⟩ := 𝒦.normal
  have t : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (b := 𝓝[>] 0) (.prodMk_nhds ?_ (by simpa using t.const_sub r)) (eventually_mem_nhdsWithin.mono b)
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun e p =>
    n _ e (sub_nonneg.2 (a e p).1) (le_of_lt p) (sub_le_iff_le_add'.2 (a e p).2)) (by simpa using t.const_mul c))

theorem mean_mem_values (lists : Lists ϖ.K ϖ.B (1 ::ₘ R)) (fixed : ∀ k ∈ ϖ.K, 𝒦.act k ξ = ξ) (p : 0 < a)
    (c : 𝒦.cls Z ∈ Set.Icc (a • ξ) (a • (ξ + e • H))) (ball : ∀ k ∈ ϖ.B, a * (r - e) ≤ 𝒦.τ (k • Z)) (all : ∀ k ∈ ϖ.K, a * (s - e) ≤ 𝒦.τ (k • Z)) :
    ∃ ζ ∈ Set.Icc ξ (ξ + e • H), (ζ, (r + R.card * s) / (R.card + 1) - e) ∈ 𝒦.values := by
  obtain ⟨T, m, t⟩ := 𝒦.exists_stable B_le Z
  let n := (R.card + 1) * ((T.card + 1) * a)
  have n0 : 0 < n := by positivity
  have eq {ξ} (f : ∀ k ∈ ϖ.K, 𝒦.act k ξ = ξ) : ξ = n⁻¹ • 𝒦.acts (1 ::ₘ R) (𝒦.acts (1 ::ₘ T) (a • ξ)) := by
    simp only [map_smul, 𝒦.acts_eq fun g i => f g (B_le (m g i)), 𝒦.acts_eq fun g i => f g (lists.mem g i), Multiset.card_cons, n]
    match_scalars; field_simp
  refine ⟨_, ⟨(eq fixed).trans_le ?_, le_of_le_of_eq ?_ (eq fun k i => by simp [fixed k i, scale_of_mem i]).symm⟩, _, t.ap fun _ => lists.fixes, n⁻¹, by positivity, rfl, ?_⟩
  · simp only [𝒦.cls_ap]; gcongr n⁻¹ • ?_; exact 𝒦.acts_mono _ (𝒦.acts_mono _ c.1)
  · simp only [𝒦.cls_ap]; gcongr n⁻¹ • ?_; exact 𝒦.acts_mono _ (𝒦.acts_mono _ c.2)
  have x := 𝒦.radius.le_ap (k := 1) fun g i => ball _ (mul_mem (one_mem _) (m g i))
  have y := 𝒦.radius.le_ap (k := 1) (T := R) fun k j => 𝒦.radius.le_ap fun g i =>
    all _ (mul_mem (mul_mem (one_mem _) (lists.mem k (Multiset.mem_cons_of_mem j))) (B_le (m g i)))
  rw [one_smul] at y
  grw [ap_cons (T := R), ← 𝒦.radius.concave, ← x, ← y]
  apply le_of_eq; simp only [Multiset.card_cons, n]; push_cast; field_simp; ring

theorem Attains.glue (h : 𝒦.Attains Z r) (lists : Lists ϖ.K ϖ.B (1 ::ₘ R)) (z : Stable ϖ.K Z) (l : s ≤ r) (l' : s ≤ 𝒦.τ Z) :
    (𝒦.cls Z, (r + R.card * s) / (R.card + 1)) ∈ closure 𝒦.values := mem_closure_values fun e e0 => by
  obtain ⟨X, Y, w₁, a, b, margin, gap, low, high⟩ := 𝒦.exists_margin
  obtain ⟨c, c0, size⟩ := 𝒦.exists_le (𝒦.cls X)
  obtain ⟨N, big⟩ := exists_nat_gt (2 * c / e)
  have N0 : (0 : ℝ) < N := lt_trans (by positivity) big
  rw [div_lt_iff₀ e0] at big
  have gap := sub_pos.2 gap
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε > 0, ε ≤ e / 2 ∧ ε ≤ (b - a) / 3 / N := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ N0] at ε2
  obtain ⟨n, n0, h⟩ := h ε ε0
  have n0 : (0 : ℝ) < n := mod_cast n0
  obtain ⟨P, Z', w, u, small, pair, flat, t⟩ := h.pow N
  have tol : 0 < N * n * e / 2 := by positivity
  obtain ⟨_, -, x⟩ := 𝒦.radius.eventually_enters (Z' * Y ^ n) tol
  obtain ⟨_, -, y⟩ := 𝒦.radius.eventually_enters (P * (Z ^ n) ^ N * X ^ n) tol
  obtain ⟨δ, d, x, y⟩ := (eventually_mem_nhdsWithin.and (x.and y)).exists
  obtain ⟨m, ⟨G, cls, g⟩, m0, x, y⟩ := ((𝒦.glue (𝒦.pair_mul pair (𝒦.pair_pow margin n)) (a := u + N * (n * ε) + n * a) (b := u - N * (n * ε) + n * b)
    (by nlinarith) d).and ((eventually_gt_atTop 0).and (x.and y))).exists
  have err : N * (n * ε) ≤ N * n * e / 2 := by grw [ε1]; exact le_of_eq (by ring)
  have ball (k) (i : k ∈ ϖ.B) : m * (N * n) * (r - e) ≤ 𝒦.τ (k • G) := by
    have := abs_le.1 (flat k (B_le i))
    grw [← x k (B_le i) _ (fun Z _ => (g k (B_le i)).1 (by simp at this ⊢; nlinarith [low k i]) Z), mul_assoc, smul_mul', ← 𝒦.radius.le_mul, ← t k i]
    gcongr _ * ?_; linarith
  refine mean_mem_values lists (fun k i => by rw [← 𝒦.cls_smul, z k i]) (by positivity) ?_ ball fun k i => ?_
  · rw [cls, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [𝒦.cls_mul, 𝒦.cls_pow, mul_smul (m : ℝ)]
    constructor <;> gcongr (m : ℝ) • ?_
    · grw [← 𝒦.nonneg P, ← 𝒦.nonneg X]; simp [mul_smul]
    · grw [small, size]
      rw [← sub_nonneg]
      convert smul_nonneg (a := N * n * e - N * (n * ε) - n * c) (by nlinarith) 𝒦.H_nonneg using 1; module
  by_cases j : k ∈ ϖ.B
  · grw [l]; exact ball k j
  have := abs_le.1 (flat k i)
  grw [← y k i _ (fun Z _ => (g k i).2 (by simp at this ⊢; nlinarith [high k i j]) Z), mul_assoc, smul_mul', ← 𝒦.radius.le_mul, mul_comm P, smul_mul', ← 𝒦.radius.le_mul,
    (z.pow n).pow N k i, ← 𝒦.radius.pow, ← 𝒦.radius.pow, ← l']
  gcongr _ * ?_; linarith

end SteinbergRankThree.Frobenius.CalculusWithRadius
