import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PoincareSeriesNumerator.PS
open Filter Topology

variable {G A : Type} [Group G] (X : Set A) (a : G → A → A) (j : G → A → ℂ) (μ t : A → ℝ)
structure Num : Prop where
  mem : ∀ γ, ∀ x ∈ X, a γ x ∈ X
  one : ∀ x ∈ X, a 1 x = x
  mul : ∀ γ δ, ∀ x ∈ X, a (γ * δ) x = a γ (a δ x) ∧ j (γ * δ) x = j γ (a δ x) * j δ x
  uni : ∀ γ, ∀ x ∈ X, ‖j γ x‖ * μ (a γ x) = μ x
  pos : ∀ x ∈ X, 0 < μ x ∧ 1 ≤ t x
  dec : ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ x ∈ X, μ x ^ n * t x ≤ C
  sum : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ
def nt (k : ℕ) (h : A → ℂ) (γ : G) (x : A) : ℂ := h (a γ x) / j γ x ^ k
def ns (k : ℕ) (h : A → ℂ) (x : A) : ℂ := ∑' γ, nt a j k h γ x

variable {X a j μ t} (K : Num X a j μ t) {h : A → ℂ} {x : A}
include K
theorem Num.automorphyFactor_ne_zero₂ (γ : G) (hx : x ∈ X) : j γ x ≠ 0 := fun e =>
  (K.pos x hx).1.ne' (by rw [← K.uni γ x hx, e, norm_zero, zero_mul])
theorem Num.norm (k : ℕ) (γ : G) (hx : x ∈ X) : ‖nt a j k h γ x‖ * μ x ^ k = ‖h (a γ x)‖ * μ (a γ x) ^ k := by
  rw [nt, norm_div, norm_pow, ← K.uni γ x hx, mul_pow, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (K.automorphyFactor_ne_zero₂ γ hx)))]
theorem Num.law (k : ℕ) (δ : G) (hx : x ∈ X) : ns a j k h (a δ x) = j δ x ^ k * ns a j k h x := by
  rw [ns, ns, ← tsum_mul_left, ← (Equiv.mulRight δ).tsum_eq fun γ => j δ x ^ k * nt a j k h γ x]
  refine tsum_congr fun γ => ?_
  rw [Equiv.coe_mulRight, nt, nt, (K.mul γ δ x hx).1, (K.mul γ δ x hx).2, mul_pow, ← mul_div_assoc, mul_comm,
    mul_div_mul_right _ _ (pow_ne_zero _ (K.automorphyFactor_ne_zero₂ δ hx))]
theorem Num.fin (hx : x ∈ X) : {γ | μ x ≤ μ (a γ x)}.Finite := by
  obtain ⟨C, n, -, hC⟩ := K.dec
  obtain ⟨c, u, hu, h1⟩ := K.sum
  obtain ⟨p, q⟩ := K.pos x hx
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) (hC x hx)
  refine Set.Finite.subset (hu.tendsto_cofinite_zero.eventually_lt_const
    (show 0 < (t x * (C / μ x ^ n))⁻¹ ^ c by positivity)) fun γ hγ hh => hh.not_ge (le_trans ?_ (h1 γ x hx))
  have m := K.mem γ x hx
  have r := (K.pos _ m).2
  have : t (a γ x) ≤ C / μ x ^ n := (le_div_iff₀' (by positivity)).2
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le hγ n) (by positivity)).trans (hC _ m))
  gcongr
variable (hh : ∃ (D : ℝ) (p : ℕ), ∀ y ∈ X, ‖h y‖ ≤ D * t y ^ p)
include hh
theorem Num.small (q : ℕ) : ∀ᶠ k in atTop, ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ q := by
  obtain ⟨C, n, n0, hC⟩ := K.dec
  obtain ⟨D, p, hD⟩ := hh
  filter_upwards [eventually_ge_atTop (n * (p + q))] with k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨|D| * |C| ^ (p + q) * max 1 C ^ r, by positivity, fun y hy => ?_⟩
  obtain ⟨b1, b2⟩ := K.pos y hy
  have b3 : μ y ≤ max 1 C := (le_total (μ y) 1).elim (fun u => le_max_of_le_left u) fun u => le_max_of_le_right
    (((le_self_pow₀ u n0.ne').trans (le_mul_of_one_le_right (by positivity) b2)).trans (hC y hy))
  have b4 := (hC y hy).trans (le_abs_self C)
  have b5 := (hD y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ |D| * t y ^ p * μ y ^ (n * (p + q) + r) * t y ^ q := by gcongr
    _ = |D| * (μ y ^ n * t y) ^ (p + q) * μ y ^ r := by ring
    _ ≤ _ := by gcongr
theorem Num.maj : ∀ᶠ k in atTop, ∀ R : ℝ, ∃ u : G → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ X, t y ≤ R →
    ‖nt a j k h γ y‖ * μ y ^ k ≤ u γ := by
  obtain ⟨c, u, hu, h1⟩ := K.sum
  filter_upwards [K.small hh c] with k ⟨D, D0, hD⟩ R
  refine ⟨_, (hu.mul_left (R ^ c)).mul_left D, fun γ y hy r => ?_⟩
  have b1 := (K.pos y hy).2
  have b2 := (K.pos _ (K.mem γ y hy)).2
  rw [K.norm k γ hy]
  refine (hD _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (mul_le_mul
    (pow_le_pow_left₀ (by positivity) r c) (h1 γ y hy) (by positivity) (pow_nonneg (by linarith) c))) D0)
  rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]
theorem Num.bdd : ∀ᶠ k in atTop, ∃ B : ℝ, ∀ y ∈ X, ‖ns a j k h y‖ * μ y ^ k ≤ B := by
  obtain ⟨c, u, hu, h1⟩ := K.sum
  filter_upwards [K.small hh (2 * c)] with k ⟨D, D0, hD⟩
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have bb : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖nt a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le bb ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) D0)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, nt a j k h γ (a δ x) = _ from K.law k δ hx, norm_mul, norm_pow] at h3
  rw [← K.uni δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem Num.ne (hx : x ∈ X) (h0 : h x ≠ 0) (hz : ∀ γ, μ x ≤ μ (a γ x) → a γ x ≠ x → h (a γ x) = 0) :
    ∃ᶠ k in atTop, ns a j k h x ≠ 0 := by
  classical
  let S : Subgroup G := ⟨⟨⟨{γ | a γ x = x}, fun {γ δ} u v => (K.mul γ δ x hx).1.trans ((congrArg _ v).trans u)⟩,
    K.one x hx⟩, fun {γ} u => (congrArg _ u.symm).trans (((K.mul γ⁻¹ γ x hx).1.symm.trans
      (by rw [inv_mul_cancel])).trans (K.one x hx))⟩
  have hf : {γ | a γ x = x}.Finite := (K.fin hx).subset fun γ u => (congrArg μ u).ge
  have : Finite S := hf.to_subtype
  let χ : S →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ x) (K.automorphyFactor_ne_zero₂ _ hx)) fun γ δ =>
    Units.ext ((K.mul γ δ x hx).2.trans (by rw [show a δ x = x from δ.2]; rfl))
  have e0 : 0 < Nat.card S := Nat.card_pos
  have he : ∀ γ, a γ x = x → j γ x ^ Nat.card S = 1 := fun γ u => (Units.val_pow_eq_pow_val (χ ⟨γ, u⟩) _).symm.trans
    (congrArg Units.val ((map_pow χ ⟨γ, u⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ))))
  generalize Nat.card S = e at e0 he
  have p := (K.pos x hx).1
  have nm : ∀ k γ, ‖nt a j k h γ x‖ = ‖h (a γ x)‖ * (μ (a γ x) / μ x) ^ k := fun k γ => by
    rw [div_pow, ← mul_div_assoc, ← K.norm k γ hx, mul_div_cancel_right₀ _ (by positivity)]
  have q := fun γ => (div_pos (K.pos _ (K.mem γ x hx)).1 p).le
  obtain ⟨k, hk⟩ := (K.maj hh).exists
  obtain ⟨u, hu, h1⟩ := hk (t x)
  have l : Tendsto (fun m => ns a j (e * m) h x) atTop (𝓝 (∑' γ : G, if a γ x = x then h x else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (hu.div_const (μ x ^ k)) (fun γ => ?_) ((eventually_ge_atTop k).mono
      fun m hm γ => le_trans ?_ ((le_div_iff₀ (by positivity)).2 (h1 γ x hx le_rfl)))
    · split_ifs with b
      · exact tendsto_const_nhds.congr fun m => by rw [nt, b, pow_mul, he γ b, one_pow, div_one]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [nm, pow_mul]
      rcases le_or_gt (μ x) (μ (a γ x)) with c | c
      · simp [hz γ c b]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (q γ) e)
          (pow_lt_one₀ (q γ) ((div_lt_one p).2 c) e0.ne')).const_mul ‖h (a γ x)‖
    · rw [nm, nm]
      rcases le_or_gt (μ (a γ x)) (μ x) with c | c
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (q γ) ((div_le_one p).2 c)
          (hm.trans (Nat.le_mul_of_pos_left m e0))) (norm_nonneg _)
      · simp [hz γ c.le fun b => c.ne' (congrArg μ b)]
  refine (tendsto_id.const_mul_atTop' e0).frequently (l.eventually_ne ?_).frequently
  rw [tsum_eq_sum (s := hf.toFinset) fun γ u => if_neg fun b : a γ x = x => u (hf.mem_toFinset.2 b),
    Finset.sum_congr rfl fun γ u => if_pos (show a γ x = x from hf.mem_toFinset.1 u), Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (K.one x hx)))) h0

end PoincareSeriesNumerator.PS
