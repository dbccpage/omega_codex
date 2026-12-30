import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.PrimeSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic

noncomputable section
namespace AutomorphicGLn.Converse.Narrow
open AutomorphicGLn.Statement MvPolynomial Filter Finset Real Topology

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {K N r r' : ℕ} {β D : ℝ} {a a' : Power k → ℂ}

theorem eventually_mul_le {β : ℝ} (hβ : 0 < β) (c : ℝ) : ∀ᶠ θ in 𝓝[>] 0, θ * c ≤ β :=
  (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hβ).filter_mono nhdsWithin_le_nhds

theorem tendsto_exp_mul (hβ : 0 < β) : Tendsto (fun D => exp (β * D)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ)

theorem eventually_negligible (c a : ℝ) : ∀ᶠ D in atTop, c * exp (a * D) * exp (-2 * D ^ 2) ≤ exp (-D ^ 2) := by
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop c, eventually_ge_atTop 0, eventually_ge_atTop (a + 1)] with D h _ _
  grw [h, ← exp_add, ← exp_add, exp_le_exp]; nlinarith

variable (F K N β D r a) in
structure Seen : Prop where
  orthogonal (ex Y x u) : IsOrthogonal F K ex Y x u → exp (β * D) ≤ Y → x ∈ Set.Icc (β * D) (K * D) →
    len (bin k K ex x) u ≤ 1 → ‖eval a (lin (bin k K ex x) u)‖ ≤ r * exp (-2 * D ^ 2)
  dual (τ) : ∃ Z : Multiset ℂ, Z.card ≤ r ∧ (∀ z ∈ Z, |z.re| ≤ N) ∧ ∀ ex B T ξ g,
    IsDualSum F K ex B (exp (β * D)) T τ ξ g → T ≤ exp (K * D) → ξ ∈ Set.Icc (β * D) (K * D) →
    ‖eval a g - (Z.map fun z => Complex.exp (-z * ξ)).sum‖ ≤ r * exp (-2 * D ^ 2)

theorem seen_zero (r) : Seen F K N r β D 0 := by
  refine ⟨fun _ _ _ _ _ _ _ _ => ?_, fun τ => ⟨0, by simp, by simp, ?_⟩⟩
  · rw [eval_lin]; simp only [Pi.zero_apply, mul_zero, sum_const_zero, norm_zero]; positivity
  · rintro ex B T ξ _ ⟨Y, x, U, -, -, -, -, -, rfl⟩ - -
    rw [eval_lin]; simp only [Pi.zero_apply, mul_zero, sum_const_zero, Multiset.map_zero, Multiset.sum_zero, sub_self, norm_zero]
    positivity

theorem Seen.add (h : Seen F K N r β D a) (h' : Seen F K N r' β D a') : Seen F K N (r + r') β D (a + a') := by
  have e (I u) : eval (a + a') (lin I u) = eval a (lin I u) + eval a' (lin I u) := by simp [mul_add, sum_add_distrib]
  refine ⟨fun ex Y x u p q s t => ?_, fun τ => ?_⟩
  · rw [e, Nat.cast_add, add_mul]
    exact norm_add_le_of_le (h.orthogonal ex Y x u p q s t) (h'.orthogonal ex Y x u p q s t)
  obtain ⟨Z, c, re, h⟩ := h.dual τ
  obtain ⟨Z', c', re', h'⟩ := h'.dual τ
  refine ⟨Z + Z', by rw [Multiset.card_add]; omega, fun z hz => (Multiset.mem_add.1 hz).elim (re z) (re' z),
    fun ex B T ξ g p q s => ?_⟩
  have := norm_add_le_of_le (h ex B T ξ g p q s) (h' ex B T ξ g p q s)
  obtain ⟨Y, x, U, -, -, -, -, -, rfl⟩ := p
  rwa [e, Nat.cast_add, add_mul, Multiset.map_add, Multiset.sum_add, add_sub_add_comm]

theorem seen_shift (hM : HasMeanSquares F) (hβ : 0 < β) (K N : ℕ) : ∀ᶠ D in atTop, ∀ τ ∈ F.small K (exp (β / 2 * D)),
    ∀ s : ℂ, ‖s‖ ≤ exp (β * D) → |s.re| ≤ N → Seen F K N 1 β D (shift (F.seq τ) (1 / 2 + s)) := by
  obtain ⟨A, A1, hA⟩ := hM.len_le K
  have fast := ((isLittleO_pow_exp_pos_mul_atTop 2 hβ).const_mul_left 9).eventuallyLE
  filter_upwards [tendsto_exp_mul (half_pos hβ) |>.eventually hA, fast, eventually_negligible (2 * A) (K + N * K),
    (tendsto_id.const_mul_atTop hβ).eventually_ge_atTop 1] with D hA fast neg (hD : 1 ≤ β * D) τ hτ s hs re
  have mem {Y} (h : exp (β * D) ≤ Y) : τ ∈ F.small K Y := F.small_mono le_rfl ((exp_le_exp.2 (by linarith)).trans h) hτ
  have key {T Y x ξ : ℝ} (ex) (hT : T ≤ exp (K * D)) (hY : exp (β * D) ≤ Y) (hξ : ξ ∈ Set.Icc (β * D) (K * D))
      (hx : ξ ≤ x + 1 / 4) :
      T * len (bin k K ex x) (shift (F.seq τ) (1 / 2)) * (2 * exp (-s.re * ξ - Y / 3)) ≤ (1 : ℕ) * exp (-2 * D ^ 2) := by
    have := len_nonneg (bin k K ex x) (shift (F.seq τ) (1 / 2))
    have e : -s.re * ξ ≤ N * (K * D) := mul_le_mul ((neg_le_abs _).trans re) hξ.2 (by linarith [hξ.1]) N.cast_nonneg
    have fast : 9 * D ^ 2 ≤ exp (β * D) := by simpa using fast
    grw [hT, hA ex x (by rw [log_exp]; linarith [hξ.1]) τ hτ, e, ← hY, ← fast]
    calc _ = 2 * A * exp ((K + N * K) * D) * exp (-2 * D ^ 2) * exp (-D ^ 2) := by
          rw [mul_right_comm, mul_left_comm (exp _), mul_right_comm 2]; simp only [mul_assoc, ← exp_add]; ring_nf
      _ ≤ _ := by grw [neg, ← exp_add]; exact le_of_eq (by push_cast; ring_nf)
  refine ⟨fun ex Y x u h hY hx hu => (h.eval_shift (mem hY) (hs.trans hY)).trans
    (key ex (hu.trans (one_le_exp (by linarith [hx.1, hx.2]))) hY hx (by linarith)), fun τ' => ?_⟩
  classical
  refine ⟨if τ = τ' then {s} else 0, by split_ifs <;> simp, by split_ifs <;> simp [re], ?_⟩
  rintro ex B T ξ _ ⟨Y, x, U, h, hY, hB, hτ', hx, rfl⟩ hT hξ
  convert (h.eval_shift hτ' hx (mem hY) (hs.trans hY)).trans
    (key ex (hB.trans hT) hY hξ (by linarith [hx.2, bin_width_le K])) using 3
  split_ifs <;> simp

theorem seen_small (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : HasMeanSquares F) (hβ : 0 < β) (K : ℕ) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ N : ℕ, ∀ᶠ D in atTop, ∀ l : Multiset (F.Form × ℝ), (l.map fun x => F.rank x.1).sum ≤ K →
      (∀ x ∈ l, F.conductor x.1 ≤ exp (θ * D) ∧ |x.2| ≤ N) →
      Seen F K N (l.map fun x => F.rank x.1).sum β D (l.map fun x => shift (F.seq x.1) (x.2 + 1 / 2)).sum := by
  filter_upwards [eventually_mul_le (half_pos hβ) (2 * K + 1), self_mem_nhdsWithin] with θ hθ (pos : 0 < θ) N
  filter_upwards [seen_shift hM hβ K N, eventually_ge_atTop 0, (tendsto_exp_mul (half_pos hβ)).eventually_ge_atTop (N + 2)]
    with D h hD big l
  induction l using Multiset.induction_on with
  | empty => exact fun _ _ => seen_zero 0
  | cons x l ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.forall_mem_cons]
    rintro le ⟨⟨hc, ha⟩, hl⟩
    refine Seen.add ?_ (ih (by omega) hl)
    obtain ⟨τ, t, nor, rank, e, ht, cond⟩ := P.exists_normalised x.1
    have four := P.four_le_conductor x.1
    have pow {j : ℕ} (hj : j ≤ 2 * K + 1) : F.conductor x.1 ^ j ≤ exp (β / 2 * D) := by
      have : (j : ℝ) ≤ 2 * K + 1 := mod_cast hj
      refine (pow_le_pow_left₀ (by linarith) hc j).trans ?_
      grw [← exp_nat_mul, this, ← hθ, exp_le_exp]; linarith
    have := h τ ⟨nor, by omega, cond.trans (pow (by omega))⟩ (x.2 + t * Complex.I) (by
      have := pow (j := 1) (by omega)
      rw [pow_one] at this
      grw [norm_add_le, show exp (β * D) = exp (β / 2 * D) * exp (β / 2 * D) by rw [← exp_add]; ring_nf]
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, norm_eq_abs]
      nlinarith [N.cast_nonneg (α := ℝ)]) (by simpa)
    convert this.add (seen_zero (F.rank x.1 - 1)) using 1
    · have := P.rank_pos x.1; omega
    · rw [e, shift_shift, add_zero]; ring_nf

end AutomorphicGLn.Converse.Narrow
