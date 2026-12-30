import Gln.GaussianModel.SteinbergRankThree.Frobenius.LimitOverPrimes

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {l : Filter (Prime W)}

theorem hasReductions_of_big (h : ∀ ε > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ X : Fin 4 → Sys 𝓕.Fn, (∀ j, 𝒞.Good (X j)) → (∀ j, 0 < 𝒞.V.cls (X j) ⬝ 𝒞.V.cls (X j)) →
    ∃ (n : Fin 4 → ℕ) (Q : Fin 4 → Sys 𝓕.Fn), (∀ j, 0 < n j ∧ 𝒞.Good (Q j) ∧ 𝒞.V.cls (Q j) ≤ (2 * δ * n j) • 𝒞.H) ∧ ∀ᶠ x in l, ∃ R : Reduction 𝒞 x ε,
      ∀ j (Y : LocalActionSystems 𝒞 x), Y.1 = X j ^ n j * Q j → n j * (√(𝒞.V.cls (X j) ⬝ 𝒞.V.cls (X j)) - δ) ≤ R.ρ (R.plain Y)) : HasReductions 𝒞 l := by
  intro ε e X good
  obtain ⟨δ, h, d, small⟩ := ((h ε e).and (Ioo_mem_nhdsGT (show 0 < ε / 9 by positivity))).exists
  obtain ⟨T, t, big⟩ : ∃ T, 𝒞.Good T ∧ 0 < 𝒞.V.cls T ⬝ 𝒞.V.cls T := by
    obtain ⟨_, ⟨p, -⟩, T, t, c, -, rfl⟩ := mem_closure_iff_nhds.1 𝒞.nef _ (eventually_timelike 𝒞.timelike)
    exact ⟨T, t, (cls_dot_nonneg T T).lt_of_ne' fun z => by simp [z] at p⟩
  have H : 0 ≤ 𝒞.H := 𝒞.timelike.nonneg
  obtain ⟨C, norm⟩ := exists_le_norm_smul 𝒞.timelike
  obtain ⟨a, a0, far⟩ := ((eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.const_mul_atTop d).eventually_ge_atTop (C * ‖𝒞.V.cls T‖))).exists
  have a1 : (1 : ℝ) ≤ a := mod_cast a0
  have vol (j) : (a * √(𝒞.V.cls (X j) ⬝ 𝒞.V.cls (X j))) ^ 2 < 𝒞.V.cls (X j ^ a * T) ⬝ 𝒞.V.cls (X j ^ a * T) := by
    simp only [mul_pow, Real.sq_sqrt (cls_dot_nonneg ..), cls_mul ((good j).finite.pow a) t.finite, cls_pow (good j).finite, add_dot, dot_add, smul_dot, dot_smul]
    nlinarith [cls_dot_nonneg (V := 𝒞.V) (X j) T, cls_dot_nonneg (V := 𝒞.V) T (X j)]
  have good' (j) := 𝒞.good.mul_mem (𝒞.good.pow_mem (good j) a) t
  obtain ⟨n, Q, pads, h⟩ := h _ good' fun j => (sq_nonneg _).trans_lt (vol j)
  choose n0 pad le using pads
  choose q eq using fun j => Finset.dvd_prod_of_mem n (Finset.mem_univ j)
  have m0 := Finset.prod_pos (s := .univ) fun j _ => n0 j
  generalize ∏ j, n j = m at eq m0
  have rest (s) := 𝒞.good.prod_mem (t := s) fun j _ => 𝒞.good.pow_mem (pad j) (q j)
  refine ⟨a * m, by positivity, _, 𝒞.good.mul_mem (𝒞.good.pow_mem t m) (rest .univ), ?_, h.mono fun x ⟨R, low⟩ => ⟨R, fun j Y y => ?_⟩⟩
  · have each (j) : 𝒞.V.cls (Q j ^ q j) ≤ (2 * δ * m) • 𝒞.H := by rw [cls_pow (pad j).finite, eq j]; grw [le j]; push_cast; exact le_of_eq (by module)
    rw [cls_mul (t.finite.pow m) (Functions.Classes.Good.finite (rest _)), cls_pow t.finite, cls_prod fun j _ => (pad j).finite.pow _]
    grw [Finset.sum_le_sum fun j _ => each j, norm (𝒞.V.cls T), far]
    refine le_of_eq_of_le (b := (δ * m * (a + 8)) • 𝒞.H) (by simp only [Fin.sum_univ_four]; module) (smul_le_smul_of_nonneg_right ?_ H)
    grw [small, show (a + 8 : ℝ) ≤ 9 * a by linarith]; push_cast; linarith
  obtain ⟨V, v⟩ : ∃ V : LocalActionSystems 𝒞 x, V.1 = (X j ^ a * T) ^ n j * Q j := ⟨⟨_, 𝒞.good.mul_mem (𝒞.good.pow_mem (good' j) (n j)) (pad j)⟩, rfl⟩
  obtain ⟨P, rfl⟩ : V ^ q j ∣ Y := ⟨⟨_, rest (Finset.univ.erase j)⟩, Subtype.ext <| show _ = V.1 ^ q j * _ by
    rw [y, v, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), eq j]; simp only [mul_pow, pow_mul, mul_assoc]⟩
  have key (i : ℕ) : i * R.ρ (R.plain V) ≤ R.ρ (R.plain (V ^ i * P)) := by
    induction i with
    | zero => simpa using R.radius.nonneg _
    | succ i h => rw [pow_succ', mul_assoc, map_mul]; grw [← R.radius.concave, ← h]; push_cast; linarith
  grw [← key, ← low j V v, ← Real.le_sqrt_of_sq_le (vol j).le, show δ ≤ a * ε by nlinarith]
  rw [eq j]; push_cast; linarith

end SteinbergRankThree.Frobenius.Radius
