import Gln.GaussianModel.RankTwo.Descent.Modules.Basic

namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois Maass Descent Lin.Sub Filter

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S} {M : Y.Meaning f}
  {Γ J J' : k.Sub Unit} {A : Ω.Sub Unit} {δ δ' t d u η : ℝ}

theorem exists_mix (h : M.Takes J A δ) (h' : M.Takes J' A δ') (p : 0 ≤ t) (l : t ≤ 1) :
    ∃ Z ≤ J ⊔ J', M.Takes Z A (δ * t + δ' * (1 - t)) ∧ rk Z = rk J * t + rk J' * (1 - t) := by
  obtain ⟨T, c, j, j', a⟩ := Site.exists_large ((eventually_on J).and ((eventually_on J').and (eventually_on A)))
  obtain ⟨C, -, -, -, r⟩ := (rich_top (Ω := S.const.lin)).exists_between (N' := (⊥ : Lin.Sub _ Unit)) (N := ⊤) (t := t) trivial trivial le_top (by simpa) (by simpa)
  obtain ⟨D, -, i⟩ := (rich_top (Ω := S.const.lin)).exists_isCompl (X := C) (le_baseConstants_of_swaps rich_top.swaps trivial)
  obtain ⟨U, cU, oC, oD⟩ := Site.exists_large ((eventually_on C).and (eventually_on D))
  obtain ⟨g, new⟩ := Site.exists_disjoint cU (Y.countable.union c)
  obtain ⟨y, new⟩ := Set.disjoint_union_left.1 new
  replace oC := On.image oC g; replace oD := On.image oD g
  have s : rk D = 1 - t := by simpa [r, eq_sub_iff_add_eq'] using rk_add_of_isCompl i
  have := M.sup (M.mul_const h y (by sites) (by sites) oC) (M.mul_const h' y (by sites) (by sites) oD)
  rw [(perm g).rk_eq, (perm g).rk_eq, r, s] at this
  refine ⟨_, sup_le_sup inf_le_left inf_le_left, this, ?_⟩
  have := rk_sup_add_inf (J ⊓ f (perm g C)) (J' ⊓ f (perm g D))
  rw [inf_inf_inf_comm, ← Hom.map_inf, ← Hom.map_inf, i.inf_eq_bot, (On.indep j (f.on oC) new).rk_inf, (On.indep j' (f.on oD) new).rk_inf] at this
  simpa [r, s] using this

theorem price_exists_takes_of_forall_two_pow (pu : 0 < u) (p : 0 < η) (h : ∀ n : ℕ, ∃ J ≤ Γ, ∃ δ, M.Takes J A δ ∧ d + u * 2 ^ n * (δ - η) ≤ rk J) :
    ∃ J ≤ Γ, M.Takes J A (6 * η) ∧ d - u * η ≤ rk J := by
  by_contra! no
  have all (n : ℕ) : ∀ J ≤ Γ, M.Takes J A (3 * η) → rk J < d - u * 2 ^ n * η := by
    induction n with
    | zero => exact fun J l t => by simpa using no J l (M.mono_err t (by linarith))
    | succ n ih =>
      intro J' l' t'
      obtain ⟨J, l, δ, t, big⟩ := h n
      have q : 0 < u * 2 ^ n := by positivity
      have lt : 3 * η < δ := not_le.1 fun s => by linarith [ih J l (M.mono_err t s), mul_nonneg q.le (M.nonneg t)]
      obtain ⟨x, x0, x1, e⟩ : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ δ * x = 3 * η :=
        have : 0 < δ := by linarith
        ⟨3 * η / δ, by positivity, div_le_one_of_le₀ lt.le this.le, by field_simp⟩
      obtain ⟨Z, z, t, r⟩ := exists_mix t t' x0 x1
      have := no Z (z.trans (sup_le l l')) (M.mono_err t (by nlinarith))
      by_contra! big'
      rw [pow_succ] at big'
      linarith [mul_le_mul_of_nonneg_right big x0, mul_le_mul_of_nonneg_right big' (sub_nonneg.2 x1), congrArg (u * 2 ^ n * ·) e, mul_pos pu p,
        mul_nonneg (mul_pos q p).le x0, mul_pos q p]
  obtain ⟨_, -, _, t, -⟩ := h 0
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (d / (u * η)) (one_lt_two (α := ℝ))
  have := all n ⊥ bot_le (M.mono (M.const (C := ⊥) (Class.bot _)) bot_le (M.off t) (by rw [excess_eq_zero₂.2 (by simp)]; linarith))
  linarith [rk_nonneg (⊥ : k.Sub Unit), (div_lt_iff₀ (mul_pos pu p)).1 l]

end RankTwoForms.Same.Side
