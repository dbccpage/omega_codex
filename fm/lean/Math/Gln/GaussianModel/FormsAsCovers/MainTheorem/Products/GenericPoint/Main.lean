import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.SmallProductSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SharedUnits

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open Grand.Limit Filter Topology Finset Products.Lat Products.Lat.Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {𝓢 : Profiles}
  {τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H} {β A : ℝ} {q : ℕ} {K : Rounding F.first} {K' : Rounding F.second}

theorem covering {W : Stage F} {𝒟 : Family W} {p : Presented W} {L : Leg ι} {g R τ τ' a b} {S : Stairs 𝒟 (g + p.e none) L.f R} (h : S.Covered p q τ)
    (fine : 𝒟.IsFine) (le : τ ≤ τ') (la : a ≤ 2 * q) (lb : b ≤ 2 * q) : Covering S (grid q a b 0) τ' := fun n l => by
  obtain ⟨c, eq, has, near⟩ := h
  obtain rfl := add_right_cancel eq
  have flat := up_slow L (o := grid q a b 0) (by simp [grid]) n
  replace near := near n l a la b lb
  refine ⟨fine, has_add has _, ?_, ?_, ?_, ?_, near.2.2.trans le⟩ <;> rw [add_right_comm]
  exacts [S.left.span fine flat, S.right.span fine flat, near.1.trans le, near.2.1.trans le]

variable [NeZero d] (U : Setup F)

def IsHuge (q : ℕ) (n : ℚ≥0 → ℕ) (Λ : ℝ) : Prop := ∃ Λ₀, Λ₀ ^ 30 ≤ Λ ^ 30 ∧ IsLarge U q n Λ₀ ∧ Passes d F.r₁ q U.A (Λ₀ ^ 30) (Λ ^ 30) ∧ Balances d F.r₁ q U.A (Λ₀ ^ 30) (Λ ^ 30)

theorem IsHuge.small {U : Setup F} {n Λ ε} (h : IsHuge U q n Λ) (p : 0 < ε) (l : Λ ^ 30 * ε ≤ 1) :
    ε ≤ 1 ∧ U.C₀ * ε ≤ (3 * (d + 1) : ℝ)⁻¹ ∧ U.C₀ * ε ≤ 1 ∧ U.C₁ * ε ≤ 1 / 2 := let ⟨_, a, b, _⟩ := h; b.small p (by grw [a, l])

variable (d) in
theorem exists_isHuge (r q C D A n) (wide : side d (r + 5) 0 + (r + 5) < q) : ∃ Λ ≥ 1, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}
    {F : Lat.Frame ι X H} (U : Setup F), F.r₁ = r → U.w = grid q 1 0 1 → U.C = C → U.D = D → U.A = A → IsHuge U q n Λ := by
  obtain ⟨Λ₀, one, large⟩ := exists_isLarge d r q C D A n (show 2 * centreOf d (r + 5) + (r + 5) < q by rw [side, start] at wide; omega)
  obtain ⟨Λ, le, passes⟩ := ((eventually_ge_atTop Λ₀).and ((tendsto_pow_atTop (n := 30) (by simp)).eventually ((eventually_isStable d r wide A (one_le_pow₀ (n := 30) one)).and
    (eventually_balances d r wide A (one_le_pow₀ (n := 30) one))))).exists
  exact ⟨Λ, one.trans le, fun U a b c e f => ⟨Λ₀, by gcongr, large U a b c e f, a ▸ f ▸ passes⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_product_le {q₁ k Λ ε B} (large : IsHuge U q₁ k Λ) (ε0 : 0 < ε) (ε₁ : Λ ^ 30 * ε ≤ 1) (pieces : HasDepth F 𝓢 τ₁ t₂ τ₂ β q₁ (Λ ^ 30) ε q) (βp : 0 < β)
    (good : ∀ E, (K.both K' E).IsGood F.first B)
    (b₁ : ∀ ψ, F.Bounds U.w (τ₁ ψ) U.A) (b₂ : ∀ ψ, ∀ τ ∈ [t₂ ψ, τ₂ ψ, fun n => t₂ ψ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) τ A)
    (reg : ∀ E, ∀ x ∈ [F.first, F.second], (K.both K' E).IsReg x U.C (U.D x.r)) (embeds : ∀ t ≤ 1, ∀ E, (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t (k t)) :
    ∃ C ≥ (0 : ℝ), ∀ (pos : 0 ≤ ε) (small : U.C₁ * ε ≤ 1 / 2), ∃ q' > 0, q ∣ q' ∧ ∃ γ > (0 : ℝ), ∀ R : ℕ, ∃ τ > (0 : ℝ),
    ∀ ⦃l⦄, l + ε * U.C₀ ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → ∀ ψ, ∃ τ' > (0 : ℝ),
      ∀ ⦃E g f⦄ (S : Stairs (K.both K' E) g f R) (p : Presented (K.on (K'.on E))) (r : ℕ → _), g .slow = 1 → 0 < f → ∀ m > 0,
      (∀ n < R, SingleSlice.Relates (r n) p (g - p.e none + (Dir.fast.by ((n + 1 : ℕ) * f) + grid q' (F.r₁ + F.r₂ + 1) (F.r₁ + F.r₂ + 1) 0)) (τ' * m)) →
      (∀ ⦃E'⦄ (c : Lat.Copy E E'), letI S := S.copy (c.both K K'); Nonempty (S.Covered (p.copy ((c.pow _).pow _)) q' (τ' * m)) ∧
        (∀ z : Scalar _ _, z.IsFixed → S.IsRegular z q' m (γ * m) (τ * m)) ∧
        𝓢.Most ψ γ fun χ => ∀ z : Scalar _ _, z.IsFixed → S.IsTight ⟨U, τ₁ χ, b₁ χ, ε, pos, small⟩ l z q' (γ * m)) →
      ∀ σ : ℝ, |σ| ≤ 1 → ∃ (E' : Stage F) (c : Lat.Copy E E') (z : Scalar _ _), z.IsFixed ∧ ∀ ⦃N x⦄, (S.copy (c.both K K')).Ends z (grid q 1 1 1) N x →
        letI T := Margins.product ⟨q, 0, ε, 0, 0, 0, 0, 0, l + ε * U.C₀⟩ (t₂ ψ) (τ₂ ψ) (g + Dir.fast.by (R * f)) ∘ N; σ * (T R - T 0) ≤ 2 * (β * twoFactorBound U.C) * ε * m + C * x := by
  obtain ⟨wide, δ, δ0, pieces⟩ := pieces
  obtain ⟨Λ₀, le, large₀, passes⟩ := id large
  obtain ⟨C, one, ends⟩ := exists_ends (wide_of_side (F.span_grid (a := 1) (s := 1) wide.pos) wide) A
  obtain ⟨ω, ω0, tiny⟩ := exists_pos_mul_lt (mul_pos βp ε0) (4 * ((3 * d + 5) * C + 1))
  obtain ⟨ζ, ζ0, point⟩ := exists_point large₀ passes ε0 (by grw [le, ε₁]) δ0 βp ω0 wide B A
  obtain ⟨c, n, n0, η, η0, pieces⟩ := pieces ζ ζ0
  obtain ⟨Q, Q0, dvd, γ, γ0, γ₁, point⟩ := point c n n0 η η0
  refine ⟨(3 * d + 5) * C, by positivity, fun pos small => ⟨Q, Q0, dvd, γ, γ0, fun R => (exists_pos_mul_lt γ0 ((R + 1) * (2 * (R + 20)))).imp fun τ ⟨τ0, τ₁⟩ =>
    ⟨τ0, fun l slope ψ => ⟨τ / (8 * c + 12), by positivity, fun E g f S p r slow f0 m m0 relates all σ sign => ?_⟩⟩⟩⟩
  have z : 0 ≤ R * (τ * m) ∧ 0 ≤ R * (R * (τ * m)) ∧ 0 < τ * m ∧ 0 < ω * m := ⟨by positivity, by positivity, by positivity, by positivity⟩
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h m0.le
  have deep := scale (div_le_self τ0.le (show (1 : ℝ) ≤ 8 * c + 12 by norm_cast; omega))
  obtain ⟨g, eq, has, -⟩ := (all (.refl E)).1
  obtain rfl : g + p.e none = _ := eq
  rw [Pi.add_apply, p.slow, add_zero] at slow; simp only [add_tsub_cancel_right, ← add_assoc g] at relates
  obtain ⟨L, rfl, unit⟩ := exists_leg F f0
  obtain ⟨E', copy, N, w, χ, mean, obeys⟩ := pieces _ slope ψ E _ _ p L R r (fun j => g + L.up (j + 1) + L.up 3) ((F.r₁ + F.r₂ + 1 : ℕ) / Q) ((F.r₁ + F.r₂ + 1 : ℕ) / (2 * Q)) fun j l =>
    ⟨(Point.Pos.add has.1 _).add _, by simpa [Leg.up], (relates j l).flat, by convert has_add (relates j l).has (L.up 3) using 1; ext1 i; cases i <;> simp [grid, Leg.up]⟩
  obtain ⟨⟨cover⟩, regular, most⟩ := all copy
  obtain ⟨bad, few, tight⟩ := most mean
  refine ⟨E', copy, ?_⟩
  clear all most; generalize S.copy (copy.both K K') = S at cover regular tight
  let p' : Presented (K.on (K'.on E')) := p.copy ((copy.pow _).pow _)
  have fits : U.Fits (K.both K' E') := ⟨K.isFine_both K' E', reg _ _ (by simp)⟩
  have fixed j : (L.point (K.on (K'.on E')) j).IsFixed := Scalar.isFixed_point (x := F.fastAxis) (L.point · j) (fun _ _ => rfl) (unit · j) _
  have covers {x} le a la b lb := covering (p := p') (τ' := x) (a := a) (b := b) cover fits.fine le la lb
  obtain ⟨j, flaws, best⟩ := point (p := p') (𝒟₀ := E'.natural K.toMult K'.toMult) (b₁ <| χ ·) pos small (good E') (reg E' F.second (by simp)) (embeds · · E') rfl (b₂ ψ) slope has slow m0 z.2.2.1
    (by linarith only [scale τ₁.le]) (τ₀ := τ / (8 * c + 12) * m) (by rw [← mul_assoc, mul_div_cancel₀ _ (by norm_cast)]) (fun a la b lb => ⟨covers le_rfl a la b lb, covers deep a la b lb⟩)
    (fun j l => have h := (relates j l).copy (has_add (has_add (p := p) has _) _) ((copy.pow _).pow _); { h with ge := h.ge.trans deep }) (regular _ <| fixed ·) (𝓢.nonneg mean) (𝓢.sum mean) few
    (fun i h j => tight i h _ (fixed j)) obeys σ sign
  refine ⟨L.point _ j, fixed j, fun N y h => ?_⟩
  obtain ⟨t, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  have y0 := quotientIrregularity_nonneg.trans (h 0 (by simp)).2.1; have up : y ≤ ω * m + y := le_add_of_nonneg_left z.2.2.2.le
  have last := abs_combine ((abs_of_nonneg (le_trans (by positivity) slope.1)).trans_le slope.2) ((abs_of_pos ε0).trans_le (large.small ε0 ε₁).1) fun u k => ends (p := p') (fun a la b lb =>
    have x := Nat.mul_le_mul_left t la; have y := Nat.mul_le_mul_left t lb
    grid_mul (Nat.pos_of_mul_pos_right Q0) q a b 0 ▸ Level.mk fits.fine (by simp [grid]) (covers deep (t * a) (by omega) (t * b) (by omega)) ((regular _ (fixed j)).into · · _ x _ (by omega)))
    has slow.ge z.2.2.1.le (by linarith only [scale τ₁.le, scale γ₁, z, y0]) (L.fibre_single p'.ker j ▸ le_add_of_le_of_nonneg flaws y0)
    (fun n k => ⟨(h n k).1, (h n k).2.1.trans up, fun o m => ((h n k).2.2 o m).trans up⟩) (b₂ ψ u k)
  replace last := (le_abs_self _).trans ((abs_mul σ _).trans_le (mul_le_mul sign last (abs_nonneg _) zero_le_one))
  refine (le_of_eq_of_le ?_ (add_le_add best last)).trans (by linarith only [mul_le_mul_of_nonneg_right (one_le_twoFactorBound U.C) (mul_pos (mul_pos βp ε0) m0).le, scale tiny.le])
  simp only [combine, Margins.product, Function.comp, sum_sub_distrib, sum_add_distrib, ← mul_sum, Leg.small, L.fibre_single, NNRat.cast_one,
    show (g + p.e none + Dir.fast.by (R * L.f)) .slow = 1 by simpa [p.slow], show g + p'.e none + L.up R = g + p.e none + Dir.fast.by (R * L.f) from rfl]
  ring

end FormsAsCovers.Summit.Products.Generic
