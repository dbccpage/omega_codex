import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost

namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology Hulls

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {G Q : ∀ n, Sys (Ω n)} {c d v w x θ : ℝ}

theorem relations (g : 𝓕.Line G) (vol : 𝓕.vol (𝓕.cls G) = v) (q : 𝓕.Rational Q) (w0 : 0 < w) (t : 0 ≤ θ) (l : (1 + θ / 2) * 𝓕.dot (𝓕.cls G) (𝓕.cls Q) < c) :
    ∀ᶠ E : 𝓕.Pad in 𝓕.late .univ, ∀ᶠ n in 𝓕.𝒰, ∀ ⦃N A Y R⦄ (S : Set Site), sys N A = E.sys n * G n → sys ⊤ Y = Q n → w ≤ 1 - rk Y →
      IsMinimiser (𝓕.const n) ((1 + θ) ^ 2 * v * E.κ n) N (A ⊔ Y) R → On S N → On S A → On Sᶜ Y →
        v * (exc (N ⊓ Y) (A ⊔ R) + θ * (2 + θ) * exc R (A ⊔ Y)) ≤ c * (exc N A * (1 - rk Y)) := by
  have v0 : 0 ≤ v := vol ▸ Growth.vol_nonneg (.cls _)
  have p : 0 ≤ (1 + θ) ^ 2 * v := by positivity
  have full : 𝓕.hull G v = v := by rw [g.hull_eq v0, vol, min_self]
  have o := g.over.mul q.over
  obtain ⟨b, lo, hi⟩ := exists_between ((q.cost_hull_mul_sub_le_dot g.rational full vol t).trans_lt l)
  have e := mul_pos (sub_pos.2 hi) w0
  filter_upwards [(tendsto_hullOver .univ o p).eventually_lt_const ((hullOver_univ o p).trans_lt (sub_lt_iff_lt_add.1 lo))] with E h
  rw [Pad.unit_univ] at h
  filter_upwards [Stable.eventually_hull_le (E.over.mul o) E.κ_pos p h, E.over.mul g.over,
    Stable.eventually_le_hull (E.over.mul g.over) E.κ_pos v0 ((sub_lt_self v e).trans_le (full.ge.trans (E.isPad.hull_le g.over v0)))]
    with n few pos many N A Y R S s y big r oN oA oY
  have top : exc ⊤ Y = 1 - rk Y := by simp [exc]
  have rank := excess_inf_sup_of_on_compl₂ oN oA (Class.top _) oY
  rw [inf_top_eq, top] at rank
  replace pos : 0 < exc N A := by simpa [← s] using pos.3
  simp only [Pi.mul_apply] at few many
  rw [← mul_assoc, ← s, ← y, sys_mul oN oA (Class.top _) oY, inf_top_eq, Sys.hull_sys, rank, div_le_iff₀ (mul_pos pos (w0.trans_le big)), r.eq] at few
  rw [← s, Sys.hull_sys, le_div_iff₀ pos] at many
  have κ0 := E.κ_pos n
  replace many := many.trans (rawHull_le (by positivity) r.mem)
  have key : exc N (A ⊔ Y ⊔ R) ≤ exc N (A ⊔ R ⊔ N ⊓ Y) := excess_mono₃ le_rfl (by order)
  rw [exc_sup_eq_sub_of_le r.le, exc_sup_eq_sub_of_le inf_le_left, exc_sup_eq_sub_of_le r.le, rank] at key
  refine le_of_mul_le_mul_right ?_ κ0
  have := sub_pos.2 hi
  linear_combination few + many + v * E.κ n * key + (c - b) * E.κ n * exc N A * big

theorem exists_relations (g : 𝓕.Box G fun _ => x) (x0 : 0 < x) (q : 𝓕.Rational Q) (deg : ∀ i, 𝓕.deg Q i ≤ d) (d0 : 0 < d) (w0 : 0 < w) :
    ∀ᶠ E : 𝓕.Pad in 𝓕.late .univ, ∀ᶠ n in 𝓕.𝒰, ∀ ⦃N A Y⦄ (S : Set Site), sys N A = E.sys n * G n → sys ⊤ Y = Q n → w ≤ 1 - rk Y →
      On S N → On S A → On Sᶜ Y → ∃ X, 𝓕.const n X ∧ X ≤ N ∧ (∀ U, On U N → On U (A ⊔ Y) → On U X) ∧
        exc X (A ⊔ Y) + exc (N ⊓ Y) (A ⊔ X) ≤ 4 * d / x * (exc N A * (1 - rk Y)) := by
  have l : (1 + 1 / 2) * 𝓕.dot (𝓕.cls G) (𝓕.cls Q) < 4 * d * x := by
    rw [g.cls_cube.1, map_smul, LinearMap.smul_apply, dot_rulings, degree_cls q, degree_cls q, smul_eq_mul]
    nlinarith [deg 0, deg 1]
  filter_upwards [relations g.line g.cls_cube.2 q w0 zero_le_one l] with E h
  filter_upwards [h, E.over.mul g.even.over] with n h o N A Y S s y big oN oA oY
  have p : 0 ≤ (1 + 1) ^ 2 * x ^ 2 * E.κ n := by have := E.κ_pos n; positivity
  have r := isMinimiser (Sys.over_sys.1 (s ▸ o : (sys N A).Over (𝓕.const n) (𝓕.field n))).1 p (A ⊔ Y)
  refine ⟨_, r.mem, r.le, fun _ => on_minimiser p, le_of_mul_le_mul_left ?_ (pow_pos x0 2)⟩
  refine le_trans ?_ ((h S s y big r oN oA oY).trans_eq (by field_simp))
  rw [add_comm]; gcongr; exact le_mul_of_one_le_left (exc_nonneg ..) (by norm_num)

end RankTwoForms.Diagonals
