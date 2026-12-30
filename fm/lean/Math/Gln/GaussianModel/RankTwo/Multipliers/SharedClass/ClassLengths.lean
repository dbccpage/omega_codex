import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Powers

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

namespace Changes
variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω n)] [∀ n, Complete (Ω' n)]
  {𝓕 : Varieties Ω (Fin 2)} {𝓖 : Varieties Ω' (Fin 2)} (e : Changes 𝓕 𝓖) {X Y : ∀ n, Sys (Ω n)}

theorem length_cls_sub (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : ‖𝓖.cls (e.sys X) - 𝓖.cls (e.sys Y)‖ = ‖𝓕.cls X - 𝓕.cls Y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), length_sq, length_sq]
  simp only [map_sub, LinearMap.sub_apply, dot_rulings_cls, x, y, e.rational, e.deg x.over, e.deg y.over]
  simp only [dot_apply, e.inter_cls, x, y]

theorem converges_sys (x : 𝓕.Converges X) : 𝓖.Converges (e.sys X) := by
  refine ⟨e.rational x.rational, e.filter_eq ▸ x.term.mono fun n => (e.term n).family.rational, fun i => ?_⟩
  rw [e.filter_eq, e.unit_eq, e.deg x.rational.over]
  exact (x.tendsto i).congr' (x.term.mono fun n h => congrArg (· i / 𝓕.unit n) ((e.term n).family.deg h.over).symm)

end Changes

namespace Surf
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {u : ℕ → ℕ} {X Y : ℕ → Sys (Fun k)} {c : ℝ}

theorem eventually_norm_cls_sub (pos : ∀ n, 0 < u n) (x : (S.V.family.scale u).Converges X) (y : (S.V.family.scale u).Converges Y)
    (h : ‖(S.V.family.scale u).cls X - (S.V.family.scale u).cls Y‖ < c) : ∀ᶠ n in hyperfilter ℕ, ‖S.cls (X n) - S.cls (Y n)‖ ≤ c * u n := by
  have c0 := (norm_nonneg _).trans_lt h
  replace h := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  simp only [length_sq, map_sub, LinearMap.sub_apply, dot_rulings_cls x.rational, dot_rulings_cls y.rational] at h
  filter_upwards [x.term, y.term, (((((x.tendsto 0).add (x.tendsto 1)).sub ((y.tendsto 0).add (y.tendsto 1))).pow 2).sub
    (((x.tendsto_dot x).sub (y.tendsto_dot x)).sub ((x.tendsto_dot y).sub (y.tendsto_dot y)))).eventually_le_const h] with n (x : S.Fixed _) (y : S.Fixed _) h
  have p := pos n
  have key : letI α := S.cls (X n) - S.cls (Y n); (α.1 0 + α.1 1) ^ 2 - dot α α ≤ (c * u n) ^ 2 := by
    rw [mul_pow, ← div_le_iff₀ (by positivity)]
    refine le_of_eq_of_le ?_ h
    simp only [dot_sub_left, dot_sub_right, dot_cls, ← dot_apply, Prod.fst_sub, Pi.sub_apply, x.cls_fst, y.cls_fst, unit_scale _ pos, Variety.family_unit, one_mul]
    simp only [← add_div, ← sub_div, div_pow]
    rw [sub_add_sub_comm]; rfl
  generalize S.cls (X n) - S.cls (Y n) = α at key
  rw [dot_self] at key
  have := And.intro (sq_nonneg (α.1 0)) (And.intro (sq_nonneg (α.1 1)) (sq_nonneg ‖α.2‖))
  exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2
    ⟨abs_le_of_sq_le_sq (by linarith) (by positivity), abs_le_of_sq_le_sq (by linarith) (by positivity)⟩), le_of_sq_le_sq (by linarith) (by positivity)⟩

end Surf
end RankTwoForms
