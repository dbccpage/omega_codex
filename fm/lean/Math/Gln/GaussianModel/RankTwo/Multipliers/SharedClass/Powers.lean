import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.MaassForms.Variety.Roof.Main

namespace Maass.Varieties
open GaussianFoundations Filter Topology Roofs

theorem vol_up {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} (ξ : 𝓕.Cl) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale k).vol (𝓕.up k ξ) = 𝓕.vol ξ :=
  (inter_up (ξ.toChow ^ Fintype.card (Fin 2))).mono fun k h => by rw [vol, vol, ← h, map_pow (𝓕.upChow k), upChow_coe]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Y : Sys Ω} {u : ℕ → ℕ} (x : V.family.Rational fun _ => X)
  (pos : ∀ n, 0 < u n) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos

theorem tendsto_div_self : Tendsto (fun n => (u n / u n : ℝ)) (hyperfilter ℕ) (𝓝 1) := by simp [(pos _).ne']

include x top

theorem Rational.line_bundle : (V.family.scale u).Line (bundle u fun _ => X) := x.fixed_line top (tendsto_div_self pos)

theorem Rational.converges_bundle : (V.family.scale u).Converges (bundle u fun _ => X) := (x.converges_pow top (tendsto_div_self pos)).2

theorem Rational.deg_bundle : (V.family.scale u).deg (bundle u fun _ => X) = V.family.deg fun _ => X :=
  (x.converges_pow top (tendsto_div_self pos)).1.deg_eq.trans (one_smul ..)

theorem Rational.dot_bundle (y : V.family.Rational fun _ => Y) : letI 𝓖 := V.family.scale u
    𝓖.dot (𝓖.cls (bundle u fun _ => X)) (𝓖.cls (bundle u fun _ => Y)) = V.family.dot (V.family.cls fun _ => X) (V.family.cls fun _ => Y) := by
  refine tendsto_nhds_unique ((x.converges_bundle pos top).tendsto_dot (y.converges_bundle pos top)) (tendsto_const_nhds.congr fun n => ?_)
  change _ = V.family.dot (V.family.cls ((fun _ => X) ^ u n)) (V.family.cls ((fun _ => Y) ^ u n)) / _
  have := pos n
  rw [cls_pow x, cls_pow y, unit_scale _ pos]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Variety.family_unit]
  field_simp

end Maass.Varieties
