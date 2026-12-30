import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Basic
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Slabs
import Gln.GaussianModel.Foundations.Moduli.Germ.Germs

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Stages
open Lin.Sub Set Rules GaussianFoundations.Flow MeasureTheory
open Real (exp exp_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Ω : Lin} [Tensor Ω] (c : SmoothCurve L) (s : Stage) (ξ : ℝ)

theorem isProfile (z h) : IsProfile (θ z h) := isProfile_exp ..

theorem mass_eq (z) {h} (p : 0 ≤ h) : mass (θ z h) = (1 - exp (-h)) / exp z := by
  refine (mass_onLine (χ := (Icc z (z + h)).indicator fun ξ => exp (-ξ))).trans ?_
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_neg exp, integral_exp]
  simp only [Real.exp_neg, Real.exp_add]; ring

def cuts : Cuts := ⟨exp ξ * s.w, exp ξ * s.δ, s.n⟩

def profile : line → ℝ := (exp ξ)⁻¹ • onLine s.χ

def slabs : Slabs (L.Sub (Fin s.k × Fin s.k)) where
  toCuts := cuts s ξ
  ρ := mass (θ ξ s.h) ^ 2
  x a := (c.K s.k (max a 0 • θ ξ s.h)).left _
  y a := (perm c.second (c.K s.k (max a 0 • θ ξ s.h))).right _
  u a := c.σ.Γ s.k (Sheaf.sheaf (perm c.second (c.K s.k (max a 0 • profile s ξ))))
  s w := c.flow ξ (c.order s (max w 0 / exp ξ))

theorem all_slabs : (slabs c s ξ).All (c.OnLegs ·) := fun _ => ⟨Class.left _ (c.onLegs_K ..), Class.right _ (c.onLegs_second ..),
  ⟨c.alg_of_const (c.σ.const_Γ ..), c.σ.on_Γ (Sheaf.lies_sheaf (On.image (c.on_K ..) _))⟩, (c.onLegs_order ..).imp (c.alg_tr _) (c.on_tr _)⟩

theorem max_div (a : ℝ) : max (a / exp ξ) 0 = max a 0 / exp ξ := by simpa using max_div_div_right (exp_pos ξ).le a 0

theorem flow_germ (a) : c.flow ξ (c.germ s (a / exp ξ)) = c.K s.k (max a 0 • θ ξ s.h) := by
  refine (c.K_shift ((isProfile_exp 0 s.h).smul (le_max_right ..)) ..).symm.trans (congrArg _ (funext fun σ => ?_))
  simp only [Flow.shift, Pi.smul_apply, onLine_apply, line.pos_mul, line.pos_inv, line.pos_real, θ, max_div, indicator_apply, mem_Icc, ← sub_eq_add_neg,
    sub_nonneg, sub_le_iff_le_add', neg_sub, Real.exp_sub, Real.exp_neg, smul_eq_mul]
  split <;> simp [field]

theorem flow_x (a) : c.flow ξ ((c.germ s (a / exp ξ)).left _) = (slabs c s ξ).x a :=
  (PHom.map_left _ (c.alg_K _ _)).trans (congrArg _ (flow_germ ..))

theorem flow_y (a) : c.flow ξ ((perm c.second (c.germ s (a / exp ξ))).right _) = (slabs c s ξ).y a :=
  (PHom.map_right _ (c.onLegs_second ..).1).trans (congrArg _ ((c.tr_perm ..).trans (congrArg (perm c.second ·) (flow_germ ..))))

theorem flow_u (a) : c.flow ξ (c.diagonal s (a / exp ξ)) = (slabs c s ξ).u a := by
  rw [c.tr_const (c.const_diagonal ..), SmoothCurve.diagonal, max_div]; simp only [slabs, profile, smul_smul]; rfl

theorem isSum_slabs : IsSum (slabs c s ξ).x (slabs c s ξ).y (slabs c s ξ).s := by
  have o w := (c.onLegs_order s w).1
  have x a : c.Alg ((c.germ s a).left (Fin s.k)) := Class.left _ (c.alg_K _ _)
  have y a : c.Alg ((perm c.second (c.germ s a)).right (Fin s.k)) := Class.right _ (c.onLegs_second ..).1
  refine ⟨fun a b l => PHom.mono _ (o _) (o _) (c.order_anti s (by positivity) (by gcongr)), fun p q => ?_, fun p q => ?_⟩
  · rw [← flow_x, ← flow_y, ← PHom.map_inf _ (x _) (y _)]
    refine PHom.mono _ (Class.inf _ (x _) (y _)) (o _) ?_
    rw [max_eq_left (add_nonneg p q), add_div]; exact c.tens_le_order s (by positivity) (by positivity)
  · rw [← flow_x, ← flow_y, ← PHom.map_sup _ (x _) (y _)]
    refine PHom.mono _ (o _) (Class.sup _ (x _) (y _)) ?_
    rw [max_eq_left (add_nonneg p q), add_div]; exact c.order_le_sup ..

theorem rough_slabs (v : c.ValidStage s) (x : c.Valued Ω) : ((slabs c s ξ).map (x ·) 1).rough = (c.tripod s (c.shift ξ x)).rescale (exp ξ) := by
  have := v.w; have := v.δ
  have o {w w'} (p : 0 ≤ w) (e : w' = exp ξ * w) : (slabs c s ξ).s w' = c.flow ξ (c.order s w) := by
    simp only [slabs, e, max_eq_left (mul_nonneg (exp_pos ξ).le p), mul_div_cancel_left₀ _ (exp_pos ξ).ne']
  have e (i : ℕ) {Y Y'} (h : c.flow ξ Y' = Y) : ((slabs c s ξ).map (x ·) 1).induce i (x Y) =
      (c.shift ξ x Y' ⊔ c.shift ξ x (c.order s (s.w + i * s.δ + s.δ))) ⊓ c.shift ξ x (c.order s (s.w + i * s.δ)) := by
    simp only [Slabs.induce, Slabs.zero, Slabs.map_s, c.shift_apply, h]
    congr 2; congr 1
    all_goals exact o (by positivity) (by simp only [Slabs.map, slabs, cuts]; ring)
  refine (Rough.mk.injEq ..).mpr ⟨congrArg _ (funext fun i => .trans ?_ (e i (PHom.map_bot _))), ?_, ?_, ?_, ?_⟩
  · rw [x.map_bot, Slabs.induce, bot_sup_eq, left_eq_inf]
    exact x.mono (all_slabs c s ξ _).2.2.2.1 (all_slabs c s ξ _).2.2.2.1 ((isSum_slabs c s ξ).anti (le_add_of_nonneg_right (mul_pos (exp_pos ξ) v.δ).le))
  · simp only [Slabs.unit, Slabs.map, slabs, cuts, mass_eq ξ v.h.le, SmoothCurve.tripod]; field_simp
  all_goals refine funext fun a => congrArg _ (funext fun i : Fin s.n => e i ?_)
  · beta_reduce; rw [show s.w + i.1 * s.δ - a / exp ξ = (exp ξ * s.w + i.1 * (exp ξ * s.δ) - a) / exp ξ by field_simp]; exact flow_y c s ξ _
  exacts [flow_x .., flow_u ..]

end GaussianFoundations.Moduli.Germ.Stages
