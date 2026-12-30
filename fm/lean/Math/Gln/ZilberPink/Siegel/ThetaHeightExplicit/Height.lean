import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Defs
import Gln.ZilberPink.Siegel.ThetaHeightComparison.Height

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.N
open SiegelZilberPink.Bridge AbcNumberFields.ThetaHeights Matrix Complex

section
open ThetaBound NumberField Module

def siegelFactorialLevel (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  siegelLevel g * (degree G (equationBound g (siegelLevel g)) g (siegelLevel g)).factorial
def steps (G : ℕ → ℕ) (g : ℕ) : ℕ := FibrePower.bound G (size (equationBound g (siegelLevel g)) g (siegelLevel g))
def szB (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (steps G g), G n + 1
def szA (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  steps G g * (ModularCone.heightLoss (systemBound g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (steps G g), G n

theorem siegelFactorialLevel_pos (G : ℕ → ℕ) (g : ℕ) : 0 < siegelFactorialLevel G g := by unfold siegelFactorialLevel siegelLevel; positivity

theorem thetaN {G : ℕ → ℕ} (h : GaussHyp.GaussWith G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : siegelFactorialLevel G g ∣ M) : ThetaAt g M fun d => szA G g M * d ^ szB G g := by
  have N0 : siegelLevel g ≠ 0 := by unfold siegelLevel; positivity
  have N4 : 4 ∣ siegelLevel g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := thetaAt_of_dvd h tangentKernel torsionRational torsionDense
    (equations_of tangentKernel torsionRational torsionDense) (even_iff_two_dvd.2 (dvd_trans (by norm_num) N4))
    ((estimates g).immersion_level jetPeriodic modularAction N0) M0 hM
    ((estimates g).tangentHeight jetPeriodic modularAction nullInClass jetBound jetExpansion (by positivity) M0 N4
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [szA, szB, ← steps, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem szWith_of {lev B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < lev g)
    (h : ∀ g M, M ≠ 0 → lev g ∣ M → ThetaBound.ThetaAt g M fun d => A' g M * d ^ B' g) : ThetaHeightBoundWith lev A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => nulls_eq (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (ex_int 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (ch.symm c) / ζ ^ n (ch.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AnalyticThetaSeries.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, thetaNull₂ M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := ch.surjective c
      have h1 : algebraMap k ℂ (y i) = thetaNull₂ M τ i / thetaNull₂ M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_ne (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Characteristic g M => y (ch.symm c) / ζ ^ n (ch.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (ch (g := g) (M := M)).symm y]
    refine ThetaBound.logHeight_congr fun v c => ?_
    have hv : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hv, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem theta_height_named_constants_holds : ThetaHeightBoundWith (siegelFactorialLevel ThetaHeightTheory.size) (szA ThetaHeightTheory.size) (szB ThetaHeightTheory.size) :=
  szWith_of (siegelFactorialLevel_pos _) (thetaN ThetaHeightTheory.gaussPoly)

end SiegelZilberPink.N
