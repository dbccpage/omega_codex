import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.GenericPencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.InnerMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GenericInjectivity

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound NearSectionPair Fibres.Finer.FibreRefinement

variable {F Ω P : Type} [OpField F] [OpField Ω] [Divisors P] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F}
  {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} {a b f : Deg H} {𝒪 : Order Y.C F}

theorem le_vol_add {D E : P → ℝ} (c : Grand.Limit.IsConvex D) (e : Grand.Limit.IsConvex E) : X.vol D ≤ X.vol (E + D) := by
  obtain ⟨z, m, u, -⟩ := Free.exists_scalar X.self e
  have := Rk.mono_left (Y := ⊥) (Free.map_Γ_le m D)
  rwa [Rk.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (u.map _)).1, Free.Rk_Γ _ c, Free.Rk_Γ _ (Divisors.add_mem e c),
    ENNReal.ofReal_le_ofReal_iff (Free.vol_nonneg X (Divisors.add_mem e c))] at this

theorem unit_generically_injective_step (liftingCondition : IsFed M) (h : IsLeg X f.1) (c : Grand.Limit.IsConvex a.1) : ∀ j : ℕ, Fills M (a + f) (a + 2 ^ j • f) (2 ^ j)
  | 0 => by rw [pow_zero, one_smul]; exact ⟨1, fun _ => Y.all.one (by simp), top_unique (le_iSup_of_le 0 fun v _ => ⟨v, by simp [Over.mul, Tests.Filtration.of_one]⟩)⟩
  | j + 1 => by
    obtain ⟨x, _, div⟩ := (h.nsmul (2 ^ j)).divides Y
    have e : a + 2 ^ j • f + 2 ^ j • f = a + 2 ^ (j + 1) • f := by module
    exact (congrArg (Fills M _ _) (pow_succ' 2 j)).mpr ((unit_generically_injective_step liftingCondition h c j).trans ⟨(x ·), eq_sub_of_add_eq' e ▸ div.mem,
      by simpa only [Over.mul, ← eq_sub_of_add_eq' e] using liftingCondition div (by rwa [add_sub_cancel_right]) (h.nsmul _).isConvex e⟩)

variable (T) in
structure NearSectionPair.HasLegs : Prop where
  fast : IsLeg X (T.deg (1, 0)).1
  slow : IsLeg X (T.deg (0, 1)).1

namespace NearSectionPair.HasLegs
variable (h : T.HasLegs)

theorem split (n : ℕ) : n • T.deg (1, 0) + n • T.deg (0, 1) = T.deg (n, n) := by rw [← map_nsmul, ← map_nsmul, ← map_add]; simp

include h

theorem exists_vol (c : Grand.Limit.IsConvex a.1) : ∃ x y z : ℝ, ∀ n : ℕ, X.vol (a + T.deg (n, n)).1 = x + y * n + z * n ^ 2 := by
  have _ (a) := (Free.isPlain (Y := Y) (pos := one_pos) (H := H)).space a
  obtain ⟨x, y, y', z, e⟩ := exists_affine (M := Free.module Y one_pos H) Free.isRegular h.1 h.2 c
  refine ⟨x, y + y', z, fun n => ?_⟩
  specialize e n n
  rw [split, Free.dim_module (a := a + _) (c.add (T.isConvex (and_self_iff.2 n.cast_nonneg)))] at e; linarith

theorem exists_lt (three : 2 < d) {W D : P → ℝ} (c : Grand.Limit.IsConvex W) (k : Grand.Limit.IsConvex D) (big : 0 < X.vol D) (v) : ∃ p, (T.deg v).1 p < W p + D p := by
  by_contra! le
  obtain ⟨⟨m, l⟩, x, y, z, e⟩ := And.intro (tendsto_square.eventually_ge_atTop v).exists (h.exists_vol (a := 0) Grand.Limit.IsConvex.zero)
  obtain ⟨n, one, lt⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_id.atTop_mul_const big).eventually_gt_atTop (|x| + |y * m| + z * m ^ 2)))).exists
  have key := Free.vol_mono X (Divisors.smul_mem n.cast_nonneg (c.add k)) (T.isConvex (and_self_iff.2 (n * m).cast_nonneg : 0 ≤ (((n * m : ℕ) : ℝ), ((n * m : ℕ) : ℝ))))
    ((smul_le_smul_of_nonneg_left (le_trans le (T.mono l)) n.cast_nonneg).trans_eq (by rw [← Submodule.coe_smul, ← map_smul]; simp))
  specialize e (n * m); rw [zero_add] at e
  grw [e, X.vol_smul (c.add k) n.cast_nonneg, ← show X.vol D ≤ X.vol fun p => W p + D p from le_vol_add k c, ← pow_le_pow_right₀ one three] at key
  push_cast at key; dsimp only [id] at lt
  nlinarith [le_abs_self x, mul_le_mul_of_nonneg_right (le_abs_self (y * m)) n.cast_nonneg, mul_lt_mul_of_pos_left lt (show (0 : ℝ) < n ^ 2 by positivity),
    le_mul_of_one_le_right (abs_nonneg x) (one_le_pow₀ (n := 2) one), le_mul_of_one_le_right (show 0 ≤ |y * m| * n by positivity) one]

set_option maxHeartbeats 800000 in
theorem exists_left [Serves Y.C F] [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (W : Plane S φ T.reserved) (clears : T.Clears) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (liftingCondition : IsFed M)
    (c : Grand.Limit.IsConvex (a - T.deg 1).1) (g : T.Generates L a) (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) {R : T.Room} {y} {m : ℕ} (fresh : R.Fresh a b fun _ => y) (unit : IsUnit y)
    (e : a + T.deg (m, m) = b) : ∃ w : Matrix (Fin k) (Fin l) (Up F), w * sec A B (fun _ => y) = A.one := by
  rw [sec_eq A B fresh.free]
  refine exists_retraction (mat_one ..) ((rk_hom ..).trans_le (W.le_rk_mat clears g A.1 B.1 fun x lt => ?_))
  obtain ⟨δ, δ0, C, bound⟩ := exists_coker_le thick g.big a (half_pos (sub_pos.2 lt))
  have r : Grand.Limit.IsConvex (δ • Tests.Space.polar H).1 := Divisors.smul_mem δ0.le H.2
  generalize δ • Tests.Space.polar H = D at r bound
  obtain ⟨α, β, γ, vol⟩ := h.exists_vol r
  have cv (n : ℕ) := T.isConvex (show 0 ≤ ((n : ℝ), (n : ℝ)) from and_self_iff.2 n.cast_nonneg)
  have small := (Continuous.tendsto (f := fun t : ℝ × ℝ => t.1 * (1 + m * t.2) ^ 2 - (1 + (m + 1) * t.2) ^ 2 * ((Mx.rk A.P - x) / 2) - C * (2 * γ * m * t.2 + (β * m + γ * m ^ 2) * t.2 ^ 2))
    (by fun_prop) _).comp (((g.tendsto_dim A.1).comp (tendsto_add_atTop_nat m)).prodMk_nhds tendsto_inv_atTop_nhds_zero_nat)
  have dyadic : ∃ᶠ n in atTop, ∃ j, n + m + 1 = 2 ^ j := frequently_atTop.2 fun n => ⟨2 ^ (n + m) - (m + 1), by have := @Nat.lt_two_pow_self (n + m); exact ⟨by omega, n + m, by omega⟩⟩
  refine (dyadic.and_eventually ((small.eventually_const_le (u := x) (by simp; linarith)).and (eventually_gt_atTop 0))).mono fun n ⟨⟨j, eq⟩, le, pos⟩ => le.trans ?_
  have fills := unit_generically_injective_step (a := a - T.deg 1 + T.deg (1, 0)) liftingCondition h.2 (c.add h.1.isConvex) j
  rw [add_right_comm _ _ (2 ^ j • _)] at fills
  replace fills := fills.trans (unit_generically_injective_step (a := a - T.deg 1 + 2 ^ j • T.deg (0, 1)) liftingCondition h.1 (c.add (h.2.nsmul (2 ^ j)).isConvex) j)
  have one : T.deg (1, 0) + T.deg (0, 1) = T.deg 1 := by rw [← map_add]; simp [Prod.one_eq_mk]
  rw [add_assoc, one, sub_add_cancel, ← eq, show a - T.deg 1 + (n + m + 1) • T.deg (0, 1) + (n + m + 1) • T.deg (1, 0) = b + T.deg (n, n) by simp only [← e, ← split, ← one]; module] at fills
  specialize bound (f := T.deg (n, n)) fills (r.add (cv n)) (cv m) (by rw [← e, add_right_comm]) (eq_sub_of_add_eq' e ▸ fresh.sec 0) unit
  have val := tendsto_nhds_unique (tendsto_const_nhds (x := reach M (a + T.deg (n, n)) (b + T.deg (n, n)) y)) (len_seq L (fresh.add (T.deg (n, n))).sec (by simpa [← e] using cv m))
  rw [← map_add, Prod.mk_add_mk, ← Nat.cast_add, vol, vol, val] at bound
  rw [LinearMap.ext (fresh.lim L (n, n))]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (sub_le_comm.1 bound) (sq_nonneg _))
  rw [show b + T.deg (n, n) = a + T.deg ((n + m : ℕ), (n + m : ℕ)) by simp only [← e, ← split]; module]
  dsimp only [Function.comp]; generalize dim M _ = t; push_cast; field_simp; ring

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.HasLegs
