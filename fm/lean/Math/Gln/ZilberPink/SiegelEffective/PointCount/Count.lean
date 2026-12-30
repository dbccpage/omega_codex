import Gln.ZilberPink.SiegelEffective.PointCount.CurveSelection
import Gln.ZilberPink.SiegelEffective.PointCount.FiltrationPreservingTensors
import Gln.ZilberPink.SiegelEffective.PointCount.Disc
import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.PointCounting.ThetaConstants
import Gln.ZilberPink.Siegel.AxSchanuel.Assembly.SymmetricCoordinates
import Gln.ZilberPink.Khovanskii.PfaffianCalculus.FunctionSpaces

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.C
open SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc SiegelZilberPink.Count SiegelZilberPink.Count.IdempotentFiltration Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem cnt_of (wca : ComplexFunctionCalculus) (cw : ModularEffective.EffectivePointCount) (m0c : M0c) (j3 : J3) : PointCountBound := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, c3, c4, c5, c6, c7, c8⟩ δ e V he ⟨𝒢, G1, rfl⟩ T S v hT hS hc
  have al := KhovanskiiBound.A.alg_holds
  obtain ⟨F, f1, f2⟩ := exists_finset_equations_same_zeros 𝒢
  obtain ⟨c, k1, k2⟩ := keep (g := g)
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := num al δ e (tw_eq _ _ ▸ hb)
  have sy : ∀ t, sym (upperTriangleCoords (τ t)) = τ t := fun t => sym_crd (c5 t).1.1
  have hs : ∀ t, upperTriangleCoords (τ t) ∈ HS g := fun t => show sym _ ∈ siegel g from (sy t).symm ▸ (c5 t).1
  have cd : Fintype.card (I8 g) = 16 * g ^ 4 := by simp; ring
  choose k k3 k4 using fun n : F => (G1 n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => c6 p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := count (φ := fun (n : F) z => eval (thetaNull₂ M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    wd_holds al cw K (y := fun t => upperTriangleCoords (τ t)) (continuous_pi fun p => c3.matrix_elem _ _)
    (fun t t' h => c4 ((sy t).symm.trans ((congrArg sym h).trans (sy t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (m0c g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * thetaNull₂ M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X x2
      ((wca I L _ 0 _ 0).2.2.1 ((wca I L b δ 0 0).2.2.2.1 _ _ n.1 c8 ((k4 n).totalDegree_le.trans (k3 n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [hom_smul (k4 n), sy]
      simp [(c5 t).2])
    (fun l a => (wca I L b 4 0 0).2.2.2.1 _ (fun (p : UpperTriangleIndex g) t => τ t p.1.1 p.1.2) (c l a) (fun p => c7 _ _) (k1 l a)) x3
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [k2, sy, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (keeps_int _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, x5,
        ← tw_eq]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 x4))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := disc_of (Q := fun d σ => (∀ P ∈ 𝒢, eval (thetaNull₂ M σ) P = 0) ∧ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent σ))
    (fun d z h => ⟨f2 _ h.1, (k2 d z).1 h.2⟩) ((j3 g).1.mem_nhds (hs _)) a3
  rw [sy, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, arc_of_disc _ _ _ this⟩

end SiegelEffective.C
