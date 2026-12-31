import Gln.ZilberPink.SiegelEffective.GoodLevels.LevelBounds
import Gln.ZilberPink.SiegelEffective.GoodLevels.Markings
import Gln.ZilberPink.SiegelEffective.EffectiveSizes.HalfLines
import Gln.ZilberPink.Siegel.AuxiliaryFunction.Basic
import Gln.ZilberPink.Siegel.AuxiliaryFunction.Statement

set_option autoImplicit false

noncomputable section
namespace SiegelEffective.G
open SiegelZilberPink SiegelZilberPink.N Matrix

theorem tw_ack (k x : ℕ) : powerTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tw_succ, pow_add]
    have h1 : 2 ^ powerTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ powerTower k x = z at h1 ⊢
    omega

theorem E_ack {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ]
    refine (tw_ack _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem start_ack (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem good_of (l1 : L1) (l2 : L2) (j2 : AxSchanuelOnArc.J2) (a1d : AxSchanuelOnArc.A1d) (t3 : AxSchanuelOnArc.T3) (conn : AxSchanuelOnArc.ThetaConnectionExists) (asu : AxSchanuelOnArc.AxSchanuelUniformisation)
    (p1 : ScaleAuxiliaryFunction.P1) : EffectiveGoodLevel := by
  intro g M hM hd
  obtain ⟨hred, hbase, hconj, hsz, hrel⟩ := closed
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, Big R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (E_ack (start_ack g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have dv : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have hM4 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : Big M := (hR.E 4).mono hM4
  have gM : g ≤ M := (up0 4 hg).trans hM4
  have r0 := red_pos g
  have r1 := red_le hR hg
  have rM : red g ≤ M := le_trans (by omega) ((up r1).trans hM4)
  have dB : ∀ n, n ≤ E 1 R → thetaBaseLevel g n * thetaImageLevel g ∣ M := fun n hn => dv _ (Nat.mul_pos (thetaBaseLevel_pos g n) (thetaImageLevel_pos g))
    (up (j := 2) (E_E 1 1 R ▸ levB_mul_levI_le (hR.E 1) (up0 1 hg) (by omega) hn))
  obtain ⟨d4, b1, dc⟩ := hbase g (red g) M r0 hM ((dvd_mul_right _ _).trans (dB _ (by omega)))
  obtain ⟨-, b8, -⟩ := hbase g (8 * red g) M (by omega) hM ((dvd_mul_right _ _).trans (dB _ r1))
  have c0 : (0 : ℝ) < 1 / red g := by positivity
  rw [show (1 : ℝ) / ((8 * red g : ℕ) : ℝ) = 1 / red g / 8 by push_cast; ring] at b8
  have hL : Lvl g M (QuarterTransversals g M) := ⟨hM, d4, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((hred g).1 τ hτ).imp fun γ h => (hred g).2 _ h, A1x g _ c0, b8⟩
  have s1 := (hsz g).2 M hM (dv _ (hsz g).1 (levS_le tw_size hR hg (num_le hR)))
  have s2 := sz_le tw_size bM gM le_rfl (num_le bM)
  have q1 := (hrel g).2 M hM (dv _ (hrel g).1 (up (levR_le hR hg)))
  have q2 : rel g M ≤ E 20 M := up (rel_le bM gM le_rfl)
  have e1 : dec g (red g) ≤ E 20 M := up (dec_le bM gM rM)
  have s3 : szA ThetaHeightTheory.size g M ≤ E 20 M := up s2.1
  have s4 : szB ThetaHeightTheory.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := le_E 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (low_le bM gM le_rfl).2
  generalize E 20 M = b at q2 e1 s3 s4 h1 h2 ⊢
  generalize szA ThetaHeightTheory.size g M = A at s1 s3
  generalize szB ThetaHeightTheory.size g = B at s1 s4
  have e0 : (0 : ℝ) < dec g (red g) := Nat.cast_pos.2 (by unfold dec; positivity)
  have e2 : (dec g (red g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have e3 : 1 / (b : ℝ) ≤ 1 / dec g (red g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (low_le hR hg hg).1).trans hM4, ⟨h1, h2⟩, dv 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    ThetaGaloisAction.gal1At l1 l2 (fun L h h' => ?_) (hconj g) hM (dB 1 (by omega)), AxSchanuelOnArc.asAt j2 a1d t3 conn asu hL,
    ⟨(hred g).1, (hred g).2, rM.trans h1⟩, b1, fun τ hτ => ?_, fun τ k _ c₀ y k1 k2 k3 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨k1, k2, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at k2
    exact ⟨k1, _, k2⟩
  · obtain ⟨⟨i, k1⟩, k2, k3⟩ := dc τ hτ
    refine ⟨⟨i, e3.trans k1⟩, fun i => (k2 i).trans e2, fun T hT => (k3 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e3
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y k1 k2 k3).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 s3)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) s4) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, ps, pv⟩ := q1.1 c
    exact ⟨P, p0, ps.mono q2 (pow_le_pow_right₀ one_le_two q2), fun τ hτ s => pv s τ hτ⟩
  · obtain ⟨P, p0, ps, pv⟩ := q1.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ ps).1.trans q2), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, gd, ← det_transpose]
      exact pv s τ hτ

end SiegelEffective.G
