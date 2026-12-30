import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice

namespace SteinbergRankThree.Descent.Slopes
open GaussianFoundations GaussianFoundations.Nullstellensatz HarderNarasimhanLattice Filter Topology Set MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L] [RankLattice L] {P : L → Prop} {d φ G : L → ℝ} {a b : L} {s t u v c ε : ℝ}

theorem le_of_second_order {D r : ℝ → ℝ} (m : Antitone r) (l : u ≤ v) (h : ∀ s t, u ≤ s → s ≤ t → t ≤ v → D s ≤ D t + (t - s) * (r s - r t)) : D u ≤ D v := by
  have := Shadow.le_of_second_order (D := fun s => D (projIcc u v l s)) (r := fun s => r (projIcc u v l s)) (fun s t k => by
    have o : (projIcc u v l s).1 ≤ projIcc u v l t := monotone_projIcc l k
    have n := abs_projIcc_sub_projIcc l (c := t) (d := s)
    rw [abs_of_nonneg (sub_nonneg.2 o), abs_of_nonneg (sub_nonneg.2 k)] at n
    linarith [h _ _ (projIcc u v l s).2.1 o (projIcc u v l t).2.2, mul_le_mul_of_nonneg_right n (sub_nonneg.2 (m o))]) l
  simpa using this

theorem sweep (S : HarderNarasimhanLattice P rk d) [S.IsComplete] (p : Pair P a b) (l : u ≤ v) (lo : S.QuotientSlopesGe a b u) (hi : S.Le a b v) (f : L → ℝ → ℝ) (c0 : 0 ≤ c)
    (H : ∀ x y s t, Pair P x y → a ≤ x → y ≤ b → u ≤ s → s ≤ t → t ≤ v → S.QuotientSlopesGe x y s → S.Le x y t → (∀ w ∈ Icc s t, S.step a b w ∈ Icc x y) →
      f y s ≤ f x t + c * (t - s) * (rk y - rk x)) : f b u ≤ f a v := by
  have := le_of_second_order (D := fun s => f (S.step a b s) s) (r := fun s => c * rk (S.step a b s))
    (fun _ _ k => mul_le_mul_of_nonneg_left (rk_mono (S.step_anti p k)) c0) l fun s t i j k => by
      linear_combination H _ _ s t (S.pair_steps p j) (S.le_step p _) (S.step_le p _) i j k ((S.ge_step p _).quot (S.le_step p _))
        ((S.le_quot_step p _).sub (S.step_le p _)) fun _ w => ⟨S.step_anti p w.2, S.step_anti p w.1⟩
  rw [(S.step_eq_right p).2 lo] at this
  linear_combination this + H _ _ v v (S.pair_step p v) le_rfl (S.step_le p _) l le_rfl le_rfl (S.ge_step p _) (hi.sub (S.step_le p _))
    fun _ w => ⟨S.le_step p _, S.step_anti p w.1⟩

variable (S : HarderNarasimhanLattice P rk d) (T : HarderNarasimhanLattice P rk fun X => φ X + ε * d X) (f : Supermodular φ 0 1) (e0 : 0 < ε)
include f e0

theorem ge_neg_inv_of_ge_nonneg_for_price (s0 : 0 ≤ s) (lo : T.QuotientSlopesGe a b s) : S.QuotientSlopesGe a b (-ε⁻¹) := fun U u l l' => le_of_mul_le_mul_left (by
  linear_combination lo U u l l' + f.le l' + s * rk_mono l' - (rk b - rk U) * mul_inv_cancel₀ e0.ne') e0

variable [S.IsComplete] (safe : ∀ x y μ, Pair P x y → S.Le x y μ → G y - G x ≤ μ * (φ y - φ x))
include safe

theorem piece (p : Pair P a b) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) (lo : T.QuotientSlopesGe a b s) (hi : T.Le a b t) :
    G b - G a ≤ s * (d b - d a) + 2 * ε⁻¹ * (t - s) * (rk b - rk a) := by
  have one := mul_inv_cancel₀ e0.ne'
  have := sweep S p (neg_le_self (inv_pos.2 e0).le) (ge_neg_inv_of_ge_nonneg_for_price S T f e0 s0 lo)
    (fun U u l l' => le_of_mul_le_mul_left (by nlinarith [hi U u l l', f.ge l, rk_mono l, congrArg (· * (rk U - rk a)) one]) e0)
    (fun U μ => G U - s * d U - μ * (φ U - φ a + ε * (d U - d a) - s * (rk U - rk a) - (t - s) * (rk b - rk a))) two_pos.le fun U V μ ν q l l' i j _ ge le _ => by
      have : 0 ≤ s + 1 + μ * ε := by nlinarith
      have := sub_nonneg.2 j; have := sub_nonneg.2 st
      linear_combination safe U V ν q le + (s + 1 + μ * ε) * ge U q.1 le_rfl q.le + le V q.2 q.le le_rfl + ε * μ ^ 2 * rk_mono q.le +
        (ν - μ) * (f.le q.le + hi U q.1 l (q.le.trans l') + (t - s) * rk_mono (q.le.trans l'))
  linear_combination this + ε⁻¹ * lo a p.1 le_rfl p.le

theorem le_integral_step [T.IsComplete] (p : Pair P a b) (lo : T.QuotientSlopesGe a b 0) (hi : T.Le a b 1) :
    IntegrableOn (fun s => d (T.step a b s)) (Icc 0 1) ∧ G b - G a + d a ≤ ∫ s in 0..1, d (T.step a b s) := by
  have low {x w} (w0 : 0 ≤ w) (m : P x) (l : a ≤ x) := ge_neg_inv_of_ge_nonneg_for_price S T f e0 w0 (T.ge_step p w) x m l
  have int : IntegrableOn (fun s => d (T.step a b s)) (Icc 0 1) := by
    have m : AntitoneOn (fun s => d (T.step a b s) + ε⁻¹ * rk (T.step a b s)) (Icc 0 1) := fun s m t _ l => by
      linear_combination low m.1 (T.step_mem p t) (T.le_step p t) (T.step_anti p l)
    have n : AntitoneOn (fun s => rk (T.step a b s)) (Icc 0 1) := fun _ _ _ _ l => rk_mono (T.step_anti p l)
    exact ((m.integrableOn_isCompact isCompact_Icc).sub ((n.integrableOn_isCompact isCompact_Icc).const_mul ε⁻¹)).congr (.of_forall (by simp))
  have i {s t} (m : s ∈ Icc 0 1) (n : t ∈ Icc 0 1) := (int.mono_set (uIcc_subset_Icc m n)).intervalIntegrable
  have := sweep T p zero_le_one lo hi (fun U s => G U - s * d U + ∫ w in 0..s, d (T.step a b w)) (c := 3 * ε⁻¹) (by positivity)
    fun U V s t q l _ s0 st t1 ge le m => by
      have j := i ⟨s0, st.trans t1⟩ ⟨s0.trans st, t1⟩
      have := intervalIntegral.integral_mono_on st (intervalIntegrable_const (c := d U - ε⁻¹ * (rk V - rk U))) j fun w n => by
        linear_combination low (s0.trans n.1) q.1 l (m w n).1 + ε⁻¹ * rk_mono (m w n).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linear_combination piece S T f e0 safe q s0 st t1 ge le + this + intervalIntegral.integral_add_adjacent_intervals (i (s := 0) (by simp) ⟨s0, st.trans t1⟩) j
  exact ⟨int, by rw [intervalIntegral.integral_same] at this; linarith⟩

end SteinbergRankThree.Descent.Slopes
