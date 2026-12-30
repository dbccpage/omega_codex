import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.Local
import Gln.GaussianModel.RankTwo.BaseField.Covers.CongruentRoots
import Gln.GaussianModel.RankTwo.BaseField.Covers.Periods
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces

namespace RankTwoForms.Arithmetic.Values
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Graphs GaussianFoundations.Integers RankTwoForms.Square Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)
open Real (log)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {ι : Type} [Finite ι] {Z : Flow} {B : L.Sub ι} {θ ε : ℝ}

scoped instance (D : PrimeDivisors L RayPrime) : (most D).NeBot := Motives.PrimeWeights.neBot_most D

variable (Q : Square Θ) [Q.Crossings] [Q.Taylor]

theorem most_le_huge : most Θ.primes ≤ Q.huge := fun _ m => most_iff.1 (Taylor.most m)

theorem eventually_regular : ∀ᶠ x in most Θ.primes, 0 < Q.unit x ∧ 0 < ord (Θ.primes.div x.1) x.2 ∧ RegularPlace x.2 := by
  refine Eventually.and (most_le_huge Q (mem_inf_of_left (mem_inf_of_right (mem_principal_self _))))
    (most_le_likely (likely_of_ae (.of_forall fun p => ?_)))
  filter_upwards [ae_order_pos Θ.primes p, (placesOver_ac Θ.primes p).ae_le (ae_ord_eq_order (Θ.primes.div p))] with v o e
  replace o := o.trans_eq (Eq.symm e)
  exact ⟨o, (hasOrder_ord (Θ.primes.div_nonneg p) o).regular o⟩

theorem tendsto_taylor {A B : Posn → L.Sub ι} (a : IsRat Θ ⊤ A) (b : IsRat Θ ⊤ B) (p : 0 < θ) :
    Tendsto (fun x : PrimePlace L => exc (redAt x.2 (θ * Q.unit x) (A x.1.frob)) (redAt x.2 (θ * Q.unit x) (B x.1.frob))) (most Θ.primes)
      (𝓝 (Q.taylor θ 0 A B)) := by
  refine (((Taylor.tendsto le_top (a.isFn (Q := Q) le_top) (b.isFn le_top)).tendsto_at (a := (θ, 0)) ⟨p, trivial⟩).mono_left (most_le_huge Q)).congr' ?_
  filter_upwards [eventually_regular Q] with x h
  simp only [zero_add, reductionRankModulo, excTo_div h.2.2 (mul_pos p h.1)]

variable [HasCopies L] [Nonempty Θ.Over]

theorem tendsto_taylor_tr (b : Θ.field B) : Tendsto (fun θ => Q.taylor θ 0 (Θ.tr · B) fun _ => B) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y, r, h⟩ := Taylor.value 0 le_rfl (IsRat.isFn (Q := Q) (.tr b) le_rfl)
  generalize Q.value (Θ.tr · B) 0 = Y at y r h
  suffices B = Y by subst this; exact h
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 ((ge_of_tendsto h (eventually_nhdsWithin_of_forall fun θ p => ?_)).antisymm (exc_nonneg ..)))
    (r.trans (tendsto_const_nhds.congr fun t => ((Θ.tr t).rk_eq b).symm).limUnder_eq).le
  suffices dist B Y ≤ 2 * Q.taylor θ 0 (Θ.tr · B) (fun _ => Y) + (rk Y - rk B) by linarith [dist_eq_two_mul_excess B Y]
  refine le_of_tendsto_of_tendsto ((ThetaPeriods.unramified Θ b y).mono_left most_le_likely)
    (((tendsto_taylor Q (.tr b) (.const (X := Y) trivial) p).const_mul 2).add_const _) ?_
  filter_upwards [eventually_regular Q, most_le_likely (ThetaPeriods.period Θ)] with x h per
  have := h.2.2.rk_val_sup_le (mul_pos p h.1) (Θ.tr x.1.frob B) Y
  rw [per ι B b] at this
  simp only [dist_eq_two_mul_excess, exc, Spec.rk_eq]
  linarith

variable [Q.Reciprocity]

theorem exists_crossing_base (b : Θ.field B) (p : 0 < θ) (e : 0 < ε) :
    ∃ s : ℝ, ∀ᶠ x in most Θ.primes, locDist x.2 (θ * Q.unit x) (Θ.tr (s, 0) B) (Θ.tr ((s, 0) + x.1.frob) B) < ε := by
  obtain ⟨h, l, pos⟩ := (((tendsto_taylor_tr Q b).eventually_lt_const (half_pos e)).and self_mem_nhdsWithin).exists
  replace pos : 0 < h := pos
  have add (s t) : Θ.tr t (Θ.tr s B) = Θ.tr (s + t) B := Θ.cover.act.apply_apply _ _ b
  have mem s : Θ.field (Θ.tr s B) := Θ.cover.act.mem _ b
  have := Reciprocity.taylor_scale (Q := Q) (log (θ / h), 0) (log (θ / h), 0) 0 ⟨IsRat.isFn (.tr b) le_rfl, mem⟩ ⟨IsRat.isFn (.const b) le_rfl, fun _ => b⟩ pos
  rw [Real.exp_log (div_pos p pos), div_mul_cancel₀ _ pos.ne', add_sub_cancel_right] at this
  use log (θ / h)
  generalize ((log (θ / h), 0) : Posn) = s at this ⊢
  rw [← this, show Square.scale Θ s s (Θ.tr · B) = (Θ.tr · (Θ.tr s B)) from funext fun t => by
    rw [Square.scale, add, add, add_sub_cancel_right, add_comm]] at l
  filter_upwards [(tendsto_taylor Q (.tr (mem s)) (.const (X := Θ.tr s B) trivial) p).eventually_lt_const l, eventually_regular Q] with x l r
  rw [r.2.2.locDist_eq (mul_pos p r.1), dist_comm, dist_eq_two_mul_excess, ← add, Spec.rk_eq, Spec.rk_eq, (Θ.tr _).rk_eq (mem s)]
  linarith

theorem exists_crossing (N : Cover Θ Z) (b : N.field B) (p : 0 < θ) (e : 0 < ε) : ∃ s, ∀ z, N.posn z = (s, 0) → ∀ᶠ x in most Θ.primes,
    ∀ u ∈ N.act.periods x.2, N.posn u = x.1.frob → locDist x.2 (θ * Q.unit x) (N.act z B) (N.act (z * u) B) ≤ ε := by
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨δ, d, n, pos, κ, _, C, c, norm⟩ := N.exists_norm b e'
  refine (exists_crossing_base Q c (mul_pos pos p) d).imp fun s h z hz => ?_
  filter_upwards [h, eventually_regular Q, most_le_likely (N.dist_period (N.act.mem z b) e')] with x h r defect u per hu
  obtain ⟨g, g0, l⟩ := norm x.2 z (z * u) _ (mul_pos p r.1).le (by
    rwa [← mul_assoc, N.apply_eq_tr _ c, N.apply_eq_tr _ c, N.toLogPosition_mul, hz, hu])
  have h₁ := defect 1 (fun _ _ _ m => by rw [N.act.one_apply m]) (z⁻¹ * (g * z)) (by simp [g0])
  have h₂ := (le_locDist ..).trans l
  have h₃ := locDist_le_add x.2 (θ * Q.unit x) (N.act z B) (N.act (z * u) B) (N.act z B) (N.act (g * (z * u)) B)
  rw [mul_one, N.act.apply_apply _ _ b, mul_inv_cancel_left] at h₁
  rw [← mul_assoc] at h₂ h₃ l
  rw [N.act.val_mul per b] at h₂
  rw [dist_self, N.act.dist_mul b b] at h₃
  linarith

end RankTwoForms.Arithmetic.Values
