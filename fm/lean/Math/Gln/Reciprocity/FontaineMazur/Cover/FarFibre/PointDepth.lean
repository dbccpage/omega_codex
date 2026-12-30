import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.ChartExists

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

theorem eventually_apply_frob_eq_zero (hs : HasCompactSupport D) (x : Pt K) :
    ∀ᶠ p : ℕ in atTop, ∀ g, D ((Pt.frob p g)⁻¹ * x) = 0 := by
  obtain ⟨R, -, near⟩ := exists_livesNear hs
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (R + x.u)] with p hp g
  exact near.eq_zero (lt_abs.2 (.inr (by simp at hp ⊢; linarith)))

namespace Places

variable (V)

def weight (D : Pt K → ℝ) (x : Pt K) (p : ℕ) (g : K) : ℝ := ((Pt.frob p g)⁻¹ * x).freq * D ((Pt.frob p g)⁻¹ * x)

theorem integrable_weight (hD : Continuous D) (x : Pt K) (p : ℕ) : Integrable (weight D x p) (law.weighted p) :=
  law.integrable_weighted p (by unfold weight; fun_prop)

omit [SheetGroup K] in
theorem weight_nonneg (hD : 0 ≤ D) (x : Pt K) (p : ℕ) : 0 ≤ weight D x p := fun _ => mul_nonneg (Pt.frequency_pos₂ _).le (hD _)

theorem eventually_depthAt_eq (hs : HasCompactSupport D) (x : Pt K) :
    ∀ᶠ N in atTop, V.depthAt D x = ∑ p ∈ .range N, V.chart p (weight D x p) := by
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_apply_frob_eq_zero hs x)] with N hN
  refine finsum_eq_sum_of_support_subset _ fun p hp => by_contra fun no => hp ?_
  simp [hN p (by simpa using no)]

theorem depthAt_nonneg (hD : IsBump D) (x : Pt K) : 0 ≤ V.depthAt D x :=
  finsum_nonneg fun p => (V.chart p).nonneg (integrable_weight hD.continuous x p) (weight_nonneg hD.nonneg x p)

theorem depthAt_add (hD : Continuous D) (sD : HasCompactSupport D) (hF : Continuous F) (sF : HasCompactSupport F)
    (x : Pt K) : V.depthAt (D + F) x = V.depthAt D x + V.depthAt F x := by
  obtain ⟨N, a, b, c⟩ := ((V.eventually_depthAt_eq sD x).and ((V.eventually_depthAt_eq sF x).and
    (V.eventually_depthAt_eq (sD.add sF) x))).exists
  rw [a, b, c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (V.chart p).map_add (integrable_weight hD x p) (integrable_weight hF x p)]
  exact congrArg _ (funext fun _ => mul_add ..)

theorem depthAt_smul (a : ℝ) (hD : Continuous D) (sD : HasCompactSupport D) (x : Pt K) :
    V.depthAt (a • D) x = a • V.depthAt D x := by
  obtain ⟨N, b, c⟩ := ((V.eventually_depthAt_eq sD x).and
    (V.eventually_depthAt_eq (D := a • D) (sD.mul_left (f := fun _ => a)) x)).exists
  rw [b, c, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (V.chart p).map_smul a (integrable_weight hD x p)]
  exact congrArg _ (funext fun _ => mul_left_comm ..)

theorem depthAt_inf_eq_zero (hD : IsBump D) (hF : IsBump F) (zero : D ⊓ F = 0) (x : Pt K) :
    V.depthAt D x ⊓ V.depthAt F x = 0 := by
  obtain ⟨N, a, b⟩ := ((V.eventually_depthAt_eq hD.3 x).and (V.eventually_depthAt_eq hF.3 x)).exists
  have iD := integrable_weight (law := law) hD.2 x
  have iF := integrable_weight (law := law) hF.2 x
  have nD := weight_nonneg hD.1 x
  have nF := weight_nonneg hF.1 x
  rw [b]
  refine Depth.inf_sum_eq_zero (V.depthAt_nonneg hD x) fun p hp => ?_
  rw [inf_comm, a]
  refine Depth.inf_sum_eq_zero ((V.chart p).nonneg (iF p) (nF p)) fun q hq => ?_
  obtain rfl | ne := eq_or_ne p q
  · refine (V.chart p).inf_eq_zero (iF p) (iD p) (funext fun g => ?_)
    have : min (D _) (F _) = 0 := congrFun zero ((Pt.frob p g)⁻¹ * x)
    rw [Pi.inf_apply, weight, weight, ← mul_min_of_nonneg _ _ (Pt.frequency_pos₂ _).le, min_comm, this]; simp
  · exact Depth.inf_eq_zero_of_le ((V.apart_chart (f := fun p => weight D x p + weight F x p)
      (fun p _ => (iD p).add (iF p)) fun p _ => add_nonneg (nD p) (nF p)).disjoint p hp q hq ne)
      ((V.chart p).nonneg (iF p) (nF p)) ((V.chart q).nonneg (iD q) (nD q))
      ((V.chart p).mono (iF p) ((iD p).add (iF p)) (le_add_of_nonneg_left (nD p)))
      ((V.chart q).mono (iD q) ((iD q).add (iF q)) (le_add_of_nonneg_right (nF q)))

theorem isLatticeMap_depthAt (x : Pt K) : Chart.IsLatticeMap (V.depthAt · x) where
  add a b c d := V.depthAt_add a b c d x
  smul a _ b c := V.depthAt_smul a b c x
  inf {D F} hD sD hF sF := by
    have hM : Continuous (D ⊓ F) := hD.min hF
    have sM : HasCompactSupport (D ⊓ F) := sD.inf sF
    have a : IsBump (D - D ⊓ F) := ⟨sub_nonneg.2 inf_le_left, hD.sub hM, sD.sub sM⟩
    have b : IsBump (F - D ⊓ F) := ⟨sub_nonneg.2 inf_le_right, hF.sub hM, sF.sub sM⟩
    have ea := V.depthAt_add a.2 a.3 hM sM x
    have eb := V.depthAt_add b.2 b.3 hM sM x
    rw [sub_add_cancel] at ea eb
    rw [ea, eb, ← inf_add, V.depthAt_inf_eq_zero a b (by rw [← inf_sub, sub_self]), zero_add]

theorem size_depthAt (hD : Continuous D) (hs : HasCompactSupport D) (x : Pt K) :
    size (V.depthAt D x) = x.freq * frobeniusSum law.measure D x := by
  obtain ⟨N, a, b⟩ := ((V.eventually_depthAt_eq hs x).and
    (eventually_forall_ge_atTop.2 (eventually_apply_frob_eq_zero hs x))).exists
  rw [a, frobeniusSum, tsum_eq_sum (s := .range N) fun p hp => by simp [b p (by simpa using hp)], size_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(V.chart p).size_eq (integrable_weight hD x p), law.integral_weighted]
  obtain rfl | pos := p.eq_zero_or_pos
  · simp
  · simp only [weight, Pt.frequency_mul, Pt.frequency_inv, Pt.frequency_frobenius pos, integral_const_mul]; ring

end Places

namespace IsPrecurve

variable (h : IsPrecurve V d S) (hL : IsDivisor L) (hD : IsDivisor D) (hF : IsDivisor F) (hf : IsBump f) (x : Pt K)
include h hL hD hF hf

theorem red_depthAt_le_left (adm : Admissible d (L + Cover.left x F))
    (le : ∀ y u, 0 < f y → 0 < F u → F u + f y / u.freq ≤ D (y * u)) :
    (S (L + D)).red (V.depthAt f x) ≤ (S (L + Cover.left x F)).red (V.depthAt f x) := by
  refine h.red_le_finsum_chart hL hD (hF.left x) adm (j := -1) (by simp) (Places.integrable_weight hf.2 x)
    (Places.weight_nonneg hf.1 x) fun p _ g pos z hz => ?_
  have := le _ _ (pos_of_mul_pos_right pos (Pt.frequency_pos₂ _).le) hz
  rw [zpow_neg_one, min_eq_right (show ((Pt.frob p g)⁻¹ * z).freq ≤ z.freq from
    exp_le_exp.2 (by simp [log_natCast_nonneg]))]
  rw [mul_assoc, mul_inv_cancel_left] at this
  refine le_trans (le_of_eq ?_) this
  simp only [left_apply, Places.weight, Pt.frequency_mul, Pt.frequency_inv]
  field_simp

theorem red_left_le_depthAt (adm : Admissible d (L + D))
    (le : ∀ y u, 0 < f y → 0 < D (y * u) → D (y * u) + f y / u.freq ≤ F u) :
    (S (L + Cover.left x F)).red (V.depthAt f x) ≤ (S (L + D)).red (V.depthAt f x) := by
  refine h.red_le_finsum_chart hL (hF.left x) hD adm (j := 1) (by simp) (Places.integrable_weight hf.2 x)
    (Places.weight_nonneg hf.1 x) fun p _ g pos z hz => ?_
  have := le _ (x⁻¹ * (Pt.frob p g * z)) (pos_of_mul_pos_right pos (Pt.frequency_pos₂ _).le)
  rw [zpow_one, min_eq_left (show z.freq ≤ (Pt.frob p g * z).freq from exp_le_exp.2 (by simp [log_natCast_nonneg]))]
  rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] at this
  refine le_trans (le_of_eq ?_) (this hz)
  simp only [Places.weight, Pt.frequency_mul, Pt.frequency_inv]
  field_simp

end IsPrecurve

end FontaineMazurTheory.Cover
