import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace SteinbergRankThree.Gauss.Exponent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField MeasureTheory Set

variable {K F : Lin} [Tensor K] [Tensor F] {s t d θ : ℝ}

theorem excess_point₂ (x : Galois.Point F K) (N A : F.Sub Unit) : exc (x N) (x (N ⊓ A)) = exc N A := by
  rw [excess_of_ge₂ (x.mono inf_le_left), x.rk_eq, x.rk_eq, excess_eq_rank_sub_rank_inf₂]

theorem point_kernel (x : Galois.Point F K) {N A N' A' : F.Sub Unit} {T : Set Site} (n : On T N) (a : On T A) (n' : On Tᶜ N') (a' : On Tᶜ A') :
    x (N ⊓ N' ⊓ (A ⊔ A')) = x N ⊓ x N' ⊓ (x (N ⊓ A) ⊔ x (N' ⊓ A')) := by
  have b : On T (N ⊓ A) := by sites
  have b' : On Tᶜ (N' ⊓ A') := by sites
  have r {L : Lin} [Tensor L] (X Y : L.Sub Unit) : rk (X ⊓ Y) = rk X - exc X Y := by rw [excess_eq_rank_sub_rank_inf₂]; ring
  have e : N ⊓ N' ⊓ (N ⊓ A ⊔ N' ⊓ A') = N ⊓ N' ⊓ (A ⊔ A') := eq_of_le_of_rk_le (by gcongr <;> exact inf_le_right) <| by
    rw [r (N ⊓ N'), r (N ⊓ N'), Maass.excess_inf_sup_of_on_compl₂ n a n' a', Maass.excess_inf_sup_of_on_compl₂ n b n' b']; simp [excess_eq_rank_sub_rank_inf₂]
  have i : x (N ⊓ N') = x N ⊓ x N' := x.map_inf_of_indep (by sites)
  have j : x (N ⊓ A ⊔ N' ⊓ A') = x (N ⊓ A) ⊔ x (N' ⊓ A') := x.map_sup_of_indep (by sites)
  refine eq_of_le_of_rk_le ?_ ?_
  · rw [← e, ← i, ← j]; exact le_inf (x.mono inf_le_left) (x.mono inf_le_right)
  · rw [r, Maass.excess_inf_sup_of_on_compl₂ (x.on n) (x.on b) (x.on n') (x.on b'), excess_point₂, excess_point₂, ← i, x.rk_eq, x.rk_eq, r (N ⊓ N'), Maass.excess_inf_sup_of_on_compl₂ n a n' a']

theorem integral_le_off {f : ℝ → ℝ} (i : IntervalIntegrable f volume 0 θ) (z : 0 ≤ θ) (l : s ≤ t) (a : ∀ u, f u ≤ d + 1)
    (b : ∀ u ≤ θ, u ∉ Ioc s t → f u ≤ d) : ∫ u in 0..θ, f u ≤ θ * d + (t - s) := by
  have j : Integrable ((Ioc s t).indicator (1 : ℝ → ℝ)) := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  refine (intervalIntegral.integral_mono_on z i ((intervalIntegrable_const (c := d)).add j.intervalIntegrable) fun u m => ?_).trans ?_
  · by_cases h : u ∈ Ioc s t
    · rw [indicator_of_mem h]; exact a u
    · rw [indicator_of_notMem h, add_zero]; exact b u m.2 h
  rw [intervalIntegral.integral_add intervalIntegrable_const j.intervalIntegrable]
  refine add_le_add (by simp) ?_
  rw [intervalIntegral.integral_of_le z]
  exact (setIntegral_le_integral j (.of_forall (indicator_nonneg (by simp)))).trans (by simp [integral_indicator_one, l])

variable [ValuedField K] {ι : Type} [Finite ι] {M Y Z : K.Mod ι}

theorem expProb_sup_le (Y : K.Mod ι) (l : Z ≤ M) (w : Z ≲ ball 0) : expProb M (Y ⊔ Z) t ≤ expProb M Y t + expProb M Z t := by
  simp only [expProb_eq_rkLead, ← add_div]
  refine div_le_div_of_nonneg_right (ge_of_tendsto ((tendsto_rkLead M Z t).const_add _) (eventually_nhdsWithin_of_forall fun u (h : t < u) => ?_)) (by simp)
  obtain ⟨X, -, x, r⟩ := exists_generators Z (twist u M) w
  have a := rkLead_le_add_rk M (Y := Y ⊔ Z) (Z := Y ⊔ twist u M) (A := span X) (by have := le_sub_span X; order) t
  have c := le_rkLead_add_swap M Z (s := u) (t := 0 - u) (by simp)
  rw [rkLead_sup_twist _ _ h] at a
  rw [inf_of_le_right l, ← rkLead_twist, rkLead.eq_1 Z, twist_zero] at c
  linarith

theorem expProb_inf {N : K.Sub ι} (A : K.Sub ι) (l : Y ≤ lat N) : expProb (lat N ⊔ sub (N ⊓ A)) Y = expProb (lat N ⊔ sub A) Y := by
  have n : lat N ≤ sub N := inf_le_left
  rw [← expProb_inf_target n (l.trans n) A, sup_inf_assoc_of_le _ n, inf_comm, Hom.map_inf]

theorem expLaw_univ_le (w : Y ≲ M) : (expLaw M Y).real univ ≤ 1 :=
  le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop (expLaw M Y))) fun t =>
    (expLaw_Iic M Y t w).trans_le (expProb_le_one ..)

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s t)

theorem conv_Iic_le (a : μ.real univ ≤ 1) (b : ν.real univ ≤ 1) : (μ ∗ ν).real (Iic (s + t)) ≤ μ.real (Iic s) + ν.real (Iic t) := by
  rw [Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  refine (measureReal_mono (s₂ := Iic s ×ˢ univ ∪ univ ×ˢ Iic t) fun p => by simp; grind).trans ((measureReal_union_le ..).trans ?_)
  rw [measureReal_prod_prod, measureReal_prod_prod]
  exact add_le_add (mul_le_of_le_one_right measureReal_nonneg b) (mul_le_of_le_one_left measureReal_nonneg a)

theorem le_conv_Iic : μ.real (Iic s) * ν.real (Iic t) ≤ (μ ∗ ν).real (Iic (s + t)) := by
  rw [Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Iic, ← measureReal_prod_prod]
  exact measureReal_mono fun p m => add_le_add (α := ℝ) m.1 m.2

end SteinbergRankThree.Gauss.Exponent
