import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.MaassForms.Variety.Systems

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField MeasureTheory
noncomputable section

variable {K : Lin} [Tensor K] [ValuedField K] {Y Y' A A' : K.Sub Unit} {S : Set Site} {t u θ c : ℝ}

def short (Y A : K.Sub Unit) (t : ℝ) : ℝ := len (lat Y) (sub A ⊔ ball t)

theorem short_nonneg : 0 ≤ short Y A t := len_nonneg ..

theorem short_of_nonpos (h : t ≤ 0) : short Y A t = 0 := len_of_le (le_sup_of_le_right (inf_le_right.trans (ball_le_ball h)))

theorem short_eq (h : 0 ≤ t) : short Y A t = t * excMod t Y A := by
  obtain rfl | h := h.eq_or_lt
  exacts [by rw [short_of_nonpos le_rfl, zero_mul], (mul_excMod Y A).symm]

@[simp] theorem short_perm (g) : short (perm g Y) (perm g A) t = short Y A t := by
  obtain h | h := le_total t 0
  exacts [by simp [short_of_nonpos h], by simp [short_eq h]]

@[simp] theorem short_bot : short ⊥ A t = 0 := len_of_le (by simp [lat])

abbrev divisors (Y A : K.Sub Unit) : Measure ℝ := expLaw (lat (Y ⊔ A) ⊔ sub A) (lat Y)

theorem short_eq_mean {N} (y : Y ≤ N) (a : lat (N ⊔ A) ≤ lat N ⊔ sub A) :
    short Y A t = exc N A * ∫ e, max (t - e) 0 ∂expLaw (lat N ⊔ sub A) (lat Y) := by
  have l : lat Y ≤ lat N ⊔ sub A := le_sup_of_le_left (by gcongr)
  have e : lat N ⊔ sub A = lat (N ⊔ A) ⊔ sub A := le_antisymm (by gcongr; simp) (by simpa)
  rw [← lat_sup_sub, ← len_twist_eq_mean _ _ _ (.of_le l), e, short, ← len_inf, ← len_inf _ (twist _ _)]
  congr 1
  have b : lat Y ≤ sub (N ⊔ A) := inf_le_left.trans (by gcongr; exact le_sup_of_le_left y)
  have c : sub A ≤ sub (N ⊔ A) := by simp
  rw [Hom.map_sup, twist_lat, twist_sub, inf_sup_assoc_of_le _ c, ← inf_assoc, inf_eq_left.2 b, sup_comm]

theorem integrable_short {M : K.Mod Unit} (l : lat Y ≤ M) (t : ℝ) : Integrable (fun e => max (t - e) 0) (expLaw M (lat Y)) :=
  .of_bound (by fun_prop) (max t 0) <| (ae_le_exponent (s := 0) (by simpa using l)).mono fun e h => by
    rw [Real.norm_of_nonneg (le_max_right ..)]; gcongr; linarith

theorem short_mono (h : t ≤ u) : short Y A t ≤ short Y A u := len_mono_right _ (sup_le_sup_left (ball_le_ball h) _)

theorem mass_le_one {M : K.Mod Unit} (l : lat Y ≤ M) : (expLaw M (lat Y)).real .univ ≤ 1 :=
  le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop _)) fun t =>
    (expLaw_Iic M (lat Y) t (.of_le l)).trans_le (expProb_le_one ..)

theorem lat_le_target (Y A : K.Sub Unit) : lat Y ≤ lat (Y ⊔ A) ⊔ sub A := le_sup_of_le_left (by gcongr; simp)

theorem short_eq_integral (Y A : K.Sub Unit) (t) : short Y A t = exc Y A * ∫ e, max (t - e) 0 ∂divisors Y A := by
  rw [short_eq_mean (N := Y ⊔ A) le_sup_left (by simp)]; simp [exc]

theorem short_add_le (h : 0 ≤ u) : short Y A (t + u) ≤ short Y A t + exc Y A * u := by
  have l := lat_le_target Y A
  rw [short_eq_integral, short_eq_integral, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((integral_mono (integrable_short l _) ((integrable_short l t).add (integrable_const u)) fun e => ?_).trans ?_) (exc_nonneg ..)
  · simp only [Pi.add_apply]; grind
  · rw [integral_add' (integrable_short l t) (integrable_const u), integral_const, smul_eq_mul]; grw [mass_le_one l, one_mul]

theorem short_inf (y : On S Y) (a : On S A) (y' : On Sᶜ Y') (a' : On Sᶜ A') :
    short (Y ⊓ Y') (A ⊔ A') t = exc Y A * ∫ e, short Y' A' (t - e) ∂divisors Y A := by
  have n : On S (Y ⊔ A) := by sites
  have n' : On Sᶜ (Y' ⊔ A') := by sites
  have l : Y ⊓ Y' ≤ (Y ⊔ A) ⊓ (Y' ⊔ A') := inf_le_inf le_sup_left le_sup_left
  have law := expLaw_mul_target (.of_le (lat_le_target Y A)) (.of_le (lat_le_target Y' A'))
  rw [lat_mul_lat, lat_mul_lat] at law
  have r := excess_inf_sup_of_on_compl₂ n a n' a'
  rw [short_eq_mean l, law, integral_conv (law ▸ integrable_short (le_sup_of_le_left (by gcongr lat ?_)) t), r]
  · simp only [short_eq_integral, integral_const_mul, sub_sub, mul_assoc]; simp [exc]
  · refine (lat_sup (red.map_sup_of_rk ?_)).trans_le (sup_le_sup_left inf_le_left _)
    have s := excess_inf_sup_of_on_compl₂ (red.on n) (red.on a) (red.on n') (red.on a')
    rw [excess_of_ge₂ (red.mono (le_sup_right : A ≤ _)), excess_of_ge₂ (red.mono (le_sup_right : A' ≤ _)), ← red.map_inf_of_indep (by sites),
      ← red.map_sup_of_indep (Q := A) (Q' := A') (by sites), exc] at s
    rw [excess_of_ge₂ (le_sup_right : A ≤ _), excess_of_ge₂ (le_sup_right : A' ≤ _), exc] at r
    simp only [Spec.rk_eq] at s; linarith

theorem short_inf_le (y : On S Y) (a : On S A) (y' : On Sᶜ Y') (a' : On Sᶜ A') (h : ∀ u ∈ Set.Icc 0 θ, short Y' A' (t + u) ≤ short Y' A' t + c * u) :
    short (Y ⊓ Y') (A ⊔ A') (t + θ) ≤ exc Y A * short Y' A' t + c * short Y A θ := by
  have l := lat_le_target Y A
  have i := (integrable_short l θ).const_mul c
  rw [short_inf y a y' a', short_eq_integral Y, mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg (.of_forall fun _ => short_nonneg) ((integrable_const (short Y' A' t)).add i) ?_).trans ?_) (exc_nonneg ..)
  · filter_upwards [ae_le_exponent (s := 0) (by rwa [twist_zero])] with e p
    obtain q | q := le_total (θ - e) 0
    · simpa [max_eq_right q] using short_mono (by linarith)
    · simpa [max_eq_left q, add_sub] using h _ ⟨q, by linarith⟩
  · rw [integral_add' (integrable_const _) i, integral_const, integral_const_mul]
    exact add_le_add_left (mul_le_of_le_one_left short_nonneg (mass_le_one l)) _

theorem short_add_le_of_le (p : 0 < θ) (h : u ∈ Set.Icc 0 θ) : short Y A (t + u) ≤ short Y A t + short Y A (t + θ) / θ * u := by
  have i := integrable_short (lat_le_target Y A)
  have := integral_mono (i (t + u)) ((i t).add ((i (t + θ)).const_mul (u / θ))) fun e => by
    obtain ⟨c, rfl⟩ : ∃ c, u = c * θ := ⟨u / θ, by field_simp⟩
    have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left h.1 p
    have c1 : c ≤ 1 := (mul_le_iff_le_one_left p).1 h.2
    simp only [Pi.add_apply, mul_div_cancel_right₀ _ p.ne']
    exact max_le (by nlinarith [le_max_left (t - e) 0, le_max_right (t - e) 0, le_max_left (t + θ - e) 0]) (by positivity)
  rw [integral_add' (i t) ((i _).const_mul _), integral_const_mul] at this
  simp only [short_eq_integral]
  exact (mul_le_mul_of_nonneg_left this (exc_nonneg ..)).trans_eq (by ring)

end
end SteinbergRankThree.Frobenius.Radius
