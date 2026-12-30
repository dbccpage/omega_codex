import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Exponents

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre.Arc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Exponent MeasureTheory

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (w : B.Arc) {N A N' A' : F.Sub Unit} {I J : B.κ.Sub Unit} {s t θ d : ℝ} {T : Set Site}

@[simp] theorem cdf_nonneg : 0 ≤ w.cdf N A I t := expProb_nonneg ..

@[simp] theorem cdf_le_one : w.cdf N A I t ≤ 1 := expProb_le_one ..

theorem cdf_mono (l : I ≤ J) (h : s ≤ t) : w.cdf N A I s ≤ w.cdf N A J t := expProb_mono (lat_mono (w.j.mono l)) h

theorem intervalIntegrable_cdf : IntervalIntegrable (w.cdf N A I) volume s t := Monotone.intervalIntegrable fun _ _ => w.cdf_mono le_rfl

@[simp] theorem cdf_perm (g) : w.cdf (perm g N) (perm g A) (perm g I) = w.cdf N A I := by
  refine .trans ?_ (expProb_move g ..)
  rw [cdf, ← Hom.map_inf, w.x.map_perm, w.x.map_perm, w.j.map_perm, Hom.map_sup, move_lat, move_lat, move_sub]

theorem latticeRank_target_eq_excess : frk (lat (w.x N) ⊔ sub (w.x (N ⊓ A))) = exc N A := by rw [lat_sup_sub, excess_point₂]

def divisorLaw (N A : F.Sub Unit) (I : B.κ.Sub Unit) : Measure ℝ := expLaw (lat (w.x N) ⊔ sub (w.x (N ⊓ A))) (lat (w.j I))

instance : IsFiniteMeasure (w.divisorLaw N A I) := by unfold divisorLaw; infer_instance

variable (n : k N)
include n

theorem cdf_top (p : 0 < exc N A) (h : 0 ≤ t) : w.cdf N A (B.c N) t = 1 := by
  rw [cdf, ← w.const n, ← expProb_sup_sub]
  exact expProb_eq_one (twist_le _ h) (w.latticeRank_target_eq_excess.trans_ne p.ne')

variable (i : I ≤ B.c N)
include i

theorem lat_le_source : lat (w.j I) ≤ lat (w.x N) := lat_mono ((w.j.mono i).trans (w.const n).ge)

theorem divisorLaw_Iic : (w.divisorLaw N A I).real (.Iic t) = w.cdf N A I t := by
  have := w.lat_le_source n i
  exact expLaw_Iic _ _ _

theorem divisorLaw_univ_le : (w.divisorLaw N A I).real .univ ≤ 1 := by
  have := w.lat_le_source n i
  exact expLaw_univ_le (by within)

theorem cdf_neg (h : t < 0) : w.cdf N A I t = 0 := expProb_eq_zero (by rw [twist_zero]; exact le_sup_of_le_left (w.lat_le_source n i)) h

omit i in
theorem cdf_sup_le' (j : J ≤ B.c N) : w.cdf N A (I ⊔ J) t ≤ w.cdf N A I t + w.cdf N A J t := by
  rw [cdf, w.j.map_sup, lat_sup (by rw [← w.trivial, w.j.map_sup])]
  exact expProb_sup_le _ (le_sup_of_le_left (w.lat_le_source n j)) (by within)

set_option linter.unusedSectionVars false in
theorem cdf_sup_le (j : J ≤ B.c N) : w.cdf N A (I ⊔ J) t ≤ w.cdf N A I t + w.cdf N A J t := w.cdf_sup_le' n j

theorem excMod_eq_integral_cdf (z : 0 ≤ θ) : excMod θ (w.j I) (w.x (N ⊓ A)) = exc N A * (∫ u in 0..θ, w.cdf N A I u) / θ := by
  have l := w.lat_le_source n i
  rw [← w.latticeRank_target_eq_excess, cdf, ← len_twist_eq_intervalIntegral (by rw [twist_zero]; exact le_sup_of_le_left l) z, Hom.map_sup, twist_sub, twist_lat, sup_comm,
    inf_comm _ (ball θ), ← sup_inf_assoc_of_le _ (sub.mono (w.x.mono inf_le_left)), len_inf_of_le (l.trans (lat_le_sub _)), excMod]

theorem potential_eq_integral_cdf (p : 0 < exc N A) (z : 0 ≤ θ) : w.potential θ N A I = 1 - (∫ u in 0..θ, w.cdf N A I u) / θ := by
  rw [potential, w.excMod_eq_integral_cdf n i z, mul_div_assoc, mul_div_cancel_left₀ _ p.ne']

theorem potential_le_of_cdf (j : J ≤ B.c N) (p : 0 < exc N A) (z : 0 < θ) (l : s ≤ t) (a : w.cdf N A J s ≤ d) (b : t < θ → 1 - d ≤ w.cdf N A I t) :
    w.potential θ N A I ≤ w.potential θ N A (I ⊔ J) + (d + (t - s) / θ) := by
  have : ∫ u in 0..θ, w.cdf N A (I ⊔ J) u - w.cdf N A I u ≤ θ * d + (t - s) := by
    have top (u) : w.cdf N A (I ⊔ J) u ≤ 1 := w.cdf_le_one
    refine integral_le_off (w.intervalIntegrable_cdf.sub w.intervalIntegrable_cdf) z.le l (fun u => ?_) fun u h m => ?_
    · linarith [top u, w.cdf_nonneg.trans a, show 0 ≤ w.cdf N A I u from w.cdf_nonneg]
    obtain c | c : u ≤ s ∨ t < u := by grind
    · linarith [w.cdf_sup_le' (A := A) (I := I) (t := u) n j, (w.cdf_mono le_rfl c).trans a]
    · linarith [top u, (b (c.trans_le h)).trans (w.cdf_mono le_rfl c.le)]
  rw [intervalIntegral.integral_sub w.intervalIntegrable_cdf w.intervalIntegrable_cdf] at this
  rw [w.potential_eq_integral_cdf n i p z.le, w.potential_eq_integral_cdf n (sup_le i j) p z.le]
  field_simp; linarith

variable (n' : k N') (oN : On T N) (oA : On T A) (oI : On T I) (oN' : On Tᶜ N') (oA' : On Tᶜ A')
include n' oN oA oI oN' oA'

theorem cdf_mul (j : J ≤ B.c N') (oJ : On Tᶜ J) : w.cdf (N ⊓ N') (A ⊔ A') (I ⊓ J) t = (w.divisorLaw N A I ∗ w.divisorLaw N' A' J).real (.Iic t) := by
  have l := w.lat_le_source n i; have l' := w.lat_le_source n' j
  have : On T (w.x (N ⊓ A)) := w.x.on (by sites)
  have : On Tᶜ (w.x (N' ⊓ A')) := w.x.on (by sites)
  have : On T (w.j I) := w.j.toPoint.on oI
  have : On Tᶜ (w.j J) := w.j.toPoint.on oJ
  have := w.x.on oN; have := w.x.on oN'
  have m : lat (w.j I ⊓ w.j J) ≤ lat (w.x N ⊓ w.x N') := by rw [lat_inf, lat_inf]; gcongr
  rw [divisorLaw, divisorLaw, ← expLaw_mul_target, lat_mul_lat, lat_mul_lat, expLaw_Iic _ _ _, cdf, point_kernel w.x oN oA oN' oA',
    w.x.map_inf_of_indep (Q := N) (Q' := N') (by sites), w.j.map_inf, expProb_inf _ m]

theorem cdf_multiple (p : 0 < exc N' A') : w.cdf (N ⊓ N') (A ⊔ A') (I ⊓ B.c N') = w.cdf N A I := by
  have : w.divisorLaw N' A' (B.c N') = .dirac 0 := by rw [divisorLaw, ← w.const n', ← expLaw_sup_sub, expLaw_self (w.latticeRank_target_eq_excess.trans_ne p.ne')]
  ext t
  rw [w.cdf_mul n i n' oN oA oI oN' oA' le_rfl (B.c.on n' oN'), this, Measure.conv_dirac_zero, w.divisorLaw_Iic n i]

variable (j : J ≤ B.c N') (oJ : On Tᶜ J)
include j oJ

theorem cdf_mul_le : w.cdf (N ⊓ N') (A ⊔ A') (I ⊓ J) (s + t) ≤ w.cdf N A I s + w.cdf N' A' J t := by
  rw [w.cdf_mul n i n' oN oA oI oN' oA' j oJ, ← w.divisorLaw_Iic n i, ← w.divisorLaw_Iic n' j]
  exact conv_Iic_le _ _ _ _ (w.divisorLaw_univ_le n i) (w.divisorLaw_univ_le n' j)

theorem le_cdf_mul : w.cdf N A I s + w.cdf N' A' J t - 1 ≤ w.cdf (N ⊓ N') (A ⊔ A') (I ⊓ J) (s + t) := by
  rw [w.cdf_mul n i n' oN oA oI oN' oA' j oJ]
  refine le_trans ?_ (le_conv_Iic ..)
  rw [w.divisorLaw_Iic n i, w.divisorLaw_Iic n' j]
  nlinarith [show w.cdf N A I s ≤ 1 from w.cdf_le_one, show w.cdf N' A' J t ≤ 1 from w.cdf_le_one]

end SteinbergRankThree.Gauss.Fibre.Arc
