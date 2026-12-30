import Gln.GaussianModel.Foundations.Motives.PolynomialValues.FrobeniusResponse
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Orbit

namespace GaussianFoundations.Motives
open Places Values MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [PrimeWeights]

instance stepanov [Averages L] [Averages.Quotients L] : Stepanov L where
  isSections S := S.isSections
  le_slopes h n := h.le_slopes n
  count {D _ _ w _ _ _ _ _} F P Δ h n p l := by
    choose J j e using fun g => exists_depth D P (Δ g) (p g)
    have := (h.jets n).count_len F (fun g => (j g).2) fun g => le_of_eq_of_le (by simpa [shareTo] using e g 1 ⊥) (l g)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun g _ => (e g 1 _).symm.trans (by rw [one_mul])) (this.trans_eq ?_)
    field_simp; ring
  exists_zeros C _ c _ := C.exists_zeros c
  below h s z t := (h.below s z t).trans (by nlinarith [h.pos, h.probe.mass_pos])
  rk_le {_ _ _ _ S} _ _ _ _ _ _ _ _ _ h s z t := (h.rk_le s z t).trans (by nlinarith [h.pos, S.width_pos])
  le_rk {_ _ _ _ S} _ _ _ _ _ _ _ _ _ h c z far _ t := (h.le_rk c z far t).trans (by nlinarith [h.pos, S.width_pos])
  values h c z far := (h.values c z far).trans (by nlinarith [h.pos, h.probe.mass_pos])
  rk_free := Background.rk_free
  response_approx_of_crosses {_ _ _ _ S} _ _ _ _ _ _ _ _ c h q z d := by
    obtain ⟨R, A, m, s, k⟩ := h.response_approx_of_crosses c q z d
    exact ⟨R, A, m, s, fun p => (k p).mono fun _ k a _ _ _ _ b c d e f g => (k a _ _ _ _ b c d e f g).trans (by nlinarith [mul_pos h.pos S.width_pos])⟩
  orbit_code z _ c := c.orbit z

end GaussianFoundations.Motives
