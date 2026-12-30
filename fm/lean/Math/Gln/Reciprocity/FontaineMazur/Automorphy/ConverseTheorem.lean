import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Main

namespace FontaineMazurTheory.Automorphy

theorem isCuspidal_of_smallSeries {K : Type} [Field K] [NumberField K] {n : ℕ} {a : Place K → Fin n → ℂ} {θ : ℝ}
    (aux : HasAuxiliaryForms K) (ha : IsUnitary a) (irr : IsIrreducible a) (hθ : 0 < θ) (series : ∀ j > 0, SmallSeries a j θ) :
    IsCuspidal a := by
  by_contra no
  have le (v i) := (ha v i).le
  obtain ⟨P, pole⟩ := exists_not_smallOperators le irr.mean hθ series
  obtain ⟨p, prime, size, sums⟩ := exists_smallSums aux ha irr (half_pos hθ) (fun j hj => (series j hj).smallPairing ha hj hθ) no P
  exact pole p (fun N => (prime N).pos) size fun l hl => smallOperators_of_smallSums (fun _ => Hecke.norm_off_le le _)
    (fun _ => (Hecke.omits_off _ a).of_dvd (dvd_mul_right ..)) (Finset.mem_Icc.1 hl).1
    fun k pos hk => sums k ⟨pos, hk.trans (Finset.mem_Icc.1 hl).2⟩

end FontaineMazurTheory.Automorphy
