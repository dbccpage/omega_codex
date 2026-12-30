import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Square
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.ThetaProfileDensity

namespace FormsAsCovers.Period

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Powers.Bands

variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}

theorem Over.exists_data (n : ℕ) [HasField n] (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) :
    ∃ (Z' : GaussianFoundations.Flow) (M : Integers.Cover (thetaCode L) Z'), Z'.Lie ∧ N.field ≤ M.field ∧ Nonempty (CoverField.of M).Moderate ∧
      (∃ 𝓣 : (CoverField.of M).Two, Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb (CoverField.of M).incl (𝓣.x i)) ∧
      ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation M L'), (consts R.curve).Rich :=
  let ⟨Z', M, lie, le, legs, moderate, _⟩ := CoverField.exists_factor n N lie
  ⟨Z', M, lie, le, moderate, CoverField.exists_two (F := .of M) n legs, exists_realisation_rich M⟩

theorem Delay.main {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') {ψ : Z → ℝ} {r K ε : ℝ} (test : ψ ∈ Zeros.flowTestFunctions Z) (start : Starts r ψ)
    (k : 2 ≤ K) (e : 0 < ε) : ∃ θ θ', IsTheta R.curve.square θ ∧ IsTheta R.curve.square θ' ∧ Starts r (θ - θ') ∧ Bands.Bound (1 / 4) ε (θ - θ' - ψ) ∧
      ∃ M, Bands.Bound (-K) M (θ - θ') := exists_theta_profile_approx (exists_spectrum R).choose_spec test start k e

end FormsAsCovers.Period
