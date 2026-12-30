import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.RationalFunctions
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ResidueFields
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.Local
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Surfaces
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.PositiveUltrafilters

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Filter Topology Set MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (Λ : Legs) {ι κ : Type} [Finite ι] [Finite κ]

theorem meanAt_eq {x : PrimePlace L} {θ} (r : Motives.RegularPlace x.2) (o : 0 < ord (Θ.primes.div x.1) x.2) (p : 0 < θ * Q.unit x) (f : Mat ι κ) (X) :
    meanAt x.2 (θ * Q.unit x) f X = Q.reductionRankModulo x θ X (.ker f) :=
  (Values.integral_rkAt (Θ.primes.div_nonneg _) o p f X).trans (Values.excTo_div r p ..).symm

variable {R Q} in
theorem red_f {𝒞 : Choice S W} {P : Path W} {B : P.Chosen R 𝒞} {d d'} (A : B.Residue Q d) (F : FarField R Θ d') {u} (t : Tendsto u P.𝒰.toFilter F.𝒰.toFilter)
    (e : P.σ = F.σ ∘ u) {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : A.red (FieldUltraproduct.reindex (fun _ => L) t (F.incl (F.f X))) = A.f X := by
  rw [F.comm, ← A.comm]
  refine congrArg (A.red ·) (R.ext_const ((FieldUltraproduct.reindex (fun _ => L) t).compPartialFieldEmb _) _ (fun X h => ?_) (fun g m _ => ?_) (S.const.incl_mem X))
  exacts [by simp [R.atLegs_base _ h], by rw [SitedFieldEmbedding.compPartialFieldEmb_apply, R.atLegs_value, R.atLegs_value]; simp [e]]

variable [Q.Rationals]

variable {Q Λ} in
theorem eventually_taylor {𝒱} {t : ℕ → ℝ} (heavy : Λ.HasMeasureBoundedBelow (fun n => window Θ.primes 1 (t n)) 𝒱) (le : ∀ n, (Λ.σ n).1 ≤ t n + 4)
    {A B : ℕ → Posn → L.Sub ι} (a : Q.Rational Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) A) (b : Q.Rational Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) B) {h ε : ℝ} (p : 0 < h) (e : 0 < ε) :
    ∀ᶠ y : ℕ × PrimePlace L in 𝒱, (Λ.σ y.1).1 - Real.log y.2.1 ∈ Icc 0 2 → dist (Q.reductionRankModulo y.2 (h * Λ.D y.1) (A y.1 (posn (Λ.σ y.1))) (B y.1 (posn (Λ.σ y.1))))
      (Q.taylor (h * Λ.D y.1) (posn (Λ.σ y.1 - y.2.1.leg.log)) (A y.1) (B y.1)) < ε := by
  simp only [map_sub posn]
  refine heavy.eventually (ENNReal.tendsto_nhds_zero.2 fun c q => ?_)
  obtain ⟨r, -, q, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min q (ENNReal.ofReal_pos.2 e))
  rw [lt_min_iff, ENNReal.ofReal_lt_ofReal_iff e] at l
  obtain ⟨δ, d, k⟩ := (Λ.laws Q).reduced a b r (ENNReal.ofReal_pos.1 q)
  have big := a.tendsto.const_mul_atTop d
  filter_upwards [k, Λ.moderate _ (half_pos d), Λ.tendsto.eventually_ge_atTop 1, big.eventually_ge_atTop (2 + 2 * |h.log|), a.tendsto.eventually_ge_atTop 8]
    with n k m one _ _
  refine le_trans (measure_mono fun x => mt fun g i => ?_) ((k _ (by linarith [le n])).trans l.1.le)
  refine (g (posn (Λ.σ n)) le_rfl _ (by positivity) (show |(Λ.σ n).1 - _| ≤ _ by linarith [abs_of_nonneg i.1, i.2, abs_nonneg h.log]) ?_).trans_lt l.2
  grw [Real.log_mul p.ne' (by positivity), abs_add_le, abs_of_nonneg (Real.log_nonneg one), m, Real.log_exp]
  linarith

variable [Large L] [Q.Taylor] [Q.HasMembers Y] {P P' : SubField (FieldUltrapower Λ.𝒰 L)}

instance : IsRich (Λ.base Q Θ.field).lin := (Legs.rich_baseField le_rfl).isRich_lin

abbrev coeff (l : Λ.base Q Θ.field ≤ P) : Coeff S where
  k := P.lin
  rich := (rich_of_ultrapower_le ((Legs.constants_le_base le_rfl).trans l)).isRich_lin
  f := (SubField.inclusion l).comp ((R.atLegs (Legs.generic Λ.tendsto_legs)).toSitedFieldEmbedding.codRestrict _ fun _ _ X => Legs.base_atLegs R.toMembers (S.const.incl_mem X))

theorem incl_f (l : Λ.base Q Θ.field ≤ P) (X : S.const.lin.Sub ι) : P.incl ((coeff R Q Λ l).f X) = R.atLegs (Legs.generic Λ.tendsto_legs) (S.const.incl X) :=
  (SubField.incl_inclusion l _).trans (SitedFieldEmbedding.incl_codRestrict ..)

abbrev baseField : Coeff S := coeff R Q Λ le_rfl
abbrev ratField : Coeff S := coeff R Q Λ inf_le_left
abbrev farField : Coeff S := coeff R Q Λ inf_le_right

def ofBase (l : Λ.base Q Θ.field ≤ P) : (baseField R Q Λ).Hom (coeff R Q Λ l) := ⟨SubField.inclusion l, SitedFieldEmbedding.ext fun _ _ _ => P.incl.eq_iff.1 (by simp)⟩

end RankTwoForms.Arithmetic.ArithmeticSynthesis
