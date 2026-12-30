import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology MeasureTheory Set ValuedField
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (F : Far W) (Q : Square Θ) [Q.Crossings]
  {ι : Type} [Finite ι] {c θ : ℝ} {ξ : Posn}

structure Far.HasUnit (c : ℝ) : Prop where
  pos : 0 < c
  tendsto : Tendsto (fun i => Q.unit (F.p i, F.v i) / ord (power W (F.p i) 1) (F.v i)) F.𝒰 (𝓝 c)

theorem typical_hasUnit (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, ∃ c, F.HasUnit Q c := by
  refine eventually_typicalFar.2 fun ε e => ?_
  obtain ⟨c, pos, h⟩ := Square.Crossings.comparable (Q := Q) ε e
  have n : (0 : ℝ) < classDeg := mod_cast classDeg_pos
  refine ⟨{x | Q.unit x / ord (power W x.1 1) x.2 ∉ Icc (c * classDeg) (c⁻¹ * classDeg)}, ?_, fun F m => ?_⟩
  · filter_upwards [eventually_primesIn h 1, eventually_ge_atTop firstWindow] with i h p
    rw [primeLaw_eq p, Measure.smul_apply, smul_eq_mul, ← ENNReal.div_eq_inv_mul, window_apply, window_apply]
    refine ENNReal.div_le_of_le_mul' ((Finset.sum_le_sum fun p m => ?_).trans (Finset.sum_mul ..).ge)
    simp only [mem_univ, ofPred_true, measure_univ, mul_one]; gcongr
    refine le_trans ?_ (h p m)
    simp only [placesOver, same]
    refine measure_mono_ae ((withDensity_absolutelyContinuous ..).ae_le ((ae_ord_eq_order (W.primes.div p)).mono fun v e (m : _ ∉ _) => ?_))
    rwa [ord_power W _ _ zero_le_one, one_mul, e, div_mul_eq_mul_div, ← div_mul, mem_Icc, mul_le_mul_iff_left₀ n, mul_le_mul_iff_left₀ n] at m
  obtain ⟨d, m, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.𝒰.map fun i => Q.unit (F.p i, F.v i) / ord (power W (F.p i) 1) (F.v i)) (m.mono fun _ => not_not.1)
  exact ⟨d, (mul_pos pos n).trans_le m.1, l⟩

theorem Legs.isGaloisExt_self {Ω : Lin} [Tensor Ω] (k : SubField Ω) : IsGaloisExt k k :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun _ => .refl k, fun _ _ x => x, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => continuous_const, fun _ _ => rfl, by simp⟩⟩

namespace Far.HasUnit
variable {F Q} (u : F.HasUnit Q c) {P : SubField L} {A B : Posn → L.Sub ι} {σ : F.I → Posn}
include u

theorem eventually_pos : ∀ᶠ i in F.𝒰, 0 < Q.unit (F.p i, F.v i) ∧ 0 < ord (power W (F.p i) 1) (F.v i) :=
  (u.tendsto.eventually (lt_mem_nhds u.pos)).mono fun _ h => (div_pos_iff.1 h).resolve_right fun h => h.1.not_ge (Square.Crossings.unit_nonneg _)

theorem large : Tendsto (fun i => (F.p i, F.v i)) F.𝒰 Q.large :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 F.tendsto_cofinite,
    tendsto_principal.2 (u.eventually_pos.mono fun _ => And.left)⟩

variable [Q.Taylor] (g : IsGaloisExt Θ.field P) (a : Q.IsFn P A) (b : Q.IsFn P B) (t : Tendsto (fun i => σ i - (F.p i).frob) F.𝒰 (𝓝 ξ))
include g a b t

theorem excMod_eq (p : 0 < θ) : excMod θ (F.limit.lim fun i => A (σ i)) (F.limit.lim fun i => B (σ i)) = Q.taylor (θ / c) ξ A B := by
  have lim {A : Posn → L.Sub ι} (a : Q.IsFn P A) : HasLim fun i => A (σ i) := let ⟨_, c, o⟩ := a.sites; .of_on c fun _ => o _
  have := lim a; have := lim b
  have m : (θ / c, ξ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Posn) := ⟨div_pos p u.pos, trivial⟩
  have k := (Square.Taylor.tendsto g.le a b)
  replace k : TendstoLocallyUniformlyOn (fun i (y : ℝ × Posn) => Q.reductionRankModulo (F.p i, F.v i) y.1 (A (y.2 + (F.p i).frob)) (B (y.2 + (F.p i).frob)))
      (fun y => Q.taylor y.1 y.2 A B) F.𝒰 (Ioi 0 ×ˢ univ) :=
    fun U h y m => (k U h y m).imp fun _ => .imp_right (u.large.mono_right (Square.Taylor.large_le g)).eventually
  refine tendsto_nhds_unique (F.limit.tendsto_excMod _ _ p) ((k.tendsto_comp (Square.Taylor.continuous a.toTop b.toTop _ m) m
    (((tendsto_const_nhds.div u.tendsto u.pos.ne').prodMk_nhds t).mono_right ((isOpen_Ioi.prod isOpen_univ).nhdsWithin_eq m).ge)).congr' ?_)
  filter_upwards [u.eventually_pos] with i ⟨x, y⟩
  simp only [Pi.div_apply, sub_add_cancel, Square.reductionRankModulo]
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ x.ne', mul_comm θ, excTo_eq_testAt _ _ p.le, mul_div_cancel_left₀ _ (by positivity)]

theorem exc_lim_eq_genericExcess : exc (F.limit.lim fun i => A (σ i)) (F.limit.lim fun i => B (σ i)) = Square.genericExcess A B := 
  tendsto_nhds_unique ((tendsto_excMod_atTop ..).congr' ((eventually_gt_atTop 0).mono fun _ => u.excMod_eq g a b t))
    ((Square.Taylor.deep ξ a.toTop b.toTop).comp (tendsto_id.atTop_div_const u.pos))

end Far.HasUnit
end RankTwoForms.Points
