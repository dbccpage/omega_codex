import Gln.GaussianModel.RankTwo.BaseField.Existence.IdeleClassQuotient
import Gln.GaussianModel.RankTwo.BaseField.Defs
import Gln.GaussianModel.RankTwo.BaseField.Divisors

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Motives Maass NumberField

theorem primeDiv_under_le {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (i : H →+* Qbar) (𝔓 : Ideles.Place H) : primeDiv W i 𝔓 ≤ (Module.finrank ℚ F : ℝ) • primeDiv W (i.comp (algebraMap F H)) (𝔓.under (𝓞 F)) :=
  have l := (Finset.single_le_sum (fun v _ => W.part_nonneg i v) ((Adic.mem_placesAbove₂ (algebraMap F H) (v := some 𝔓) (u := some (𝔓.under (𝓞 F)))).2
    rfl)).trans_eq (W.sum_part ..)
  ((le_smul_of_one_le_left ((W.wide _).div_nonneg _) (Nat.one_le_cast.2 (Fields.NumberFieldEmbedding.weight_pos _))).trans l).trans
    (smul_le_smul_of_nonneg_right (Nat.cast_le.2 (Fields.NumberFieldEmbedding.weight_le _)) ((W.wide _).div_nonneg _))

end RayClassTheory

namespace RankTwoForms.Datum.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Maass Filter Topology NumberField Module RayClassTheory
open GaussianFoundations.Ideles (Place pnorm primeClass)
variable {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L} (B : datum.Base (primeDiv W datum.emb))

structure Gives (Θ : RankTwoForms.Integers.Theta L) : Prop where
  primes_eq : Θ.primes = W.primes
  A_eq (t) : Θ.A t = B.code.A (B.chart.j t)

namespace Gives
variable {B} {Θ : RankTwoForms.Integers.Theta L} (h : B.Gives Θ)
include h

theorem map (φ : Ext L L') : Gives (W := W.map φ) (B.map φ) (Θ.map φ.weak) := by
  refine ⟨?_, fun t => congr(φ $(h.A_eq t))⟩
  rw [RankTwoForms.Integers.Theta.map_primes, h.primes_eq]
  exact (PrimeDivisors.mk.injEq ..).mpr (funext fun _ => φ.div.map_smul ..)

theorem field_eq : Θ.field = fieldOf B.code.A := le_antisymm (fieldOf_le.2 ⟨constants_le_fieldOf _, fun t => h.A_eq t ▸ fieldOf_self _ _⟩)
  (fieldOf_le.2 ⟨Θ.constants_le, B.chart.surjective.forall.2 fun t => h.A_eq t ▸ Θ.mem t⟩)

theorem translate {N : SubField L} (σ : PartialFieldEmb N L) (s : Posn) : (∀ t, σ (Θ.A t) = Θ.A (t + s)) ↔ ∀ y, σ (B.code.A y) = B.code.A (y * B.chart.j s) := by
  simp only [h.A_eq, B.chart.surjective.forall, B.chart.j_add]

end Gives

theorem exists_gives : ∃ Θ, B.Gives Θ := by
  let below (p : RayPrime) : Ideles.DegOne Fld := ⟨p.ideal, by simpa using p.2⟩
  have t : Tendsto below .cofinite .cofinite := Function.Injective.tendsto_cofinite fun _ _ e => RayPrime.ideal_injective (congrArg Subtype.val e :)
  refine ⟨⟨W.primes, (B.code.A <| B.chart.j ·),
    B.code.uniformContinuous.comp (B.chart.hom.uniformContinuous_of_continuousAt_one B.chart.isOpenEmbedding.continuous.continuousAt),
    B.code.ht_le.imp fun _ k t => ⟨B.code.bdl _, B.chart.pos_j t ▸ k _⟩,
    B.lipschitz.imp fun C lip h h0 => (t.eventually (lip h h0)).mono fun p k t j l => ?_, B.injective.comp B.chart.isOpenEmbedding.injective⟩, rfl, fun _ => rfl⟩
  simpa [B.chart.j_add, B.chart.j_nsmul, B.chart.j_frob, B.chart.pos_j, Flow.exp, W.primes_div, B.div_eq, below] using k (B.chart.j t) j l

end RankTwoForms.Datum.Base
