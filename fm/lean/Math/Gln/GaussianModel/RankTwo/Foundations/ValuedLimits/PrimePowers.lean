import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Length
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.UniformiserPowers

noncomputable section
namespace RankTwoForms.RayPrime
open GaussianFoundations GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Maass NumberField
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (p : RayPrime)

theorem natCast_mem_above : (p.1 : 𝓞 ClassFld) ∈ p.above.asIdeal := p.absNorm_above ▸ p.above.asIdeal.absNorm_mem

theorem localDeg_above : weight (some p.above) = 1 := by
  have le : Ideal.span {(p.1 : ℤ)} ≤ p.above.asIdeal.under ℤ := by simpa using p.natCast_mem_above
  have : p.above.asIdeal.LiesOver (.span {(p.1 : ℤ)}) := ⟨(Int.ideal_span_isMaximal_of_prime p.1).eq_of_le Ideal.IsPrime.ne_top' le⟩
  have f := Ideal.pow_inertiaDeg p.1 p.above.asIdeal
  rw [absNorm_above, Nat.pow_eq_self_iff p.2.one_lt] at f
  rw [weight, f, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx (.span {(p.1 : ℤ)}) _ (by simpa using p.2.ne_zero)]
  by_contra n
  exact datum.unramified p.out (by simpa [Ideal.map_span, p.norm_eq, ideal] using (Ideal.ramificationIdx'_ne_one_iff (Ideal.map_le_iff_le_comap.2 le)).1 n)

theorem div_summand : (W.wide datum.datumEmbedding).div (some p.above) ⊓ (W.splitting.div p.rat - (W.wide datum.datumEmbedding).div (some p.above)) = 0 := by
  classical
  have e : (W.wide datum.datumEmbedding).div (some p.above) = W.part datum.datumEmbedding (some p.above) := by simp [AllFields.part, localDeg_above]
  rw [e, W.splitting_div, ← W.part_rat (datum.datumEmbedding.comp (Rat.castHom _)), ← W.sum_part,
    ← Finset.sum_erase_eq_sub (by simpa [under_rat] using p.natCast_mem_above)]
  exact GaussianFoundations.Reduction.inf_sum_eq_zero (W.part_nonneg _ _) fun w m => W.part_inf _ (Finset.ne_of_mem_erase m).symm

end RankTwoForms.RayPrime

namespace Maass.Reduction.ValuationRanks.Valuations.Numbers
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives _root_.RankTwoForms

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {V U : L.Div} {c θ : ℝ}

@[simps] def ofOrd (N : Numbers V) (h : 0 ≤ U) (p : 0 < c) (e : ∀ v, 0 < ord U v → ord U v = c * ord V v) : Numbers U :=
  have pos {v} (o : 0 < ord U v) : 0 < ord V v := (mul_pos_iff_of_pos_left p).1 (e v o ▸ o)
  { toFun s := N.toFun (c * s)
    nonneg := h
    ne_zero _ := N.ne_zero _
    bdl _ := N.bdl _
    mul_le o s t := by rw [mul_add]; exact N.mul_le (pos o) ..
    le_mul o s t := by rw [mul_add]; exact N.le_mul (pos o) ..
    order {v s a} o z := by rw [e v o, mul_comm c, mul_assoc, N.order (pos o) (by positivity)]; simp [p] }

@[simps!] protected def smul (N : Numbers V) (p : 0 < c) : Numbers (c • V) :=
  N.ofOrd (smul_div_nonneg p.le N.nonneg) p fun v _ => ord_place_smul v N.nonneg p.le

theorem ord_summand (d : U ⊓ (V - U) = 0) {v} (o : 0 < ord U v) : ord U v = ord V v := by
  have h : 0 ≤ U := d ▸ inf_le_left; have k : 0 ≤ V - U := d ▸ inf_le_right
  have a := ordAt_add h k v; have b := ordAt_inf h k v
  rw [d, (HasOrder.zero v).ordAt, ENNReal.ofReal_zero, eq_comm, min_eq_zero, or_iff_right (ENNReal.toReal_pos_iff.1 o).1.ne'] at b
  rw [add_sub_cancel, b] at a; simp [ord, a]

@[simps!] def summand (N : Numbers V) (d : U ⊓ (V - U) = 0) : Numbers U :=
  N.ofOrd (d ▸ inf_le_left) one_pos fun v o => by rw [ord_summand d o, one_mul]

variable (W : AllFields τ L) (p : RayPrime)

def prime : Numbers ((W.wide datum.datumEmbedding).div (some p.above)) := (numbers p.rat W.rat).summand (p.div_summand W)

def power (h : 0 < θ := by positivity) : Numbers (Planes.power W p θ) := (prime W p).smul (mul_pos h (log_prime_pos p))

@[simp] theorem power_toFun (h : 0 < θ) (s) : (power W p h).toFun s = (prime W p).toFun (θ * Real.log p * s) := rfl

theorem prime_toFun (s) : (prime W p).toFun s = (numbers p.rat W.rat).toFun s := congrArg (numbers p.rat W.rat).toFun (one_mul s)

end Maass.Reduction.ValuationRanks.Valuations.Numbers

namespace RankTwoForms
open GaussianFoundations Maass Maass.Reduction.ValuationRanks.Valuations

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] (W : AllFields τ L) (p : RayPrime) {θ : ℝ}

theorem placeLaw_power (h : 0 < θ := by positivity) : PlaceLaw (Planes.power W p θ) (placesOver W.primes p) :=
  Planes.power_eq W p θ ▸ (placeLaw _ p).smul (by have := log_prime_pos p; have := classDeg_pos; positivity)

theorem ord_power (v) (h : 0 ≤ θ := by positivity) : ord (Planes.power W p θ) v = θ * Real.log p / classDeg * ord (W.primes.div p) v :=
  Planes.power_eq W p θ ▸ ord_place_smul v (W.primes.div_nonneg p) (by positivity)

theorem ord_power_pos {v} (h : 0 < θ := by positivity) : 0 < ord (Planes.power W p θ) v ↔ 0 < ord (W.primes.div p) v := by
  have := log_prime_pos p; have := classDeg_pos
  rw [ord_power W p v, mul_pos_iff_of_pos_left (by positivity)]

theorem ord_primes_div {v} (o : 0 < ord (W.primes.div p) v) : ord (W.primes.div p) v = classDeg * ord (W.splitting.div p.rat) v := by
  rw [W.primes_div, ord_place_smul v ((W.wide _).div_nonneg _) (by simp)] at o ⊢
  rw [Numbers.ord_summand (p.div_summand W) (pos_of_mul_pos_right o (by simp))]

theorem ord_power_rat {v} (o : 0 < ord (W.primes.div p) v) (h : 0 ≤ θ := by positivity) :
    ord (Planes.power W p θ) v = θ * Real.log p * ord (W.splitting.div p.rat) v := by
  have := classDeg_pos
  rw [ord_power W p v, ord_primes_div W p o]; field_simp

theorem testAt_power (v s) (f : Mat ι κ) (X) (h : 0 ≤ θ := by positivity) :
    testAt (Planes.power W p θ) v s f X = testAt (W.primes.div p) v (θ * Real.log p / classDeg * s) f X :=
  Planes.power_eq W p θ ▸ testAt_smul v s f X (W.primes.div_nonneg p) (by positivity)

end RankTwoForms
