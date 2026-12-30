import Gln.GaussianModel.RankTwo.Points.Levels.Statement
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Points.Blocks.VanishingMeanErrors
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.RowDepths

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Lattices Planes Lin.Sub Filter Topology MeasureTheory Real
open Maass.Reduction.ValuationRanks.Valuations (Numbers)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] (W : AllFields τ L) {ι : Type} [Finite ι]

structure Gauge (ι : Type) where
  {κ : Type}
  [finite : Finite κ]
  f : Mat ι κ
  d : κ → ℝ
  θ : ℝ
  d_pos (k) : 0 < d k
  pos : 0 < θ

attribute [instance] Gauge.finite

namespace Gauge
variable (T : Gauge ι) (p : RayPrime) (v : L.Place) (X Y X' Y' : L.Sub ι)

def value : ℝ := testAt (power W p 1) v T.θ .snd (scaledGraph (Numbers.power W p one_pos) T.d T.f X)

def gap : ℝ := |T.value W p v X - T.value W p v Y|

def apart : ℝ := ∫ v, T.gap W p v X Y ∂places W p

theorem gap_le : T.gap W p v X Y ≤ Nat.card T.κ := abs_sub_le_of_nonneg_of_le (testAt_nonneg ..) (testAt_le_card ..) (testAt_nonneg ..) (testAt_le_card ..)

theorem abs_gap_le : |T.gap W p v X Y| ≤ Nat.card T.κ := (abs_abs _).trans_le (T.gap_le ..)

@[fun_prop] theorem bdd_gap {α : Type*} (p : α → _) (v : α → _) (X Y : α → L.Sub ι) : Bdd fun a => T.gap W (p a) (v a) (X a) (Y a) :=
  ⟨_, fun _ => T.abs_gap_le ..⟩

theorem measurable_gap : Measurable (T.gap W p · X Y) := by unfold gap value; fun_prop

theorem integrable_gap : Integrable (T.gap W p · X Y) (places W p) := Bdd.integrable (by fun_prop) (T.measurable_gap ..).aestronglyMeasurable

theorem continuous_gap {X Y : G → L.Sub ι} (x : Continuous X) (y : Continuous Y) : Continuous fun B => T.gap W p v (X B) (Y B) := by
  unfold gap value scaledGraph; fun_prop

theorem measurable_gap_prod {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {X Y : G × α → L.Sub ι}
    (x : ∀ a, Continuous fun B => X (B, a)) (y : ∀ a, Continuous fun B => Y (B, a)) : Measurable fun z : _ × _ => T.gap W p z.1 (X z.2) (Y z.2) :=
  (measurable_from_prod_countable_left (f := fun z : (G × L.Place) × α => T.gap W p z.1.2 (X (z.1.1, z.2)) (Y (z.1.1, z.2))) fun a =>
    measurable_uncurry_of_continuous_of_measurable (u := fun B v => T.gap W p v (X (B, a)) (Y (B, a))) (fun v => T.continuous_gap W p v (x a) (y a))
      fun _ => T.measurable_gap ..).comp (f := fun z : L.Place × G × α => ((z.2.1, z.1), z.2.2)) (by fun_prop)

theorem apart_nonneg : 0 ≤ T.apart W p X Y := integral_nonneg fun _ => abs_nonneg _

theorem apart_le : T.apart W p X Y ≤ Nat.card T.κ := (integral_mono (T.integrable_gap ..) (integrable_const _) fun _ => T.gap_le ..).trans (by simp)

@[fun_prop] theorem bdd_apart {α : Type*} (p : α → _) (X Y : α → L.Sub ι) : Bdd fun a => T.apart W (p a) (X a) (Y a) :=
  .of_mem fun _ => ⟨T.apart_nonneg .., T.apart_le ..⟩

theorem continuous_apart {X Y : G → L.Sub ι} (x : Continuous X) (y : Continuous Y) : Continuous fun B => T.apart W p (X B) (Y B) :=
  continuous_of_dominated (fun _ => (T.integrable_gap ..).1) (fun _ => .of_forall fun _ => T.abs_gap_le ..) (integrable_const _)
    (.of_forall fun v => T.continuous_gap W p v x y)

theorem apart_le_add [ValuedLimits] [HasCopies L] : T.apart W p X Y ≤ T.apart W p X' Y' + (distAt (power W p T.θ) X X' + distAt (power W p T.θ) Y Y') := by
  have h (X Y : L.Sub ι) : T.apart W p X Y ≤ distAt (power W p T.θ) X Y := by
    have law := placeLaw_power W p (θ := 1)
    rw [← mul_one T.θ, ← smul_power, ← law.integral_dist T.pos]
    refine integral_mono_ae (T.integrable_gap ..) (by simp) (law.ae_ord_pos.mono fun v o => abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
      exact sub_le_iff_le_add'.2 ((testAt_rowGraph_le _ o _ _ _ (T.d_pos · |>.le) T.pos).trans (add_le_add le_rfl (by simp)))
  grw [← h, ← h]
  simp only [apart]
  rw [← integral_add (T.integrable_gap ..) (T.integrable_gap ..), ← integral_add (T.integrable_gap ..) ((T.integrable_gap ..).fun_add (T.integrable_gap ..))]
  exact integral_mono (T.integrable_gap ..) ((T.integrable_gap ..).fun_add ((T.integrable_gap ..).fun_add (T.integrable_gap ..))) fun v => by
    simp only [gap]; grind

theorem sum_apart_le {X Y : RayPrime → L.Sub ι} {t δ : ℝ} (pos : 0 ≤ δ)
    (h : window W.primes 1 t {x | δ < T.gap W x.1 x.2 (X x.1) (Y x.1)} ≤ .ofReal δ) :
    ∑ p ∈ primesIn 1 t, log p / p * (T.apart W p (X p) (Y p) - δ) ≤ Nat.card T.κ * δ := by
  have k (p) : T.apart W p (X p) (Y p) - δ ≤ Nat.card T.κ * (places W p).real {v | δ < T.gap W p v (X p) (Y p)} := by
    have m := measurableSet_lt (measurable_const (a := δ)) (T.measurable_gap W p (X p) (Y p))
    have := integral_mono ((T.integrable_gap W p (X p) (Y p)).sub (integrable_const δ)) ((integrable_const (Nat.card T.κ : ℝ)).indicator m) fun v => by
      have := T.gap_le W p v (X p) (Y p)
      simp only [Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred]; split <;> linarith
    simpa [integral_sub (T.integrable_gap ..), integral_indicator_const _ m, mul_comm, apart] using this
  rw [window_apply] at h
  replace h := ENNReal.toReal_le_of_le_ofReal pos h
  rw [ENNReal.toReal_sum fun _ _ => by finiteness] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (k p) (weight_pos p).le).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos p).le, mul_left_comm]; rfl

end Gauge
end RankTwoForms.Points.Levels
