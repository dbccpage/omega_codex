import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue poles Numbers ord Powers)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] (v : L.Place)

def PlaceField : Lin := (Galois.exists_complete (Fib v)).choose

instance : Tensor (PlaceField v) := (Galois.exists_complete (Fib v)).choose_spec.choose
instance : Complete (PlaceField v) := (Galois.exists_complete (Fib v)).choose_spec.choose_spec.choose

def placeEmb : SitedFieldEmbedding (Fib v) (PlaceField v) := (Galois.exists_complete (Fib v)).choose_spec.choose_spec.choose_spec.some

def placePoint : Galois.Point L (PlaceField v) := ⟨⟨(placeEmb v).toLax.comp (val v).toLax, by simp⟩, by simp [val_perm]⟩

theorem placePoint_apply (X : L.Sub ι) : placePoint v X = placeEmb v (val v X) := rfl

@[simp] theorem rk_map_placePoint (f : Mat ι κ) (X : L.Sub ι) : rk ((placePoint v X).map f) = rk ((val v X).map f) := by
  rw [placePoint_apply, ← Hom.map_map, Emb.rk_eq]

@[simp] theorem excess_placePoint (X Y : L.Sub ι) : exc (placePoint v X) (placePoint v Y) = exc (val v X) (val v Y) := by simp [placePoint_apply]
@[simp] theorem dist_placePoint (X Y : L.Sub ι) : dist (placePoint v X) (placePoint v Y) = dist (val v X) (val v Y) := by simp [dist_eq_excess_add_excess]

@[simp] theorem rk_poles_placePoint (R : L.Sub (ι ⊕ κ)) : rk (poles (placePoint v).toSpec R) = rk (poles (val v) R) := by
  simp only [Reduction.ValuationRanks.Valuations.rk_poles, rk_map_placePoint]

@[simp] theorem pol_placePoint (a : L.Map ι κ) : pol (placePoint v).toSpec a = pol (val v) a := rk_poles_placePoint ..

variable {v} in
theorem hasValue_placePoint {a : L.Map ι κ} {a'} (h : HasValue (val v) a a') : HasValue (placePoint v).toSpec a ((placeEmb v).onMap a') := by
  rw [HasValue, ← Hom.map_graph, ← h]; rfl

variable [HasCopies L]

theorem placePoint_constants : Reduction.Valuation.HasConstants (placePoint v) (Integers.constants L) :=
  ⟨Integers.rich le_rfl, exchangeable_of_constants_le le_rfl, fun _ _ X Y x y => by
    simp [placePoint_apply, -Hom.map_sup, ← (placeEmb v).map_sup, ← val_sup v x y]⟩

namespace Prevaluation
variable {v} {V : L.Div} (N : Numbers V) (o : 0 < ord V v) {s t θ : ℝ}

@[simps power const] def ofPlace : Prevaluation L where
  Ω := PlaceField v
  point := placePoint v
  const := Integers.constants L
  constants := placePoint_constants v
  power := N.toFun
  ne_zero := N.ne_zero
  mul_le s t := (pol_placePoint ..).trans_le (N.mul_le o s t)
  le_mul s t := (pol_placePoint ..).trans_le (N.le_mul o s t)
  zero p := by simpa [Numbers.powers] using hasValue_placePoint ((N.powers o).zero p)

theorem ofPlace_point : (ofPlace N o).point = placePoint v := rfl

@[simp] theorem pol_ofPlace (a : L.Map ι κ) : pol (ofPlace N o).point.toSpec a = pol (Places.val v) a := pol_placePoint ..

theorem ofPlace_count (s) (f : Mat ι κ) (X) : (ofPlace N o).count s f X = (N.powers o).rOn s X (.ofMat f) := by
  rw [Powers.rOn_eq_poles]; exact rk_poles_placePoint v _

theorem ofPlace_count_le (p : 0 < s) (l : s < t) (f : Mat ι κ) (X) : (ofPlace N o).count s f X ≤ Remote.rkAt v (ord V v * t) f X :=
  (ofPlace_count ..).trans_le (N.scalesPos o f X p l).1

theorem le_ofPlace_count (p : 0 < s) (l : s < t) (f : Mat ι κ) (X) : Remote.rkAt v (ord V v * s) f X ≤ (ofPlace N o).count t f X :=
  (N.scalesPos o f X p l).2.trans_eq (ofPlace_count ..).symm

@[simp] theorem ofPlace_test (p : 0 < θ) (f : Mat ι κ) (X) : (ofPlace N o).test θ f X = testAt V v θ f X := by
  simp only [test, testAt, ofPlace_count, mul_left_comm _ (ord V v)]
  rw [intervalIntegral.integral_comp_mul_right ((N.powers o).rOn · X (.ofMat f)) p.ne',
    intervalIntegral.integral_comp_mul_right (fun s => Remote.rkAt v (ord V v * s) f X) p.ne']
  exact congrArg _ (intervalIntegral.integral_congr_ae (((N.scalesPos o f X).ae_eq (Powers.monotone_rOn _ _ _)).mono
    fun _ h m => h (by simpa [p.le] using m.1)))

end Prevaluation
end RankTwoForms
