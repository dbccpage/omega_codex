import Gln.GaussianModel.Foundations.Ideles.Volume

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Topology

variable {K : Type} [Field K] [NumberField K] {v w : Place K}

open Classical in
def adeleAt (v : Place K) (x : v.adicCompletion K) : Adele K :=
  (0, RestrictedProduct.single (fun w : Place K => w.adicCompletionIntegers K) v x)

open Classical in
@[simp] theorem ev_adeleAt (x) : ev v (adeleAt v x) = x :=
  RestrictedProduct.single_eq_same (fun w : Place K => w.adicCompletionIntegers K) v x

open Classical in
theorem ev_adeleAt_ne (h : w ≠ v) (x) : ev w (adeleAt v x) = 0 :=
  RestrictedProduct.single_eq_of_ne (fun w : Place K => w.adicCompletionIntegers K) x h

@[simp] theorem arch_adeleAt (x) : arch (adeleAt v x) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K)

def Away (v : Place K) : Type := RingHom.ker (ev v)

namespace Away

instance instCommRing : CommRing (Away v) where
  __ : NonUnitalCommRing (Away v) := inferInstanceAs (NonUnitalCommRing (RingHom.ker (ev v)))
  one := ⟨1 - adeleAt v 1, by simp⟩
  one_mul x := Subtype.ext <| show (1 - adeleAt v 1) * x.1 = x.1 from Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w v
    · simp [show ev w x.1 = 0 from x.2]
    · simp [ev_adeleAt_ne h]
  mul_one x := Subtype.ext <| show x.1 * (1 - adeleAt v 1) = x.1 from Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w v
    · simp [show ev w x.1 = 0 from x.2]
    · simp [ev_adeleAt_ne h]

def adele : Away v →ₙ+* Adele K := ⟨⟨Subtype.val, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem adele_injective : Function.Injective (adele (v := v)) := Subtype.val_injective
theorem adele_one : adele (1 : Away v) = 1 - adeleAt v 1 := rfl
@[simp] theorem ev_adele (x : Away v) : ev v (adele x) = 0 := x.2

@[ext] theorem ext {x y : Away v} (a : arch (adele x) = arch (adele y)) (f : ∀ w ≠ v, ev w (adele x) = ev w (adele y)) : x = y :=
  adele_injective <| Adele.ext a fun w => by obtain rfl | h := eq_or_ne w v <;> simp [*]

variable (v) in
def proj : Adele K →+* Away v where
  toFun z := ⟨adele (1 : Away v) * z, by simp⟩
  map_one' := Subtype.ext (mul_one _)
  map_mul' x y := Subtype.ext <| show adele 1 * (x * y) = adele 1 * x * (adele 1 * y) by rw [mul_mul_mul_comm, ← map_mul, mul_one]
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add ..)

theorem adele_proj (z : Adele K) : adele (proj v z) = adele (1 : Away v) * z := rfl
@[simp] theorem proj_adele (x : Away v) : proj v (adele x) = x := adele_injective (by rw [adele_proj, ← map_mul, one_mul])
theorem proj_surjective : Function.Surjective (proj v) := fun _ => ⟨_, proj_adele _⟩
@[simp] theorem arch_proj (z : Adele K) : arch (adele (proj v z)) = arch z := by simp [adele_proj, adele_one]
theorem ev_proj (h : w ≠ v) (z : Adele K) : ev w (adele (proj v z)) = ev w z := by simp [adele_proj, adele_one, ev_adeleAt_ne h]

@[simp] theorem proj_adeleAt (x) : proj v (adeleAt v x) = 0 :=
  ext (by simp) fun w h => by simp [ev_proj h, ev_adeleAt_ne h]

def inf : Away v →+* mixedEmbedding.mixedSpace K :=
  { (arch (K := K)).toNonUnitalRingHom.comp adele with map_one' := show arch (adele 1) = 1 by simp [adele_one] }

def fin (w : Place K) (h : w ≠ v) : Away v →+* w.adicCompletion K :=
  { (ev w).toNonUnitalRingHom.comp adele with map_one' := show ev w (adele 1) = 1 by simp [adele_one, ev_adeleAt_ne h] }

theorem inf_apply (x : Away v) : inf x = arch (adele x) := rfl
theorem fin_apply (h : w ≠ v) (x : Away v) : fin w h x = ev w (adele x) := rfl
@[simp] theorem inf_proj (z : Adele K) : inf (proj v z) = arch z := arch_proj z
@[simp] theorem fin_proj (h : w ≠ v) (z : Adele K) : fin w h (proj v z) = ev w z := ev_proj h z

instance instAlgebra : Algebra K (Away v) := ((proj v).comp (algebraMap K _)).toAlgebra

@[simp] theorem proj_algebraMap (a : K) : proj v (algebraMap K _ a) = algebraMap K _ a := rfl
@[simp] theorem inf_algebraMap (a : K) : inf (algebraMap K (Away v) a) = mixedEmbedding K a := (inf_proj _).trans (arch_algebraMap a)

@[simp] theorem fin_algebraMap (h : w ≠ v) (a : K) : fin w h (algebraMap K _ a) = algebraMap K _ a :=
  (fin_proj h _).trans (ev_algebraMap w a)

instance instNontrivial : Nontrivial (Away v) := (inf (v := v)).domain_nontrivial

instance instTopologicalSpace : TopologicalSpace (Away v) := .induced adele inferInstance

theorem isClosedEmbedding_adele : IsClosedEmbedding (adele (v := v)) :=
  (isClosed_eq (continuous_ev v) (continuous_const (y := 0))).isClosedEmbedding_subtypeVal

@[fun_prop] theorem continuous_adele : Continuous (adele (v := v)) := continuous_induced_dom

@[fun_prop] theorem continuous_proj : Continuous (proj v) :=
  continuous_induced_rng.2 (continuous_const.mul continuous_id : Continuous fun z => adele (1 : Away v) * z)

@[fun_prop] theorem continuous_inf : Continuous (inf (v := v)) := continuous_arch.comp continuous_adele
@[fun_prop] theorem continuous_fin (h : w ≠ v) : Continuous (fin w h) := (continuous_ev w).comp continuous_adele

instance instIsTopologicalRing : IsTopologicalRing (Away v) where
  __ := isClosedEmbedding_adele.isInducing.continuousAdd (adele (v := v))
  __ := isClosedEmbedding_adele.isInducing.continuousMul (adele (v := v))
  __ := isClosedEmbedding_adele.isInducing.continuousNeg (map_neg (adele (v := v)))

instance instT2Space : T2Space (Away v) := isClosedEmbedding_adele.t2Space
instance instLocallyCompactSpace : LocallyCompactSpace (Away v) := isClosedEmbedding_adele.locallyCompactSpace
instance instSecondCountableTopology : SecondCountableTopology (Away v) := isClosedEmbedding_adele.secondCountableTopology
instance instMeasurableSpace : MeasurableSpace (Away v) := borel _
instance instBorelSpace : BorelSpace (Away v) := ⟨rfl⟩

end Away

end SteinbergRankThree
