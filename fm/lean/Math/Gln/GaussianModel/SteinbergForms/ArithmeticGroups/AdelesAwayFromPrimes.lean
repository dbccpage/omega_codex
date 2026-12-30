import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.AdelesAwayFromPrime

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Topology

export SteinbergRankThree (adeleAt ev_adeleAt ev_adeleAt_ne arch_adeleAt)

variable {K : Type} [Field K] [NumberField K] {S T : Finset (Place K)} {v w : Place K}

def Away.ideal (S : Finset (Place K)) : Ideal (Adele K) where
  carrier := {z | ∀ v ∈ S, ev v z = 0}
  zero_mem' := by simp
  add_mem' a b v h := by simp [a v h, b v h]
  smul_mem' _ _ a v h := by simp [a v h]

def Away (S : Finset (Place K)) : Type := Away.ideal S

namespace Away

def idem (S : Finset (Place K)) : Adele K := 1 - ∑ v ∈ S, adeleAt v 1

@[simp] theorem arch_idem : arch (idem S) = 1 := by simp [idem]

theorem ev_idem_of_mem (h : v ∈ S) : ev v (idem S) = 0 := by
  rw [idem, map_sub, map_sum, Finset.sum_eq_single_of_mem v h fun w _ k => ev_adeleAt_ne k.symm _]; simp

theorem ev_idem (h : v ∉ S) : ev v (idem S) = 1 := by
  rw [idem, map_sub, map_sum, Finset.sum_eq_zero fun w k => ev_adeleAt_ne (ne_of_mem_of_not_mem k h).symm _]; simp

private theorem idem_mul (x : ideal S) : idem S * x.1 = x.1 := Adele.ext (by simp) fun w => by
  by_cases h : w ∈ S
  · simp [x.2 w h]
  · simp [ev_idem h]

instance instCommRing : CommRing (Away S) where
  __ : NonUnitalCommRing (Away S) := inferInstanceAs (NonUnitalCommRing (ideal S))
  one := ⟨idem S, fun _ => ev_idem_of_mem⟩
  one_mul x := Subtype.ext (idem_mul x)
  mul_one x := Subtype.ext ((mul_comm ..).trans (idem_mul x))

def adele : Away S →ₙ+* Adele K := ⟨⟨Subtype.val, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem adele_injective : Function.Injective (adele (S := S)) := Subtype.val_injective
theorem adele_one : adele (1 : Away S) = idem S := rfl
theorem ev_adele (h : v ∈ S) (x : Away S) : ev v (adele x) = 0 := x.2 v h

@[ext] theorem ext {x y : Away S} (a : arch (adele x) = arch (adele y)) (f : ∀ w ∉ S, ev w (adele x) = ev w (adele y)) : x = y :=
  adele_injective <| Adele.ext a fun w => by by_cases h : w ∈ S <;> simp [ev_adele, *]

variable (S) in
def proj : Adele K →+* Away S where
  toFun z := ⟨adele (1 : Away S) * z, fun v h => by simp [ev_adele h]⟩
  map_one' := Subtype.ext (mul_one _)
  map_mul' x y := Subtype.ext <| show adele 1 * (x * y) = adele 1 * x * (adele 1 * y) by rw [mul_mul_mul_comm, ← map_mul, mul_one]
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add ..)

theorem adele_proj (z : Adele K) : adele (proj S z) = adele (1 : Away S) * z := rfl
@[simp] theorem proj_adele (x : Away S) : proj S (adele x) = x := adele_injective (by rw [adele_proj, ← map_mul, one_mul])
theorem proj_surjective : Function.Surjective (proj S) := fun _ => ⟨_, proj_adele _⟩
@[simp] theorem arch_proj (z : Adele K) : arch (adele (proj S z)) = arch z := by simp [adele_proj, adele_one]
theorem ev_proj (h : w ∉ S) (z : Adele K) : ev w (adele (proj S z)) = ev w z := by simp [adele_proj, adele_one, ev_idem h]

theorem proj_adeleAt (h : v ∈ S) (x) : proj S (adeleAt v x) = 0 :=
  ext (by simp) fun w k => by simp [ev_proj k, ev_adeleAt_ne (ne_of_mem_of_not_mem h k).symm]

def inf : Away S →+* mixedEmbedding.mixedSpace K :=
  { (arch (K := K)).toNonUnitalRingHom.comp adele with map_one' := show arch (adele 1) = 1 by simp [adele_one] }

def fin (w : Place K) (h : w ∉ S) : Away S →+* w.adicCompletion K :=
  { (ev w).toNonUnitalRingHom.comp adele with map_one' := ev_idem h }

theorem inf_apply (x : Away S) : inf x = arch (adele x) := rfl
theorem fin_apply (h : w ∉ S) (x : Away S) : fin w h x = ev w (adele x) := rfl
@[simp] theorem inf_proj (z : Adele K) : inf (proj S z) = arch z := arch_proj z
@[simp] theorem fin_proj (h : w ∉ S) (z : Adele K) : fin w h (proj S z) = ev w z := ev_proj h z

theorem ext_fin {x y : Away S} (a : inf x = inf y) (f : ∀ v h, fin v h x = fin v h y) : x = y := ext a f

instance instAlgebra : Algebra K (Away S) := ((proj S).comp (algebraMap K _)).toAlgebra

@[simp] theorem proj_algebraMap (a : K) : proj S (algebraMap K _ a) = algebraMap K _ a := rfl
@[simp] theorem inf_algebraMap (a : K) : inf (algebraMap K (Away S) a) = mixedEmbedding K a := (inf_proj _).trans (arch_algebraMap a)

@[simp] theorem fin_algebraMap (h : w ∉ S) (a : K) : fin w h (algebraMap K _ a) = algebraMap K _ a :=
  (fin_proj h _).trans (ev_algebraMap w a)

instance instNontrivial : Nontrivial (Away S) := (inf (S := S)).domain_nontrivial
instance instTopologicalSpace : TopologicalSpace (Away S) := .induced adele inferInstance

theorem isClosedEmbedding_adele : IsClosedEmbedding (adele (S := S)) :=
  IsClosed.isClosedEmbedding_subtypeVal (s := {z | ∀ v ∈ S, ev v z = 0}) <| by
    convert isClosed_biInter (s := (S : Set (Place K))) fun v _ => isClosed_eq (continuous_ev v) (continuous_const (y := 0)); ext; simp

@[fun_prop] theorem continuous_adele : Continuous (adele (S := S)) := continuous_induced_dom

@[fun_prop] theorem continuous_proj : Continuous (proj S) :=
  continuous_induced_rng.2 (continuous_const.mul continuous_id : Continuous fun z => adele (1 : Away S) * z)

@[fun_prop] theorem continuous_inf : Continuous (inf (S := S)) := continuous_arch.comp continuous_adele
@[fun_prop] theorem continuous_fin (h : w ∉ S) : Continuous (fin w h) := (continuous_ev w).comp continuous_adele

instance instIsTopologicalRing : IsTopologicalRing (Away S) where
  __ := isClosedEmbedding_adele.isInducing.continuousAdd (adele (S := S))
  __ := isClosedEmbedding_adele.isInducing.continuousMul (adele (S := S))
  __ := isClosedEmbedding_adele.isInducing.continuousNeg (map_neg (adele (S := S)))

instance instT2Space : T2Space (Away S) := isClosedEmbedding_adele.t2Space
instance instLocallyCompactSpace : LocallyCompactSpace (Away S) := isClosedEmbedding_adele.locallyCompactSpace
instance instSecondCountableTopology : SecondCountableTopology (Away S) := isClosedEmbedding_adele.secondCountableTopology
instance instMeasurableSpace : MeasurableSpace (Away S) := borel _
instance instBorelSpace : BorelSpace (Away S) := ⟨rfl⟩

variable (S) in
def projₐ : Adele K →ₐ[K] Away S := ⟨proj S, proj_algebraMap⟩

@[simp] theorem projₐ_apply (z : Adele K) : projₐ S z = proj S z := rfl

theorem proj_adele_proj (h : S ⊆ T) (z) : proj T (adele (proj S z)) = proj T z :=
  ext_fin (by simp) fun v k => by simp [ev_proj fun a => k (h a)]

def restrict (h : S ⊆ T) : Away S →ₐ[K] Away T where
  __ := (proj T).toNonUnitalRingHom.comp adele
  map_one' := show proj T (adele 1) = 1 by simpa using proj_adele_proj h 1
  commutes' _ := proj_adele_proj h _

theorem restrict_apply (h : S ⊆ T) (x) : restrict h x = proj T (adele x) := rfl
@[simp] theorem restrict_proj (h : S ⊆ T) (z) : restrict h (proj S z) = proj T z := proj_adele_proj h z
@[fun_prop] theorem continuous_restrict (h : S ⊆ T) : Continuous (restrict h) := continuous_proj.comp continuous_adele

def idele : (Away S)ˣ →* Idele K :=
  Units.map ⟨⟨fun x => adele x + (1 - idem S), by simp [adele_one]⟩, fun x y => Adele.ext (by simp) fun w => by
    by_cases h : w ∈ S
    · simp [ev_adele h, ev_idem_of_mem h]
    · simp [ev_idem h]⟩

theorem val_idele (z : (Away S)ˣ) : (idele z).1 = adele z.1 + (1 - idem S) := rfl

@[fun_prop] theorem continuous_idele : Continuous (idele (S := S)) := Units.continuous_map (continuous_adele.add continuous_const)

end Away

end SteinbergForms
