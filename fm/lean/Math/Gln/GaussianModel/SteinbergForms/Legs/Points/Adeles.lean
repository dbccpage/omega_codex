import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs

noncomputable section
namespace SteinbergForms.CM
open NumberField GaussianFoundations.Ideles Module Filter Topology
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both dense_both both_self adeleMap_both₂)
open SteinbergRankThree (adeleMap₃ adeleCoords primeUnder)

variable [Datum] {K : Type} [Field K] [NumberField K]

def ofBoth (a b : D) : Full D := Alg.of FullAdeleRing b + (Adelic.realUnit ∅ : FullAdeleRing) • (Alg.of FullAdeleRing a - Alg.of FullAdeleRing b)

@[simp] theorem realMat_ofBoth (a b) : realMat (ofBoth a b) = realMat (Alg.of FullAdeleRing a) := by simp [ofBoth, ← realAddr_realMat]
@[simp] theorem fin_ofBoth (v h a b) : Addr.fin v h (ofBoth a b) = Alg.of _ b := by simp [ofBoth, ← realAddr_realMat]

theorem algebraMap_both (a) : algebraMap FullAdeleRing (Full D) (Away.proj ∅ (both F a)) = ofBoth (algebraMap F D a.1) (algebraMap F D a.2) := by
  simp only [ofBoth, Alg.of_algebraMap, Algebra.smul_def, ← map_sub, ← map_mul, ← map_add]
  exact congrArg _ (Scal.ext (by simp) (by simp))

theorem exists_extension (f : K →+* D) : ∃ φ : Adele K →+* Full D, Continuous φ ∧ ∀ a, φ (both K a) = ofBoth (f a.1) (f a.2) := by
  obtain ⟨φ, c, h⟩ : ∃ φ : Adele K → Full D, Continuous φ ∧ ∀ a, φ (both K a) = ofBoth (f a.1) (f a.2) := by
    choose Φ c h using fun i => SteinbergRankThree.exists_adeleLinear (((basisD D).coord i).toAddMonoidHom.comp f.toAddMonoidHom).toRatLinearMap
    refine ⟨fun z => Alg.coords.symm fun i => Away.proj ∅ (Φ i z), by fun_prop, fun a => Alg.ext_coord fun i => ?_⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, h]
    exact Scal.ext (by simp [ofBoth, Alg.coord_of]) (by simp [ofBoth, Alg.coord_of])
  refine ⟨⟨⟨⟨φ, by simpa [ofBoth] using h 1⟩, ?_⟩, by simpa [ofBoth] using h 0, ?_⟩, c, h⟩ <;> dsimp <;>
    refine (dense_both (K := K)).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => ?_
  · rw [← map_mul, h, h, h]; exact Addr.ext_real (by simp) (by simp)
  · rw [← map_add, h, h, h]; exact Addr.ext_real (by simp) (by simp)

@[irreducible] def adele (f : K →+* D) : Adele K →+* Full D := (exists_extension f).choose

section
variable (f : K →+* D)

@[fun_prop] theorem continuous_adele : Continuous (adele f) := by rw [adele]; exact (exists_extension f).choose_spec.1
theorem adele_both (a) : adele f (both K a) = ofBoth (f a.1) (f a.2) := by rw [adele]; exact (exists_extension f).choose_spec.2 a
@[simp] theorem adele_algebraMap (a) : adele f (algebraMap K _ a) = Alg.of FullAdeleRing (f a) := by simp [← both_self, adele_both, ofBoth]

end

variable [Algebra F K] (f : K →ₐ[F] D) {y z : Adele K}

theorem adele_map_algebraMap : ∀ r, adele f.toRingHom (adeleMap₃ (algebraMap F K) r) = algebraMap FullAdeleRing _ (Away.proj ∅ r) :=
  ext_both (fun a b => by simp [adeleMap_both₂, adele_both, algebraMap_both]) ((continuous_adele _).comp (SteinbergRankThree.continuous_adeleMap₄ _))

theorem adele_eq_sum {ι : Type} [Fintype ι] (b : Basis ι F K) (z) : adele f.toRingHom z = ∑ i, Away.proj ∅ (adeleCoords b z i) • Alg.of FullAdeleRing (f (b i)) := by
  conv_lhs => rw [← SteinbergRankThree.sum_adeleCoords b z]
  simp only [map_sum, map_mul, adele_map_algebraMap, adele_algebraMap, Algebra.smul_def]; rfl

theorem fin_adele_congr {v} (h) (e : ∀ w, primeUnder (algebraMap F K) w = v → ev w y = ev w z) :
    Addr.fin v h (adele f.toRingHom y) = Addr.fin v h (adele f.toRingHom z) := by
  simp only [adele_eq_sum f (finBasis F K), map_sum, Addr.fin_smul, Away.fin_proj, (SteinbergRankThree.ev_adeleCoords_eq_iff (finBasis F K)).2 e]

theorem realMat_adele_congr (e : arch y = arch z) : realMat (adele f.toRingHom y) = realMat (adele f.toRingHom z) := funext fun w => by
  simp only [realMat, RingHom.pi_apply, adele_eq_sum f (finBasis F K), map_sum (realSplit D ∅ w).mat, Split.mat_smul, val_realSplit, Away.inf_proj,
    (SteinbergRankThree.arch_adeleCoords_eq_iff (finBasis F K)).2 e]

open Classical in
theorem exists_smul_adele : ∃ N ≠ 0, ∀ z ∈ integral K, N • adele f.toRingHom z ∈ Adelic.multiples D ∅ 1 := by
  obtain ⟨N, o, s⟩ := exists_small_subset ((continuous_adele f.toRingHom).tendsto' 0 0 (map_zero _) ((Addr.isOpen_multiples one_ne_zero).mem_nhds (zero_mem _)))
  refine ⟨N, o, fun z i => Addr.mem_multiples_iff_fin.2 fun v h => ?_⟩
  rw [← map_nsmul, fin_adele_congr f h (y := N • z) (z := withArch 0 (N • z)) fun _ _ => rfl]
  refine Addr.mem_multiples_iff_fin.1 (s ⟨by rw [arch_withArch, norm_zero]; positivity, fun w => ?_⟩) v h
  rw [ev_withArch, map_nsmul, nsmul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (i w)

end SteinbergForms.CM
