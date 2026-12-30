import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPowerSeries.Rename
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.Distributions.ProductSums
section

noncomputable section
namespace PhiModuleTheory.D.WeightDivisibleSeries
open ChangeOfWeight

variable {O : Type} [CommRing O] {ι : Type}

def IsWeightDivisible (ϖ : O) (w : ι → ℕ) (f : MvPowerSeries ι O) : Prop :=
  ∀ l, ϖ ^ weightedDegree w l ∣ MvPowerSeries.coeff l f

theorem weightedDegree_add₄ (w : ι → ℕ) (a b : ι →₀ ℕ) : weightedDegree w (a + b) = weightedDegree w a + weightedDegree w b := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem weightedDegree_zero₄ (w : ι → ℕ) : weightedDegree w 0 = 0 := by simp [weightedDegree]

theorem isWeightDivisible_iff (ϖ : O) (w : ι → ℕ) (f : MvPowerSeries ι O) : IsWeightDivisible ϖ w f ↔ HasWeightedBound ϖ w 0 f := by
  unfold IsWeightDivisible HasWeightedBound
  simp only [Nat.sub_zero, Ideal.mem_span_singleton]

theorem isWeightDivisible_add {ϖ : O} {w : ι → ℕ} {f g : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (hg : IsWeightDivisible ϖ w g) :
    IsWeightDivisible ϖ w (f + g) := fun l => by rw [map_add]; exact dvd_add (hf l) (hg l)

theorem isWeightDivisible_mul {ϖ : O} {w : ι → ℕ} {f g : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (hg : IsWeightDivisible ϖ w g) :
    IsWeightDivisible ϖ w (f * g) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp, weightedDegree_add₄, pow_add]
  exact mul_dvd_mul (hf p.1) (hg p.2)

theorem isWeightDivisible_C (ϖ : O) (w : ι → ℕ) (r : O) : IsWeightDivisible ϖ w (MvPowerSeries.C r) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · rw [h, weightedDegree_zero₄, pow_zero]; exact one_dvd _
  · exact dvd_zero _

theorem isWeightDivisible_one (ϖ : O) (w : ι → ℕ) : IsWeightDivisible ϖ w (1 : MvPowerSeries ι O) := by
  simpa using isWeightDivisible_C ϖ w (ι := ι) 1

theorem isWeightDivisible_invOfUnit {ϖ : O} {w : ι → ℕ} {f : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (u : Oˣ) :
    IsWeightDivisible ϖ w (f.invOfUnit u) := by
  classical
  intro l
  induction l using WellFoundedLT.induction with
  | _ n ih =>
    rw [MvPowerSeries.coeff_invOfUnit]
    split_ifs with h
    · rw [h, weightedDegree_zero₄, pow_zero]; exact one_dvd _
    · refine Dvd.dvd.mul_left (Finset.dvd_sum fun p hp => ?_) _
      replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      split_ifs with hlt
      · rw [← hp, weightedDegree_add₄, pow_add]
        exact mul_dvd_mul (hf p.1) (ih p.2 hlt)
      · exact dvd_zero _

theorem isWeightDivisible_of_coeff_mem {ϖ : O} {w : ι → ℕ} {c : ℕ} {f : MvPowerSeries ι O}
    (hf : ∀ l, MvPowerSeries.coeff l f ∈ Ideal.span {ϖ ^ (weightedDegree w l + c)}) : IsWeightDivisible ϖ w f := fun l =>
  (pow_dvd_pow ϖ (Nat.le_add_right _ c)).trans (Ideal.mem_span_singleton.mp (hf l))

theorem isWeightDivisible_map {A : Type} [CommRing A] (φ : O →+* A) {ϖ : O} {w : ι → ℕ} {f : MvPowerSeries ι O}
    (hf : IsWeightDivisible ϖ w f) : IsWeightDivisible (φ ϖ) w (MvPowerSeries.map φ f) := fun l => by
  rw [MvPowerSeries.coeff_map, ← map_pow]; exact map_dvd φ (hf l)

theorem le_weightedDegree₃ {w : ι → ℕ} (i : ι) (hw : 0 < w i) (j : ι →₀ ℕ) : j i ≤ weightedDegree w j := by
  classical
  unfold weightedDegree Finsupp.sum
  by_cases hi : i ∈ j.support
  · calc j i ≤ w i * j i := Nat.le_mul_of_pos_left _ hw
      _ ≤ _ := Finset.single_le_sum (f := fun i => w i * j i) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

theorem mem_pow_of_pow_dvd {I : Ideal O} {ϖ : O} (hϖ : ϖ ∈ I) {n k : ℕ} (hk : k ≤ n) {x : O}
    (hx : ϖ ^ n ∣ x) : x ∈ I ^ k := by
  obtain ⟨t, rfl⟩ := hx
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hϖ n))

theorem isRestricted_of_isWeightDivisible [Finite ι] {I : Ideal O} {ϖ : O} (hϖ : ϖ ∈ I) {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {f : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) : TateRestrictedSeries.IsRes I f := by
  classical
  intro k
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => k)).subset fun j hj => ?_
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  show j i ≤ k
  by_contra hlt
  exact hj (mem_pow_of_pow_dvd hϖ ((Nat.le_of_not_le hlt).trans (le_weightedDegree₃ i (hw i) j)) (hf j))

theorem monomialValue_map {A : Type} [CommRing A] (φ : O →+* A) (x : ι → O) (j : ι →₀ ℕ) :
    TateRestrictedSeries.monomialValue₄ (fun i => φ (x i)) j = φ (TateRestrictedSeries.monomialValue₄ x j) := by
  unfold TateRestrictedSeries.monomialValue₄ Finsupp.prod
  rw [map_prod]
  simp only [map_pow]

theorem mem_pow_map {A : Type} [CommRing A] (φ : O →+* A) {I : Ideal O} {J : Ideal A}
    (hIJ : ∀ x ∈ I, φ x ∈ J) {k : ℕ} {x : O} (hx : x ∈ I ^ k) : φ x ∈ J ^ k := by
  have h1 := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hIJ) k h1

theorem evalRestricted_map {A : Type} [CommRing A] (φ : O →+* A) {I : Ideal O} {J : Ideal A}
    [IsAdicComplete I O] [IsAdicComplete J A] (hIJ : ∀ x ∈ I, φ x ∈ J) {f : MvPowerSeries ι O}
    (hf : TateRestrictedSeries.IsRes I f) (hf' : TateRestrictedSeries.IsRes J (MvPowerSeries.map φ f)) (x : ι → O) :
    TateRestrictedSeries.evF J (MvPowerSeries.map φ f) (fun i => φ (x i)) = φ (TateRestrictedSeries.evF I f x) := by
  have hterm : ∀ j, MvPowerSeries.coeff j (MvPowerSeries.map φ f) * TateRestrictedSeries.monomialValue₄ (fun i => φ (x i)) j =
      φ (MvPowerSeries.coeff j f * TateRestrictedSeries.monomialValue₄ x j) := fun j => by
    rw [MvPowerSeries.coeff_map, monomialValue_map, map_mul]
  unfold TateRestrictedSeries.evF
  refine TateRestrictedSeries.nsum_eq_of_isNull_of_isLimSum (hf'.isNull_terms _) fun k => ?_
  obtain ⟨S, hS1, hS2⟩ := TateRestrictedSeries.isLimSum_nsum (hf.isNull_terms x) k
  refine ⟨S, fun j hj => ?_, ?_⟩
  · rw [hterm]; exact mem_pow_map φ hIJ (hS1 j hj)
  · simp only [hterm, ← map_sum, ← map_sub]
    exact mem_pow_map φ hIJ hS2

theorem isWeightDivisible_sub {ϖ : O} {w : ι → ℕ} {f g : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (hg : IsWeightDivisible ϖ w g) :
    IsWeightDivisible ϖ w (f - g) := fun l => by rw [map_sub]; exact dvd_sub (hf l) (hg l)

theorem evalRestricted_one (I : Ideal O) [IsAdicComplete I O] (x : ι → O) :
    TateRestrictedSeries.evF I (1 : MvPowerSeries ι O) x = 1 := by
  have h := TateRestrictedSeries.restricted_eval_C (I := I) (1 : O) x
  rwa [map_one] at h

def WeightDivisibleUnits (ϖ : O) (w : ι → ℕ) : Subgroup (MvPowerSeries ι O)ˣ where
  carrier := {U | IsWeightDivisible ϖ w U.val ∧ IsWeightDivisible ϖ w U⁻¹.val}
  mul_mem' ha hb := ⟨by rw [Units.val_mul]; exact isWeightDivisible_mul ha.1 hb.1,
    by rw [mul_inv_rev, Units.val_mul]; exact isWeightDivisible_mul hb.2 ha.2⟩
  one_mem' := ⟨by simpa using isWeightDivisible_one ϖ w, by simpa using isWeightDivisible_one ϖ w⟩
  inv_mem' ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem unit_mem_weightDivisibleUnits {ϖ : O} {w : ι → ℕ} {f : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (hu : IsUnit f) :
    hu.unit ∈ WeightDivisibleUnits ϖ w := by
  have hc : IsUnit (MvPowerSeries.constantCoeff f) := hu.map _
  refine ⟨hf, ?_⟩
  have h1 : f.invOfUnit hc.unit * (hu.unit : MvPowerSeries ι O) = 1 := by
    rw [IsUnit.unit_spec]; exact MvPowerSeries.invOfUnit_mul f hc.unit hc.unit_spec.symm
  show IsWeightDivisible ϖ w ((hu.unit⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)
  rw [Units.inv_eq_of_mul_eq_one_left h1]
  exact isWeightDivisible_invOfUnit hf _

def evalHom [Finite ι] {I : Ideal O} [IsAdicComplete I O] {ϖ : O} (hϖ : ϖ ∈ I) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (x : ι → O) : WeightDivisibleUnits ϖ w →* Oˣ where
  toFun U := ⟨TateRestrictedSeries.evF I U.1.val x, TateRestrictedSeries.evF I U.1⁻¹.val x,
    by rw [← TateRestrictedSeries.restricted_eval_mul (isRestricted_of_isWeightDivisible hϖ hw U.2.1) (isRestricted_of_isWeightDivisible hϖ hw U.2.2), Units.mul_inv, evalRestricted_one],
    by rw [← TateRestrictedSeries.restricted_eval_mul (isRestricted_of_isWeightDivisible hϖ hw U.2.2) (isRestricted_of_isWeightDivisible hϖ hw U.2.1), Units.inv_mul, evalRestricted_one]⟩
  map_one' := Units.ext (by simp [evalRestricted_one])
  map_mul' U V := Units.ext (by
    show TateRestrictedSeries.evF I (U.1 * V.1).val x = TateRestrictedSeries.evF I U.1.val x * TateRestrictedSeries.evF I V.1.val x
    rw [Units.val_mul, TateRestrictedSeries.restricted_eval_mul (isRestricted_of_isWeightDivisible hϖ hw U.2.1) (isRestricted_of_isWeightDivisible hϖ hw V.2.1)])

theorem evalHom_val [Finite ι] {I : Ideal O} [IsAdicComplete I O] {ϖ : O} (hϖ : ϖ ∈ I) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (x : ι → O) (U : WeightDivisibleUnits ϖ w) :
    ((evalHom hϖ hw x U : Oˣ) : O) = TateRestrictedSeries.evF I U.1.val x := rfl

theorem evalRestricted_sub_constantCoeff_mem [Finite ι] {I : Ideal O} [IsAdicComplete I O] {ϖ : O} (hϖ : ϖ ∈ I) {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) {f : MvPowerSeries ι O} (hf : IsWeightDivisible ϖ w f) (x : ι → O) :
    TateRestrictedSeries.evF I f x - MvPowerSeries.constantCoeff f ∈ I := by
  classical
  set g := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) with hgdef
  have hg : IsWeightDivisible ϖ w g := isWeightDivisible_sub hf (isWeightDivisible_C ϖ w _)
  have hrg := isRestricted_of_isWeightDivisible hϖ hw hg
  have hfe : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) + g := by rw [hgdef]; ring
  have hev : TateRestrictedSeries.evF I f x = MvPowerSeries.constantCoeff f + TateRestrictedSeries.evF I g x := by
    conv_lhs => rw [hfe]
    rw [TateRestrictedSeries.restricted_eval_add (TateRestrictedSeries.isRes_C _) hrg, TateRestrictedSeries.restricted_eval_C]
  rw [hev, add_sub_cancel_left]
  have h1 := TateRestrictedSeries.nsum_mem_pow (hrg.isNull_terms x) (k := 1) fun j => by
    refine Ideal.mul_mem_right _ _ ?_
    by_cases hj : j = 0
    · rw [hj, hgdef, map_sub, MvPowerSeries.coeff_C, if_pos rfl,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]
      exact zero_mem _
    · obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hj (Finsupp.ext hno)
      exact mem_pow_of_pow_dvd hϖ ((Nat.one_le_iff_ne_zero.mpr hi).trans (le_weightedDegree₃ i (hw i) j)) (hg j)
  rw [pow_one] at h1
  exact h1

end PhiModuleTheory.D.WeightDivisibleSeries
end
end
section

noncomputable section
namespace PhiModuleTheory.O.WeightDivisibleRename
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightDivisibleSeries

section
variable {A : Type} [CommRing A] {J : Ideal A} {Y Z : Type}

theorem isNull_reindex {h : Y → A} {g : Z → A} (hh : IsNull J h) {ι : Y → Z} (hι : Function.Injective ι)
    (hg : ∀ y, g (ι y) = h y) (h0 : ∀ x, x ∉ Set.range ι → g x = 0) : IsNull J g := by
  intro k
  refine ((hh k).image ι).subset fun x hx => ?_
  by_cases hr : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hr
    exact ⟨y, by simpa [hg y] using hx, rfl⟩
  · exact absurd (by rw [h0 x hr]; exact zero_mem _) hx

theorem isLimSum_reindex {h : Y → A} {g : Z → A} {L : A} (hh : IsLimSum J h L) {ι : Y → Z}
    (hι : Function.Injective ι) (hg : ∀ y, g (ι y) = h y) (h0 : ∀ x, x ∉ Set.range ι → g x = 0) :
    IsLimSum J g L := by
  intro k
  obtain ⟨T, hT, hTL⟩ := hh k
  refine ⟨T.map ⟨ι, hι⟩, fun x hx => ?_, ?_⟩
  · by_cases hr : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hr
      rw [hg y]
      exact hT y fun hy => hx (Finset.mem_map_of_mem _ hy)
    · rw [h0 x hr]; exact zero_mem _
  · rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hg]
    exact hTL
end

section
variable {A : Type} [CommRing A] {Y Z : Type}

theorem mval_embDomain (e : Y ↪ Z) (x : Z → A) (y : Y →₀ ℕ) : monomialValue₄ x (Finsupp.embDomain e y) = monomialValue₄ (x ∘ e) y := by
  unfold monomialValue₄
  rw [Finsupp.prod_embDomain]
  rfl

theorem not_range {e : Y ↪ Z} {x : Z →₀ ℕ} (hx : x ∉ Set.range (Finsupp.embDomain e)) :
    x ∉ Set.range (Finsupp.mapDomain e) := by
  rintro ⟨y, rfl⟩
  exact hx ⟨y, by rw [Finsupp.embDomain_eq_mapDomain]⟩

theorem evalRestricted_rename {J : Ideal A} [IsAdicComplete J A] (e : Y ↪ Z) {f : MvPowerSeries Y A}
    (hf : IsRes J f) (x : Z → A) :
    evF J (MvPowerSeries.rename e f) x = evF J f (x ∘ e) := by
  have hg : ∀ y, MvPowerSeries.coeff (Finsupp.embDomain e y) (MvPowerSeries.rename e f) *
      monomialValue₄ x (Finsupp.embDomain e y) = MvPowerSeries.coeff y f * monomialValue₄ (x ∘ e) y := fun y => by
    rw [MvPowerSeries.coeff_embDomain_rename, mval_embDomain]
  have h0 : ∀ z, z ∉ Set.range (Finsupp.embDomain e) →
      MvPowerSeries.coeff z (MvPowerSeries.rename e f) * monomialValue₄ x z = 0 := fun z hz => by
    rw [MvPowerSeries.coeff_rename_eq_zero _ _ (not_range hz), zero_mul]
  unfold evF
  exact nsum_eq_of_isNull_of_isLimSum (isNull_reindex (hf.isNull_terms _) (Finsupp.embDomain_injective e) hg h0)
    (isLimSum_reindex (isLimSum_nsum (hf.isNull_terms _)) (Finsupp.embDomain_injective e) hg h0)

theorem wdeg_embDomain (e : Y ↪ Z) (w : Z → ℕ) (y : Y →₀ ℕ) :
    weightedDegree w (Finsupp.embDomain e y) = weightedDegree (w ∘ e) y := by
  unfold weightedDegree
  rw [Finsupp.sum_embDomain]
  rfl

theorem isWeightDivisible_rename {ϖ : A} (e : Y ↪ Z) (w : Z → ℕ) {f : MvPowerSeries Y A} (hf : IsWeightDivisible ϖ (w ∘ e) f) :
    IsWeightDivisible ϖ w (MvPowerSeries.rename e f) := fun z => by
  by_cases hz : z ∈ Set.range (Finsupp.embDomain e)
  · obtain ⟨y, rfl⟩ := hz
    rw [MvPowerSeries.coeff_embDomain_rename, wdeg_embDomain]
    exact hf y
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ (not_range hz)]
    exact dvd_zero _
end

end PhiModuleTheory.O.WeightDivisibleRename
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

def zeroProfiniteModule₃ : ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F _ := ⊤
  anti := fun _ _ _ => le_rfl
  stab := fun _ _ _ _ => Submodule.mem_top
  fin := fun _ => Finite.of_surjective _ (Submodule.mkQ_surjective (⊤ : Submodule A PUnit))

namespace ZeroModuleExactSequence

theorem subsingleton_zeroPM : Subsingleton (zeroProfiniteModule₃ (A := A) (Δ := Δ)).X :=
  inferInstanceAs (Subsingleton PUnit)

def zeroHom (M : ProfiniteCoefficientModule A Δ) : ProfiniteCoefficientModule.Hom (zeroProfiniteModule₃ (A := A) (Δ := Δ)) M :=
  ⟨0, fun _ _ => by simp, fun _ => ⟨0, fun _ _ => by simp⟩⟩

theorem shortExactExists_of_iso {M N : ProfiniteCoefficientModule A Δ} (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N M)
    (hgf : ∀ x, g.1 (f.1 x) = x) (hfg : ∀ y, f.1 (g.1 y) = y) :
    ProfiniteCoefficientModule.ShortExactExists (zeroProfiniteModule₃ (A := A) (Δ := Δ)) M N := by
  refine ⟨zeroHom M, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim (α := PUnit) a b
  · intro y
    exact ⟨g.1 y, hfg y⟩
  · ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      simp [zeroHom]
    · intro hx
      refine ⟨PUnit.unit, ?_⟩
      have hx0 : x = 0 := by rw [← hgf x, hx, map_zero]
      rw [hx0]
      rfl
  · intro _
    exact ⟨0, fun _ _ => trivial⟩
  · intro i
    obtain ⟨k, hk⟩ := g.2.2 i
    exact ⟨k, fun w hw => ⟨g.1 w, hk w hw, hfg w⟩⟩

end ZeroModuleExactSequence

theorem smallSl_of_tors {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp)
    (u : A) (p c : ℕ) (M : ProfiniteCoefficientModule A Δ) (hu : IsUniformizerNormalization u p)
    (hM : ∀ δ x, 𝔇.cls δ = t → ((p : ℕ) : A) ^ c • M.act δ x = 0) : SmallSl 𝔇 t u p M := by
  obtain ⟨ϖ, h, e, hh, hv, hw⟩ := hu
  exact Or.inr ⟨ϖ, c, h, e, hh, hv, hw, hM⟩

end

theorem genIso : GenIso := by
  intro A Δ _ _ S hS M N f g hgf hfg hM
  exact Gen.right (ZeroModuleExactSequence.shortExactExists_of_iso f g hgf hfg) (Gen.base (hS zeroProfiniteModule₃ ZeroModuleExactSequence.subsingleton_zeroPM)) hM

theorem genChain : GenChain := by
  intro A Δ _ _ S n M G hs hn hG
  have key : ∀ d, d ≤ n → Gen S (M (n - d)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hn
    | succ d ih =>
      intro hd
      have hk : n - (d + 1) < n := by omega
      have e : n - (d + 1) + 1 = n - d := by omega
      have h1 : Gen S (M (n - (d + 1) + 1)) := by rw [e]; exact ih (by omega)
      rcases hs _ hk with h | h
      · exact Gen.mid h h1 (hG _ hk)
      · exact Gen.mid h (hG _ hk) h1
  simpa using key n le_rfl

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem triKer : TriKer := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J deg K P hK hP
  have hone : ∀ (Q : J → Prop) (j l : {j // Q j}), (j = l → K 1 j.1 l.1 = 1) ∧ (j ≠ l → K 1 j.1 l.1 = 0) :=
    fun Q j l => ⟨fun h => (hK.one j.1 l.1).1 (congrArg Subtype.val h),
      fun h => (hK.one j.1 l.1).2 fun h' => h (Subtype.ext h')⟩
  refine ⟨⟨fun n => (hK.lev n).preimage Subtype.val_injective.injOn, hK.cpl, hK.mem, hK.fin,
    fun δ j l => hK.wt δ j.1 l.1, hone P, fun δ δ' j l => ?_⟩,
    ⟨fun n => (hK.lev n).preimage Subtype.val_injective.injOn, hK.cpl, hK.mem, hK.fin,
    fun δ j l => hK.wt δ j.1 l.1, hone (fun j => ¬ P j), fun δ δ' j l => ?_⟩⟩
  · exact RestrictionSubExactSequence.limSum_sub_of_supp _ P (fun k hk => by rw [hP δ j.1 k j.2 hk, zero_mul])
      (hK.mul δ δ' j.1 l.1)
  · exact RestrictionSubExactSequence.limSum_sub_of_supp _ (fun j => ¬ P j)
      (fun k hk => by rw [hP δ' k l.1 (not_not.1 hk) l.2, mul_zero]) (hK.mul δ δ' j.1 l.1)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace CoordinateReindexEquiv
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {B : Type} [CommRing B] [Algebra A B]
  {J J' : Type} (e : J ≃ J') {M M' : ProfiniteCoefficientModule A Δ} (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J' → B))

def reindexCoordinateEquiv : M.X ≃ₗ[A] M'.X := (ε.trans (LinearEquiv.funCongrLeft A B e.symm)).trans ε'.symm

theorem reindexCoordinateEquiv_apply (x : M.X) (j : J) : ε' (reindexCoordinateEquiv e ε ε' x) (e j) = ε x j := by
  simp [reindexCoordinateEquiv, LinearEquiv.funCongrLeft_apply]

theorem reindexCoordinateEquiv_apply' (x : M.X) (j' : J') : ε' (reindexCoordinateEquiv e ε ε' x) j' = ε x (e.symm j') := by
  rw [← reindexCoordinateEquiv_apply e ε ε' x (e.symm j'), e.apply_symm_apply]

variable {ϖ : A} {𝔪 : Ideal A} {deg : J → ℕ} {deg' : J' → ℕ} {K : Δ → J → J → B}
  {K' : Δ → J' → J' → B}

theorem reindexCoordinateEquiv_act [IsHausdorff (Ideal.span {algebraMap A B ϖ}) B]
    (hK' : ∀ δ j l, K' δ (e j) (e l) = K δ j l) (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hM' : IsDistributionModule ϖ 𝔪 deg' K' M' ε') (δ : Δ) (x : M.X) :
    reindexCoordinateEquiv e ε ε' (M.act δ x) = M'.act δ (reindexCoordinateEquiv e ε ε' x) := by
  apply ε'.injective
  funext j'
  rw [reindexCoordinateEquiv_apply', hM.act, hM'.act]
  unfold pair
  refine Eq.trans ?_ (adicSum_equiv₂ _ e fun l' => K' δ j' l' * ε' (reindexCoordinateEquiv e ε ε' x) l')
  congr 1
  funext l
  rw [reindexCoordinateEquiv_apply, ← hK' δ (e.symm j') l, e.apply_symm_apply]

theorem reindexCoordinateEquiv_fil (hdeg : ∀ j, deg' (e j) = deg j) (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hM' : IsDistributionModule ϖ 𝔪 deg' K' M' ε') (i : ℕ) (x : M.X) :
    reindexCoordinateEquiv e ε ε' x ∈ M'.F i ↔ x ∈ M.F i := by
  rw [hM.fil, hM'.fil]
  constructor
  · intro h j
    have := h (e j)
    rwa [reindexCoordinateEquiv_apply, hdeg] at this
  · intro h j'
    have hd := hdeg (e.symm j')
    rw [e.apply_symm_apply] at hd
    rw [reindexCoordinateEquiv_apply', hd]
    exact h _

end
end CoordinateReindexEquiv

open CoordinateReindexEquiv in
theorem distributionModuleReindexing_holds : DistributionModuleReindexing := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J J' deg deg' K K' e M M' ε ε' hK hdeg hK' hM hM'
  have := hK.cpl
  refine ⟨⟨(reindexCoordinateEquiv e ε ε').toLinearMap, fun δ v => reindexCoordinateEquiv_act e ε ε' hK' hM hM' δ v,
    fun i => ⟨i, fun v hv => (reindexCoordinateEquiv_fil e ε ε' hdeg hM hM' i v).2 hv⟩⟩,
    ⟨(reindexCoordinateEquiv e ε ε').symm.toLinearMap, fun δ v => ?_, fun i => ⟨i, fun v hv => ?_⟩⟩,
    fun x => (reindexCoordinateEquiv e ε ε').symm_apply_apply x, fun y => (reindexCoordinateEquiv e ε ε').apply_symm_apply y,
    fun x j => reindexCoordinateEquiv_apply e ε ε' x j⟩
  · apply (reindexCoordinateEquiv e ε ε').injective
    show reindexCoordinateEquiv e ε ε' ((reindexCoordinateEquiv e ε ε').symm (M'.act δ v)) = reindexCoordinateEquiv e ε ε' (M.act δ ((reindexCoordinateEquiv e ε ε').symm v))
    rw [LinearEquiv.apply_symm_apply, reindexCoordinateEquiv_act e ε ε' hK' hM hM', LinearEquiv.apply_symm_apply]
  · apply (reindexCoordinateEquiv_fil e ε ε' hdeg hM hM' i _).1
    show reindexCoordinateEquiv e ε ε' ((reindexCoordinateEquiv e ε ε').symm v) ∈ M'.F i
    rwa [LinearEquiv.apply_symm_apply]

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.SmallSlopeDevissage
open ChangeOfWeight PhiModuleTheory.D

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem smallSlope_of_subsingleton (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (hu : IsUniformizerNormalization u p)
    (M : ProfiniteCoefficientModule A Δ) (hM : Subsingleton M.X) : SmallSl 𝔇 t u p M := by
  obtain ⟨ϖ, h, e, he, hv, hw⟩ := hu
  exact Or.inr ⟨ϖ, 0, h, e, he, hv, hw, fun _ _ _ => Subsingleton.elim _ _⟩

theorem stable_ker₂ {M N : ProfiniteCoefficientModule A Δ} (f : ProfiniteCoefficientModule.Hom M N) : IsStableSubmodule₅ M (LinearMap.ker f.1) := by
  intro δ v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [f.2.1, hv, map_zero]

theorem stable_range₂ {M N : ProfiniteCoefficientModule A Δ} (f : ProfiniteCoefficientModule.Hom M N) : IsStableSubmodule₅ N (LinearMap.range f.1) := by
  rintro δ _ ⟨v, rfl⟩
  exact ⟨M.act δ v, f.2.1 δ v⟩

def innerSub (M : ProfiniteCoefficientModule A Δ) (Z R : Submodule A M.X) : Submodule A Z := R.comap Z.subtype

theorem stable_innerSub (M : ProfiniteCoefficientModule A Δ) (Z R : Submodule A M.X) (hZ : IsStableSubmodule₅ M Z) (hR : IsStableSubmodule₅ M R) :
    IsStableSubmodule₅ (stableSubmoduleFiltered M Z hZ) (innerSub M Z R) := by
  intro δ v hv
  exact hR δ v.1 hv

def subSubTo (M : ProfiniteCoefficientModule A Δ) (Z R : Submodule A M.X) (hZ : IsStableSubmodule₅ M Z) (hR : IsStableSubmodule₅ M R)
    (hI : IsStableSubmodule₅ (stableSubmoduleFiltered M Z hZ) (innerSub M Z R)) :
    ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered (stableSubmoduleFiltered M Z hZ) (innerSub M Z R) hI) (stableSubmoduleFiltered M R hR) :=
  ⟨{ toFun := fun y => (⟨(y.1 : Z).1, y.2⟩ : R), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
   fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

def subSubFrom (M : ProfiniteCoefficientModule A Δ) (Z R : Submodule A M.X) (hZ : IsStableSubmodule₅ M Z) (hR : IsStableSubmodule₅ M R) (hRZ : R ≤ Z)
    (hI : IsStableSubmodule₅ (stableSubmoduleFiltered M Z hZ) (innerSub M Z R)) :
    ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered M R hR) (stableSubmoduleFiltered (stableSubmoduleFiltered M Z hZ) (innerSub M Z R) hI) :=
  ⟨{ toFun := fun x => (⟨⟨(x : R).1, hRZ x.2⟩, x.2⟩ : innerSub M Z R), map_add' := fun _ _ => rfl,
     map_smul' := fun _ _ => rfl },
   fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

theorem quoSmall (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p c : ℕ) (hu : IsUniformizerNormalization u p) (M : ProfiniteCoefficientModule A Δ)
    (Z R : Submodule A M.X) (hZ : IsStableSubmodule₅ M Z) (hI : IsStableSubmodule₅ (stableSubmoduleFiltered M Z hZ) (innerSub M Z R))
    (hT : TorsOn 𝔇 t p c M Z R) : SmallSl 𝔇 t u p (stableQuotientFiltered (stableSubmoduleFiltered M Z hZ) (innerSub M Z R) hI) := by
  obtain ⟨ϖ, h, e, he, hv, hw⟩ := hu
  refine Or.inr ⟨ϖ, c, h, e, he, hv, hw, fun δ x hδ => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have hm : ((p : ℕ) : A) ^ c • (stableSubmoduleFiltered M Z hZ).act δ z ∈ innerSub M Z R := hT δ hδ z.1 z.2
    exact (Submodule.Quotient.mk_eq_zero (innerSub M Z R)).mpr hm

theorem step (hI : GenIso) (hQ : SubQ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p c : ℕ)
    (hu : IsUniformizerNormalization u p) (S : ProfiniteCoefficientModule A Δ → Prop) (hS : ∀ P, SmallSl 𝔇 t u p P → S P) (M : ProfiniteCoefficientModule A Δ)
    (Z R : Submodule A M.X) (hZ : IsStableSubmodule₅ M Z) (hR : IsStableSubmodule₅ M R) (hRZ : R ≤ Z)
    (hT : TorsOn 𝔇 t p c M Z R) (hG : Gen S (stableSubmoduleFiltered M R hR)) : Gen S (stableSubmoduleFiltered M Z hZ) := by
  have hJ := stable_innerSub M Z R hZ hR
  have h1 : Gen S (stableSubmoduleFiltered (stableSubmoduleFiltered M Z hZ) (innerSub M Z R) hJ) :=
    hI A Δ S (fun P hP => hS P (smallSlope_of_subsingleton 𝔇 t u p hu P hP)) _ _
      (subSubFrom M Z R hZ hR hRZ hJ) (subSubTo M Z R hZ hR hJ) (fun _ => rfl) (fun _ => rfl) hG
  exact Gen.mid (hQ A Δ _ _ hJ) h1 (Gen.base (hS _ (quoSmall 𝔇 t u p c hu M Z R hZ hJ hT)))

end
end PhiModuleTheory.O.SmallSlopeDevissage
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D PhiModuleTheory.O.SmallSlopeDevissage

theorem poRes (hI : GenIso) (hC : GenChain) (hQ : SubQ) : ResolutionSplicing := by
  intro A Δ _ _ Tp _ U 𝔇 t u p c N S D bd K₀ hK₀ hu hS hbd hN hRK hSes hT0 hT hD
  have hRan : ∀ k, Gen S (stableSubmoduleFiltered (D (k + 1)) (LinearMap.ker (bd k).1) (stable_ker₂ (bd k))) →
      Gen S (stableSubmoduleFiltered (D k) (LinearMap.range (bd k).1) (stable_range₂ (bd k))) := fun k h =>
    Gen.right (hSes k _ _) h (hD (k + 1) (Nat.succ_pos k))
  have hRZ : ∀ k, LinearMap.range (bd (k + 1)).1 ≤ LinearMap.ker (bd k).1 := by
    rintro k _ ⟨x, rfl⟩
    exact hbd k x
  have hZ : ∀ n k, N ≤ k + n →
      Gen S (stableSubmoduleFiltered (D (k + 1)) (LinearMap.ker (bd k).1) (stable_ker₂ (bd k))) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hs : Subsingleton (D (k + 1)).X := hN (k + 1) (by omega)
      exact Gen.base (hS _ (smallSlope_of_subsingleton 𝔇 t u p hu _
        ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩))
    | succ n ih =>
      intro k hk
      exact step hI hQ 𝔇 t u p c hu S hS (D (k + 1)) _ _ (stable_ker₂ (bd k)) (stable_range₂ (bd (k + 1)))
        (hRZ k) (hT k) (hRan (k + 1) (ih (k + 1) (by omega)))
  exact step hI hQ 𝔇 t u p c hu S hS (D 0) K₀ _ hK₀ (stable_range₂ (bd 0)) hRK hT0
    (hRan 0 (hZ N 0 (by omega)))

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.RestrictionSubExactSequence
open ChangeOfWeight PhiModuleTheory.D

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {B : Type} [CommRing B] [Algebra A B] {J : Type}
  (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (P : J → Prop)

def resP : M.X →ₗ[A] ({j // P j} → B) := (LinearMap.funLeft A B Subtype.val).comp ε.toLinearMap
def restrictToComplement : M.X →ₗ[A] ({j // ¬ P j} → B) := (LinearMap.funLeft A B Subtype.val).comp ε.toLinearMap
def vanishingDistributions : Submodule A M.X := LinearMap.ker (resP M ε P)

theorem mem_vanishingDistributions (x : M.X) : x ∈ vanishingDistributions M ε P ↔ ∀ j, P j → ε x j = 0 := by
  unfold vanishingDistributions
  rw [LinearMap.mem_ker, funext_iff]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩

open Classical in
def extendByZeroOffSubtype {Q : J → Prop} (y : {j // Q j} → B) : J → B := fun j => if h : Q j then y ⟨j, h⟩ else 0

theorem extendByZeroOffSubtype_of_pos {Q : J → Prop} (y : {j // Q j} → B) (j : J) (h : Q j) : extendByZeroOffSubtype y j = y ⟨j, h⟩ := by
  unfold extendByZeroOffSubtype; rw [dif_pos h]

theorem extendByZeroOffSubtype_of_neg {Q : J → Prop} (y : {j // Q j} → B) (j : J) (h : ¬ Q j) : extendByZeroOffSubtype y j = 0 := by
  unfold extendByZeroOffSubtype; rw [dif_neg h]

theorem restrictToPredicate_surjective : Function.Surjective (resP M ε P) := fun y =>
  ⟨ε.symm (extendByZeroOffSubtype y), funext fun j => by
    show ε (ε.symm (extendByZeroOffSubtype y)) j.1 = y j
    rw [LinearEquiv.apply_symm_apply, extendByZeroOffSubtype_of_pos y j.1 j.2]⟩

def quotientVanishingEquiv : (M.X ⧸ vanishingDistributions M ε P) ≃ₗ[A] ({j // P j} → B) :=
  (resP M ε P).quotKerEquivOfSurjective (restrictToPredicate_surjective M ε P)

theorem quotientVanishingEquiv_mk (x : M.X) (j : {j // P j}) :
    quotientVanishingEquiv M ε P (Submodule.Quotient.mk x) j = ε x j.1 := by
  rfl

theorem restrictToComplement_comp_injective : Function.Injective ((restrictToComplement M ε P).comp (vanishingDistributions M ε P).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, funext_iff] at hx
  have hv := (mem_vanishingDistributions M ε P x.1).1 x.2
  apply Subtype.ext
  apply ε.injective
  simp only [ZeroMemClass.coe_zero, map_zero]
  funext j
  by_cases h : P j
  · exact hv j h
  · exact hx ⟨j, h⟩

theorem restrictToComplement_comp_surjective : Function.Surjective ((restrictToComplement M ε P).comp (vanishingDistributions M ε P).subtype) := fun y =>
  ⟨⟨ε.symm (extendByZeroOffSubtype y), (mem_vanishingDistributions M ε P _).2 fun j h => by
      rw [LinearEquiv.apply_symm_apply, extendByZeroOffSubtype_of_neg y j (not_not.2 h)]⟩,
    funext fun j => by
      show ε (ε.symm (extendByZeroOffSubtype y)) j.1 = y j
      rw [LinearEquiv.apply_symm_apply, extendByZeroOffSubtype_of_pos y j.1 j.2]⟩

def vanishingDistributionsEquiv : vanishingDistributions M ε P ≃ₗ[A] ({j // ¬ P j} → B) :=
  LinearEquiv.ofBijective _ ⟨restrictToComplement_comp_injective M ε P, restrictToComplement_comp_surjective M ε P⟩

theorem vanishingDistributionsEquiv_apply (x : vanishingDistributions M ε P) (j : {j // ¬ P j}) : vanishingDistributionsEquiv M ε P x j = ε x.1 j.1 := rfl

end
end PhiModuleTheory.O.RestrictionSubExactSequence
end
end
