import Mathlib
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
section

noncomputable section
namespace Classicality
namespace RestrictedSeriesRescaling
variable {O : Type} [CommRing O] {I : Ideal O}

theorem isRes_rescale {x : O} (hx : x ∈ I) (g : PowerSeries O) :
    ChangeOfWeight.TateRestrictedSeries.IsRes (I) (PowerSeries.rescale x g : MvPowerSeries Unit O) := by
  intro k
  refine Set.Finite.subset (s := (fun n : ℕ => (Finsupp.single () n : Unit →₀ ℕ)) '' Set.Iio k)
    ((Set.finite_Iio k).image _) fun j hj => ?_
  have hj' : j = Finsupp.single () (j ()) := by
    exact Finsupp.ext fun u => by cases u; simp
  refine ⟨j (), ?_, hj'.symm⟩
  by_contra hk
  apply hj
  simp only [Set.mem_Iio, not_lt] at hk
  have e : MvPowerSeries.coeff j (PowerSeries.rescale x g : MvPowerSeries Unit O) =
      PowerSeries.coeff (j ()) (PowerSeries.rescale x g) := by
    conv_lhs => rw [hj']
    rfl
  show MvPowerSeries.coeff j _ ∈ I ^ k
  rw [e, PowerSeries.coeff_rescale]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hx _))

def rescA {x : O} (hx : x ∈ I) : PowerSeries O →ₐ[O] ChangeOfWeight.TateRestrictedSeries.RestrictedSeriesSubalgebra (I) Unit where
  toFun g := ⟨PowerSeries.rescale x g, isRes_rescale hx g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ f g)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f g)
  commutes' a := by
    apply Subtype.ext
    change PowerSeries.rescale x (algebraMap O (PowerSeries O) a) = _
    rw [PowerSeries.algebraMap_apply]
    ext n
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]

variable [IsAdicComplete I O]

def evalPt {x : O} (hx : x ∈ I) (a : O) : PowerSeries O →ₐ[O] O :=
  (ChangeOfWeight.TateRestrictedSeries.evI I (fun _ : Unit => a)).comp (rescA hx)

theorem evalPt_X {x : O} (hx : x ∈ I) (a : O) : evalPt hx a PowerSeries.X = x * a := by
  have e : rescA hx PowerSeries.X = algebraMap O (ChangeOfWeight.TateRestrictedSeries.RestrictedSeriesSubalgebra I Unit) x *
      ⟨MvPowerSeries.X (), ChangeOfWeight.TateRestrictedSeries.isRes_X ()⟩ := by
    apply Subtype.ext
    change PowerSeries.rescale x PowerSeries.X = _
    rw [PowerSeries.rescale_X]
    rfl
  rw [evalPt, AlgHom.comp_apply, e, map_mul, AlgHom.commutes, ChangeOfWeight.TateRestrictedSeries.restricted_evalHom_apply, ChangeOfWeight.TateRestrictedSeries.restricted_eval_X]
  rfl

end RestrictedSeriesRescaling
end Classicality
end
end
section

open IsLocalRing

noncomputable section
namespace Classicality
namespace RestrictedSeriesInductionStep
open VandermondeDivisibility KroneckerSubstitution

theorem pow_dvd_coeff_of_pow_dvd_eval {O J : Type} [CommRing O] [IsDomain O] [CharZero O] [Fintype J] {ϖ : O} (hϖ : ϖ ≠ 0) (D : ℕ) {dy K1 : ℕ}
    (hdy : Associated (vandermondeDetRange O ((D + 1) ^ Fintype.card J)) (ϖ ^ dy)) (c : (J →₀ ℕ) →₀ O)
    (h : ∀ y : J → O, ϖ ^ ((K1 + dy) * (D + 1)) ∣ c.sum fun l a => a * l.prod fun x k => y x ^ k) :
    ∀ l, (l.sum fun _ k => k) ≤ D → ϖ ^ K1 ∣ c l := by
  intro l₀ hl₀
  set m := D + 1 with hm
  set a := K1 + dy with ha
  set M := m ^ Fintype.card J with hM
  have hbox : ∀ l : J →₀ ℕ, ¬ (∀ x, l x < m) → m ≤ l.sum fun _ k => k := by
    intro l hl
    push Not at hl
    obtain ⟨x, hx⟩ := hl
    by_cases hxs : x ∈ l.support
    · exact hx.trans (Finset.single_le_sum (f := fun x => l x) (fun _ _ => Nat.zero_le _) hxs)
    · rw [Finsupp.notMem_support_iff] at hxs
      omega
  have hl₀box : ∀ x, l₀ x < m := by
    intro x
    by_contra hx
    have := hbox l₀ (fun h => hx (h x))
    omega
  set sb := c.support.filter (fun l => ∀ x, l x < m) with hsb
  set F : ℕ → O := fun k => ∑ l ∈ sb.filter (fun l => kap m l = k), c l * ϖ ^ (a * l.sum fun _ k => k) with hF
  have hv : ∀ t < M, ϖ ^ (a * m) ∣ ∑ k ∈ Finset.range M, F k * (t : O) ^ k := by
    intro t ht
    have h1 := h (fun x => ϖ ^ a * (t : O) ^ (m ^ (Fintype.equivFin J x : ℕ)))
    rw [Finsupp.sum] at h1
    simp only [prod_pt] at h1
    rw [← Finset.sum_filter_add_sum_filter_not c.support (fun l => ∀ x, l x < m)] at h1
    have h2 : ϖ ^ (a * m) ∣ ∑ l ∈ c.support.filter (fun l => ¬ ∀ x, l x < m),
        c l * (ϖ ^ (a * l.sum fun _ k => k) * (t : O) ^ kap m l) := by
      refine Finset.dvd_sum fun l hl => ?_
      have := hbox l (Finset.mem_filter.1 hl).2
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow ϖ (Nat.mul_le_mul_left a this)) _) _
    have h3 := (dvd_add_left h2).1 h1
    convert h3 using 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := kap m) (t := Finset.range M)
      (fun l hl => Finset.mem_range.2 (kap_lt (Finset.mem_filter.1 hl).2))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2]
    ring
  have hk := dvd_vandermonde_mul _ M F hv (kap m l₀) (kap_lt hl₀box)
  by_cases hs : l₀ ∈ c.support
  · have hF0 : F (kap m l₀) = c l₀ * ϖ ^ (a * l₀.sum fun _ k => k) := by
      rw [hF]
      dsimp only
      rw [Finset.sum_eq_single l₀]
      · intro l hl hne
        exfalso
        apply hne
        have hl' := Finset.mem_filter.1 hl
        exact kap_inj (Finset.mem_filter.1 hl'.1).2 hl₀box hl'.2
      · intro hn
        exfalso
        apply hn
        simp [hsb, hs, hl₀box]
    rw [hF0] at hk
    have h4 : ϖ ^ (a * (m - l₀.sum fun _ k => k) + a * l₀.sum fun _ k => k) ∣
        ϖ ^ (a * l₀.sum fun _ k => k) * (vandermondeDetRange O M * c l₀) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
      exact hk.trans (dvd_of_eq (by ring))
    have h5 := dvd_cancel (Associated.refl _) hϖ h4
    refine dvd_cancel (A := K1) hdy hϖ ((pow_dvd_pow ϖ ?_).trans h5)
    have h6 : 1 ≤ m - l₀.sum fun _ k => k := by omega
    generalize m - l₀.sum (fun _ k => k) = u at h6 ⊢
    nlinarith
  · rw [Finsupp.notMem_support_iff] at hs
    rw [hs]
    exact dvd_zero _
end RestrictedSeriesInductionStep
end Classicality
end
end
section

open IsLocalRing

noncomputable section
namespace Classicality
namespace RestrictedSeriesIdentity
open VandermondeDivisibility PowerSeriesIdealPow RestrictedSeriesInductionStep

theorem idt : DeepTriangularDecomposition.Idt := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO J _ D i
  have := hO.cpl
  have := hO.frac
  have : CharZero O := ⟨fun a b h => by
    have h1 := congrArg (algebraMap O E) h
    rw [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] E), ← map_natCast (algebraMap ℚ_[p] E)] at h1
    exact_mod_cast (algebraMap ℚ_[p] E).injective h1⟩
  have hϖ : ϖ ≠ 0 := hO.irr.ne_zero
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hO.irr
  have he1 : 1 ≤ e := by
    by_contra h0
    have : e = 0 := by omega
    rw [this, pow_zero] at he
    exact (mem_maximalIdeal _).1 hO.pm (he.isUnit_iff.2 isUnit_one)
  obtain ⟨dx, hdx⟩ := IsDiscreteValuationRing.associated_pow_irreducible (vandermonde_ne_zero (O := O) i) hO.irr
  obtain ⟨dy, hdy⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (vandermonde_ne_zero (O := O) ((D + 1) ^ Fintype.card J)) hO.irr
  refine ⟨(e * (dx + 1) * i + dy) * (D + 1), fun c hc l hl => ?_⟩
  refine mem_span_pow_of_dvd_eval hϖ he1 he hdx (c l) fun cc hcc => ?_
  set ev := RestrictedSeriesRescaling.evalPt hO.pm ((p ^ dx * cc : ℕ) : O)
  have hX : ev PowerSeries.X = (p : O) * ((p ^ dx * cc : ℕ) : O) := RestrictedSeriesRescaling.evalPt_X hO.pm _
  refine ⟨ev, by rw [hX]; push_cast; ring, ?_⟩
  have := pow_dvd_coeff_of_pow_dvd_eval hϖ D hdy (c.mapRange ev (map_zero _)) (fun y => by
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    exact hc y ev _ hX) l hl
  simpa using this
end RestrictedSeriesIdentity
end Classicality
end
end
section

namespace Classicality
theorem deep_elements_act_trivially : T.MonomialModuleContinuity := MonomialDegreeFiltration.monoC_of DeepElements.deep RestrictedSeriesIdentity.idt

theorem duality_of_conjugation (hLI : T.LocalIwahoriFactorisation) (hPI : T.PtsId) (hC : DeepTriangularDecomposition.Conj) : T.DualC :=
  DualCoefficientAssembly.dualC_of MatrixInvolutionTorus.grp SubstitutionComposition.sub hC CoefficientModuleStructure.mod hLI hPI
end Classicality

end
