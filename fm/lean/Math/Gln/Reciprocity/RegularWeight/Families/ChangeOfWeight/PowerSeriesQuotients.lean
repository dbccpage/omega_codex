import Mathlib.RingTheory.PowerSeries.Basic
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Basis.Basic
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Field.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Analysis.SpecificLimits.Normed
section

open PowerSeries

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesQuotientDimension

section
variable {R : Type} [CommRing R]

theorem psCoeffMem (q : Ideal R) (hq : q.FG) (J : Ideal R⟦X⟧) (hJ : ∀ r ∈ q, (C r : R⟦X⟧) ∈ J)
    (f : R⟦X⟧) (hf : ∀ n, coeff n f ∈ q) : f ∈ J := by
  obtain ⟨s, hs⟩ := hq
  have key : ∀ n, ∃ c : R → R, ∑ a ∈ s, c a • a = coeff n f := fun n => by
    have h := hf n
    rw [← hs, Submodule.mem_span_finset] at h
    obtain ⟨c, -, hc⟩ := h
    exact ⟨c, hc⟩
  choose c hc using key
  have e : f = ∑ a ∈ s, C a * PowerSeries.mk (fun n => c n a) := by
    ext n
    rw [map_sum, ← hc n]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_C_mul, coeff_mk, smul_eq_mul, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun a ha => Ideal.mul_mem_right _ _ (hJ a (hs ▸ Submodule.subset_span ha))

theorem mapMkKer (q : Ideal R) (hq : q.FG) (J : Ideal R⟦X⟧) (hJ : ∀ r ∈ q, (C r : R⟦X⟧) ∈ J) :
    RingHom.ker (PowerSeries.map (Ideal.Quotient.mk q)) ≤ J := fun f hf =>
  psCoeffMem q hq J hJ f fun n => by
    rw [RingHom.mem_ker] at hf
    have := congrArg (coeff n) hf
    rwa [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this

theorem mapSurj {S : Type} [CommRing S] (g : R →+* S) (hg : Function.Surjective g) :
    Function.Surjective (PowerSeries.map g) := fun f => by
  choose h hh using hg
  exact ⟨PowerSeries.mk fun n => h (coeff n f), by ext n; simp [hh]⟩

theorem mapInj {S : Type} [CommRing S] (g : R →+* S) (hg : Function.Injective g) :
    Function.Injective (PowerSeries.map g) := fun f f' e => by
  ext n
  exact hg (by rw [← coeff_map, ← coeff_map, e])

theorem psMapFinite {D : Type} [CommRing D] (ι : R →+* D) (h : ι.Finite) : (PowerSeries.map ι).Finite := by
  classical
  let _ := ι.toAlgebra
  have h' : Module.Finite R D := h
  obtain ⟨s, hs⟩ := h'.fg_top
  let _ := (PowerSeries.map ι).toAlgebra
  show Module.Finite R⟦X⟧ D⟦X⟧
  refine ⟨⟨s.image (fun a => (C a : D⟦X⟧)), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  have key : ∀ n, ∃ c : D → R, ∑ a ∈ s, c a • a = coeff n f := fun n => by
    have h2 : coeff n f ∈ Submodule.span R (s : Set D) := hs ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at h2
    obtain ⟨c, -, hc⟩ := h2
    exact ⟨c, hc⟩
  choose c hc using key
  have e : f = ∑ a ∈ s, (PowerSeries.mk (fun n => c n a) : R⟦X⟧) • (C a : D⟦X⟧) := by
    ext n
    rw [map_sum, ← hc n]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    show ι (c n a) * a = coeff n (PowerSeries.map ι (PowerSeries.mk fun n => c n a) * C a)
    rw [coeff_mul_C, coeff_map, coeff_mk]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image]
  exact Set.mem_image_of_mem _ ha

def quotFactorOfSurjective {P : Type} [CommRing P] (σ : R⟦X⟧ →+* P) (hσ : Function.Surjective σ) (J : Ideal R⟦X⟧)
    (h : RingHom.ker σ ≤ J) : P →+* R⟦X⟧ ⧸ J :=
  (Ideal.Quotient.factor h).comp (RingHom.quotientKerEquivOfSurjective hσ).symm.toRingHom

theorem quotFactorOfSurjective_apply {P : Type} [CommRing P] (σ : R⟦X⟧ →+* P) (hσ : Function.Surjective σ) (J : Ideal R⟦X⟧)
    (h : RingHom.ker σ ≤ J) (f : R⟦X⟧) : quotFactorOfSurjective σ hσ J h (σ f) = Ideal.Quotient.mk J f := by
  have e : (RingHom.quotientKerEquivOfSurjective hσ).symm (σ f) = Ideal.Quotient.mk _ f := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  simp only [quotFactorOfSurjective, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, e, Ideal.Quotient.factor_mk]

end
end PowerSeriesQuotientDimension
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PowerSeriesQuotientDimension

section
variable {P S₀ : Type} [CommRing P] [CommRing S₀] (πd : P →+* S₀) (L : P)

theorem locInj0 {T : Type} [CommRing T] [IsDomain T] (y : T) (hy : y ≠ 0) :
    Function.Injective (algebraMap T (Localization.Away y)) :=
  IsLocalization.injective (Localization.Away y) (powers_le_nonZeroDivisors_of_noZeroDivisors hy)

theorem locDom {T : Type} [CommRing T] [IsDomain T] (y : T) (hy : y ≠ 0) : IsDomain (Localization.Away y) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hy)

theorem kerPrime [IsDomain S₀] (hL : πd L ≠ 0) : (RingHom.ker (Localization.awayMap πd L)).IsPrime := by
  have := locDom (πd L) hL
  exact RingHom.ker_isPrime _

theorem dimStep [IsDomain P] (hπ : Function.Surjective πd) (hL0 : L ≠ 0) (x₀ : P) (hx : x₀ ≠ 0)
    (hx0 : πd x₀ = 0) :
    ringKrullDim (Localization.Away (πd L)) + 1 ≤ ringKrullDim (Localization.Away L) := by
  have := locDom L hL0
  refine ringKrullDim_succ_le_of_surjective (Localization.awayMap πd L) ?_
    (r := algebraMap P (Localization.Away L) x₀) (mem_nonZeroDivisors_of_ne_zero ?_) ?_
  · rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨b, rfl⟩ := hπ a
    exact ⟨b, 0, by simp⟩
  · intro h
    exact hx (locInj0 L hL0 (h.trans (map_zero _).symm))
  · rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, hx0, map_zero]

theorem awayMap_alg (y : P) :
    Localization.awayMap πd L (algebraMap P _ y) = algebraMap S₀ (Localization.Away (πd L)) (πd y) := by
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem quotKerDim (hπ : Function.Surjective πd) :
    ringKrullDim (Localization.Away L ⧸ RingHom.ker (Localization.awayMap πd L)) =
      ringKrullDim (Localization.Away (πd L)) := by
  have hs : Function.Surjective (Localization.awayMap πd L) := by
    rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨b, rfl⟩ := hπ a
    exact ⟨b, 0, by simp⟩
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs)

theorem minTransport [IsDomain S₀] {T : Type} [CommRing T] (σ : T →+* P) (hσ : Function.Surjective σ)
    (ξ : Ideal T) (hk : ∀ f, πd (σ f) = 0 ↔ f ∈ ξ) (hL : πd L ≠ 0) (φ : T)
    (hmin : ∀ Q₀ : Ideal T, Q₀.IsPrime → RingHom.ker σ ≤ Q₀ → φ ∈ Q₀ → Q₀ ≤ ξ → Q₀ = ξ)
    (Q' : Ideal (Localization.Away L)) (hQ' : Q'.IsPrime)
    (hx : Ideal.span {algebraMap P _ (σ φ)} ≤ Q') (hle : Q' ≤ RingHom.ker (Localization.awayMap πd L)) :
    Q' = RingHom.ker (Localization.awayMap πd L) := by
  refine le_antisymm hle ?_
  have hlocS := locInj0 (πd L) hL
  let P₀ := (Q'.comap (algebraMap P (Localization.Away L))).comap σ
  have hP₀ : P₀ = ξ := by
    have : P₀.IsPrime := Ideal.comap_isPrime _ _
    refine hmin P₀ this ?_ ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker] at hf
      show algebraMap P _ (σ f) ∈ Q'
      rw [hf, map_zero]
      exact Q'.zero_mem
    · exact hx (Ideal.mem_span_singleton_self _)
    · intro f hf
      have h1 : algebraMap P _ (σ f) ∈ RingHom.ker (Localization.awayMap πd L) := hle hf
      rw [RingHom.mem_ker, awayMap_alg] at h1
      exact (hk f).1 (hlocS (h1.trans (map_zero _).symm))
  intro z hz
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers L) z
  obtain ⟨f, rfl⟩ := hσ y
  have hf : f ∈ ξ := by
    rw [RingHom.mem_ker, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
      IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨m, hm⟩, hm0⟩ := hz
    have hm' : m ≠ 0 := by
      obtain ⟨k, rfl⟩ := hm
      exact pow_ne_zero _ hL
    exact (hk f).1 ((mul_eq_zero.1 hm0).resolve_left hm')
  rw [← hP₀] at hf
  exact (IsLocalization.mk'_mem_iff).2 hf

end
end PowerSeriesQuotientDimension
end ChangeOfWeight
end
end
section

open PowerSeries

noncomputable section
namespace ChangeOfWeight.PowerSeriesPointEvaluation

variable {R K : Type} [CommRing R] [NormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem summable_norm_coeff_mul_pow₆ (φ : R →+* K) (C : ℝ) (hφ : ∀ r, ‖φ r‖ ≤ C) (w : K) (hw : ‖w‖ < 1) (f : R⟦X⟧) :
    Summable fun n => ‖φ (coeff n f) * w ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left C)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hφ _) (pow_nonneg (norm_nonneg _) _)

def tsumEval (φ : R →+* K) (w : K) (f : R⟦X⟧) : K := ∑' n, φ (coeff n f) * w ^ n

def tsumEvalRingHom (φ : R →+* K) (C : ℝ) (hφ : ∀ r, ‖φ r‖ ≤ C) (w : K) (hw : ‖w‖ < 1) : R⟦X⟧ →+* K where
  toFun := tsumEval φ w
  map_one' := by
    unfold tsumEval
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [coeff_one, hn]
  map_mul' f g := by
    unfold tsumEval
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow₆ φ C hφ w hw f) (summable_norm_coeff_mul_pow₆ φ C hφ w hw g)]
    congr 1
    funext n
    rw [coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    replace hij : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    rw [map_mul, ← hij, pow_add]
    ring
  map_zero' := by simp [tsumEval]
  map_add' f g := by
    unfold tsumEval
    rw [← (summable_norm_coeff_mul_pow₆ φ C hφ w hw f).of_norm.tsum_add (summable_norm_coeff_mul_pow₆ φ C hφ w hw g).of_norm]
    congr 1
    funext n
    simp [add_mul]

theorem tsumEvalRingHom_comp_C (φ : R →+* K) (C : ℝ) (hφ : ∀ r, ‖φ r‖ ≤ C) (w : K) (hw : ‖w‖ < 1) :
    (tsumEvalRingHom φ C hφ w hw).comp (PowerSeries.C : R →+* R⟦X⟧) = φ := by
  ext r
  change tsumEval φ w (PowerSeries.C r) = φ r
  unfold tsumEval
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_C, hn]

theorem tsumEvalRingHom_X (φ : R →+* K) (C : ℝ) (hφ : ∀ r, ‖φ r‖ ≤ C) (w : K) (hw : ‖w‖ < 1) :
    tsumEvalRingHom φ C hφ w hw X = w := by
  change tsumEval φ w X = w
  unfold tsumEval
  rw [tsum_eq_single 1]
  · simp
  · intro n hn
    simp [coeff_X, hn]

end ChangeOfWeight.PowerSeriesPointEvaluation
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction

section
variable {A : Type} [CommRing A] {I J : Ideal A} {A₀ : Subring A} {yA : A}

theorem e_pow (e : A ⧸ I ≃+ (ℕ → A ⧸ J))
    (he2 : ∀ x k, e (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else e x (k - 1))
    (i : ℕ) (x : A ⧸ I) (k : ℕ) :
    e (Ideal.Quotient.mk I yA ^ i * x) k = if k < i then 0 else e x (k - i) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, he2]
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, ih]
      by_cases h : k - 1 < i
      · rw [if_pos h, if_pos (show k < i + 1 by omega)]
      · rw [if_neg h, if_neg (show ¬ k < i + 1 by omega), show k - 1 - i = k - (i + 1) by omega]

theorem filtA (e : A ⧸ I ≃+ (ℕ → A ⧸ J))
    (he1 : ∀ c ∈ A₀, ∀ x k, e (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk J c * e x k)
    (he2 : ∀ x k, e (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else e x (k - 1))
    (M : Ideal A) (hdec : ∀ i, ∀ m ∈ M ^ i, ∃ b ∈ A₀, b ∈ M ^ i ∧ ∃ c, m = b + yA * c)
    (i : ℕ) (x : A) (hx : x ∈ M ^ (i + i)) (a : ℕ) (ha : a < i) :
    e (Ideal.Quotient.mk I x) a ∈ Ideal.map (Ideal.Quotient.mk J) (M ^ i) := by
  let S : ℕ → Set A := fun i => {b | b ∈ A₀ ∧ b ∈ M ^ i}
  have hK : ∀ i, (Ideal.span (S 1)) ^ i ≤ Ideal.span (S i) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨A₀.one_mem, by simp⟩
    | succ i ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono_left ih).trans ?_
      rw [Ideal.span_mul_span']
      refine Ideal.span_mono ?_
      rintro _ ⟨u, ⟨hu0, hu⟩, w, ⟨hw0, hw⟩, rfl⟩
      exact ⟨A₀.mul_mem hu0 hw0, by rw [pow_succ]; exact Ideal.mul_mem_mul hu (by simpa using hw)⟩
  have hM : M ≤ Ideal.span (S 1) ⊔ Ideal.span {yA} := by
    intro m hm
    obtain ⟨b, hb0, hb, c, rfl⟩ := hdec 1 m (by simpa using hm)
    exact Submodule.add_mem_sup (Ideal.subset_span ⟨hb0, hb⟩) (Ideal.mem_span_singleton'.2 ⟨c, mul_comm _ _⟩)
  have hx' : x ∈ Ideal.span (S i) ⊔ Ideal.span {yA ^ i} := by
    have := ((Ideal.pow_right_mono hM (i + i)).trans Ideal.sup_pow_add_le_pow_sup_pow) hx
    rw [Ideal.span_singleton_pow] at this
    exact (sup_le_sup_right (hK i) _) this
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  rw [map_add, map_add, Pi.add_apply]
  refine Ideal.add_mem _ ?_ ?_
  · have key : ∀ u ∈ Ideal.span (S i), ∀ r a, e (Ideal.Quotient.mk I (r * u)) a ∈
        Ideal.map (Ideal.Quotient.mk J) (M ^ i) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem b hb =>
        intro r a
        rw [map_mul, mul_comm, he1 b hb.1]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb.2)
      | zero => intro r a; simp
      | add u v _ _ hu hv =>
        intro r a
        rw [mul_add, map_add, map_add, Pi.add_apply]
        exact Ideal.add_mem _ (hu r a) (hv r a)
      | smul s u _ hu =>
        intro r a
        rw [smul_eq_mul, ← mul_assoc]
        exact hu _ a
    simpa using key u hu 1 a
  · rw [show Ideal.Quotient.mk I (t * yA ^ i) = Ideal.Quotient.mk I yA ^ i * Ideal.Quotient.mk I t by
      rw [map_mul, map_pow, mul_comm], e_pow e he2, if_pos ha]
    exact zero_mem _

theorem mem_map_pow_of_coeff_mem (e : A ⧸ I ≃+ (ℕ → A ⧸ J))
    (he2 : ∀ x k, e (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else e x (k - 1))
    (heC : ∀ c ∈ A₀, e (Ideal.Quotient.mk I c) = fun k => if k = 0 then Ideal.Quotient.mk J c else 0)
    (M : Ideal A) (hyM : yA ∈ M) (hyJ : yA ∈ J)
    (hdec : ∀ i, ∀ m ∈ M ^ i, ∃ b ∈ A₀, b ∈ M ^ i ∧ ∃ c, m = b + yA * c)
    (i : ℕ) (x : A ⧸ I) (hx : ∀ a < i, e x a ∈ Ideal.map (Ideal.Quotient.mk J) (M ^ i)) :
    x ∈ Ideal.map (Ideal.Quotient.mk I) (M ^ i) := by
  have hch : ∀ a, ∃ b, b ∈ A₀ ∧ b ∈ M ^ i ∧ (a < i → Ideal.Quotient.mk J b = e x a) := by
    intro a
    by_cases ha : a < i
    · obtain ⟨m, hm, hmx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hx a ha)
      obtain ⟨b, hb0, hb, c, rfl⟩ := hdec i m hm
      refine ⟨b, hb0, hb, fun _ => ?_⟩
      rw [← hmx, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hyJ, zero_mul, add_zero]
    · exact ⟨0, A₀.zero_mem, zero_mem _, fun h => absurd h ha⟩
  choose b hb0 hb hbx using hch
  let z : A ⧸ I := ∑ a ∈ Finset.range i, Ideal.Quotient.mk I yA ^ a * Ideal.Quotient.mk I (b a)
  have hz : ∀ k, k < i → e z k = e x k := by
    intro k hk
    simp only [z, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · rw [e_pow e he2, if_neg (lt_irrefl k), heC _ (hb0 k)]
      simp [hbx k hk]
    · intro a _ hak
      rw [e_pow e he2, heC _ (hb0 a)]
      by_cases h1 : k < a
      · rw [if_pos h1]
      · rw [if_neg h1]
        show (if k - a = 0 then _ else _) = 0
        rw [if_neg (by omega)]
    · intro hk'
      exact absurd (Finset.mem_range.2 hk) hk'
  let w : A ⧸ I := e.symm (fun k => e (x - z) (k + i))
  have hxz : x - z = Ideal.Quotient.mk I yA ^ i * w := by
    apply e.injective
    funext k
    rw [e_pow e he2]
    split_ifs with h
    · rw [map_sub, Pi.sub_apply, hz k h, sub_self]
    · simp only [w, AddEquiv.apply_symm_apply]
      rw [Nat.sub_add_cancel (by omega)]
  have hx2 : x = z + Ideal.Quotient.mk I yA ^ i * w := by rw [← hxz, add_sub_cancel]
  rw [hx2]
  refine Ideal.add_mem _ (Submodule.sum_mem _ fun a _ => ?_) ?_
  · rw [← map_pow, ← map_mul]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (hb a))
  · rw [← map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hyM i))
end

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction

section
variable {O' Mc A X : Type} [CommRing O'] [AddCommGroup Mc] [Module O' Mc] [CommRing A] [Algebra O' A]
  [AddCommGroup X] [Module A X]

theorem homFilt (Q : Ideal A) (ε : X ≃+ (Mc →ₗ[O'] A ⧸ Q))
    (hε : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk Q a * ε x f) (K : Ideal A) {v : X}
    (hv : v ∈ K • (⊤ : Submodule A X)) (f : Mc) : ε v f ∈ K.map (Ideal.Quotient.mk Q) := by
  refine Submodule.smul_induction_on (p := fun v => ε v f ∈ K.map (Ideal.Quotient.mk Q)) hv ?_ ?_
  · intro a ha x _
    rw [hε]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply]
    exact add_mem hx hy

theorem homFiltB (Q : Ideal A) (ε : X ≃+ (Mc →ₗ[O'] A ⧸ Q))
    (hε : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk Q a * ε x f) (K : Ideal A) {β : Type} [Fintype β]
    (bs : Module.Basis β O' Mc) (w : X) (hw : ∀ i, ε w (bs i) ∈ K.map (Ideal.Quotient.mk Q)) :
    w ∈ K • (⊤ : Submodule A X) := by
  choose m hm hmk using fun i => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hw i)
  let φ : β → Mc →ₗ[O'] A ⧸ Q := fun i => (Algebra.linearMap O' (A ⧸ Q)).comp (bs.coord i)
  have key : ε w = ε (∑ i, m i • ε.symm (φ i)) := by
    ext f
    rw [map_sum, LinearMap.sum_apply]
    simp only [hε, AddEquiv.apply_symm_apply, hmk, φ, LinearMap.comp_apply, Module.Basis.coord_apply,
      Algebra.linearMap_apply]
    conv_lhs => rw [← bs.sum_repr f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def, mul_comm]
  rw [ε.injective key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hm i) Submodule.mem_top

theorem smul_quot (Q : Ideal A) (c : O') (q : A ⧸ Q) :
    c • q = Ideal.Quotient.mk Q (algebraMap O' A c) * q := by
  rw [Algebra.smul_def, Ideal.Quotient.mk_algebraMap]

variable {I J : Ideal A} {A₀ : Subring A} (e : A ⧸ I ≃+ (ℕ → A ⧸ J))
  (he1 : ∀ c ∈ A₀, ∀ x k, e (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk J c * e x k)
  (hO : ∀ x : O', algebraMap O' A x ∈ A₀)

def coeffLinearMap₂ (g : Mc →ₗ[O'] A ⧸ I) (k : ℕ) : Mc →ₗ[O'] A ⧸ J where
  toFun f := e (g f) k
  map_add' f f' := by simp only [map_add, Pi.add_apply]
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply, smul_quot, he1 _ (hO c)]

def homOfCoeffs (h : ℕ → Mc →ₗ[O'] A ⧸ J) : Mc →ₗ[O'] A ⧸ I where
  toFun f := e.symm (fun k => h k f)
  map_add' f f' := by
    rw [← map_add]; congr 1; funext k; simp
  map_smul' c f := by
    apply e.injective
    funext k
    simp only [map_smul, RingHom.id_apply, smul_quot, he1 _ (hO c), AddEquiv.apply_symm_apply]

def homCoeffEquiv : (Mc →ₗ[O'] A ⧸ I) ≃+ (ℕ → Mc →ₗ[O'] A ⧸ J) where
  toFun g k := coeffLinearMap₂ e he1 hO g k
  invFun h := homOfCoeffs e he1 hO h
  left_inv g := by
    ext f
    simp [coeffLinearMap₂, homOfCoeffs]
  right_inv h := by
    funext k
    ext f
    simp [coeffLinearMap₂, homOfCoeffs]
  map_add' g g' := by
    funext k
    ext f
    simp [coeffLinearMap₂]

theorem homCoeffEquiv_apply (g : Mc →ₗ[O'] A ⧸ I) (k : ℕ) (f : Mc) : homCoeffEquiv e he1 hO g k f = e (g f) k := rfl
end

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction

theorem exists_coeff_equiv_module {Δ O' Mc A : Type} [Monoid Δ] [CommRing O'] [AddCommGroup Mc] [Module O' Mc] [CommRing A]
    [Algebra O' A] {I : Ideal A} {yA : A} {A₀ : Subring A} (M : Ideal A) (hyM : yA ∈ M)
    (hdec : ∀ i, ∀ m ∈ M ^ i, ∃ b ∈ A₀, b ∈ M ^ i ∧ ∃ c, m = b + yA * c)
    (hO : ∀ x : O', algebraMap O' A x ∈ A₀)
    (e : A ⧸ I ≃+ (ℕ → A ⧸ (I ⊔ Ideal.span {yA})))
    (he1 : ∀ c ∈ A₀, ∀ x k, e (Ideal.Quotient.mk I c * x) k = Ideal.Quotient.mk _ c * e x k)
    (he2 : ∀ x k, e (Ideal.Quotient.mk I yA * x) k = if k = 0 then 0 else e x (k - 1))
    (he0 : ∀ (a : A) x, e (Ideal.Quotient.mk I a * x) 0 = Ideal.Quotient.mk _ a * e x 0)
    (heC : ∀ c ∈ A₀, e (Ideal.Quotient.mk I c) = fun k => if k = 0 then Ideal.Quotient.mk _ c else 0)
    {β : Type} [Fintype β] (bs : Module.Basis β O' Mc) (ρ : Δ → Mc →ₗ[O'] Mc) (Vy V₀ : ProfiniteCoefficientModule A Δ)
    (ε : Vy.X ≃+ (Mc →ₗ[O'] A ⧸ I)) (ε₀ : V₀.X ≃+ (Mc →ₗ[O'] A ⧸ (I ⊔ Ideal.span {yA})))
    (hε : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f)
    (hεa : ∀ δ x f, ε (Vy.act δ x) f = ε x (ρ δ f)) (hF : ∀ i, Vy.F i = M ^ i • ⊤)
    (hε₀ : ∀ (a : A) x f, ε₀ (a • x) f = Ideal.Quotient.mk _ a * ε₀ x f)
    (hεa₀ : ∀ δ x f, ε₀ (V₀.act δ x) f = ε₀ x (ρ δ f)) (hF₀ : ∀ i, V₀.F i = M ^ i • ⊤) :
    ∃ eV : Vy.X ≃+ (ℕ → V₀.X), (∀ δ v, eV (Vy.act δ v) = fun k => V₀.act δ (eV v k)) ∧
      (∀ c ∈ A₀, ∀ v, eV (c • v) = fun k => c • eV v k) ∧
      (∀ v k, eV (yA • v) k = if k = 0 then 0 else eV v (k - 1)) ∧
      (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ a < i, eV v a ∈ V₀.F i) ∧
      (∀ i, ∃ k, ∀ v, (∀ a < k, eV v a ∈ V₀.F k) → v ∈ Vy.F i) ∧
      ∀ (a : A) v, eV (a • v) 0 = a • eV v 0 := by
  let eV : Vy.X ≃+ (ℕ → V₀.X) := ε.trans ((homCoeffEquiv e he1 hO).trans (AddEquiv.piCongrRight fun _ => ε₀.symm))
  have hev : ∀ v k f, ε₀ (eV v k) f = e (ε v f) k := by
    intro v k f
    simp only [eV, AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, AddEquiv.apply_symm_apply, homCoeffEquiv_apply]
  refine ⟨eV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ v
    funext k
    apply ε₀.injective
    ext f
    rw [hev, hεa, hεa₀, hev]
  · intro c hc v
    funext k
    apply ε₀.injective
    ext f
    rw [hev, hε, he1 c hc, hε₀, hev]
  · intro v k
    apply ε₀.injective
    ext f
    rw [hev, hε, he2]
    split_ifs
    · simp
    · rw [hev]
  · intro i
    refine ⟨i + i, fun v hv a ha => ?_⟩
    rw [hF₀]
    apply homFiltB _ ε₀ hε₀ _ bs
    intro t
    rw [hev]
    have hv' : v ∈ M ^ (i + i) • (⊤ : Submodule A Vy.X) := by rw [← hF]; exact hv
    obtain ⟨m, hm, hmx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
      (homFilt I ε hε _ hv' (bs t))
    rw [← hmx]
    exact filtA e he1 he2 M hdec i m hm a ha
  · intro i
    refine ⟨i, fun v hv => ?_⟩
    rw [hF]
    apply homFiltB _ ε hε _ bs
    intro t
    refine mem_map_pow_of_coeff_mem e he2 heC M hyM (Ideal.mem_sup_right (Ideal.mem_span_singleton_self yA)) hdec i _ ?_
    intro a ha
    rw [← hev]
    have hv' : eV v a ∈ M ^ i • (⊤ : Submodule A V₀.X) := by rw [← hF₀]; exact hv a ha
    exact homFilt _ ε₀ hε₀ _ hv' _
  · intro a v
    apply ε₀.injective
    ext f
    rw [hev, hε, he0, hε₀, hev]

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction

theorem isCokernelOfSmul_of_coeff {A Δ : Type} [CommRing A] [Monoid Δ] (yA : A) (Vy V₀ : ProfiniteCoefficientModule A Δ) (eV : Vy.X ≃+ (ℕ → V₀.X))
    (hact : ∀ δ v, eV (Vy.act δ v) = fun k => V₀.act δ (eV v k))
    (hy : ∀ v k, eV (yA • v) k = if k = 0 then 0 else eV v (k - 1))
    (hfa : ∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ a < i, eV v a ∈ V₀.F i)
    (hfb : ∀ i, ∃ k, ∀ v, (∀ a < k, eV v a ∈ V₀.F k) → v ∈ Vy.F i)
    (h0 : ∀ (a : A) v, eV (a • v) 0 = a • eV v 0) : ProfiniteCoefficientModule.IsCokernelOfSmul yA Vy V₀ := by
  let gl : Vy.X →ₗ[A] V₀.X :=
    { toFun := fun v => eV v 0
      map_add' := fun v w => by simp
      map_smul' := fun a v => h0 a v }
  have gcont : ∀ i, ∃ k, ∀ v ∈ Vy.F k, gl v ∈ V₀.F i := by
    intro i
    obtain ⟨k, hk⟩ := hfa (i + 1)
    exact ⟨k, fun v hv => V₀.anti (Nat.le_succ i) (hk v hv 0 (Nat.succ_pos i))⟩
  let g : ProfiniteCoefficientModule.Hom Vy V₀ := ⟨gl, fun δ v => by simp [gl, hact], gcont⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
    apply eV.injective
    funext k
    have := congrFun (congrArg eV h) (k + 1)
    simpa [hy] using this
  · intro w
    refine ⟨eV.symm (fun k => if k = 0 then w else 0), ?_⟩
    show eV (eV.symm _) 0 = w
    simp
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨u, rfl⟩
      show eV (yA • u) 0 = 0
      rw [hy, if_pos rfl]
    · intro h
      change eV v 0 = 0 at h
      refine ⟨eV.symm (fun k => eV v (k + 1)), ?_⟩
      apply eV.injective
      funext k
      rw [hy]
      split_ifs with hk
      · rw [hk, h]
      · simp only [AddEquiv.apply_symm_apply]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  · intro i
    obtain ⟨k₁, hk₁⟩ := hfb i
    obtain ⟨k, hk⟩ := hfa (k₁ + 1)
    refine ⟨k, fun v hv => hk₁ v fun a ha => V₀.anti (Nat.le_succ k₁) ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv
    have := hk (yA • v) hv (a + 1) (by omega)
    rwa [hy, if_neg (by omega), Nat.add_sub_cancel] at this
  · intro i
    obtain ⟨k₁, hk₁⟩ := hfb i
    refine ⟨k₁, fun w hw => ⟨eV.symm (fun k => if k = 0 then w else 0), hk₁ _ fun a _ => ?_, ?_⟩⟩
    · simp only [AddEquiv.apply_symm_apply]
      split_ifs
      · exact hw
      · exact zero_mem _
    · show eV (eV.symm _) 0 = w
      simp

end VariableZeroRestriction
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
open scoped Classical

theorem injNat {Γ : Type} (S : ℕ → Set Γ) (h : ∀ k, (S k).Infinite) :
    ∃ c : ℕ → Γ, Function.Injective c ∧ ∀ k, c k ∈ S k := by
  have h1 : ∀ k (s : Finset Γ), ∃ x ∈ S k, x ∉ s := fun k s => (h k).exists_notMem_finset s
  choose p hp hp' using h1
  let A : ℕ → Finset Γ := fun n => Nat.rec ∅ (fun k s => insert (p k s) s) n
  have hA : ∀ n, A (n + 1) = insert (p n (A n)) (A n) := fun n => rfl
  have mono : Monotone A := monotone_nat_of_le_succ fun n => by rw [hA]; exact Finset.subset_insert _ _
  have lt : ∀ a b, a < b → p a (A a) ≠ p b (A b) := fun a b hab e =>
    hp' b (A b) (e ▸ mono (Nat.succ_le_of_lt hab) (by rw [Nat.succ_eq_add_one, hA]; exact Finset.mem_insert_self _ _))
  refine ⟨fun n => p n (A n), fun a b e => ?_, fun k => hp _ _⟩
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (lt a b h)
  · exact h
  · exact absurd e.symm (lt b a h)

theorem exists_injective_choice_of_infinite {Γ κ : Type} [Countable κ] (S : κ → Set Γ) (h : ∀ k, (S k).Infinite) :
    ∃ c : κ → Γ, Function.Injective c ∧ ∀ k, c k ∈ S k := by
  rcases isEmpty_or_nonempty κ with hk | hk
  · exact ⟨fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat κ
  obtain ⟨c, hc, hc'⟩ := injNat (fun n => S (f n)) fun n => h _
  refine ⟨fun k => c (Function.surjInv hf k), hc.comp (Function.injective_surjInv hf), fun k => ?_⟩
  simpa [Function.surjInv_eq hf k] using hc' (Function.surjInv hf k)

theorem exists_place_choice_frobenius {Γ Pl ι : Type} [Countable Pl] [Countable ι] [Nonempty Pl] (F : Pl → Γ → Prop) (hF : ∀ w, {γ | F w γ}.Infinite)
    (A : Set Pl) (Φ : Set Γ) (hΦ : Φ.Finite) (wp : ι → Pl) (N : ι → Set Γ) (hN : ∀ i, {γ | F (wp i) γ ∧ γ ∈ N i}.Infinite)
    (hw : ∀ i, wp i ∈ A) : ∃ (g : ι → Γ) (pl : Γ → Pl), (∀ i, F (wp i) (g i) ∧ g i ∈ N i ∧ g i ∉ Φ ∧ pl (g i) = wp i) ∧
      (∀ γ, (∃ w ∈ A, F w γ) → pl γ ∈ A ∧ F (pl γ) γ) ∧ ∀ w ∈ A, ∃ γ, F w γ ∧ γ ∉ Φ ∧ pl γ = w := by
  obtain ⟨c, hc, hc'⟩ := exists_injective_choice_of_infinite (κ := ι ⊕ A)
    (Sum.elim (fun i => {γ | F (wp i) γ ∧ γ ∈ N i} \ Φ) fun w => {γ | F w.1 γ} \ Φ) (by
      rintro (i | w)
      · exact (hN i).diff hΦ
      · exact (hF _).diff hΦ)
  let t : ι ⊕ A → Pl := Sum.elim wp Subtype.val
  have ht : ∀ k, t k ∈ A ∧ F (t k) (c k) := by
    rintro (i | w)
    · exact ⟨hw i, (hc' (Sum.inl i)).1.1⟩
    · exact ⟨w.2, (hc' (Sum.inr w)).1⟩
  let pl : Γ → Pl := fun γ => if h : ∃ k, c k = γ then t h.choose else Classical.epsilon fun w => w ∈ A ∧ F w γ
  have hp : ∀ k, pl (c k) = t k := fun k => by
    have h : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [pl, dif_pos h, hc h.choose_spec]
  refine ⟨fun i => c (Sum.inl i), pl, fun i => ⟨(hc' (Sum.inl i)).1.1, (hc' (Sum.inl i)).1.2, (hc' (Sum.inl i)).2, hp _⟩,
    fun γ hγ => ?_, fun w hw => ⟨c (Sum.inr ⟨w, hw⟩), (hc' (Sum.inr ⟨w, hw⟩)).1, (hc' (Sum.inr ⟨w, hw⟩)).2, hp _⟩⟩
  by_cases h : ∃ k, c k = γ
  · obtain ⟨k, rfl⟩ := h
    rw [hp]; exact ht k
  · simp only [pl, dif_neg h]
    exact Classical.epsilon_spec hγ
end CharpolyCoefficientIndex
end ChangeOfWeight
end
section

namespace ChangeOfWeight
namespace PatchedChainMapClasses

theorem liftFin {S T K : Type} [CommRing S] [CommRing T] [Field K] [IsAlgClosed K] (f : S →+* T) (hf : f.Finite)
    (z : S →+* K) (hk : RingHom.ker f ≤ RingHom.ker z) : ∃ z' : T →+* K, ∀ a, z' (f a) = z a := by
  let _ : Algebra S T := f.toAlgebra
  have : Module.Finite S T := hf
  have : Algebra.IsIntegral S T := inferInstance
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  obtain ⟨Q, -, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker z) ⊥ (by
    intro a ha
    exact hk ha)
  let q : S ⧸ Q.comap (algebraMap S T) →+* K :=
    Ideal.Quotient.lift _ z fun a ha => by rw [hc] at ha; exact ha
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hc]
    exact hx
  let _ : Algebra (S ⧸ Q.comap (algebraMap S T)) K := q.toAlgebra
  have : FaithfulSMul (S ⧸ Q.comap (algebraMap S T)) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hq
  have : FaithfulSMul (S ⧸ Q.comap (algebraMap S T)) (T ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.quotientMap_injective' le_rfl)
  have : Algebra.IsIntegral (S ⧸ Q.comap (algebraMap S T)) (T ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (S ⧸ Q.comap (algebraMap S T)) (T ⧸ Q) := inferInstance
  let y₀ := IsAlgClosed.lift (M := K) (R := S ⧸ Q.comap (algebraMap S T)) (S := T ⧸ Q)
  refine ⟨(y₀ : T ⧸ Q →+* K).comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have h1 : Ideal.Quotient.mk Q (f a) =
      algebraMap (S ⧸ Q.comap (algebraMap S T)) (T ⧸ Q) (Ideal.Quotient.mk _ a) := rfl
  show y₀ (Ideal.Quotient.mk Q (f a)) = z a
  rw [h1, AlgHom.commutes]
  rfl

end PatchedChainMapClasses
end ChangeOfWeight
end
section

open Polynomial

namespace ChangeOfWeight.RootListBlocks

theorem ofList {K : Type*} [Field K] {n : ℕ} (l : List K) (hl : l.length = n) :
    ∃ α : Fin n → K, (∏ s, (X - C (α s))) = (l.map fun a => X - C a).prod := by
  subst hl
  exact ⟨fun i => l[i.1], Fin.prod_univ_fun_getElem l (fun a => X - C a)⟩

theorem exRoots {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    ∃ α : Fin n → K, (∏ s, (X - C (α s))) = M.charpoly := by
  have hm : M.charpoly.Monic := Matrix.charpoly_monic M
  have hc : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨α, hα⟩ := ofList (n := n) M.charpoly.roots.toList (by
    rw [Multiset.length_toList, hc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  refine ⟨α, hα.trans ?_⟩
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc

theorem rootOf {K : Type*} [Field K] {n : ℕ} (α : Fin n → K) (p : K[X]) (h : (∏ s, (X - C (α s))) = p)
    (s : Fin n) : p.IsRoot (α s) := by
  rw [← h, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)

end ChangeOfWeight.RootListBlocks
end
section

namespace ChangeOfWeight.RootListBlocks

variable {K : Type*} [Field K] {qL eps : K}

theorem qNe (hq : qL * eps = 1) : qL ≠ 0 := left_ne_zero_of_mul_eq_one hq

theorem qPow (hq : qL * eps = 1) (he : ∀ i : ℕ, 0 < i → eps ^ i ≠ 1) (e : ℕ) (h1 : 1 ≤ e) : qL ^ e ≠ 1 := by
  intro h
  apply he e h1
  calc eps ^ e = qL ^ e * eps ^ e := by rw [h, one_mul]
    _ = 1 := by rw [← mul_pow, hq, one_pow]

theorem qRat (hq : qL * eps = 1) {x y : K} (h : x * eps ≠ y) : x ≠ qL * y := by
  intro hx
  apply h
  rw [hx, mul_comm qL y, mul_assoc, hq, mul_one]

theorem qZpow (hq : qL * eps = 1) {x y : K} {e : ℤ} (h : x * y * eps ^ e ≠ 1) : x * y ≠ qL ^ e := by
  intro hx
  apply h
  rw [hx, ← mul_zpow, hq, one_zpow]

end ChangeOfWeight.RootListBlocks
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace ChangeOfWeight
namespace BallPointValues
variable {l : ℕ} [Fact l.Prime] (E : Cf l)

theorem integers_completeSpace (fd : FiniteDimensional ℚ_[l] E) : CompleteSpace (OE E) :=
  (isCompact_coefficientRing fd).isComplete.completeSpace_coe

def integerBallIdeal (n : ℕ) : Ideal (OE E) where
  carrier := {x | ‖(x : Ql l)‖ < 1 / ((n : ℝ) + 1)}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact norm_add_lt_of_lt_of_lt₂ ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, norm_zero]
    positivity
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : Ql l)‖ * ‖(x : Ql l)‖ ≤ 1 * ‖(x : Ql l)‖ := mul_le_mul_of_nonneg_right (nle c) (norm_nonneg _)
      _ < _ := by rwa [one_mul]

theorem integers_isLinearTopology : IsLinearTopology (OE E) (OE E) := by
  refine IsLinearTopology.mk_of_hasBasis (OE E) (p := fun _ : ℕ => True) (s := integerBallIdeal E) ?_
  convert Metric.nhds_basis_ball_inv_nat_succ (x := (0 : OE E)) using 1
  funext n
  ext x
  simp only [integerBallIdeal, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk, Set.mem_ofPred_eq,
    Metric.mem_ball, dist_zero_right]
  rfl

theorem isTopologicallyNilpotent_of_norm_lt_one {x : OE E} (hx : ‖(x : Ql l)‖ < 1) : IsTopologicallyNilpotent x := by
  unfold IsTopologicallyNilpotent
  rw [tendsto_subtype_rng]
  simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx

end BallPointValues
end ChangeOfWeight
end
end
