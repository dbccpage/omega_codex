import Mathlib
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.PowerSeriesRings
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
section
namespace ReciprocityAssembly.AssociatedPrimeDimensionStep
open IsLocalRing Pointwise

theorem dim_step {R : Type} [CommRing R] {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] {x : R}
    (hPQ : P ≤ Q) (hxQ : x ∈ Q) (hxP : x ∉ P) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  have hr : Ideal.Quotient.mk P x ∈ nonZeroDivisors (R ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hxP)
  have H : ∀ a : R ⧸ P, a ∈ Ideal.span {Ideal.Quotient.mk P x} → Ideal.Quotient.factor hPQ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    have : Ideal.Quotient.factor hPQ (Ideal.Quotient.mk P x) = 0 := by
      simp [Ideal.Quotient.eq_zero_iff_mem, hxQ]
    rw [this, mul_zero]
  have hs := ringKrullDim_le_of_surjective _
    (Ideal.Quotient.lift_surjective_of_surjective _ H (Ideal.Quotient.factor_surjective hPQ))
  exact le_trans (add_le_add_left hs 1) (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr)

theorem exists_associatedPrime_quotSMulTop_ge {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) {P : Ideal R} (hP : P ∈ associatedPrimes R M) :
    ∃ Q : Ideal R, Q ∈ associatedPrimes R (QuotSMulTop x M) ∧ P ≤ Q ∧ x ∈ Q ∧ x ∉ P := by
  obtain ⟨hPp, m, rfl⟩ := (isAssociatedPrime_iff (R := R)).1 hP
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hPp.ne_top
    ext r; simp [Submodule.mem_colon_singleton]
  have hxP : x ∉ (⊥ : Submodule R M).colon {m} := by
    intro h
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at h
    exact hm0 (hreg (by simpa using h))
  set N := Submodule.torsionBySet R M ((⊥ : Submodule R M).colon {m} : Set R) with hN
  have memN : ∀ z : M, z ∈ N ↔ ∀ p ∈ (⊥ : Submodule R M).colon {m}, p • z = 0 := by
    intro z; rw [hN, Submodule.mem_torsionBySet_iff]; simp
  have hmN : m ∈ N := (memN m).2 fun p hp => by
    simpa [Submodule.mem_colon_singleton] using hp
  have key : ∃ z ∈ N, (Submodule.Quotient.mk z : QuotSMulTop x M) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have hle : N ≤ Ideal.span {x} • N := by
      intro z hz
      have h0 := hc z hz
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h0
      obtain ⟨y, -, rfl⟩ := h0
      have hy : y ∈ N := (memN y).2 fun p hp => by
        apply hreg
        simp only [smul_zero]
        rw [smul_comm]
        exact (memN _).1 hz p hp
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hy
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N
      (IsNoetherian.noetherian N) hle
      (((Ideal.span_singleton_le_iff_mem _).2 hx).trans (IsLocalRing.maximalIdeal_le_jacobson ⊥))
    rw [this] at hmN
    exact hm0 ((Submodule.mem_bot R).1 hmN)
  obtain ⟨z, hzN, hz0⟩ := key
  obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hz0
  have hsub : ∀ r : R, r • z = 0 → r ∈ Q := by
    intro r hr
    apply hle
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, hr,
      Submodule.Quotient.mk_zero]
  refine ⟨Q, hQ, fun p hp => hsub p ((memN z).1 hzN p hp), ?_, hxP⟩
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul z x ⊤ trivial

end ReciprocityAssembly.AssociatedPrimeDimensionStep
end
section
namespace ReciprocityAssembly.T
open IsLocalRing RingTheory.Sequence
def DepthLeDimQuotAssociatedPrime : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]
  [Module.Finite R M] (rs : List R) (P : Ideal R), (∀ x ∈ rs, x ∈ maximalIdeal R) → IsWeaklyRegular M rs →
  P ∈ associatedPrimes R M → (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P)
def DepDrop : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Nontrivial M] (rs : List R) (n : ℕ) (x : R), (∀ y ∈ rs, y ∈ maximalIdeal R) → IsWeaklyRegular M rs →
  rs.length = n + 1 → x ∈ maximalIdeal R → IsSMulRegular M x →
  ∃ rs' : List R, (∀ y ∈ rs', y ∈ maximalIdeal R) ∧ rs'.length = n ∧ IsWeaklyRegular (QuotSMulTop x M) rs'
def CohenMacaulayPrimesRegularSequences : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (rs : List R),
  (∀ x ∈ rs, x ∈ maximalIdeal R) → IsWeaklyRegular R rs → ringKrullDim R = rs.length → ∀ 𝔭 : Ideal R, 𝔭.IsPrime →
  (∃ s : List R, (∀ x ∈ s, x ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧ IsWeaklyRegular R s) ∧
    ringKrullDim (R ⧸ 𝔭) + (𝔭.height : WithBot ℕ∞) = rs.length
def CohenMacaulayPrimesOfDepth : Prop := DepthLeDimQuotAssociatedPrime → DepDrop → CohenMacaulayPrimesRegularSequences
end ReciprocityAssembly.T
end
section
namespace ReciprocityAssembly.DepthLeDimAssociatedPrime
open IsLocalRing RingTheory.Sequence

theorem depthLeDimQuotAssociatedPrime_aux (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (rs : List R) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (P : Ideal R),
    (∀ x ∈ rs, x ∈ maximalIdeal R) → IsWeaklyRegular M rs →
    P ∈ associatedPrimes R M → (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  induction rs with
  | nil =>
    intro M _ _ _ P _ _ hP
    have hp : P.IsPrime := IsAssociatedPrime.isPrime hP
    have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hp.ne_top
    simpa using (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ P))
  | cons x rs ih =>
    intro M _ _ _ P hmem hreg hP
    rw [isWeaklyRegular_cons_iff] at hreg
    obtain ⟨Q, hQ, hPQ, hxQ, hxP⟩ :=
      ReciprocityAssembly.AssociatedPrimeDimensionStep.exists_associatedPrime_quotSMulTop_ge (hmem x List.mem_cons_self) hreg.1 hP
    have hpP : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hpQ : Q.IsPrime := IsAssociatedPrime.isPrime hQ
    have h1 := ih (QuotSMulTop x M) Q (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hreg.2 hQ
    have h2 := ReciprocityAssembly.AssociatedPrimeDimensionStep.dim_step hPQ hxQ hxP
    calc ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by
          simp [List.length_cons, Nat.cast_succ]
      _ ≤ ringKrullDim (R ⧸ Q) + 1 := add_le_add_left h1 1
      _ ≤ ringKrullDim (R ⧸ P) := h2

end ReciprocityAssembly.DepthLeDimAssociatedPrime

namespace ReciprocityAssembly
theorem depthLeDimQuotAssociatedPrime_holds : ReciprocityAssembly.T.DepthLeDimQuotAssociatedPrime := by
  intro R _ _ _ M _ _ _ rs P hmem hreg hP
  exact ReciprocityAssembly.DepthLeDimAssociatedPrime.depthLeDimQuotAssociatedPrime_aux R rs M P hmem hreg hP
end ReciprocityAssembly

end
section
namespace ReciprocityAssembly.DepthDropQuotient₂
open IsLocalRing RingTheory.Sequence CategoryTheory Abelian Limits Pointwise

theorem quot_smul_lt {R : Type} [CommRing R] [IsLocalRing R] {M : Type} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (I : Ideal R) (hI : I ≤ maximalIdeal R) :
    I • (⊤ : Submodule R M) < ⊤ :=
  (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (hI.trans (maximalIdeal_le_jacobson _))).symm.lt_top

theorem supp_res (R : Type) [CommRing R] [IsLocalRing R] :
    Module.support R (R ⧸ maximalIdeal R) = PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := by
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

theorem main : ReciprocityAssembly.T.DepDrop := by
  intro R _ _ _ M _ _ _ _ rs n x hrs hreg hlen hx hxr
  have hQ : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal (L := M) (mem := hx)
  let K : ModuleCat.{0} R := ModuleCat.of R (R ⧸ maximalIdeal R)
  have hK : Module.support R K = PrimeSpectrum.zeroLocus (maximalIdeal R : Set R) := supp_res R
  have h1 := ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) K hK.subset
    (ModuleCat.of R M) (quot_smul_lt _ le_rfl) rs hrs
    (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (L := M) (mem := hrs) (reg := hreg))
  rw [hlen] at h1
  have h2 : ∀ i < n, Subsingleton (Ext K (ModuleCat.of R (QuotSMulTop x M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' K (hxr.smulShortComplex_shortExact (M := ModuleCat.of R M))) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  obtain ⟨rs', len, mem, reg⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) n
    (ModuleCat.of R (QuotSMulTop x M)) (quot_smul_lt (M := QuotSMulTop x M) _ le_rfl) K hK h2
  exact ⟨rs', mem, len, reg.toIsWeaklyRegular⟩

end ReciprocityAssembly.DepthDropQuotient₂
end
section

theorem ReciprocityAssembly.depDrop_holds : ReciprocityAssembly.T.DepDrop := ReciprocityAssembly.DepthDropQuotient₂.main

end
section
namespace ReciprocityAssembly.HeightAdditivity
open IsLocalRing RingTheory.Sequence

theorem htAdd {R : Type} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) ≤ ringKrullDim R := by
  let p : PrimeSpectrum R := ⟨P, hP⟩
  have hset : PrimeSpectrum.zeroLocus (R := R) (P : Set R) = Set.Ici p := by
    ext q
    rw [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal]
    rfl
  have h1 : ringKrullDim (R ⧸ P) = (Order.coheight p : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    exact Order.krullDim_eq_of_orderIso (OrderIso.setCongr _ _ hset)
  have h2 : P.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  have : Nonempty (PrimeSpectrum R) := ⟨p⟩
  have h3 : ringKrullDim R = ((⨆ a : PrimeSpectrum R, Order.height a + Order.coheight a : ℕ∞) : WithBot ℕ∞) :=
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty
  rw [h1, h2, h3, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) p

theorem wc (n : ℕ) : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by simp

theorem arith1 (h : ℕ∞) (D : WithBot ℕ∞) (d k : ℕ) (hk : k ≤ d)
    (h1 : ((d - k : ℕ) : WithBot ℕ∞) ≤ D) (h2 : (h : WithBot ℕ∞) + D ≤ (d : WithBot ℕ∞)) : h ≤ k := by
  have h3 : (h : WithBot ℕ∞) + ((d - k : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
    (add_le_add le_rfl h1).trans h2
  induction h using ENat.recTopCoe with
  | top =>
    exfalso
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((d - k : ℕ) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [wc (d - k), ← WithBot.coe_add, top_add]
    rw [this, show (d : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) by simp, WithBot.coe_le_coe] at h3
    exact ENat.natCast_ne_top d (top_le_iff.mp h3)
  | coe n =>
    rw [wc, wc, ← WithBot.coe_add, WithBot.coe_le_coe, ← Nat.cast_add, Nat.cast_le] at h3
    exact Nat.cast_le.mpr (show n ≤ k by omega)

theorem arith2 (D : WithBot ℕ∞) (d k : ℕ) (hk : k ≤ d)
    (h1 : ((d - k : ℕ) : WithBot ℕ∞) ≤ D) (h2 : (k : WithBot ℕ∞) + D ≤ (d : WithBot ℕ∞)) :
    D + (k : WithBot ℕ∞) = d := by
  induction D using WithBot.recBotCoe with
  | bot => exact absurd h1 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      rw [show (k : WithBot ℕ∞) = ((k : ℕ∞) : WithBot ℕ∞) by simp, ← WithBot.coe_add,
        show (d : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) by simp, WithBot.coe_le_coe, add_top] at h2
      exact ENat.natCast_ne_top d (top_le_iff.mp h2)
    | coe e =>
      rw [wc, WithBot.coe_le_coe, Nat.cast_le] at h1
      rw [wc, wc, ← WithBot.coe_add, WithBot.coe_le_coe, ← Nat.cast_add, Nat.cast_le] at h2
      rw [wc, wc, ← WithBot.coe_add, ← Nat.cast_add]
      congr 2
      omega

end ReciprocityAssembly.HeightAdditivity
end
section
namespace ReciprocityAssembly.RegularSequenceInduction
open IsLocalRing RingTheory.Sequence

theorem key {R : Type} [CommRing R] (s : List R) :
    (Ideal.ofList s • ⊤ : Submodule R R) = Ideal.ofList s := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem invStep (hDA : ReciprocityAssembly.T.DepthLeDimQuotAssociatedPrime) (hDD : ReciprocityAssembly.T.DepDrop) {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (d : ℕ) (hd : ringKrullDim R = d) (𝔭 : Ideal R) [h𝔭 : 𝔭.IsPrime] (k : ℕ)
    (hk : (k : ℕ∞) < 𝔭.height) (s t : List R) (hs : ∀ x ∈ s, x ∈ 𝔭)
    (ht : ∀ x ∈ t, x ∈ maximalIdeal R) (hsl : s.length = k) (htl : t.length = d - k)
    (hreg : IsWeaklyRegular R (s ++ t))
    (hQ : ∀ Q : Ideal R, Q.IsPrime → Ideal.ofList s ≤ Q → (k : ℕ∞) ≤ Q.height) :
    ∃ s' t' : List R, (∀ x ∈ s', x ∈ 𝔭) ∧ (∀ x ∈ t', x ∈ maximalIdeal R) ∧ s'.length = k + 1 ∧
      t'.length = d - (k + 1) ∧ IsWeaklyRegular R (s' ++ t') ∧
      ∀ Q : Ideal R, Q.IsPrime → Ideal.ofList s' ≤ Q → ((k + 1 : ℕ) : ℕ∞) ≤ Q.height := by
  have hpd : 𝔭.height ≤ d := by
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔭)
    rw [hd, ReciprocityAssembly.HeightAdditivity.wc, WithBot.coe_le_coe] at this
    exact this
  have hkd : k < d := by exact_mod_cast hk.trans_le hpd
  rw [isWeaklyRegular_append_iff, key] at hreg
  have hI𝔭 : Ideal.ofList s ≤ 𝔭 := Ideal.span_le.mpr fun x hx => hs x hx
  have hIt : Ideal.ofList s ≠ ⊤ := ne_top_of_le_ne_top h𝔭.ne_top hI𝔭
  have : Nontrivial (R ⧸ Ideal.ofList s) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have hass : ∀ P ∈ associatedPrimes R (R ⧸ Ideal.ofList s), P.height ≤ k := by
    intro P hP
    have hPp : P.IsPrime := IsAssociatedPrime.isPrime hP
    have h1 := hDA R (R ⧸ Ideal.ofList s) t P ht hreg.2 hP
    rw [htl] at h1
    have h2 := ReciprocityAssembly.HeightAdditivity.htAdd P
    rw [hd] at h2
    exact ReciprocityAssembly.HeightAdditivity.arith1 _ _ d k hkd.le h1 h2
  have hfin := associatedPrimes.finite R (R ⧸ Ideal.ofList s)
  have hnot : ¬ ((𝔭 : Set R) ⊆ ⋃ P ∈ associatedPrimes R (R ⧸ Ideal.ofList s), (P : Set R)) := by
    intro hsub
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun P hP _ _ => IsAssociatedPrime.isPrime (hfin.mem_toFinset.mp hP))).mp (by simpa using hsub)
    rw [hfin.mem_toFinset] at hP
    exact absurd hk (not_lt.mpr ((Ideal.height_mono hle).trans (hass P hP)))
  obtain ⟨x, hx𝔭, hxU⟩ := Set.not_subset.mp hnot
  have hxreg : IsSMulRegular (R ⧸ Ideal.ofList s) x := by
    intro a b hab
    by_contra hne
    apply hxU
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨a - b, sub_ne_zero.mpr hne, by rw [smul_sub]; exact sub_eq_zero.mpr hab⟩
  have hm : 𝔭 ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal h𝔭.ne_top
  obtain ⟨t', ht'm, ht'l, ht'reg⟩ :=
    hDD R (R ⧸ Ideal.ofList s) t (d - k - 1) x ht hreg.2 (by omega) (hm hx𝔭) hxreg
  refine ⟨s ++ [x], t', ?_, ht'm, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hs y hy
    · exact hx𝔭
  · simp [hsl]
  · omega
  · rw [List.append_assoc, List.singleton_append, isWeaklyRegular_append_iff, key,
      isWeaklyRegular_cons_iff]
    exact ⟨hreg.1, hxreg, ht'reg⟩
  · intro Q hQp hsQ
    rw [Ideal.ofList_append, sup_le_iff] at hsQ
    have h2 := hsQ.2
    rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem] at h2
    obtain ⟨Q', hQ'min, hQ'Q⟩ := Ideal.exists_minimalPrimes_le hsQ.1
    have hQ'p : Q'.IsPrime := hQ'min.1.1
    have hQ'ass : Q' ∈ associatedPrimes R (R ⧸ Ideal.ofList s) := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ Ideal.ofList s)
      rw [Ideal.annihilator_quotient]
      exact hQ'min
    have hxQ' : x ∉ Q' := fun h => hxU (Set.mem_biUnion hQ'ass h)
    have hlt : Q' < Q := lt_of_le_of_ne hQ'Q (fun e => hxQ' (e ▸ h2))
    have h3 := Ideal.height_strict_mono_of_isPrime hlt
    have h4 := hQ Q' hQ'p hQ'min.1.2
    push_cast
    exact Order.add_one_le_of_lt (h4.trans_lt h3)

end ReciprocityAssembly.RegularSequenceInduction
end
section
open IsLocalRing RingTheory.Sequence

theorem ReciprocityAssembly.cohenMacaulayPrimesOfDepth_holds : ReciprocityAssembly.T.CohenMacaulayPrimesOfDepth := by
  intro hDA hDD R _ _ _ rs hrs hreg hdim 𝔭 h𝔭
  obtain ⟨d, hdl⟩ : ∃ d, rs.length = d := ⟨_, rfl⟩
  rw [hdl] at hdim ⊢
  have hpd : 𝔭.height ≤ d := by
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔭)
    rw [hdim, ReciprocityAssembly.HeightAdditivity.wc, WithBot.coe_le_coe] at this
    exact this
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 𝔭.height = h :=
    ⟨𝔭.height.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hpd)).symm⟩
  have hhd : h ≤ d := by rw [hh] at hpd; exact_mod_cast hpd
  have inv : ∀ k ≤ h, ∃ s t : List R, (∀ x ∈ s, x ∈ 𝔭) ∧ (∀ x ∈ t, x ∈ maximalIdeal R) ∧
      s.length = k ∧ t.length = d - k ∧ IsWeaklyRegular R (s ++ t) ∧
      ∀ Q : Ideal R, Q.IsPrime → Ideal.ofList s ≤ Q → (k : ℕ∞) ≤ Q.height := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rs, by simp, hrs, rfl, by simp [hdl], by simpa using hreg, fun Q _ _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, t, a, b, c, e, f, g⟩ := ih (by omega)
      exact ReciprocityAssembly.RegularSequenceInduction.invStep hDA hDD d hdim 𝔭 k (by rw [hh]; exact_mod_cast hk) s t a b c e f g
  obtain ⟨s, t, hs, ht, hsl, htl, hreg2, hQinv⟩ := inv h le_rfl
  rw [isWeaklyRegular_append_iff, ReciprocityAssembly.RegularSequenceInduction.key] at hreg2
  have hI𝔭 : Ideal.ofList s ≤ 𝔭 := Ideal.span_le.mpr fun x hx => hs x hx
  refine ⟨⟨s, hs, by rw [hsl, hh], hreg2.1⟩, ?_⟩
  have hmin : 𝔭 ∈ (Ideal.ofList s).minimalPrimes := by
    refine ⟨⟨h𝔭, hI𝔭⟩, fun Q hQ hQ𝔭 => ?_⟩
    by_contra hne
    have hlt : Q < 𝔭 := lt_of_le_not_ge hQ𝔭 hne
    have : Q.IsPrime := hQ.1
    have h3 := Ideal.height_strict_mono_of_isPrime hlt
    have h4 := hQinv Q hQ.1 hQ.2
    rw [hh] at h3
    exact absurd (h4.trans_lt h3) (lt_irrefl _)
  have hass : 𝔭 ∈ associatedPrimes R (R ⧸ Ideal.ofList s) :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R _
      (by rw [Ideal.annihilator_quotient]; exact hmin)
  have h1 := hDA R _ t 𝔭 ht hreg2.2 hass
  rw [htl] at h1
  have h2 := ReciprocityAssembly.HeightAdditivity.htAdd 𝔭
  rw [hdim, hh, ← ReciprocityAssembly.HeightAdditivity.wc] at h2
  rw [hh, ← ReciprocityAssembly.HeightAdditivity.wc]
  exact ReciprocityAssembly.HeightAdditivity.arith2 _ d h hhd h1 h2

end
section

open IsLocalRing RingTheory.Sequence

noncomputable section
namespace ReciprocityAssembly
namespace RegularSequenceTransfer

theorem dim_eq {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.IsIntegral R B]
    (h : Function.Injective (algebraMap R B)) : ringKrullDim R = ringKrullDim B := by
  refine le_antisymm (Ultrapatching.dim_le_of_integral h) ?_
  exact Order.krullDim_le_of_strictMono (fun I ↦ ⟨Ideal.comap (algebraMap R B) I.asIdeal, inferInstance⟩)
    (fun I J hIJ => Ideal.IsIntegral.comap_lt_comap (R := R) hIJ)

theorem isIntegralElem_of_comp {R R' B : Type} [CommRing R] [CommRing R'] [CommRing B] (ψ : R' →+* R) (g : R →+* B) {y : B}
    (hy : (g.comp ψ).IsIntegralElem y) : g.IsIntegralElem y := by
  obtain ⟨p, hp, he⟩ := hy
  exact ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map]; exact he⟩

theorem isIntegralElem_comp_map {R B B' : Type} [CommRing R] [CommRing B] [CommRing B'] (g : R →+* B) (k : B →+* B') {y : B}
    (hy : g.IsIntegralElem y) : (k.comp g).IsIntegralElem (k y) := by
  obtain ⟨p, hp, he⟩ := hy
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, he, map_zero]⟩

theorem reg_map {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (rs : List R)
    (h : IsWeaklyRegular R rs) : IsWeaklyRegular S (rs.map e) := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have h1 : IsWeaklyRegular S rs := by
    let f : R ≃ₗ[R] S :=
      { e.toAddEquiv with map_smul' := fun r x => by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
    exact (f.isWeaklyRegular_congr rs).1 h
  exact (isWeaklyRegular_map_algebraMap_iff S S rs).2 h1

end RegularSequenceTransfer
end ReciprocityAssembly
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries RingTheory.Sequence

noncomputable section
namespace ReciprocityAssembly
namespace LocalizedRegularSequence

theorem dim_loc {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (hf : Function.Injective f)
    (x : R) (hx : IsUnit (f x)) (hi : ∀ b, ∃ N : ℕ, f.IsIntegralElem (f x ^ N * b)) :
    ringKrullDim (Localization.Away x) = ringKrullDim B := by
  let g : Localization.Away x →+* B := IsLocalization.Away.lift x hx
  have hg : ∀ r : R, g (algebraMap R _ r) = f r := IsLocalization.Away.lift_eq x hx
  have hgc : g.comp (algebraMap R _) = f := RingHom.ext hg
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) y
    have h1 := congrArg g (IsLocalization.mk'_spec (Localization.Away x) r s)
    rw [map_mul, hy, zero_mul, hg] at h1
    have h2 : r = 0 := hf (by rw [← h1, map_zero])
    subst h2
    exact IsLocalization.mk'_zero _
  let _ : Algebra (Localization.Away x) B := g.toAlgebra
  have hal : algebraMap (Localization.Away x) B = g := RingHom.algebraMap_toAlgebra g
  have : Algebra.IsIntegral (Localization.Away x) B := ⟨fun b => by
    obtain ⟨N, hN⟩ := hi b
    have h1 : IsIntegral (Localization.Away x) (f x ^ N * b) := by
      change (algebraMap (Localization.Away x) B).IsIntegralElem _
      rw [hal]
      exact RegularSequenceTransfer.isIntegralElem_of_comp (algebraMap R _) g (by rw [hgc]; exact hN)
    let m := IsLocalization.mk' (Localization.Away x) (1 : R) (⟨x ^ N, N, rfl⟩ : Submonoid.powers x)
    have h2 : g m * f x ^ N = 1 := by
      have := congrArg g (IsLocalization.mk'_spec (Localization.Away x) (1 : R) (⟨x ^ N, N, rfl⟩ : Submonoid.powers x))
      rw [map_mul, hg, hg, map_one] at this
      simpa [map_pow] using this
    have h3 : b = algebraMap (Localization.Away x) B m * (f x ^ N * b) := by
      rw [hal, ← mul_assoc, h2, one_mul]
    rw [h3]
    exact (isIntegral_algebraMap).mul h1⟩
  exact RegularSequenceTransfer.dim_eq (by rw [hal]; exact hinj)

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def seq (ϖ : OE E) (h : ℕ) : List (PS E h) := (List.finRange h).map X ++ [C ϖ]

theorem seq_length (ϖ : OE E) (h : ℕ) : (seq ϖ h).length = h + 1 := by simp [seq]

theorem seq_reg {ϖ : OE E} (h0 : (ϖ : Ql l) ≠ 0) (h : ℕ) : IsWeaklyRegular (PS E h) (seq ϖ h) := by
  refine Classicality.VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C _ (fun i hi => ?_) (fun c hc => ?_)
  · simp only [List.length_finRange] at hi
    rw [List.getElem_finRange]
    intro hm
    rw [List.mem_take_iff_getElem] at hm
    obtain ⟨j, hj, hj'⟩ := hm
    rw [List.getElem_finRange] at hj'
    have := congrArg Fin.val hj'
    simp at this
    omega
  · have h1 := congrArg (fun z : OE E => (z : Ql l)) hc
    simp only [Subring.coe_mul, Subring.coe_zero] at h1
    exact Subtype.ext (by simpa [h0] using h1)

theorem seq_mem {ϖ : OE E} (h1 : ‖(ϖ : Ql l)‖ < 1) (h : ℕ) : ∀ x ∈ seq ϖ h, x ∈ maximalIdeal (PS E h) := by
  intro x hx
  simp only [seq, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rw [LocalLiftingRing.A.mem_max]
  rcases hx with ⟨i, -, rfl⟩ | rfl
  · simp
  · simpa using mem_lam.2 h1

end LocalizedRegularSequence
end ReciprocityAssembly
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw)

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.PatchingLocalRings
structure PowerSeriesCompleteLocal {l : ℕ} [Fact l.Prime] (E : Cf l) (h : ℕ) : Prop where
  noeth : IsNoetherianRing (PS E h)
  lr : IsLocalRing (PS E h)
  complete : IsAdicComplete (@maximalIdeal (PS E h) _ lr) (PS E h)
  lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ (PS E h) o ∈ @maximalIdeal (PS E h) _ lr
  res : ∀ x : PS E h, ∃ o : OE E, x - algebraMap _ (PS E h) o ∈ @maximalIdeal (PS E h) _ lr
abbrev PowerSeriesCompleteLocal.A {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} (k : PowerSeriesCompleteLocal E h) : CompleteNoetherianLocalAlgebra E :=
  { R := PS E h, noeth := k.noeth, lr := k.lr, complete := k.complete, lam := k.lam, res := k.res }
def iη (q r : ℕ) (i : Fin q) : Fin (q + r + 1) := (Fin.castAdd r i).castSucc
def iσ (q r : ℕ) (i : Fin r) : Fin (q + r + 1) := (Fin.natAdd q i).castSucc
def iy (q r : ℕ) : Fin (q + r + 1) := Fin.last _
def iwahoriLevelAbove {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) : LvJ L m :=
  fun w => if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w m else J w
structure LocalBaseOfSize (O : Type) [CommRing O] : Type 1 where
  Op : Type
  [cr : CommRing Op]
  ϖp : Op
  Emb : Type
  [ft : Fintype Emb]
  [de : DecidableEq Emb]
  τ : Emb → Op →+* O
abbrev LocalBaseOfSize.B {O : Type} [CommRing O] (M : LocalBaseOfSize O) (m : ℕ) : LocalDataAtP O :=
  { m := m, Op := M.Op, cr := M.cr, ϖp := M.ϖp, Emb := M.Emb, ft := M.ft, de := M.de, τ := M.τ }
abbrev ClassicalWeightIndex (Em : Type) (m r : ℕ) : Type := {lam : Em → Fin m → ℤ // ∀ e, Antitone (lam e)} × (Fin r → ℕ) × Bool
def patchingVariableIdeal {l : ℕ} [Fact l.Prime] {E : Cf l} (q r : ℕ) (sc : OE E) (a : Fin r → ℕ) (y0 : Bool) : Ideal (PS E (q + r + 1)) :=
  Ideal.span (Set.range fun i => (MvPowerSeries.X (iσ q r i) - MvPowerSeries.C (sc * (a i : OE E)) : PS E (q + r + 1))) ⊔
    if y0 then Ideal.span {MvPowerSeries.X (iy q r)} else ⊥

structure WeightChangeBaseData [Rank] {l : ℕ} [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] {q : ℕ}
    (D : GlobalLiftingData l E Rank.r) (Q : ℕ → TaylorWilesPrimes q) (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (r : ℕ) (Λp : CompleteNoetherianLocalAlgebra E) : Type 2 where
  U : Ultrafilter ℕ
  kA : PowerSeriesCompleteLocal E (q + r + 1)
  kS : PowerSeriesCompleteLocal E q
  Λ : AuxiliaryLocalData L l q U
  𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)
  𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)
  ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool
  ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool
  ιb : ∀ n, 𝒬.I n → 𝒬b.I n
  Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J) (sphericalHeckeMultiset Rank.r S)
  ιx : ∀ n, (Y n).I → 𝒬b.I n
  O' : Subring E
  lO : IsLocalRing O'
  aO : Algebra O' (PS E (q + r + 1))
  LM : LocalBaseOfSize O'
  s : ℕ
  ϖ' : O'
  hL : LocalHypotheses₂ (LM.B Rank.r) s ϖ'
  eb : LM.Emb ≃ (L →+* Ql l)
  JA : ℕ → Ideal D.R₀.R
  Aμ : ClassicalWeightIndex LM.Emb Rank.r r → ℕ
  Vμ : ClassicalWeightIndex LM.Emb Rank.r r → ProfiniteCoefficientModule kA.A.R (LM.B Rank.r).IwahoriTorusMonoid
  𝒜 : AutDat E Rank.r q 1 D U (fun _ => 1) Q (DnW ix Q) kA.A.R (LM.B Rank.r).IwahoriTorusMonoid (LM.B Rank.r).IwahoriDoubleCoset₃
    (ClassicalWeightIndex LM.Emb Rank.r r) Vμ (fun μ => JA (Aμ μ)) (fun _ _ _ => True) (fun _ => 0)
  W : @ConcretePatchedFunctor _ l _ E L _ _ q U Λ 𝒬 (iwahoriLevelAbove l J) (q + r + 1) kA.lr O' (LM.B Rank.r) 𝒜.𝔇
  levelwiseMap : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (@maximalIdeal (PS E (q + r + 1)) _ kA.lr) n
  cx : G
  Pd : PlacesOverPData l Rank.r D.R₀.R LM.Emb (LM.B Rank.r).IwahoriDoubleCoset₃
  Cp : PlaceComparison (LB := LM.B Rank.r) W.D Pd
  Gl : PlaceGaloisData (LB := LM.B Rank.r) W.pa W.κa W.D D cx Pd Cp
  Rw : Raw D U (fun _ : Fin 1 => 1) Q
  sA : kS.A.R →ₐ[OE E] kA.A.R
  sZ : kS.A.R →ₐ[OE E] Rw.pat.R.R
  xΛ : Rw.pat.R.R →ₐ[OE E] Λp.R
  fΛ : Finite Λp.R
  G₀ : ℕ
  fr : ℕ
  ξs : OPt Rw.pat.R
  ξR : OPt Rw.pat.R
  aG : (ℕ → G) → OE E
  eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool
  cP : ℕ
  L₁ : Fld
  sc : OE E
  ε₀ : ℝ
  θ' : IxS Rank.r S → OE E
  g₀ : 𝒜.Ig → G
  σk : Fin 𝒜.dL → G
  Fn : ℕ → Fld
  ℓ : 𝒜.Ig → ℕ → ℕ

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)
abbrev WeightChangeBaseData.LocalRingAtRank : LocalDataAtP b.O' := b.LM.B Rank.r
abbrev WeightChangeBaseData.A : CompleteNoetherianLocalAlgebra E := b.kA.A
abbrev WeightChangeBaseData.Z : PatchedRingCoordinates D q 1 := b.Rw.pat
abbrev WeightChangeBaseData.GaloisSubsetSequence : ℕ → Set G := DnW b.ix Q
def WeightChangeBaseData.σ (i : Fin r) : b.A.R := MvPowerSeries.X (iσ q r i)
def WeightChangeBaseData.y : b.A.R := MvPowerSeries.X (iy q r)
abbrev WeightChangeBaseData.hk : HeckeSideData E q 1 b.U b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ :=
  { 𝔇 := b.𝒜.𝔇, t := b.𝒜.t, u := b.𝒜.u, 𝒦 := b.𝒜.𝒦₀, η := b.𝒜.η, X := b.𝒜.X, g := b.𝒜.g, Th := b.𝒜.Th }
abbrev WeightChangeBaseData.F (ϖ : OE E) (bb N : ℕ) (A₀ : CompleteNoetherianLocalAlgebra E) (t : A₀.R) (j : Λp.R →ₐ[OE E] A₀.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A₀.R) :
    FixedWeightSetting E Rank.r q 1 D b.U b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ :=
  { Z := b.Z, 𝒜 := b.hk, V := b.Vμ (⟨0, fun _ => antitone_const⟩, 0, true), S := b.kS.A, sA := b.sA, sZ := b.sZ,
    ηS := fun i _ => MvPowerSeries.X i, J' := D.J, ϖ := ϖ, b := bb, c := 0, N := N, G₀ := b.G₀, d := 0, fr := b.fr,
    Λ := Λp.R, fiΛ := b.fΛ, xΛ := b.xΛ, A₀ := A₀, u₀ := t, jΛ := j }
end
end ChangeOfWeight.PatchingLocalRings
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
abbrev PatchingInputRecord.rk (I : PatchingInputRecord L n₀ mC l ι E) : Rank := ⟨n₀ * mC, lt_trans Nat.zero_lt_one I.one_lt⟩
abbrev PatchingInputRecord.Base (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) : Type 2 := @PatchingLocalRings.WeightChangeBaseData I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ
abbrev PatchingInputRecord.F (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) := @PatchingLocalRings.WeightChangeBaseData.F I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b I.ϖ I.b I.N I.A I.t I.j
namespace PatchingLocalRings
section
variable [Rank] {q : ℕ} {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)
def WeightChangeBaseData.ComparisonPlaces₂ (E₀ : Fld) (n : ℕ) : Set (AdelicSymplecticBasics.Pl L) := heckeComparisonPlaces₂ l b.cP E₀ L ∪ Set.range fun i => UnitaryLift.cP ((b.Y n).w i)
structure WeightChangeBaseData.TaylorWilesLevelConditions (E₀ : Fld) : Prop where
  free : (b.U : Filter ℕ) ≤ atTop
  good : IsHyperspecialOutsideLevel l J S ∧ IsHyperspecialOutsideLevel l (iwahoriLevelAbove l J) S
  generalLinearData : GeneralLinearGlobalData b.𝒬 (iwahoriLevelAbove l J) b.ix ∧ GeneralLinearGlobalData b.𝒬b (iwahoriLevelAbove l J) b.ixb
  ixb : ∀ n a, b.ixb n (b.ιb n a) = b.ix n a
  ops : ∀ n a, (b.ix n a).2.2 = true ∧ 0 < (b.ix n a).2.1 ∧ (b.ix n a).2.1 ≤ Rank.r ∧ (b.ix n a).1 ∈ b.ComparisonPlaces₂ E₀ n ∧
    (b.ix n a).1 ∉ S ∧ UnitaryLift.cP (b.ix n a).1 ≠ (b.ix n a).1 ∧ ∃ y, ((b.Y n).inj y).1.1 = (b.ix n a).1
  all : ∀ n y, ((b.Y n).inj y).1.1 ∈ b.ComparisonPlaces₂ E₀ n → ∃ a, b.ix n a = (((b.Y n).inj y).1.1, ((b.Y n).inj y).2.val + 1, true)
  inj : ∀ n, Function.Injective (b.ix n) ∧ Function.Injective (b.ixb n)
  lev : ∀ n, TwOf (b.Y n) (Q n) (placesOverSplitPrimes E₀ L) ∧ (b.Y n).w = b.Λ.w n ∧ HEq (b.Y n).ϖ (b.Λ.π n) ∧ HEq (b.Y n).u (b.Λ.u n) ∧
    (∀ a, b.ixb n (b.ιx n a) = (((b.Y n).inj a).1.1, ((b.Y n).inj a).2.val + 1, true)) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((b.Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i)
  twp : (∀ n i, b.Λ.w n i ∉ S ∧ ∀ j, UnitaryLift.cP (b.Λ.w n i) ≠ b.Λ.w n j) ∧ (∀ n, Function.Injective (b.Λ.w n)) ∧
    ∀ i (w : AdelicSymplecticBasics.Pl L), ∀ᶠ n in (b.U : Filter ℕ), b.Λ.w n i ≠ w
  pk : ∀ (E' : Cf l) (A : Type) [CommRing A] [Algebra (OE E') A] (I : Ideal A) (η : Fin q → A), FiniteDimensional ℚ_[l] E' →
    (∀ a, η a ∈ I) → (∀ o : OE E', ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ I) → HasPackages b.Λ (OE E') I η
  psi : IsCyclotomicCongruenceField l Rank.r b.cP L E₀ b.L₁
structure WeightChangeBaseData.OkA (ϖ : OE E) (iw : Prop) (A₀ : ℕ) : Prop where
  emb : ∀ (σ : L →+* Ql l) x, σ x ∈ E
  dvr : ∃ _ : IsDiscreteValuationRing (OE E), CoefficientRingConditions l (OE E) E ϖ
  uni : b.ϖ' = b.W.D.oe ϖ
  alg : ∀ x, @algebraMap b.O' (PS E (q + r + 1)) _ _ b.aO (b.W.D.oe x) = MvPowerSeries.C x
  rad : ∀ s, 1 ≤ s → letI := b.lO
    LocalHypotheses₂ b.LocalRingAtRank s b.ϖ' ∧ PhiModuleTheory.D.Hyp b.LocalRingAtRank s
  one : 1 ≤ b.s
  ell : (∀ n : ℕ, ¬ l ∣ n → IsUnit ((n : ℕ) : b.O')) ∧
    ∃ (e : ℕ) (w : b.O'ˣ), 0 < e ∧ ((l : ℕ) : b.O') = b.ϖ' ^ e * w ∧ BinomialWeightLine.BinSetting l e b.ϖ' (w : b.O')
  sc : ‖(b.sc : Ql l)‖ < 1
  std : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, letI := b.lO; letI := b.aO
    b.hL.IsStd μ.1.1 μ.1.2 (patchingVariableIdeal q r b.sc μ.2.1 μ.2.2) (b.Vμ μ)
  bnd : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, (∀ e a, |μ.1.1 e a| ≤ b.Aμ μ) ∧ ((∀ e a, |μ.1.1 e a| ≤ A₀) → b.Aμ μ = A₀)
  jA₀ : b.JA A₀ = D.J
  sA : ∀ i, b.sA (MvPowerSeries.X i) = MvPowerSeries.X (iη q r i)
  sAr : ∀ x, b.sA x = MvPowerSeries.rename (iη q r) x
end
end PatchingLocalRings
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
namespace PatchingLocalRings
section
variable [Rank] {q : ℕ} {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)
structure WeightChangeBaseData.PatchedComplexLaws (ϖ : OE E) : Prop where
  discreteValuationCondition : ∃ _ : IsDiscreteValuationRing (OE E), ∀ s, 1 ≤ s → letI := b.lO
    PatchedGaloisInput b.W ϖ s S b.ix
  cx : AutomorphicRepresentationsGL.IsCx b.cx ∧ b.cx ∈ Gal D.F ∧ b.cx ∉ Gal D.L ∧ b.cx * b.cx = 1 ∧ ∀ g ∈ Gal D.L, b.cx * g * b.cx⁻¹ ∈ Gal D.L
  ok : ∀ [FiniteDimensional ℚ_[l] E], b.Pd.Ok E
  eV : ∀ v, b.Gl.PT v = (b.eV v).1.1 ∧ b.Gl.b v = (b.eV v).2
  same : ∀ v δ δ', b.Pd.em v δ = b.Pd.em v δ' → SameFixedFieldEmbedding (b.Pd.H v) δ δ'
  pi : ∀ v, ∀ δ ∈ b.Pd.T v, b.Pd.π v δ ≠ 0
  unif : ∀ v, ∃ ϖv, SemistableCompatibility.UnifOf (b.Pd.H v) ϖv ∧ ∀ δ ∈ b.Pd.T v, b.Pd.π v δ = δ ϖv
  tU : ∀ v v' (i i' : Fin (Rank.r + 1)), 0 < i.val → b.Pd.tU v i = b.Pd.tU v' i' → v = v' ∧ i = i'
  ex : (∀ v (i : Fin (Rank.r + 1)) v' i', 0 < i.val → b.Pd.ex (b.Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) ∧
    ∀ v v' i', b.Pd.ex (b.Pd.tU v 0) v' i' = 0
  eb : ∀ e (x : L), b.eb e x = ((b.W.LA.τ (b.W.D.em e) ((b.W.κa _).symm (algebraMap L _ x)) : E) : Ql l)
  dvd : ∀ e, b.ϖ' ∣ b.LocalRingAtRank.τ e b.LocalRingAtRank.ϖp
structure WeightChangeBaseData.HeckeIdealLaws (iw : Prop) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (rad : ℝ → ℝ) (K0 : Fld) : Prop where
  idl : b.𝒜.𝔇.I = maximalIdeal (PS E (q + r + 1))
  top : b.𝒜.𝔇.TopDegree = Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1
  eta : ∀ i, b.W.η i = MvPowerSeries.X (iη q r i) ∧ ∀ k, b.𝒜.η i k = b.W.η i
  twin : Twin b.W b.𝒬b b.ιb J (if iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else hyperspecialSubgroup b.W.LA Rank.r)
  t0 : b.𝒜.t = b.LocalRingAtRank.t0c ∧ b.𝒜.g = 1
  k0 : b.𝒜.𝒦₀.D = b.𝒜.𝔇.TopDegree ∧ (∀ a c d, b.𝒜.𝒦₀.Ses a c d ↔ ProfiniteCoefficientModule.ShortExactExists a c d) ∧
    ∀ (x : b.A.R) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → b.𝒜.𝒦₀.SesX (b.𝒜.𝔇.alg l x) a c ∧ ∀ j (v : b.𝒜.𝒦₀.K j c), b.𝒜.𝔇.alg l x • v = 0
  th : ∀ (γ : ℕ → G) (e : ℕ), b.𝒜.Th γ e =
    algebraMap (∀ n, b.𝒜.𝔇.H n) (b.𝒜.𝔇.Tr l) fun n => b.W.φ n (MvPolynomial.C (b.levelwiseMap n (γ n) e))
  trX : ∀ γ, b.𝒜.X γ = -b.𝒜.Th γ (Rank.r - 1)
  thQ : ∀ n i, (∀ k : Fin Rank.r, b.𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1)
      ((-1) ^ (k.val + 1) * b.levelwiseMap n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
    b.levelwiseMap n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, b.levelwiseMap n ((Q n).φ i)⁻¹ e = 0
  thD : ∀ n, ∀ γ ∈ b.GaloisSubsetSequence n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (b.ix n a).1 γ ∧ HkP b.ix n (b.ix n a).1 (b.levelwiseMap n γ)
  thOff : ∀ n g e, g ∉ b.GaloisSubsetSequence n → b.levelwiseMap n g e = 0
  thA : ∀ n a, ∃ γ, FrI (b.ix n a).1 γ ∧ HkP b.ix n (b.ix n a).1 (b.levelwiseMap n γ)
  eps0 : 0 < b.ε₀ ∧ b.ε₀ < 1 ∧ b.𝒜.rad b.ε₀ = rad b.ε₀
  heckeOperatorValue₂ : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (b.θ' x)
  th₀ : ∀ γ, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (b.U : Filter ℕ)
    (nhds (b.𝒜.th₀ γ e))
  dlP : ∀ μ (val : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l), iw ∨ IsGenericOperatorValues b.W μ.1.1 val → MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) val (b.𝒜.dlP μ) ≠ 0
  exps : ∀ μ, ∀ e ∈ b.𝒜.𝓔 μ, e ≤ -2 * (b.Aμ μ : ℤ) ∨ 2 * ((Rank.r : ℤ) + b.Aμ μ) - 2 ≤ e
  tr : (∀ g : G, ∃! k, g * (b.σk k)⁻¹ ∈ Gal L) ∧ (∀ k, b.cx * b.σk k * (b.σk (b.𝒜.cc k))⁻¹ ∈ Gal L) ∧
    ∀ i (σ : G), σ * b.g₀ i * σ⁻¹ ∈ Gal L
  fn : ∀ n, FiniteDimensional ℚ (b.Fn n) ∧ GalOver ⊥ (b.Fn n) ∧ L ≤ b.Fn n ∧ cyc (l ^ n) ≤ b.Fn n
  lv : ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → (∀ n, (γ n)⁻¹ * γ' n ∈ Gal (b.Fn n)) → b.Z.r γ = b.Z.r γ'
  gam : ∀ i k n, (∃ h ∈ Gal (b.Fn n), b.𝒜.γg i k n = b.σk k * (b.g₀ i * h) * (b.σk k)⁻¹) ∧
    ∃ w : AdelicSymplecticBasics.Pl L, FrI w (b.𝒜.γg i k n) ∧ Ideal.absNorm w.asIdeal = b.ℓ i n
  qL : ∀ i, Tendsto (fun n => (b.ℓ i n : Ql l)) (b.U : Filter ℕ) (nhds (b.𝒜.qL i)) ∧ b.𝒜.qL i * AutomorphyLiftingStatement.eps l (b.g₀ i) = 1
structure WeightChangeBaseData.GaloisSideConditions (R : G → BlockMatrix₃ Rank.r (OE E)) (rt : G → BlockMatrix₃ Rank.r Λp.R) (x₀ : D.R₀.R →ₐ[OE E] Λp.R) (y₀ y₁ : OPt D.R₀)
    (β : Λp.R) (CA : ℕ → FramedDeformation.BlockLocalCondition l Rank.r) : Prop where
  sZ : ∀ i, b.sZ (MvPowerSeries.X i) = b.Z.η i 0
  xr : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ᶠ n in (b.U : Filter ℕ), (b.Z.r γ).map b.xΛ = rt (γ n)
  xα : (∀ v, (b.Z.α v).map b.xΛ = 1) ∧ (∀ i k, b.xΛ (b.Z.η i k) = 0) ∧ b.xΛ.comp b.Z.f = x₀
  quasiProjective : FramedDeformation.QuasiProjectiveRepresenting Λp.R (FramedDeformation.DerivationsAlong (b.Z.f : D.R₀.R →+* b.Z.R.R) (b.xΛ : b.Z.R.R →+* Λp.R)) β b.G₀
  cnt : b.G₀ = Nat.card (FramedDeformation.Omg Rank.r D.pol) + q ∧
    b.fr + 1 = Nat.card (FramedDeformation.Omg Rank.r D.pol) * (Nat.card (FramedDeformation.FramedPlace D.F D.T) + 1)
  xs : (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j))) ∧
    (∀ v, (b.Z.α v).map b.ξs = 1) ∧ (∀ i k, b.ξs (b.Z.η i k) = 0) ∧ b.ξs.comp b.Z.f = y₀
  xR : (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => R (γ n) i j) (b.ξR (b.Z.r γ i j))) ∧
    (∀ v, (b.Z.α v).map b.ξR = 1) ∧ (∀ i k, b.ξR (b.Z.η i k) = 0) ∧ b.ξR.comp b.Z.f = y₁
  aG : ∀ γ, IsUltrafilterLimit b.U (fun n => D.a (γ n)) (b.aG γ)
  box : ∀ A, FramedDeformation.GlobalLiftingData.Ok { D with J := b.JA A } ∧ FramedDeformation.IsFrameInvariantIdeal D.pol (FramedDeformation.dgp D.F D.T D.c) D.ρ (b.JA A) ∧
    ∀ y : PolarisedDeformation.Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ (b.JA A) ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → CA A D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y
  den : (∀ n, b.GaloisSubsetSequence n ⊆ Gal D.L) ∧ FrobeniusSetsDense D b.L₁ b.GaloisSubsetSequence
end
end PatchingLocalRings
structure PatchingInputRecord.PatchingBaseLaws (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) : Prop where
  lv : @PatchingLocalRings.WeightChangeBaseData.TaylorWilesLevelConditions L _ _ l _ E I.rk _ _ _ _ _ _ _ b I.E₀
  lo : @PatchingLocalRings.WeightChangeBaseData.OkA L _ _ l _ E I.rk _ _ _ _ _ _ _ b I.ϖ I.iw I.A₀
  pl : @PatchingLocalRings.WeightChangeBaseData.PatchedComplexLaws L _ _ l _ E I.rk _ _ _ _ _ _ _ b I.ϖ
  hk : @PatchingLocalRings.WeightChangeBaseData.HeckeIdealLaws L _ _ l _ E I.rk _ _ _ _ _ _ _ b I.iw I.R' (I.rad I.δ₀) I.K0
  ga : @PatchingLocalRings.WeightChangeBaseData.GaloisSideConditions L _ _ l _ E I.rk _ _ _ _ _ _ _ b I.r I.rt I.x₀ I.y₀ I.y₁ (algebraMap _ I.Λ.R I.ϖ ^ I.b)
    fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2
  near : letI := I.rk
    (I.F b).Near I.a₀ I.N b.ξs ∧ (I.F b).Near I.a₁ I.N b.ξR
def PatchingInputRecord.IsGenericForStepPoints (I : PatchingInputRecord L n₀ mC l ι E) (g : G) : Prop := (∀ i : ℕ, 0 < i → AutomorphyLiftingStatement.eps l g ^ i ≠ 1) ∧
  ∃ β : Fin (I.Ks + 1) → G → Fin (n₀ * mC) → Ql l,
    (∀ k σ, ∃ (P : I.D.T) (τ : G), τ ∈ Gal I.D.F ∧ τ * (σ * g * σ⁻¹) * τ⁻¹ ∈ FramedDeformation.dgp I.D.F I.D.T I.D.c (Sum.inl P) ∧
      (if τ ∈ Gal I.D.L then (((I.D.ρ (Sum.inl P) (τ * (σ * g * σ⁻¹) * τ⁻¹)).map (I.yk k)).map ((↑) : OE E → Ql l)).toBlocks₁₁
        else (((I.D.ρ (Sum.inl P) (τ * (σ * g * σ⁻¹) * τ⁻¹)).map (I.yk k)).map ((↑) : OE E → Ql l)).toBlocks₂₂).charpoly =
        ∏ a, (Polynomial.X - Polynomial.C (β k σ a))) ∧
    ∀ k σ σ' a a', β k σ a ≠ 0 ∧
      (∀ e : ℤ, |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ a' ∨ e ≠ 0) → β k σ a ≠ AutomorphyLiftingStatement.eps l g ^ e * β k σ a') ∧
      β k σ a * β k σ' a' ∉ Set.range (algebraMap ℚ_[l] (Ql l))
def PatchingInputRecord.IsGenericForSeed (I : PatchingInputRecord L n₀ mC l ι E) (g : G) : Prop := (∀ i : ℕ, 0 < i → AutomorphyLiftingStatement.eps l g ^ i ≠ 1) ∧
  ∀ (σ σ' : G) (x y : Ql l), (gen I.R' (σ * g * σ⁻¹)).val.charpoly.IsRoot x → (gen I.R' (σ' * g * σ'⁻¹)).val.charpoly.IsRoot y →
    x ≠ AutomorphyLiftingStatement.eps l g * y ∧ x * AutomorphyLiftingStatement.eps l g ≠ y ∧ ∀ e : ℤ, e ≠ ((n₀ * mC : ℕ) : ℤ) - 1 → x * y * AutomorphyLiftingStatement.eps l g ^ e ≠ 1
structure PatchingInputRecord.Pre (I : PatchingInputRecord L n₀ mC l ι E) (cP : ℕ) (L₁ : Fld) (gd gs : G) : Prop where
  hd : I.IsGenericForStepPoints gd
  hs : I.IsGenericForSeed gs
  c₀ : I.ds.choose ≤ cP
  psi : IsCyclotomicCongruenceField l (n₀ * mC) cP L I.E₀ L₁
  fix : ∀ g ∈ ({gd, gs} : Set G), (∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
    ∀ k, 0 < k → k ≤ (4 * (n₀ * mC)) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (cP + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖
structure PatchingInputRecord.Std (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (e : ℕ) : Prop where
  ok : I.PatchingBaseLaws b
  two : 2 ≤ r
  ram : ∃ w : (OE E)ˣ, (l : OE E) = I.ϖ ^ e * w
  eq : letI := I.rk
    I.c + 4 + e ≤ b.s ∧ b.sc = I.ϖ ^ (I.c + 2) ∧ b.cx = I.cx ∧ b.ε₀ = I.ε₀
  pre : letI := I.rk
    ∃ gd gs, I.Pre b.cP b.L₁ gd gs ∧ (∃ i, b.g₀ i = gd) ∧ ∃ i, b.g₀ i = gs
namespace T
def BaseEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E) (r s : ℕ) (sc : OE E) (n₁ : ℕ → ℕ) (j₀ : I.D.T → Bool → Qb →+* Ql l) (K₀ cP : ℕ)
  (L₁ : Fld) (gd gs : G),
  1 ≤ s → ‖(sc : Ql l)‖ < 1 → (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) →
  0 < K₀ → I.ε₀ < 1 → I.ε₀ ≤ ‖(l : Ql l)‖ ^ K₀ → ‖(l : Ql l)‖ ^ K₀ < I.δ₀ → I.ds.choose ≤ cP →
  IsCyclotomicCongruenceField l (n₀ * mC) cP L I.E₀ L₁ →
  (∀ g ∈ ({gd, gs} : Set G), (∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
    ∀ k, 0 < k → k ≤ n₀ * mC → ‖(l : Ql l)‖ ^ (cP + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖) →
  letI := I.rk
  ∃ b : I.Base r, I.PatchingBaseLaws b ∧ Classicality.T.Slow b.Λ n₁ ∧ b.s = s ∧ b.sc = sc ∧ b.cx = I.cx ∧ b.ε₀ = I.ε₀ ∧ b.cP = cP ∧
    b.L₁ = L₁ ∧ (∀ v, b.Pd.j v = j₀ (b.eV v).1.1 (b.eV v).2) ∧ (∃ i, b.g₀ i = gd) ∧ (∃ i, b.g₀ i = gs) ∧
    ∀ i, b.g₀ i = gd ∨ b.g₀ i = gs
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries LocalLiftingRing.A

noncomputable section
namespace ReciprocityAssembly
namespace PowerSeriesEnumeration
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def eY (q r : ℕ) : Fin q ⊕ Fin r ⊕ Unit ≃ Fin (q + r + 1) :=
  (Equiv.sumAssoc (Fin q) (Fin r) Unit).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)

theorem eY_inl (q r : ℕ) (i : Fin q) : eY q r (Sum.inl i) = ChangeOfWeight.PatchingLocalRings.iη q r i := by
  ext; simp [eY, ChangeOfWeight.PatchingLocalRings.iη]
theorem eY_inr_inl (q r : ℕ) (i : Fin r) : eY q r (Sum.inr (Sum.inl i)) = ChangeOfWeight.PatchingLocalRings.iσ q r i := by
  ext; simp [eY, ChangeOfWeight.PatchingLocalRings.iσ]
theorem eY_inr_inr (q r : ℕ) : eY q r (Sum.inr (Sum.inr ())) = ChangeOfWeight.PatchingLocalRings.iy q r := by
  ext; simp [eY, ChangeOfWeight.PatchingLocalRings.iy]

theorem powerSeriesCompleteLocal_of_finiteDimensional (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) : ChangeOfWeight.PatchingLocalRings.PowerSeriesCompleteLocal E h :=
  ⟨(mvPowerSeriesCompleteLocal fd (Fin h)).noeth, (mvPowerSeriesCompleteLocal fd (Fin h)).lr, (mvPowerSeriesCompleteLocal fd (Fin h)).complete, (mvPowerSeriesCompleteLocal fd (Fin h)).lam,
    (mvPowerSeriesCompleteLocal fd (Fin h)).res⟩

theorem wrC (q : ℕ) (b : OE E) (hb : b ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular (PS E q) ((List.finRange q).map X ++ [C b]) := by
  refine Classicality.VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C _ (fun i hi => ?_) fun c hc => (mul_eq_zero.1 hc).resolve_left hb
  simp only [List.length_finRange] at hi
  rw [List.getElem_finRange]
  intro hm
  rw [List.mem_take_iff_getElem] at hm
  obtain ⟨j, hj, hj'⟩ := hm
  rw [List.getElem_finRange] at hj'
  have := congrArg Fin.val hj'
  simp at this
  omega
end PowerSeriesEnumeration
end ReciprocityAssembly
end
end
section

namespace ReciprocityAssembly
namespace T
theorem powerSeries_generators_dense : PowerSeriesGeneratorsDense := PowerSeriesDensity.powerSeries_generators_dense_holds
theorem auxiliary_property : PowerSeriesUniversalProperty₂ := PowerSeriesUniversalProperty.auxiliary_property
theorem powerSeries_map_existsUnique : PowerSeriesMapExistsUnique := PowerSeriesUniversalProperty.powerSeries_map_existsUnique_holds
theorem variablesIdealWeaklyRegular_holds : VariablesIdealWeaklyRegular := PowerSeriesDensity.variablesIdeal_weaklyRegular

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries in
theorem powerSeries_dense_enumerated {l : ℕ} [Fact l.Prime] {E : Cf l} {q r : ℕ} (a : Fin r → OE E) (fd : FiniteDimensional ℚ_[l] E)
    (ha : ∀ i, ‖((a i : OE E) : Ql l)‖ < 1) (x : PS E (q + r + 1)) (K : ℕ) :
    ∃ x' ∈ Algebra.adjoin (OE E)
      (Set.range (fun i : Fin q => (X (ChangeOfWeight.PatchingLocalRings.iη q r i) : PS E (q + r + 1))) ∪
        Set.range (fun i : Fin r => (X (ChangeOfWeight.PatchingLocalRings.iσ q r i) - C (a i) : PS E (q + r + 1))) ∪
        {(X (ChangeOfWeight.PatchingLocalRings.iy q r) : PS E (q + r + 1))}),
      x - x' ∈ maximalIdeal (PS E (q + r + 1)) ^ K := by
  have := (powerSeries_generators_dense (PowerSeriesEnumeration.eY q r) a fd ha).1 x K
  simpa only [PowerSeriesEnumeration.eY_inl, PowerSeriesEnumeration.eY_inr_inl, PowerSeriesEnumeration.eY_inr_inr] using this

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries in
theorem powerSeries_universal_enumerated {l : ℕ} [Fact l.Prime] {E : Cf l} {q r : ℕ} (a : Fin r → OE E) (fd : FiniteDimensional ℚ_[l] E)
    (ha : ∀ i, ‖((a i : OE E) : Ql l)‖ < 1) (B : CompleteNoetherianLocalAlgebra E) (φ : PS E q →ₐ[OE E] B.R) (σv : Fin r → B.R) (yv : B.R)
    (hσ : ∀ i, σv i ∈ maximalIdeal B.R) (hy : yv ∈ maximalIdeal B.R) :
    ∃ ψ : PS E (q + r + 1) →ₐ[OE E] B.R, ψ.comp (powerSeriesVariableInclusion (PowerSeriesEnumeration.eY q r)) = φ ∧
      (∀ i, ψ (X (ChangeOfWeight.PatchingLocalRings.iσ q r i) - C (a i)) = σv i) ∧ ψ (X (ChangeOfWeight.PatchingLocalRings.iy q r)) = yv := by
  have := auxiliary_property (PowerSeriesEnumeration.eY q r) a fd ha B φ σv yv hσ hy
  simpa only [PowerSeriesEnumeration.eY_inr_inl, PowerSeriesEnumeration.eY_inr_inr] using this

theorem sAm_X {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {q r : ℕ} (i : Fin q) :
    powerSeriesVariableInclusion (E := E) (PowerSeriesEnumeration.eY q r) (MvPowerSeries.X i) = MvPowerSeries.X (ChangeOfWeight.PatchingLocalRings.iη q r i) := by
  rw [← PowerSeriesEnumeration.eY_inl]; exact MvPowerSeries.rename_X _ i

theorem powerSeriesCompleteLocal_holds {l : ℕ} [Fact l.Prime] (E : LocalLiftingRing.Cf l) (h : ℕ) (fd : FiniteDimensional ℚ_[l] E) : ChangeOfWeight.PatchingLocalRings.PowerSeriesCompleteLocal E h :=
  PowerSeriesEnumeration.powerSeriesCompleteLocal_of_finiteDimensional fd h

theorem weaklyRegular_variables_append_const {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} (q : ℕ) (b : LocalLiftingRing.OE E) (hb : b ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular (PolarisedDeformation.PS E q) ((List.finRange q).map MvPowerSeries.X ++ [MvPowerSeries.C b]) :=
  PowerSeriesEnumeration.wrC q b hb
end T
end ReciprocityAssembly

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries RingTheory.Sequence

noncomputable section
namespace ReciprocityAssembly
namespace SupportDimension

theorem arith (a b : WithBot ℕ∞) (n : ℕ) (H : a + 1 + b = ((n + 1 : ℕ) : WithBot ℕ∞)) : a + b = n := by
  rw [add_right_comm] at H
  generalize a + b = c at H ⊢
  induction c using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add] at H; exact absurd H.symm (WithBot.natCast_ne_bot _)
  | coe c =>
    induction c using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [h2] at H
      have h3 : ((n + 1 : ℕ) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
      rw [h3] at H
      exact ENat.top_ne_natCast _ (WithBot.coe_injective H)
    | coe m =>
      have : m + 1 = n + 1 := by exact_mod_cast H
      have : m = n := by omega
      subst this; rfl

theorem supportDimension_of_cohenMacaulay (hCM : ReciprocityAssembly.T.CohenMacaulayPrimesRegularSequences) : ChangeOfWeight.T.PowerSeriesCohenMacaulay₂ := by
  intro l _ E h S _ e fd
  obtain ⟨ϖ, h0, h1, -⟩ := unif fd
  let A := LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)
  have : IsNoetherianRing (PS E h) := A.noeth
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv (PS E h) e
  have : IsLocalRing S := e.isLocalRing
  have hlen : ((LocalizedRegularSequence.seq ϖ h).map e).length = h + 1 := by simp [LocalizedRegularSequence.seq_length]
  have hreg := RegularSequenceTransfer.reg_map e _ (LocalizedRegularSequence.seq_reg h0 h)
  have hmem : ∀ x ∈ (LocalizedRegularSequence.seq ϖ h).map e, x ∈ maximalIdeal S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := LocalizedRegularSequence.seq_mem h1 h y hy
    rw [mem_maximalIdeal, mem_nonunits_iff] at this ⊢
    exact fun hu => this ((isUnit_map_iff e y).1 hu)
  have hdim : ringKrullDim S = ((LocalizedRegularSequence.seq ϖ h).map e).length := by
    rw [← ringKrullDim_eq_of_ringEquiv e, PolarisedDeformation.ca1.ringKrullDim_powerSeries_eq fd h, hlen]
  have key := hCM S _ hmem hreg hdim
  refine ⟨fun 𝔭 h𝔭 => (key 𝔭 h𝔭).1, ?_, ?_⟩
  · obtain ⟨s, hs, hr⟩ := ReciprocityAssembly.T.variablesIdealWeaklyRegular_holds (l := l) (E := E) h
    refine ⟨s.map e, ?_, RegularSequenceTransfer.reg_map e s hr⟩
    have e1 : {r | r ∈ s.map e} = (e : PS E h → S) '' {r | r ∈ s} := by ext; simp
    have e2 : Set.range (fun i => e (X i)) = (e : PS E h → S) '' Set.range X := by
      rw [← Set.range_comp]; rfl
    rw [Ideal.ofList, e1, e2, ← Ideal.map_span, ← Ideal.map_span]
    congr 1
  · intro T _ ι I hl hI P hP hIP
    have hd := (key (P.comap ι) (Ideal.comap_isPrime ι P)).2
    rw [hlen] at hd
    let φ : PS E h →+* T := ι.comp (e : PS E h →+* S)
    let 𝔮 : Ideal (PS E h) := P.comap φ
    have hq : 𝔮.IsPrime := Ideal.comap_isPrime φ P
    have hlq : ((l : ℕ) : A.R) ∉ 𝔮 := by
      intro hm
      change φ (l : PS E h) ∈ P at hm
      rw [map_natCast] at hm
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hl)
    have hloc := ChangeOfWeight.dimLocHolds l E A 𝔮 fd hq hlq
    have hq2 : ringKrullDim (PS E h ⧸ 𝔮) = ringKrullDim (S ⧸ P.comap ι) :=
      ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv 𝔮 (P.comap ι) e
        (Ideal.map_comap_of_surjective _ e.surjective _).symm)
    let fb : PS E h ⧸ 𝔮 →+* T ⧸ P := Ideal.quotientMap P φ le_rfl
    have hinj : Function.Injective fb := Ideal.quotientMap_injective
    let x : PS E h ⧸ 𝔮 := ((l : ℕ) : PS E h ⧸ 𝔮)
    have hfx : fb x = Ideal.Quotient.mk P (l : T) := by simp [fb, x]
    have hx : IsUnit (fb x) := by
      rw [hfx]; exact hl.map _
    have hint : ∀ b, ∃ N : ℕ, fb.IsIntegralElem (fb x ^ N * b) := by
      intro b
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨N, hN⟩ := hI t
      refine ⟨N, ?_⟩
      have h1 := RegularSequenceTransfer.isIntegralElem_comp_map _ (Ideal.Quotient.factor hIP) hN
      have h2 : (Ideal.Quotient.factor hIP).comp ((Ideal.Quotient.mk I).comp ι) =
          (fb.comp (Ideal.Quotient.mk 𝔮)).comp (e.symm : S →+* PS E h) := by
        ext s; simp [fb, φ]
      rw [h2, Ideal.Quotient.factor_mk] at h1
      have h3 := RegularSequenceTransfer.isIntegralElem_of_comp _ _ (RegularSequenceTransfer.isIntegralElem_of_comp _ _ h1)
      have e3 : fb x ^ N * Ideal.Quotient.mk P t = Ideal.Quotient.mk P ((l : T) ^ N * t) := by
        rw [hfx]; simp
      rw [e3]; exact h3
    have hTP := LocalizedRegularSequence.dim_loc fb hinj x hx hint
    have hsum : ringKrullDim (T ⧸ P) + 1 = ringKrullDim (S ⧸ P.comap ι) := by
      rw [← hTP, ← hq2]; exact hloc
    rw [← hsum] at hd
    exact arith _ _ h hd
end SupportDimension
end ReciprocityAssembly
end
end
section

namespace ReciprocityAssembly
theorem sDim_of (h : ReciprocityAssembly.T.CohenMacaulayPrimesRegularSequences) : ChangeOfWeight.T.PowerSeriesCohenMacaulay₂ := SupportDimension.supportDimension_of_cohenMacaulay h
end ReciprocityAssembly

end
section
theorem ReciprocityAssembly.sDim_holds : ChangeOfWeight.T.PowerSeriesCohenMacaulay₂ := ReciprocityAssembly.sDim_of (ReciprocityAssembly.cohenMacaulayPrimesOfDepth_holds ReciprocityAssembly.depthLeDimQuotAssociatedPrime_holds ReciprocityAssembly.depDrop_holds)
end
