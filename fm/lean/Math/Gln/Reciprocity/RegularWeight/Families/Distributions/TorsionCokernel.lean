import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Gln.Reciprocity.RegularWeight.Families.Distributions.ProductSums
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.Classicality.ShortExactSequences
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight

namespace StableRangeStrictLift
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem isStableSubmodule_range (M V : ProfiniteCoefficientModule A Δ) (g : ProfiniteCoefficientModule.Hom M V) : IsStableSubmodule₅ V (LinearMap.range g.1) := by
  rintro δ _ ⟨x, rfl⟩
  exact ⟨M.act δ x, g.2.1 δ x⟩

def liftH (M V : ProfiniteCoefficientModule A Δ) (g : ProfiniteCoefficientModule.Hom M V) (hN : IsStableSubmodule₅ M (LinearMap.ker g.1)) :
    ProfiniteCoefficientModule.Hom (stableQuotientFiltered M _ hN) V :=
  ⟨(LinearMap.ker g.1).liftQ g.1 le_rfl, fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact g.2.1 δ x, fun i => by
    obtain ⟨k, hk⟩ := g.2.2 i
    refine ⟨k, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hk v hv⟩

theorem strict (M V : ProfiniteCoefficientModule A Δ) (g : ProfiniteCoefficientModule.Hom M V) (hN : IsStableSubmodule₅ M (LinearMap.ker g.1)) (𝔪 : Ideal A)
    [IsNoetherianRing A] [Module.Finite A V.X] (hVF : ∀ i, V.F i = 𝔪 ^ i • ⊤)
    (hMF : ∀ i, 𝔪 ^ i • (⊤ : Submodule A M.X) ≤ M.F i) (i : ℕ) :
    ∃ k, ∀ v, (liftH M V g hN).1 v ∈ V.F k → v ∈ (stableQuotientFiltered M _ hN).F i := by
  obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (LinearMap.range g.1)
  refine ⟨i + k₀, fun v hv => ?_⟩
  induction v using Submodule.Quotient.induction_on with
  | H m =>
  change g.1 m ∈ V.F (i + k₀) at hv
  rw [hVF] at hv
  have h1 : g.1 m ∈ 𝔪 ^ (i + k₀) • ⊤ ⊓ LinearMap.range g.1 := ⟨hv, m, rfl⟩
  rw [hk₀ _ (by omega), Nat.add_sub_cancel] at h1
  have h2 : g.1 m ∈ 𝔪 ^ i • (LinearMap.range g.1) := Submodule.smul_mono le_rfl inf_le_right h1
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
  obtain ⟨m', hm', hgm⟩ := h2
  refine ⟨m', hMF i hm', ?_⟩
  show Submodule.Quotient.mk m' = Submodule.Quotient.mk m
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, hgm, sub_self]

end StableRangeStrictLift

theorem imK : ImK := by
  intro A Δ _ _ Tp _ U 𝔇 t u ϖ 𝔪 p h e c M V g hN hA hV hVF hMF hu he hp hc
  have hR := StableRangeStrictLift.isStableSubmodule_range M V g
  refine ⟨stableQuotientFiltered V _ hR, ⟨StableRangeStrictLift.liftH M V g hN, SmallSlopeQuotientStep.prH V _ hR, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  · exact Submodule.mkQ_surjective _
  · show LinearMap.range ((LinearMap.ker g.1).liftQ g.1 le_rfl) = LinearMap.ker (LinearMap.range g.1).mkQ
    rw [Submodule.range_liftQ, Submodule.ker_mkQ]
  · exact StableRangeStrictLift.strict M V g hN 𝔪 hVF hMF
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · refine Or.inr ⟨ϖ, c, h, e, Or.inr he, hu, hp, fun δ x hδ => ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((p : ℕ) : A) ^ c • V.act δ y) = (0 : V.X ⧸ LinearMap.range g.1)
    exact (Submodule.Quotient.mk_eq_zero _).2 (hc _)

end PhiModuleTheory.D
end
end
section

open IsLocalRing

noncomputable section
namespace PhiModuleTheory.RescaledSeriesIdentity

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

def rescaleToRestrictedSeries {x : O} (hx : x ∈ I) : PowerSeries O →ₐ[O] ChangeOfWeight.TateRestrictedSeries.RestrictedSeriesSubalgebra (I) Unit where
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

def evalP {x : O} (hx : x ∈ I) (a : O) : PowerSeries O →ₐ[O] O :=
  (ChangeOfWeight.TateRestrictedSeries.evI I (fun _ : Unit => a)).comp (rescaleToRestrictedSeries hx)

theorem evalP_X {x : O} (hx : x ∈ I) (a : O) : evalP hx a PowerSeries.X = x * a := by
  have e : rescaleToRestrictedSeries hx PowerSeries.X = algebraMap O (ChangeOfWeight.TateRestrictedSeries.RestrictedSeriesSubalgebra I Unit) x *
      ⟨MvPowerSeries.X (), ChangeOfWeight.TateRestrictedSeries.isRes_X ()⟩ := by
    apply Subtype.ext
    change PowerSeries.rescale x PowerSeries.X = _
    rw [PowerSeries.rescale_X]
    rfl
  rw [evalP, AlgHom.comp_apply, e, map_mul, AlgHom.commutes, ChangeOfWeight.TateRestrictedSeries.restricted_evalHom_apply, ChangeOfWeight.TateRestrictedSeries.restricted_eval_X]
  rfl

theorem evalPowerSeries_eq_eval_rescale {x : O} (hx : x ∈ I) (a : O) (g : PowerSeries O) :
    evalP hx a g = ChangeOfWeight.TateRestrictedSeries.evF I (PowerSeries.rescale x g : MvPowerSeries Unit O) (fun _ => a) := rfl

theorem eq_zero_of_evalP_eq_zero [IsDomain O] {x : O} (hx : x ∈ I) (hx0 : x ≠ 0) {P : Set O}
    (hP : ∀ k : ℕ, ∃ y ∈ P, y ≠ 0 ∧ y ∈ I ^ k) {g : PowerSeries O} (h : ∀ a ∈ P, evalP hx a g = 0) :
    g = 0 := by
  have h0 : (PowerSeries.rescale x g : MvPowerSeries Unit O) = 0 := by
    refine ChangeOfWeight.TateRestrictedSeries.eq_zero_of_restricted_eval_eq_zero (isRes_rescale hx g) hP fun a ha => ?_
    have ea : a = fun _ => a () := funext fun u => by cases u; rfl
    rw [ea, ← evalPowerSeries_eq_eval_rescale]
    exact h _ (ha ())
  ext n
  have := congrArg (PowerSeries.coeff n) h0
  rw [PowerSeries.coeff_rescale, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx0)

theorem eq_zero_of_limSum [IsDomain O] {J : Type} [Finite J] {c : (J →₀ ℕ) → O} (hc : ChangeOfWeight.TateRestrictedSeries.IsNull I c)
    (hP : ∀ k : ℕ, ∃ y : O, y ≠ 0 ∧ y ∈ I ^ k)
    (h : ∀ y : J → O, ChangeOfWeight.TateRestrictedSeries.IsLimSum I (fun l => c l * ChangeOfWeight.TateRestrictedSeries.monomialValue₄ y l) 0) : c = 0 := by
  have hf : ChangeOfWeight.TateRestrictedSeries.IsRes I (c : MvPowerSeries J O) := hc
  have := ChangeOfWeight.TateRestrictedSeries.eq_zero_of_restricted_eval_eq_zero hf (P := Set.univ) (fun k => by
      obtain ⟨y, h1, h2⟩ := hP k
      exact ⟨y, trivial, h1, h2⟩) fun y _ => ChangeOfWeight.TateRestrictedSeries.nsum_eq_of_isNull_of_isLimSum (hf.isNull_terms y) (h y)
  exact this

theorem ptsId : Classicality.T.PtsId := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO J _ c hc hv
  have := hO.cpl
  have hmem : ∀ (R : ℕ) (x : O), x ∈ maximalIdeal O ^ R ↔ ϖ ^ R ∣ x := fun R x => by
    rw [hO.irr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hp : (p : O) ∈ maximalIdeal O := hO.pm
  have hp0 : (p : O) ≠ 0 := by
    intro h
    have h1 := congrArg (algebraMap O E) h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap ℚ_[p] E)] at h1
    have h2 := (algebraMap ℚ_[p] E).injective (h1.trans (map_zero _).symm)
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h2
  have hnz : ∀ k : ℕ, ∃ y ∈ Set.range (Nat.cast : ℕ → O), y ≠ 0 ∧ y ∈ maximalIdeal O ^ k := fun k =>
    ⟨((p ^ k : ℕ) : O), ⟨_, rfl⟩, by rw [Nat.cast_pow]; exact pow_ne_zero _ hp0,
      by rw [Nat.cast_pow]; exact Ideal.pow_mem_pow hp k⟩
  have hϖ : ∀ k : ℕ, ∃ y : O, y ≠ 0 ∧ y ∈ maximalIdeal O ^ k := fun k =>
    ⟨ϖ ^ k, pow_ne_zero _ hO.irr.ne_zero, (hmem k _).mpr dvd_rfl⟩
  have hA : ∀ r : ℕ, (fun l => evalP hp (r : O) (c l)) = 0 := by
    intro r
    set ev := evalP hp (r : O)
    have hX : ev PowerSeries.X = p * r := evalP_X hp _
    have hC : ∀ a, ev (PowerSeries.C a) = a := fun a => by
      simpa [PowerSeries.algebraMap_apply] using ev.commutes a
    have hnull : ChangeOfWeight.TateRestrictedSeries.IsNull (maximalIdeal O) (fun l => ev (c l)) := fun k =>
      (hc k).subset fun l hl => by
        rintro ⟨q, hq⟩
        apply hl
        show ev (c l) ∈ _
        rw [hq, map_mul, map_pow, hC]
        exact (hmem k _).mpr (dvd_mul_right _ _)
    refine eq_zero_of_limSum hnull hϖ fun y k => ?_
    obtain ⟨S₀, hS₀⟩ := hv y ev r hX k
    refine ⟨S₀ ∪ (hnull k).toFinset, fun l hl => ?_, ?_⟩
    · have : ev (c l) ∈ maximalIdeal O ^ k := by
        by_contra hn
        exact hl (Finset.mem_union_right _ (by simpa using hn))
      exact Ideal.mul_mem_right _ _ this
    · rw [sub_zero]
      exact (hmem k _).mpr (hS₀ _ Finset.subset_union_left)
  intro l
  refine eq_zero_of_evalP_eq_zero hp hp0 hnz fun a ha => ?_
  obtain ⟨r, rfl⟩ := ha
  exact congrFun (hA r) l

end PhiModuleTheory.RescaledSeriesIdentity
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace RestrictionSubExactSequence

theorem stable_vanishingSubmodule {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type}
    [CommRing B] [Algebra A B] {J : Type} (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ)
    (ε : M.X ≃ₗ[A] (J → B)) (P : J → Prop) (hK : Ker A Δ ϖ 𝔪 B J deg K) (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hP : ∀ δ j l, P j → ¬ P l → K δ j l = 0) : IsStableSubmodule₅ M (vanishingDistributions M ε P) := by
  have := hK.cpl
  intro δ x hx
  rw [mem_vanishingDistributions] at hx ⊢
  intro j hj
  rw [hM.act]
  unfold pair
  apply nsum_eq_zero_of_forall_eq_zero
  intro l
  by_cases hl : P l
  · rw [hx l hl, mul_zero]
  · rw [hP δ j l hj hl, zero_mul]

theorem shortExactExists_of_stable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X)
    (h : IsStableSubmodule₅ M S) : ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M S h) M (stableQuotientFiltered M S h) := by
  refine ⟨⟨S.subtype, fun δ v => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨S.mkQ, fun δ v => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩,
    Subtype.val_injective, Submodule.mkQ_surjective S, ?_, fun i => ⟨i, fun v hv => hv⟩,
    fun i => ⟨i, fun w hw => ?_⟩⟩
  · show LinearMap.range S.subtype = LinearMap.ker S.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · obtain ⟨v, hv, e⟩ := hw
    exact ⟨v, hv, e⟩

end RestrictionSubExactSequence

open RestrictionSubExactSequence in
theorem triK : TriangularKernels := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J deg K M ε P hK hM hP
  classical
  have := hK.cpl
  have hS := stable_vanishingSubmodule ϖ 𝔪 deg K M ε P hK hM hP
  refine ⟨stableQuotientFiltered M _ hS, stableSubmoduleFiltered M _ hS, quotientVanishingEquiv M ε P, vanishingDistributionsEquiv M ε P, ⟨?_, ?_⟩, ⟨?_, ?_⟩, shortExactExists_of_stable M _ hS⟩
  · intro δ x j
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    show quotientVanishingEquiv M ε P (Submodule.Quotient.mk (M.act δ x)) j = _
    rw [quotientVanishingEquiv_mk, hM.act]
    unfold pair
    rw [nsum_eq_nsum_subtype_of_support _ P fun l hl => by rw [hP δ j.1 l j.2 hl, zero_mul]]
    rfl
  · intro i x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy, hyx⟩ j
      have hd : y - x ∈ vanishingDistributions M ε P := (Submodule.Quotient.eq _).1 hyx
      rw [mem_vanishingDistributions, map_sub] at hd
      have e : ε y j.1 = ε x j.1 := by
        have := hd j.1 j.2
        rwa [Pi.sub_apply, sub_eq_zero] at this
      show ε x j.1 ∈ _
      rw [← e]
      exact (hM.fil i y).1 hy j.1
    · intro h
      refine ⟨ε.symm (extendByZeroOffSubtype fun j : {j // P j} => ε x j.1), (hM.fil i _).2 fun j => ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]
        by_cases hj : P j
        · rw [extendByZeroOffSubtype_of_pos _ j hj]
          exact h ⟨j, hj⟩
        · rw [extendByZeroOffSubtype_of_neg _ j hj]
          exact zero_mem _
      · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq, mem_vanishingDistributions]
        intro j hj
        rw [map_sub, LinearEquiv.apply_symm_apply]
        show extendByZeroOffSubtype (fun j : {j // P j} => ε x j.1) j - ε x j = 0
        rw [extendByZeroOffSubtype_of_pos _ j hj, sub_self]
  · intro δ x j
    show ε (M.act δ x.1) j.1 = _
    rw [hM.act]
    unfold pair
    rw [nsum_eq_nsum_subtype_of_support _ (fun l => ¬ P l) fun l hl => by
      rw [(mem_vanishingDistributions M ε P x.1).1 x.2 l (not_not.1 hl), mul_zero]]
    rfl
  · intro i x
    show x.1 ∈ M.F i ↔ _
    rw [hM.fil]
    constructor
    · intro h j
      exact h j.1
    · intro h j
      by_cases hj : P j
      · rw [(mem_vanishingDistributions M ε P x.1).1 x.2 j hj]
        exact zero_mem _
      · exact h ⟨j, hj⟩

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

namespace StableChainSuccessiveQuotient
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem generated_submodule_congr (P : ProfiniteCoefficientModule A Δ → Prop) (M : ProfiniteCoefficientModule A Δ) {T₁ T₂ : Submodule A M.X}
    (h₁ : IsStableSubmodule₅ M T₁) (h₂ : IsStableSubmodule₅ M T₂) (he : T₁ = T₂) (hG : Gen P (stableSubmoduleFiltered M T₁ h₁)) :
    Gen P (stableSubmoduleFiltered M T₂ h₂) := by
  subst he
  exact hG

def successiveQuotient (M : ProfiniteCoefficientModule A Δ) (N : ℕ → Submodule A M.X) (hN : ∀ j, IsStableSubmodule₅ M (N j)) (j : ℕ) : ProfiniteCoefficientModule A Δ :=
  stableQuotientFiltered (stableSubmoduleFiltered M (N j) (hN j)) (ClassicalExactSequences.relSub M (N j) (N (j + 1)))
    (ClassicalExactSequences.relSub_stable_in_subM M (N j) (N (j + 1)) (hN j) (hN (j + 1)))

end StableChainSuccessiveQuotient

theorem clAsmC : ClAsmC := by
  intro A Δ _ _ Tp _ U 𝔇 t u p c n 𝔪 S Dl D0 Q W ι q φ N hN hφ hA hW hWF hDl hn hSm hS hGQ hGφ hc
    hle hNn hmv
  have G1 := Gen.left (ClassicalExactSequences.shortExact_ker_quotient_coker 𝔪 ι q φ hφ hA hW hWF hDl hS) hGQ
    (Gen.base (hSm _ (ClassicalExactSequences.quoTors 𝔇 t u p c Q _ _ hn
      (fun δ _ y => ClassicalExactSequences.torsion_pow_smul_act_mem_image_ker ι q φ p c hS hc δ y))))
  have G2 := Gen.left (ClassicalExactSequences.shortExact_range_ker ι φ hφ hS) hGφ G1
  have Gn : Gen S (stableSubmoduleFiltered Dl (N n) (hN n)) :=
    StableChainSuccessiveQuotient.generated_submodule_congr S Dl (ClassicalExactSequences.kerL_stable ι φ) (hN n) hNn.symm G2
  refine genChain A Δ S n (fun k => stableSubmoduleFiltered Dl (N k) (hN k)) (StableChainSuccessiveQuotient.successiveQuotient Dl N hN) ?_ Gn ?_
  · intro k hk
    exact Or.inl (ClassicalExactSequences.shortExact_inclusion_quotient Dl (N k) (N (k + 1)) (hN k) (hN (k + 1)) (hle k hk))
  · intro k hk
    refine Gen.base (hSm _ (ClassicalExactSequences.quoTors 𝔇 t u p 0 _ _ _ hn ?_))
    intro δ hδ x
    rw [pow_zero, one_smul]
    exact hmv k hk δ hδ x.1 x.2

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
  [Algebra A B] {J : Type} (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B))
  (P : J → Prop)

theorem isDistributionModule_quotient_vanishingSubmodule (hK : Ker A Δ ϖ 𝔪 B J deg K) (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    (hP : ∀ δ j l, P j → ¬ P l → K δ j l = 0) :
    IsDistributionModule ϖ 𝔪 (fun j : {j // P j} => deg j.1) (fun δ j l => K δ j.1 l.1)
      (stableQuotientFiltered M _ (RestrictionSubExactSequence.stable_vanishingSubmodule ϖ 𝔪 deg K M ε P hK hM hP)) (RestrictionSubExactSequence.quotientVanishingEquiv M ε P) := by
  classical
  have := hK.cpl
  refine ⟨?_, ?_⟩
  · intro δ x j
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    show RestrictionSubExactSequence.quotientVanishingEquiv M ε P (Submodule.Quotient.mk (M.act δ x)) j = _
    rw [RestrictionSubExactSequence.quotientVanishingEquiv_mk, hM.act]
    unfold pair
    rw [RestrictionSubExactSequence.nsum_eq_nsum_subtype_of_support _ P fun l hl => by rw [hP δ j.1 l j.2 hl, zero_mul]]
    rfl
  · intro i x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · rintro ⟨y, hy, hyx⟩ j
      have hd : y - x ∈ RestrictionSubExactSequence.vanishingDistributions M ε P := (Submodule.Quotient.eq _).1 hyx
      rw [RestrictionSubExactSequence.mem_vanishingDistributions, map_sub] at hd
      have e : ε y j.1 = ε x j.1 := by
        have := hd j.1 j.2
        rwa [Pi.sub_apply, sub_eq_zero] at this
      show ε x j.1 ∈ _
      rw [← e]
      exact (hM.fil i y).1 hy j.1
    · intro h
      refine ⟨ε.symm (RestrictionSubExactSequence.extendByZeroOffSubtype fun j : {j // P j} => ε x j.1), (hM.fil i _).2 fun j => ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]
        by_cases hj : P j
        · rw [RestrictionSubExactSequence.extendByZeroOffSubtype_of_pos _ j hj]
          exact h ⟨j, hj⟩
        · rw [RestrictionSubExactSequence.extendByZeroOffSubtype_of_neg _ j hj]
          exact zero_mem _
      · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq, RestrictionSubExactSequence.mem_vanishingDistributions]
        intro j hj
        rw [map_sub, LinearEquiv.apply_symm_apply]
        show RestrictionSubExactSequence.extendByZeroOffSubtype (fun j : {j // P j} => ε x j.1) j - ε x j = 0
        rw [RestrictionSubExactSequence.extendByZeroOffSubtype_of_pos _ j hj, sub_self]

end

end PointExtensionRestriction
end PhiModuleTheory.O
end
end
