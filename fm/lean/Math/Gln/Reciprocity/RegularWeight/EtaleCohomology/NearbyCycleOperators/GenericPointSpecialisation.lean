import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.VanishingLemmas
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.TraceMap
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GlobalSectionsCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.StalkBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
section
open PrimeSpectrum
noncomputable section
namespace NearbyCycles
namespace PrimeBelowDenseGenericPoint

theorem annPow {B : Type} [CommRing B] (m : Ideal B) [m.IsPrime] (h : B)
    (H : ∀ q : Ideal B, q.IsPrime → q ≤ m → h ∈ q) : ∃ u, u ∉ m ∧ ∃ k : ℕ, u * h ^ k = 0 := by
  by_contra hne
  push Not at hne
  let N : Submonoid B := m.primeCompl ⊔ Submonoid.powers h
  have hd : Disjoint ((⊥ : Ideal B) : Set B) N := by
    rw [Set.disjoint_left]
    intro z hz hzN
    have hz0 : z = 0 := hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Submonoid.mem_sup.mp hzN
    obtain ⟨k, rfl⟩ := hw
    exact hne u hu k hz0
  obtain ⟨q, hq, -, hqN⟩ := Ideal.exists_le_prime_disjoint ⊥ N hd
  have hqm : q ≤ m := fun z hz => by
    by_contra hzm
    exact Set.disjoint_left.mp hqN hz (Submonoid.mem_sup_left (show z ∈ m.primeCompl from hzm))
  exact Set.disjoint_left.mp hqN (H q hq hqm) (Submonoid.mem_sup_right (Submonoid.mem_powers h))

theorem denseGen {O K B : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    [CommRing B] [Algebra O B] [Algebra.FiniteType O B] (t : B)
    (ht : ∀ p : PrimeSpectrum B, p.asIdeal.comap (algebraMap O B) = ⊥ ↔ t ∉ p.asIdeal)
    (T : Set (PrimeSpectrum B)) (hT : IsOpen T)
    (hd : Dense (T ∩ {p | p.asIdeal.comap (algebraMap O B) = ⊥})) (m : Ideal B) [m.IsPrime] :
    ∃ 𝔮 : Ideal B, 𝔮.IsPrime ∧ 𝔮 ≤ m ∧ 𝔮.comap (algebraMap O B) = ⊥ ∧ ∃ h : B, h ∉ 𝔮 ∧
      ∀ p : PrimeSpectrum B, h ∉ p.asIdeal → p ∈ T ∧ p.asIdeal.comap (algebraMap O B) = ⊥ := by
  classical
  let Mo := nonZeroDivisors O
  let Mb := Mo.map (algebraMap O B)
  let S' := Localization Mb
  have ft : (IsLocalization.map S' (algebraMap O B) (Submonoid.le_comap_map Mo) : K →+* S').FiniteType :=
    RingHom.finiteType_localizationPreserves (algebraMap O B) Mo K S'
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI := (IsLocalization.map S' (algebraMap O B) (Submonoid.le_comap_map Mo) : K →+* S').toAlgebra
  have : Algebra.FiniteType K S' := ft
  have : IsNoetherianRing S' := Algebra.FiniteType.isNoetherianRing K S'
  let c := comap (algebraMap B S')
  have hrange : Set.range c = {p | Disjoint (Mb : Set B) p.asIdeal} := localization_comap_range S' Mb
  have hgen : ∀ p : PrimeSpectrum B, p.asIdeal.comap (algebraMap O B) = ⊥ ↔ p ∈ Set.range c := by
    intro p
    rw [hrange, Set.mem_ofPred_eq, Set.disjoint_left]
    constructor
    · rintro h _ ⟨a, ha, rfl⟩ hap
      have : a ∈ p.asIdeal.comap (algebraMap O B) := hap
      rw [h, Ideal.mem_bot] at this
      exact nonZeroDivisors.ne_zero ha this
    · intro h
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro hap
        by_contra ha0
        exact h ⟨a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩ hap
      · rintro rfl; rw [map_zero]; exact p.asIdeal.zero_mem
  let S := T ∩ {p : PrimeSpectrum B | p.asIdeal.comap (algebraMap O B) = ⊥}
  have hSimg : S = c '' (c ⁻¹' T) := by
    ext p
    constructor
    · rintro ⟨hpT, hpg⟩
      obtain ⟨p', rfl⟩ := (hgen p).mp hpg
      exact ⟨p', hpT, rfl⟩
    · rintro ⟨p', hp', rfl⟩
      exact ⟨hp', (hgen _).mpr ⟨p', rfl⟩⟩
  have hScomp : IsCompact S := hSimg ▸ (TopologicalSpace.NoetherianSpace.isCompact _).image (continuous_comap _)
  have hSopen : IsOpen S := by
    have : {p : PrimeSpectrum B | p.asIdeal.comap (algebraMap O B) = ⊥} = basicOpen t := by
      ext p; rw [Set.mem_ofPred_eq, ht]; rfl
    exact hT.inter (this ▸ isOpen_basicOpen)
  obtain ⟨s, hs⟩ := isCompact_isOpen_iff.mp ⟨hScomp, hSopen⟩
  have hsub : ∀ h ∈ s, ∀ p : PrimeSpectrum B, h ∉ p.asIdeal → p ∈ S := by
    intro h hh p hp
    rw [← hs]
    intro hz
    exact hp (hz hh)
  by_cases hex : ∃ h ∈ s, ∃ q : Ideal B, q.IsPrime ∧ q ≤ m ∧ h ∉ q
  · obtain ⟨h, hh, q, hq, hqm, hhq⟩ := hex
    have hqS := hsub h hh ⟨q, hq⟩ hhq
    exact ⟨q, hq, hqm, hqS.2, h, hhq, fun p hp => hsub h hh p hp⟩
  · push Not at hex
    have hu : ∀ h : s, ∃ u, u ∉ m ∧ ∃ k : ℕ, u * (h : B) ^ k = 0 :=
      fun h => annPow m h (fun q hq hqm => hex h h.2 q hq hqm)
    choose u hum k hk using hu
    let U := ∏ h ∈ s.attach, u h
    have hUm : U ∉ m := fun hU => by
      obtain ⟨h, -, hh⟩ := Ideal.IsPrime.prod_mem_iff.mp hU
      exact hum h hh
    obtain ⟨p, hpU, hpS⟩ := hd.inter_open_nonempty _ (isOpen_basicOpen (a := U))
      ⟨⟨m, inferInstance⟩, hUm⟩
    have hpS' : p ∈ (zeroLocus (s : Set B))ᶜ := hs ▸ hpS
    have : ¬ ∀ h ∈ (s : Set B), h ∈ p.asIdeal := hpS'
    push Not at this
    obtain ⟨h, hh, hhp⟩ := this
    have hup : u ⟨h, hh⟩ ∉ p.asIdeal := fun hup => hpU
      (p.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨h, hh⟩)) hup)
    have h0 : u ⟨h, hh⟩ * h ^ k ⟨h, hh⟩ ∈ p.asIdeal := by rw [hk]; exact p.asIdeal.zero_mem
    rcases p.isPrime.mem_or_mem h0 with h1 | h1
    · exact (hup h1).elim
    · exact (hhp (p.isPrime.mem_of_pow_mem _ h1)).elim

end PrimeBelowDenseGenericPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace UniversallyClosedOfCover
theorem universallyClosed_of_finite_cover₂ {Γ X : SmallScheme₂} (s : Γ ⟶ X) (I : Type) [Finite I] (C : I → SmallScheme₂) (r : ∀ a, C a ⟶ Γ)
    [∀ a, UniversallyClosed (r a ≫ s)] (hcov : ∀ γ : Γ, ∃ a z, r a z = γ) : UniversallyClosed s := by
  constructor
  intro X' Y' i₁ i₂ f' sq
  show IsClosedMap f'
  intro Z hZ
  have hP : ∀ a, IsPullback (pullback.fst (r a) i₁) (pullback.snd (r a) i₁ ≫ f') (r a ≫ s) i₂ := fun a =>
    IsPullback.paste_vert (IsPullback.of_hasPullback (r a) i₁) sq.flip
  have hU : ∀ a, UniversallyClosed (pullback.snd (r a) i₁ ≫ f') := fun a =>
    MorphismProperty.of_isPullback (P := @UniversallyClosed) (hP a) inferInstance
  have e : f' '' Z = ⋃ a, (pullback.snd (r a) i₁ ≫ f') '' (pullback.snd (r a) i₁ ⁻¹' Z) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, w, hw⟩ := hcov (i₁ z)
      obtain ⟨d, hd1, hd2⟩ := Scheme.Pullback.exists_preimage_pullback (f := r a) (g := i₁) w z hw
      refine Set.mem_iUnion.2 ⟨a, d, ?_, ?_⟩
      · show pullback.snd (r a) i₁ d ∈ Z
        rw [hd2]; exact hz
      · rw [Scheme.Hom.comp_apply, hd2]
    · intro hy
      obtain ⟨a, d, hd, rfl⟩ := Set.mem_iUnion.1 hy
      exact ⟨_, hd, (Scheme.Hom.comp_apply _ _ _).symm⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun a => (pullback.snd (r a) i₁ ≫ f').isClosedMap _ (hZ.preimage (pullback.snd (r a) i₁).continuous)
theorem exists_supp' {W X : SmallScheme₂} (p : W ⟶ X) [IsSeparated p] [LocallyOfFiniteType p] (I : Type) [Fintype I]
    (C : I → SmallScheme₂) (G : ∀ a, C a ⟶ W) [∀ a, IsFinite (G a ≫ p)] : ∃ (Γ : SmallScheme₂) (i : Γ ⟶ W) (r : ∀ a, C a ⟶ Γ),
      Mono i ∧ IsFinite (i ≫ p) ∧ ∀ a, r a ≫ i = G a := by
  classical
  have hG : ∀ a, IsFinite (G a) := fun a => IsFinite.of_comp (G a) p
  let J : W.IdealSheafData := ∏ a, (G a).ker
  have h1 : ∀ a, J.subschemeι.ker ≤ (G a).ker := fun a => by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    simp only [J]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    intro U
    rw [Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_le_left (I := (G a).ker.ideal U)
  have h2 : ∀ (s : Finset I) (w : W), w ∈ (∏ a ∈ s, (G a).ker).support → ∃ a, w ∈ Set.range (G a) := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simp; exact fun h => h.elim
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
      rintro (h | h)
      · refine ⟨a, ?_⟩
        have h' : w ∈ ((G a).ker.support : Set W) := h
        rwa [Scheme.Hom.support_ker, (G a).isClosedMap.isClosed_range.closure_eq] at h'
      · exact ih h
  have : LocallyQuasiFinite (J.subschemeι ≫ p) := by
    refine .of_finite_preimage_singleton _ fun x => ?_
    refine Set.Finite.of_finite_image (f := J.subschemeι) ?_ J.subschemeι.isClosedEmbedding.injective.injOn
    refine (Set.finite_iUnion fun a => ((G a ≫ p).finite_preimage_singleton x).image (G a)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, z, hz⟩ := h2 Finset.univ (J.subschemeι y) (by
      have : J.subschemeι y ∈ Set.range J.subschemeι := ⟨y, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this)
    refine Set.mem_iUnion.2 ⟨a, z, ?_, hz⟩
    simpa [hz] using hy
  let r : ∀ a, C a ⟶ J.subscheme := fun a => IsClosedImmersion.lift _ _ (h1 a)
  have hr : ∀ a, r a ≫ J.subschemeι = G a := fun a => IsClosedImmersion.lift_fac _ _ _
  have hcov : ∀ γ : J.subscheme, ∃ a z, r a z = γ := by
    intro γ
    obtain ⟨a, z, hz⟩ := h2 Finset.univ (J.subschemeι γ) (by
      have : J.subschemeι γ ∈ Set.range J.subschemeι := ⟨γ, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι] at this)
    refine ⟨a, z, J.subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hr, hz]
  have : ∀ a, UniversallyClosed (r a ≫ J.subschemeι ≫ p) := fun a => by
    rw [← Category.assoc, hr]; infer_instance
  have : UniversallyClosed (J.subschemeι ≫ p) := universallyClosed_of_finite_cover₂ _ I C r hcov
  have : IsProper (J.subschemeι ≫ p) :=
    { toIsSeparated := inferInstance, toUniversallyClosed := inferInstance, toLocallyOfFiniteType := inferInstance }
  exact ⟨J.subscheme, J.subschemeι, r, inferInstance, .of_isProper_of_locallyQuasiFinite _, hr⟩
end UniversallyClosedOfCover
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SeparatedCountZero
variable {Λ : Type} [CommRing Λ]
theorem isSeparated_of_quasiCompactSeparated {K : Type} [Field K] {X' : SmallScheme₂} [IsQuasiCompactSeparated X'] (f' : X' ⟶ Sp K) : IsSeparated f' := by
  have : IsSeparated (f' ≫ terminal.from _) := by
    rw [terminal.comp_from]; exact IsQuasiCompactSeparated.sep.1
  exact IsSeparated.of_comp f' (terminal.from _)
theorem card_one {α : Type} (s : Set α) (hs : s.Finite) : ∑ᶠ z ∈ s, (1 : Λ) = (Nat.card s : Λ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_eq_card_finite_toFinset hs]
theorem sum_smul_pullPushOperator_eq_zero {K : Type} [Field K] [IsAlgClosed K] {X' X : SmallScheme₂} [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (f' : X' ⟶ Sp K) (f : X ⟶ Sp K)
    [LocallyOfFiniteType f'] [LocallyOfFiniteType f] (ι : Type) [Fintype ι] (C : ι → SmallScheme₂) (d₁ : ∀ i, C i ⟶ X')
    (d₂ : ∀ i, C i ⟶ X) [∀ i, IsFinite (d₂ i)] [∀ i, Etale (d₂ i)] (a : ι → ℤ) (hd : ∀ i, d₁ i ≫ f' = d₂ i ≫ f)
    (hc : ∀ (x' : Sp K ⟶ X') (x : Sp K ⟶ X), x ≫ f = 𝟙 _ →
      ∑ i, a i * (Nat.card {z : Sp K ⟶ C i // z ≫ d₁ i = x' ∧ z ≫ d₂ i = x} : ℤ) = 0)
    (b : ℤ) (T : ι → EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b) (hT : ∀ i, IsPullPushOperator Λ (d₁ i) (d₂ i) b (T i)) :
    ∑ i, a i • T i = 0 := by
  classical
  have := isSeparated_of_quasiCompactSeparated f'
  let G : ∀ i, C i ⟶ pullback f' f := fun i => pullback.lift (d₁ i) (d₂ i) (hd i)
  have : ∀ i, IsFinite (G i ≫ pullback.snd f' f) := fun i => by
    simp only [G, pullback.lift_snd]; infer_instance
  obtain ⟨Γ, ι₀, r, _, _, hr⟩ := UniversallyClosedOfCover.exists_supp' (pullback.snd f' f) ι C G
  have h1 : ∀ i, r i ≫ ι₀ ≫ pullback.snd f' f = d₂ i := fun i => by
    rw [← Category.assoc, hr]; exact pullback.lift_snd _ _ _
  have h2 : ∀ i, r i ≫ ι₀ ≫ pullback.fst f' f = d₁ i := fun i => by
    rw [← Category.assoc, hr]; exact pullback.lift_fst _ _ _
  obtain ⟨P₀, φ₀, hφ₀, g1, g2⟩ := exists_push_integral (ι₀ ≫ pullback.snd f' f) (done Λ Γ)
  have := g1 0 inferInstance
  have := g2 0 inferInstance
  choose P φ hφ τ hτ hTe using hT
  choose ρ hρ using fun i => (hφ i 0 0 rfl P₀).2 ((DerivedArrowOver.u (r i)).comp φ₀ (d₂ i) 0 (h1 i))
  dsimp only at hρ
  have hσ : ∑ i, (a i : Λ) • (τ i).comp (ρ i) (𝟙 X) 0 = 0 := by
    refine ExtensionByZeroVanishing.zero_of_closed (κ := K) f (g := 𝟙 X) (P := P₀) (∑ i, (a i : Λ) • (τ i).comp (ρ i) (𝟙 X) 0) ?_
    intro x hx
    have key : ∀ fg (h : x ≫ 𝟙 X = fg), x = fg →
        (DerivedArrowOver.u x).comp (∑ i, (a i : Λ) • (τ i).comp (ρ i) (𝟙 X) 0) fg 0 h = 0 := by
      rintro fg h rfl
      refine ExtensionByZeroVanishing.stalk_zero φ₀ h1 φ τ ρ hρ x (fun _ _ => 1) (fun i => IsTr.isWt (hτ i) x)
        (fun i => (a i : Λ)) fun ζ => ?_
      by_cases hζ : ζ ≫ ι₀ ≫ pullback.snd f' f = x
      · have hset : ∀ i, {z : Sp K ⟶ C i | z ≫ d₂ i = x ∧ z ≫ r i = ζ} =
            {z : Sp K ⟶ C i | z ≫ d₁ i = ζ ≫ ι₀ ≫ pullback.fst f' f ∧ z ≫ d₂ i = x} := fun i => by
          ext z
          constructor
          · rintro ⟨hz, rfl⟩
            exact ⟨by rw [← h2 i, Category.assoc], hz⟩
          · rintro ⟨hz1, hz2⟩
            refine ⟨hz2, ?_⟩
            rw [← cancel_mono ι₀]
            apply pullback.hom_ext
            · simp only [Category.assoc, h2, hz1]
            · simp only [Category.assoc, h1, hz2, hζ]
        have hfin : ∀ i, {z : Sp K ⟶ C i | z ≫ d₁ i = ζ ≫ ι₀ ≫ pullback.fst f' f ∧ z ≫ d₂ i = x}.Finite :=
          fun i => (Set.finite_coe_iff.1 (finite_geometric_fiber_of_isFinite (d₂ i) x)).subset fun z hz => hz.2
        simp only [hset, fun i => card_one (Λ := Λ) _ (hfin i)]
        have := congrArg (Int.cast : ℤ → Λ) (hc (ζ ≫ ι₀ ≫ pullback.fst f' f) x hx)
        push_cast at this
        exact this
      · refine Finset.sum_eq_zero fun i _ => ?_
        have : {z : Sp K ⟶ C i | z ≫ d₂ i = x ∧ z ≫ r i = ζ} = ∅ := by
          refine Set.eq_empty_of_forall_notMem ?_
          rintro z ⟨hz, rfl⟩
          exact hζ (by rw [Category.assoc, h1, hz])
        rw [this, finsum_mem_empty, mul_zero]
    exact key _ _ (Category.comp_id x).symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, hw⟩ := (hφ₀.acyc b b (zero_add b)).2 (puL Λ (ι₀ ≫ pullback.fst f' f) b y)
  dsimp only at hw
  have key : ∀ i, T i y = ((τ i).comp (ρ i) (𝟙 X) 0).act w b := fun i => by
    rw [hTe i, LinearMap.comp_apply,
      ← DerivedArrowOver.act_act (a := b) (b := b) (d := 0) (ef := 𝟙 X) (τ i) (ρ i) w (by simp) (zero_add b) (zero_add b) rfl,
      ← trL_act_of_isPush (hφ i),
      DerivedArrowOver.act_act (a := b) (b := b) (d := 0) (ef := d₂ i) (φ i) (ρ i) w (by simp) (zero_add b) (zero_add b) rfl, hρ,
      ← DerivedArrowOver.act_act (a := b) (b := b) (d := 0) (DerivedArrowOver.u (r i)) φ₀ w (h1 i) (zero_add b) (zero_add b) rfl, hw, ← h2 i,
      puL_comp']
    rfl
  have e : ∑ i, a i • ((τ i).comp (ρ i) (𝟙 X) 0).act w b =
      (∑ i, (a i : Λ) • (τ i).comp (ρ i) (𝟙 X) 0).act w b := by
    rw [ExtensionByZeroVanishing.sum_act]
    exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul Λ (a i) _).symm
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, key]
  rw [e, hσ, zero_act_eq_zero]
end SeparatedCountZero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorZeroOfLocalised
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem op_eq_zero_of_lo (hd : OpDef Λ l) (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (hP : A'.HasProperBaseChange Λ)
    (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hs : γ.Adm s' s) (h0 : TruncationPiece.lo s s (γ.tr Λ) = 0) (b : ℤ) :
    γ.op Λ s' s b = 0 := by
  have H := (hd O K hl hL A' A γ hP).2.2.2.2 s' s hs b
  ext y
  obtain ⟨w, -, hw⟩ := (H y (γ.op Λ s' s b y)).2 rfl
  rw [LinearMap.zero_apply, ← hw, h0]
  exact DerivedArrowOver.zero_act_c3 w (zero_add b)

end OperatorZeroOfLocalised
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace BoundedNearbyTraceZero
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem bdd_psi (a : ModelBasicProperties Λ l) (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) (A : IntegralModel₂ O K) : Bdd (A.Ψ Λ) :=
  ⟨0, ((a O K hl hL).1 A).2.2.1⟩

theorem bounded_pushforward_nearbyCycles (a : ModelBasicProperties Λ l) (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) : Bdd (γ.PP Λ) :=
  (derivedPushArrow_push γ.c₂ (bdd_psi a O K hl hL γ.C)).bdd (bdd_psi a O K hl hL γ.C)

theorem piece_le_id_self {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ =>
  ⟨id, fun hY _ => ⟨hY, id, id⟩⟩

theorem lo_tr_zero (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s : TruncationPiece A.M)
    (hT : s.t.T ⊆ A.sp) (U : A.M.Opens) (hU : A.sp ⊆ U)
    (h : (DerivedArrowOver.cartesianArrow U.ι (A.Ψ Λ)).comp (γ.tr Λ) (U.ι ≫ 𝟙 _) 0 = 0) : TruncationPiece.lo s s (γ.tr Λ) = 0 := by
  refine p.zero (γ.tr Λ) U.ι (piece_le_id_self s) (bdd_psi a O K hl hL A) (bounded_pushforward_nearbyCycles a O K hl hL γ) ?_ h
  intro x hx
  rw [Scheme.Opens.range_ι]
  exact hU (hT hx.2)

end BoundedNearbyTraceZero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreWeightZero
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem genericFibre_isOpenImmersion (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance

theorem gen_inj {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) {T : SmallScheme₂} (u v : T ⟶ γ.C.G) (h₁ : u ≫ γ.d₁ = v ≫ γ.d₁)
    (h₂ : u ≫ γ.d₂ = v ≫ γ.d₂) : u = v := by
  have := genericFibre_isOpenImmersion γ.C
  have e₁ : (u ≫ γ.C.g) ≫ γ.c₁ = (v ≫ γ.C.g) ≫ γ.c₁ := by
    rw [Category.assoc, Category.assoc, ← γ.w₁, ← Category.assoc, h₁, Category.assoc]
  have e₂ : (u ≫ γ.C.g) ≫ γ.c₂ = (v ≫ γ.C.g) ≫ γ.c₂ := by
    rw [Category.assoc, Category.assoc, ← γ.w₂, ← Category.assoc, h₂, Category.assoc]
  have e : (u ≫ γ.C.g) ≫ pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) =
      (v ≫ γ.C.g) ≫ pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]; simpa using e₁
    · simp only [Category.assoc, pullback.lift_snd]; simpa using e₂
  exact (cancel_mono γ.C.g).1 ((cancel_mono _).1 e)

variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem wt_zero (gp : GcPt l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K) {A' A : IntegralModel₂ O K}
    (γ : WeightedCorrespondence A' A) (hk : γ.hk = 0) (y : A.Pt) (z : Sp K ⟶ γ.C.G) (hz : z ≫ γ.d₂ = y.gen) :
    (∑ᶠ x' : {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z}, γ.w (x'.1 (closedPoint K))) = 0 := by
  obtain ⟨-, -, -, -, -, hpt, hsum⟩ := gp O K hl hL A' A γ
  by_cases hne : Nonempty {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z}
  · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    obtain ⟨y', hy', -⟩ := (hpt y).2 x₀ (by rw [← Category.assoc, hx₀, hz])
    have hiff : ∀ x : Sp K ⟶ γ.E, x ≫ γ.e = z ↔ (x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen) := by
      intro x
      constructor
      · intro hx
        subst hx
        exact ⟨by rw [← hy', ← Category.assoc, ← Category.assoc, hx₀], by rw [← Category.assoc, hz]⟩
      · rintro ⟨h₁, h₂⟩
        apply gen_inj γ
        · rw [Category.assoc, h₁, ← hy', ← Category.assoc, hx₀]
        · rw [Category.assoc, h₂, hz]
    have := hsum y' y
    rw [hk, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [this]
    exact finsum_comp_equiv (Equiv.subtypeEquivRight hiff)
      (f := fun x : {x // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen} => γ.w (x.1 (closedPoint K)))
  · rw [not_nonempty_iff] at hne
    exact finsum_of_isEmpty _

end GenericFibreWeightZero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TraceZeroOnOpen
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem tr_zero_on {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K}
    (γ : WeightedCorrespondence A' A) (χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ))
    (hχ : (A.φΨ Λ).comp (γ.tr Λ) A.g 0 = (γ.trG Λ).comp χ A.g 0) (U : A.M.Opens)
    (h : (DerivedArrowOver.u (A.g ⁻¹ᵁ U).ι).comp (γ.trG Λ) (A.g ⁻¹ᵁ U).ι 0 = 0) :
    (DerivedArrowOver.cartesianArrow U.ι (A.Ψ Λ)).comp (γ.tr Λ) (U.ι ≫ 𝟙 _) 0 = 0 := by
  have sq : IsPullback (A.g ⁻¹ᵁ U).ι (A.g ∣_ U) A.g U.ι := (isPullback_morphismRestrict A.g U).flip
  obtain ⟨φ', hb⟩ := exists_isBC sq (A.φΨ Λ) (DerivedArrowOver.u (A.g ⁻¹ᵁ U).ι) (DerivedArrowOver.cartesianArrow U.ι (A.Ψ Λ))
    (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush : φ'.IsPush := baseChangeAlong_etale A.g U.ι φ' _ _ _ hb (bounded_single₂ _) (derivedPushArrow_push A.g (bounded_single₂ _))
  have hw : (A.g ⁻¹ᵁ U).ι ≫ A.g = (A.g ∣_ U) ≫ U.ι ≫ 𝟙 _ := by rw [Category.comp_id]; exact sq.w
  apply (hpush.bij (U.ι ≫ 𝟙 _) ((A.g ⁻¹ᵁ U).ι ≫ A.g) hw.symm 0 0 (add_zero 0) (γ.PP Λ)).1
  change φ'.comp ((DerivedArrowOver.cartesianArrow U.ι (A.Ψ Λ)).comp (γ.tr Λ) (U.ι ≫ 𝟙 _) 0) ((A.g ⁻¹ᵁ U).ι ≫ A.g) 0 hw.symm =
    φ'.comp 0 ((A.g ⁻¹ᵁ U).ι ≫ A.g) 0 hw.symm
  rw [DerivedArrowOver.comp_zero, ← DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow U.ι (A.Ψ Λ)) (γ.tr Λ) (ef := (A.g ⁻¹ᵁ U).ι ≫ A.g)
    (fg := U.ι ≫ 𝟙 _) (efg := (A.g ⁻¹ᵁ U).ι ≫ A.g) (a := 0) (b := 0) (c := 0) sq.w.symm (by simp) (by simp)
    (by simp) (by simp) (by simp), hb.w,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u (A.g ⁻¹ᵁ U).ι) (A.φΨ Λ) (γ.tr Λ) (ef := (A.g ⁻¹ᵁ U).ι ≫ A.g) (fg := A.g)
    (efg := (A.g ⁻¹ᵁ U).ι ≫ A.g) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp) (by simp) (by simp)
    (by simp), hχ,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (A.g ⁻¹ᵁ U).ι) (γ.trG Λ) χ (ef := (A.g ⁻¹ᵁ U).ι) (fg := A.g)
    (efg := (A.g ⁻¹ᵁ U).ι ≫ A.g) (a := 0) (b := 0) (c := 0) (by simp) (by simp) rfl (by simp) (by simp)
    (by simp), h, DerivedArrowOver.zero_comp]

end TraceZeroOnOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorZeroOfGeneric
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem genericPoint_comp_structureMap {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (y : A.Pt) :
    y.gen ≫ A.fG = 𝟙 _ := A.sq.lift_snd _ _ _

theorem gen_g {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (y : A.Pt) :
    y.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := A.sq.lift_fst _ _ _

theorem opZero_of (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (g : GcPt l) (d : OpDef Λ l) (hS : SuppOp Λ)
    (hC : ClosureIsModel l) : OpZero Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ hPB hk s' s hs hT b
  have hK : IsAlgClosed K := (inferInstance : Trait O K).cl
  have hgo := GenericFibreWeightZero.genericFibre_isOpenImmersion A
  obtain ⟨-, -, ⟨χ, -, -, hχ⟩, hwt, -⟩ := d O K hl hL A' A γ hPB
  have hfin : IsFinite γ.d₂ := (g O K hl hL A' A γ).2.1
  have hφ := derivedPushArrow_push γ.d₂ (bounded_single₂ (Λ := Λ) (one Λ γ.C.G))
  obtain ⟨hge, hle⟩ := SheafMapGlobalSections.push_sheaf hφ
  obtain ⟨S, hS1, hS2⟩ := hS A.G _ hge hle (γ.trG Λ)
  have key : ∀ y : A.Pt, y.gen (closedPoint K) ∉ S := by
    intro y hy
    have h1 := (hS1 ⟨K, y.gen⟩).1 hy
    apply h1
    refine StalkMapVanishing.stalk_zero hφ (γ.trG Λ) y.gen _ (hwt y.gen (genericPoint_comp_structureMap y)) ?_
    intro z hz
    rw [GenericFibreWeightZero.wt_zero g hl hL γ hk y z hz, Int.cast_zero]
  let S' : A.M.Opens := ⟨A.g.base '' (S : Set A.G), A.g.isOpenEmbedding.isOpenMap _ S.2⟩
  have hS'g : (S' : Set A.M) ⊆ Set.range A.g := by
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  have hcl : Disjoint (closure (S' : Set A.M)) A.sp := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨y₀, hy₀⟩ := ((a O K hl hL).1 A).2.2.2.2.2.2.2.2 _
      (isClosed_closure.inter (IntegralModel₂.isClosed_sp₂ A)).isLocallyClosed Set.inter_subset_right
      (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨y, -, hy⟩ := hC O K hl hL A S' hS'g y₀.red hy₀.1
    obtain ⟨w, hw, hw'⟩ := hy
    apply key y
    have : w = y.gen (closedPoint K) := by
      apply A.g.isOpenEmbedding.injective
      rw [hw']
      exact (congrArg (fun f => f.base (closedPoint K)) (gen_g y)).symm
    rw [← this]
    exact hw
  let U : A.M.Opens := ⟨(closure (S' : Set A.M))ᶜ, isClosed_closure.isOpen_compl⟩
  have hU : A.sp ⊆ U := fun x hx hx' => Set.disjoint_left.1 hcl hx' hx
  have h0 : (DerivedArrowOver.u (A.g ⁻¹ᵁ U).ι).comp (γ.trG Λ) (A.g ⁻¹ᵁ U).ι 0 = 0 := by
    apply hS2
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ hv
    have hv' : (A.g ⁻¹ᵁ U).ι v ∈ ((A.g ⁻¹ᵁ U : A.G.Opens) : Set A.G) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨v, rfl⟩
    exact hv' (subset_closure ⟨_, hv, rfl⟩)
  have h1 := TraceZeroOnOpen.tr_zero_on γ χ hχ U h0
  have h2 := BoundedNearbyTraceZero.lo_tr_zero p a O K hl hL γ s hT U hU h1
  exact OperatorZeroOfLocalised.op_eq_zero_of_lo d O K hl hL A' A γ hPB s' s hs h2 b

end OperatorZeroOfGeneric
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem opZero (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (g : GcPt l) (d : OpDef Λ l) : OpZero Λ l :=
  OperatorZeroOfGeneric.opZero_of p a g d suppOp (closMdl a)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowCompatibility
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem hm_comp_right_cancel {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) {J : D Λ W}
    {e : W ⟶ X} {ef : W ⟶ Y} (h : e ≫ f = ef) {m k : ℤ} (hk : m + n = k) {α β : DerivedArrowOver e m J K}
    (H : α.comp φ ef k h hk = β.comp φ ef k h hk) : α = β := (hφ.bij e ef h m k hk J).1 H
theorem cartesian_comp_left_cancel {f : X ⟶ Y} {m : ℤ} {P K : D Λ X} {L : D Λ Y} {ρ : DerivedArrowOver (𝟙 X) 0 P K} (hρ : ρ.IsCartesianOfDegree)
    {x y : DerivedArrowOver f m K L} (H : ρ.comp x f m = ρ.comp y f m) : x = y := by
  obtain ⟨d, -, -, h2⟩ := hρ.exists_inv 0 (add_zero 0)
  have e : ∀ z : DerivedArrowOver f m K L, z = d.comp (ρ.comp z f m) f m := fun z ↦ by
    rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (zero_add m) (zero_add m), h2, DerivedArrowOver.id_comp]
  rw [e x, e y, H]
theorem res_univ_isCartesianOfDegree {P K : D Λ X} {ρ : DerivedArrowOver (𝟙 X) 0 P K} (h : IsRes Set.univ ρ) : ρ.IsCartesianOfDegree :=
  DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ ↦ by
    have := h.2 x (Set.mem_univ _)
    exact this
theorem out_spec (s : TruncationPiece X) (K : D Λ X) :
    (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.comp (s.out K) (𝟙 X) 0 = (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι := by
  have hc := res_univ_isCartesianOfDegree (lc (Λ := Λ) (pairUnivClosed s.F s.cF) (s.mid K)).hρ
  obtain ⟨d, -, h1, -⟩ := hc.exists_inv 0 (add_zero 0)
  refine Classical.epsilon_spec (p := fun a ↦ (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.comp a (𝟙 X) 0 =
    (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι) ⟨d.comp (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι (𝟙 X) 0, ?_⟩
  rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), h1, DerivedArrowOver.id_comp]
theorem bounded_cutObject (t : ClosedPair X) {K : D Λ X} (hK : Bdd K) : Bdd (LocalisedObject t K) :=
  LocalisedPushforwardBounded.bdd_sub (lc t K).hι (LocalisedPushforwardBounded.bdd_res (lc t K).hρ hK)
theorem bounded_piece_inner (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : Bdd (s.inn K) :=
  (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_cutObject s.t hK)
theorem bdd_mid (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : Bdd (s.mid K) :=
  (derivedPushArrow_push s.Y.ι (bounded_piece_inner s hK)).bdd (bounded_piece_inner s hK)
theorem bounded_piece_object (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) : Bdd (s.ob K) :=
  bounded_cutObject _ (bdd_mid s hK)
theorem lo_comp' {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) {m m' k : ℤ} (hk : m + m' = k) {K'' : D Λ Z}
    {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K) :
    (lo h φ).comp (lo h' ψ) gg k hg hk = lo h'' (φ.comp ψ gg k hg hk) := by
  subst hk
  exact (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).1 gg hg h h' h'' φ ψ
theorem out_comp_gen {g : Y ⟶ X} {F' : Set Y} {F : Set X} {cF' : IsClosed F'} {cF : IsClosed F} {m : ℤ}
    {M' : D Λ Y} {M : D Λ X} (h : (pairUnivClosed F' cF').ClosedPairMapsTo g (pairUnivClosed F cF)) (μ : DerivedArrowOver g m M' M)
    (o' : DerivedArrowOver (𝟙 Y) 0 M' (LocalisedObject (pairUnivClosed F' cF') M')) (ho' : (lc (pairUnivClosed F' cF') M').ρ.comp o' (𝟙 Y) 0 = (lc (pairUnivClosed F' cF') M').ι)
    (o : DerivedArrowOver (𝟙 X) 0 M (LocalisedObject (pairUnivClosed F cF) M)) (ho : (lc (pairUnivClosed F cF) M).ρ.comp o (𝟙 X) 0 = (lc (pairUnivClosed F cF) M).ι) :
    o'.comp (lo h μ) g m = μ.comp o g m := by
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec h μ
  apply cartesian_comp_left_cancel (res_univ_isCartesianOfDegree (lc (Λ := Λ) (pairUnivClosed F' cF') M').hρ)
  rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
    (zero_add m) (zero_add m), ho']
  refine h2.trans ?_
  refine (congrArg (fun z ↦ ψ₁.comp z g m) ho).symm.trans ?_
  rw [← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (add_zero m) (add_zero 0) (add_zero m), h1, DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _)
    (Category.comp_id _) (Category.comp_id _) (zero_add m) (add_zero m) (add_zero m)]
theorem out_comp {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (h : (pairUnivClosed s'.F s'.cF).ClosedPairMapsTo g (pairUnivClosed s.F s.cF)) (μ : DerivedArrowOver g m (s'.mid K') (s.mid K)) :
    (s'.out K').comp (lo h μ : DerivedArrowOver g m (s'.ob K') (s.ob K)) g m = μ.comp (s.out K) g m :=
  out_comp_gen h μ (s'.out K') (out_spec s' K') (s.out K) (out_spec s K)
end LocalisedArrowCompatibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y W : SmallScheme₂}
theorem cut_lo (p : PieceCalculus Λ) {t' : ClosedPair Y} {g : Y ⟶ X} {t : ClosedPair X} (h : t'.ClosedPairMapsTo g t) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) (hK' : Bdd K') (hK : Bdd K) {e' : DerivedArrowOver (𝟙 Y) 0 ((TruncationPiece.cut t').ob K') (LocalisedObject t' K')}
    (he' : ((TruncationPiece.cut t').res K').comp e' (TruncationPiece.cut t').Y.ι 0 = DerivedArrowOver.cartesianArrow _ _)
    {e : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.cut t).ob K) (LocalisedObject t K)} (hc : e.IsCartesianOfDegree)
    (he : ((TruncationPiece.cut t).res K).comp e (TruncationPiece.cut t).Y.ι 0 = DerivedArrowOver.cartesianArrow _ _) :
    (TruncationPiece.lo (TruncationPiece.cut t') (TruncationPiece.cut t) φ).comp e g m = e'.comp (lo h φ) g m := by
  obtain ⟨ψ, hψ⟩ := (hc.bij g g (Category.comp_id _) m m (add_zero m) _).2 (e'.comp (lo h φ) g m)
  simp only at hψ
  have hle : (TruncationPiece.cut t').TruncationPieceLeOver g (TruncationPiece.cut t) := fun y => ⟨fun a => a.elim, fun _ _ => ⟨trivial, fun a => h.1 a, fun a => h.2 a⟩⟩
  rw [← (p.isLo φ hle hK' hK ψ).1 ?_, hψ]
  intro V v' v _ hv h₁ a' a E' E
  refine LocalisedArrowCompatibility.hm_comp_right_cancel hc (Category.comp_id _) (add_zero m) ?_
  rw [DerivedArrowOver.comp_assoc (a'.comp _ _ 0) ψ e hv.symm (Category.comp_id _) (Category.comp_id _) (zero_add m) (add_zero m) (add_zero m),
    hψ, ← DerivedArrowOver.comp_assoc (a'.comp _ _ 0) e' (lo h φ) (Category.comp_id _) (Category.id_comp _) hv.symm (add_zero 0) (zero_add m)
      (zero_add m),
    DerivedArrowOver.comp_assoc a' _ e' rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), he',
    DerivedArrowOver.comp_assoc a _ e rfl (Category.comp_id _) (Category.comp_id _) (add_zero m) (add_zero 0) (add_zero m), he]
  exact (congrArg (fun z => z.comp (lo h φ) _ m hv.symm (zero_add m)) E').trans
    ((LocalisedArrowCompatibility.lo_comp' _ hv.symm _ h h₁ (zero_add m) _ φ).trans E.symm)
namespace PieceRestrictionComparison
def IsIsoAfterPullback {A B : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 A B) (x : W ⟶ X) : Prop := ((DerivedArrowOver.cartesianArrow x A).comp α x 0).IsCartesianOfDegree
variable {A B C : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 A B} {β : DerivedArrowOver (𝟙 X) 0 B C} {x : W ⟶ X}
theorem cartesianAlong_of_comp_cartesian {A' : D Λ W} (a : DerivedArrowOver x 0 A' A) (ha : a.IsCartesianOfDegree) (h : (a.comp α x 0).IsCartesianOfDegree) : IsIsoAfterPullback α x := by
  obtain ⟨b, hb⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x A).bij (𝟙 _) x (Category.id_comp _) 0 0 (add_zero 0) _).2 a
  simp only at hb
  have hbc : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hb]; exact ha) (DerivedArrowOver.cart_isCartesianOfDegree x A)
  refine res_of_comp_left hbc ?_
  rw [← DerivedArrowOver.comp_assoc b (DerivedArrowOver.cartesianArrow x A) α (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), hb]
  exact h
theorem cartesianAlong_comp_iff (h : IsIsoAfterPullback β x) : IsIsoAfterPullback α x ↔ IsIsoAfterPullback (α.comp β (𝟙 X) 0) x := by
  unfold IsIsoAfterPullback
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x A) α β (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0)]
  exact res_comp_iff h _
theorem cartesianAlong_right_of_comp (h : IsIsoAfterPullback α x) (h' : IsIsoAfterPullback (α.comp β (𝟙 X) 0) x) : IsIsoAfterPullback β x := by
  refine cartesianAlong_of_comp_cartesian _ h ?_
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x A) α β (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0)]
  exact h'
theorem cp_of_isCartesian (h : α.IsCartesianOfDegree) (x : W ⟶ X) : IsIsoAfterPullback α x := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) h _ _
theorem isZero_stalk_cutObject (t : ClosedPair X) (K : D Λ X) (y : GPt X) (h : y.pt ∉ t.T ∨ y.pt ∈ t.T') : IsZero ((derivedEtalePullback Λ y.x).obj (LocalisedObject t K)) := by
  by_cases h' : y.pt ∈ t.T'
  · exact (lc t K).hι.1 y h'
  · exact EtaleDuality.StalkVanishingContraction.up_zero ((lc t K).hι.2 y h') ((lc t K).hρ.1 y (h.resolve_right h'))
theorem cut_arrow_cartesian_of_stalks (t : ClosedPair X) (h : t.ClosedPairMapsTo (𝟙 X) t) {K' K : D Λ X} (η : DerivedArrowOver (𝟙 X) 0 K' K)
    (H : ∀ y : GPt X, y.pt ∈ t.T → y.pt ∉ t.T' → IsIsoAfterPullback η y.x) : (lo h η).IsCartesianOfDegree := by
  obtain ⟨ψ₁, e₁, e₂⟩ := lo_spec h η
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun y _ => ?_
  have key : IsIsoAfterPullback (lo h η) y.x := by
    by_cases hy : y.pt ∈ t.T ∧ y.pt ∉ t.T'
    · have c₁ : IsIsoAfterPullback ψ₁ y.x := (cartesianAlong_comp_iff (show IsIsoAfterPullback (lc t K).ρ y.x from (lc t K).hρ.2 y hy.1)).2
        (e₁ ▸ (cartesianAlong_comp_iff (H y hy.1 hy.2)).1 (show IsIsoAfterPullback (lc t K').ρ y.x from (lc t K').hρ.2 y hy.1))
      exact cartesianAlong_right_of_comp (show IsIsoAfterPullback (lc t K').ι y.x from (lc t K').hι.2 y hy.2)
        (e₂ ▸ (cartesianAlong_comp_iff (show IsIsoAfterPullback (lc t K).ι y.x from (lc t K).hι.2 y hy.2)).1 c₁)
    · have : y.pt ∉ t.T ∨ y.pt ∈ t.T' := by tauto
      exact res_isCartesianOfDegree_of_isZero _ (isZero_stalk_cutObject t K' y this) (isZero_stalk_cutObject t K y this)
  have e : ∀ (w : Sp y.Ω ⟶ X) (hw : y.x = w) (h₁ : y.x ≫ 𝟙 X = w),
      ((DerivedArrowOver.cartesianArrow y.x _).comp (lo h η) w 0 h₁).IsCartesianOfDegree := by
    rintro _ rfl _; exact key
  exact e _ (Category.comp_id _).symm rfl
theorem ex_res (t : ClosedPair X) (ht : t.T' = ∅) (K : D Λ X) :
    ∃ r : DerivedArrowOver (𝟙 X) 0 (LocalisedObject t K) K, IsRes t.T r ∧ (lc t K).ι.IsCartesianOfDegree ∧ (lc t K).ι.comp r (𝟙 X) 0 = (lc t K).ρ := by
  have hc : (lc (Λ := Λ) t K).ι.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun y _ => by
    have := (lc t K).hι.2 y (by rw [ht]; exact fun a => a)
    exact this
  obtain ⟨d, hd, h₁, -⟩ := hc.exists_inv 0 (add_zero 0)
  have e : (lc t K).ι.comp (d.comp (lc t K).ρ (𝟙 X) 0) (𝟙 X) 0 = (lc t K).ρ := by
    rw [← DerivedArrowOver.comp_assoc _ d _ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), h₁, DerivedArrowOver.id_comp]
  exact ⟨_, ⟨fun y hy => isZero_stalk_cutObject t K y (Or.inl hy), fun y hy =>
    (cartesianAlong_comp_iff (show IsIsoAfterPullback (lc t K).ρ y.x from (lc t K).hρ.2 y hy)).1 (cp_of_isCartesian hd _)⟩, hc, e⟩
end PieceRestrictionComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace UniversalPieceEquiv
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem pre_all (g : Y ⟶ X) : (TruncationPiece.all X).pre g = TruncationPiece.all Y := by
  unfold TruncationPiece.pre TruncationPiece.all ClosedPair.pre ClosedPair.univ
  congr 1
theorem le_univ (g : Y ⟶ X) : (ClosedPair.univ Y).ClosedPairMapsTo g (ClosedPair.univ X) := ⟨fun _ _ => trivial, fun _ h => h⟩
def ec (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.cut (ClosedPair.univ X)).ob K) (LocalisedObject (ClosedPair.univ X) K) :=
  (p.cut (ClosedPair.univ X) hK).choose
theorem fullCut_piece_arrow_spec (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) : (ec p hK).IsCartesianOfDegree ∧
    ((TruncationPiece.cut (ClosedPair.univ X)).res K).comp (ec p hK) (TruncationPiece.cut (ClosedPair.univ X)).Y.ι 0 = DerivedArrowOver.cartesianArrow _ _ :=
  (p.cut (ClosedPair.univ X) hK).choose_spec
def rr (K : D Λ X) : DerivedArrowOver (𝟙 X) 0 (LocalisedObject (ClosedPair.univ X) K) K := (PieceRestrictionComparison.ex_res (ClosedPair.univ X) rfl K).choose
theorem fullCut_restriction_spec (K : D Λ X) : IsRes (ClosedPair.univ X).T (rr K) ∧ (lc (ClosedPair.univ X) K).ι.IsCartesianOfDegree ∧
    (lc (ClosedPair.univ X) K).ι.comp (rr K) (𝟙 X) 0 = (lc (ClosedPair.univ X) K).ρ :=
  (PieceRestrictionComparison.ex_res (ClosedPair.univ X) rfl K).choose_spec
theorem isCartesian_rr (K : D Λ X) : (rr (Λ := Λ) K).IsCartesianOfDegree := LocalisedArrowCompatibility.res_univ_isCartesianOfDegree (fullCut_restriction_spec K).1
theorem fullCut_restriction_naturality {g : Y ⟶ X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) :
    (lo (le_univ g) φ).comp (rr K) g m = (rr K').comp φ g m := by
  obtain ⟨ψ₁, e₁, e₂⟩ := lo_spec (le_univ g) φ
  obtain ⟨-, hc', hι'⟩ := fullCut_restriction_spec (Λ := Λ) K'
  obtain ⟨-, -, hι⟩ := fullCut_restriction_spec (Λ := Λ) K
  refine LocalisedArrowCompatibility.cartesian_comp_left_cancel hc' ?_
  have A1 := DerivedArrowOver.comp_assoc (lc (ClosedPair.univ Y) K').ι (lo (le_univ g) φ) (rr K) (Category.id_comp g) (Category.comp_id g)
    (Category.comp_id g) (zero_add m) (add_zero m) (add_zero m)
  have A2 := DerivedArrowOver.comp_assoc ψ₁ (lc (ClosedPair.univ X) K).ι (rr K) (Category.comp_id g) (Category.comp_id (𝟙 X))
    (Category.comp_id g) (add_zero m) (add_zero 0) (add_zero m)
  have A3 := DerivedArrowOver.comp_assoc (lc (ClosedPair.univ Y) K').ι (rr K') φ (Category.comp_id (𝟙 Y)) (Category.id_comp g)
    (Category.id_comp g) (add_zero 0) (zero_add m) (zero_add m)
  exact A1.symm.trans ((congrArg (fun z => z.comp (rr K) g m) e₂).trans (A2.trans
    ((congrArg (fun z => ψ₁.comp z g m) hι).trans (e₁.trans
      ((congrArg (fun z => z.comp φ g m) hι').symm.trans A3)))))
def eps (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.all X).ob K) K :=
  (ec p hK).comp (rr K) (𝟙 X) 0
theorem isCartesian_eps (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) : (eps p hK).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.comp (fullCut_piece_arrow_spec p hK).1 (isCartesian_rr K) (Category.comp_id _) (add_zero 0)
theorem eps_nat (p : PieceCalculus Λ) {g : Y ⟶ X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (hK' : Bdd K')
    (hK : Bdd K) : (TruncationPiece.lo (TruncationPiece.all Y) (TruncationPiece.all X) φ).comp (eps p hK) g m = (eps p hK').comp φ g m := by
  have c := cut_lo p (le_univ g) φ hK' hK (fullCut_piece_arrow_spec p hK').2 (fullCut_piece_arrow_spec p hK).1 (fullCut_piece_arrow_spec p hK).2
  have B1 := DerivedArrowOver.comp_assoc (TruncationPiece.lo (TruncationPiece.all Y) (TruncationPiece.all X) φ) (ec p hK) (rr K) (Category.comp_id g)
    (Category.comp_id (𝟙 X)) (Category.comp_id g) (add_zero m) (add_zero 0) (add_zero m)
  have B2 := DerivedArrowOver.comp_assoc (ec p hK') (lo (le_univ g) φ) (rr K) (Category.id_comp g) (Category.comp_id g)
    (Category.comp_id g) (zero_add m) (add_zero m) (add_zero m)
  have B3 := DerivedArrowOver.comp_assoc (ec p hK') (rr K') φ (Category.comp_id (𝟙 Y)) (Category.id_comp g) (Category.id_comp g)
    (add_zero 0) (zero_add m) (zero_add m)
  exact B1.symm.trans ((congrArg (fun z => z.comp (rr K) g m) c).trans (B2.trans
    ((congrArg (fun z => (ec p hK').comp z g m) (fullCut_restriction_naturality φ)).trans B3.symm)))
theorem act_nat (p : PieceCalculus Λ) {g : Y ⟶ X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (hK' : Bdd K')
    (hK : Bdd K) {b k : ℤ} (hk : m + b = k) (c : EtaleHypercohomology K b) :
    (TruncationPiece.lo (TruncationPiece.all Y) (TruncationPiece.all X) φ).act ((eps p hK).act c b) k = (eps p hK').act (φ.act c k) k := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id g) (zero_add b) hk (add_zero m), eps_nat p φ hK' hK,
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp g) hk (zero_add k) (zero_add m)]
def eqv (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) (b : ℤ) : EtaleHypercohomology K b ≃ₗ[Λ] EtaleHypercohomology ((TruncationPiece.all X).ob K) b :=
  LinearEquiv.ofBijective ((eps p hK).actLinearMap b b) ((isCartesian_eps p hK).isPush.acyc b b (zero_add b))
theorem eqv_apply (p : PieceCalculus Λ) {K : D Λ X} (hK : Bdd K) (b : ℤ) (c : EtaleHypercohomology K b) :
    eqv p hK b c = (eps p hK).act c b := rfl
end UniversalPieceEquiv
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open MiddleDegreeVanishing IntegralModel₂ PieceRestrictionComparison
variable {Λ : Type} [CommRing Λ] {l : ℕ}
namespace SpecialFibreClosedSubscheme
theorem acyc {X : SmallScheme₂} {A B : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 A B} (h : α.IsCartesianOfDegree) (b : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology B b => α.act c b := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 h).acyc b b (zero_add b)
theorem aa {X Y : SmallScheme₂} {f : X ⟶ Y} {A : D Λ X} {B C : D Λ Y} (α : DerivedArrowOver f 0 A B) (β : DerivedArrowOver (𝟙 Y) 0 B C) (b : ℤ) (c : EtaleHypercohomology C b) :
    α.act (β.act c b) b = (α.comp β f 0).act c b :=
  DerivedArrowOver.act_act α β c (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0)
theorem k_abs {X : SmallScheme₂} {P J P' J' K : D Λ X} {ι' : DerivedArrowOver (𝟙 X) 0 P' J'} {ι : DerivedArrowOver (𝟙 X) 0 P J} {ψ : DerivedArrowOver (𝟙 X) 0 J' J}
    {ψ₁ : DerivedArrowOver (𝟙 X) 0 P' P} {r : DerivedArrowOver (𝟙 X) 0 J K} {r' : DerivedArrowOver (𝟙 X) 0 J' K} {ρ : DerivedArrowOver (𝟙 X) 0 P K} {ρ' : DerivedArrowOver (𝟙 X) 0 P' K}
    (ic' : ι'.IsCartesianOfDegree) (e₁ : ψ₁.comp ρ (𝟙 X) 0 = ρ'.comp (DerivedArrowOver.id K) (𝟙 X) 0) (e₂ : ι'.comp ψ (𝟙 X) 0 = ψ₁.comp ι (𝟙 X) 0)
    (er : ι.comp r (𝟙 X) 0 = ρ) (er' : ι'.comp r' (𝟙 X) 0 = ρ') : ψ.comp r (𝟙 X) 0 = r' := by
  refine LocalisedArrowCompatibility.cartesian_comp_left_cancel ic' ?_
  rw [← DerivedArrowOver.comp_assoc _ _ r (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
    (add_zero 0), e₂, DerivedArrowOver.comp_assoc ψ₁ _ r (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0), er, e₁, DerivedArrowOver.comp_id, er']
theorem sub_pull {X Z : SmallScheme₂} (i : Z ⟶ X) {T : Set X} {P J : D Λ X} {ι₀ : DerivedArrowOver (𝟙 X) 0 P J} (h : IsSub T ι₀) {P' : D Λ Z}
    {φ : DerivedArrowOver i 0 P' P} (φc : φ.IsCartesianOfDegree) : ∃ ι : DerivedArrowOver (𝟙 Z) 0 P' ((derivedEtalePullback Λ i).obj J), IsSub (i ⁻¹' T) ι := by
  obtain ⟨ι, hι⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree i J).bij (𝟙 _) i (Category.id_comp _) 0 0 (add_zero 0) _).2 (φ.comp ι₀ i 0)
  simp only at hι
  refine ⟨ι, VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) h.1, fun y hy => ?_⟩
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.cartesianArrow i J) (fg := y.x ≫ i) (k := 0) rfl (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x _) ι _ (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (add_zero 0) (add_zero 0),
    hι, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y.x _) φ _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0)]
  exact (res_comp_iff (h.2 (y.map i) hy) _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) φc _ _)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem exists_specialFibre_closedImmersion (hf : ¬ IsField O) (A : IntegralModel₂ O K) : ∃ (As : SmallScheme₂) (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O)),
    IsPullback i fs A.f (specMapOfRingHom₂ (residue O)) ∧ IsClosedImmersion i ∧ Set.range i = A.sp := by
  have hc : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
  refine ⟨_, pullback.fst A.f (specMapOfRingHom₂ (residue O)), pullback.snd _ _, .of_hasPullback _ _, inferInstance, ?_⟩
  have hT := (inferInstance : Trait O K)
  have := hT.dom
  have := hT.fr
  have e : Set.range A.g = A.f ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
    rw [← Scheme.Pullback.range_fst]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨A.sq.isoPullback.hom w, by rw [← Scheme.Hom.comp_apply, A.sq.isoPullback_hom_fst]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨A.sq.isoPullback.inv w, by rw [← Scheme.Hom.comp_apply, A.sq.isoPullback_inv_fst]⟩
  rw [Scheme.Pullback.range_fst, IntegralModel₂.sp, e, ← Set.preimage_compl]
  congr 1
  have hb : (⊥ : Ideal O) ≠ maximalIdeal O := fun h => hf (isField_iff_maximalIdeal_eq.2 h.symm)
  have k₁ : ∀ q : PrimeSpectrum (ResidueField O), (specMapOfRingHom₂ (residue O) q).asIdeal = maximalIdeal O := fun q => by
    obtain rfl : q = closedPoint _ := Subsingleton.elim _ _
    exact congrArg PrimeSpectrum.asIdeal (comap_closedPoint (residue O))
  have k₂ : ∀ q : PrimeSpectrum K, (specMapOfRingHom₂ (algebraMap O K) q).asIdeal = ⊥ := fun q => by
    have : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.2.ne_top
    show q.asIdeal.comap (algebraMap O K) = ⊥
    rw [this]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
  ext q
  constructor
  · rintro ⟨a, rfl⟩ ⟨b, hb'⟩
    exact hb ((k₂ b).symm.trans ((congrArg PrimeSpectrum.asIdeal hb').trans (k₁ a)))
  · intro h
    rcases hT.two q.asIdeal q.2 with h₀ | h₀
    · exact absurd ⟨closedPoint K, PrimeSpectrum.ext ((k₂ _).trans h₀.symm)⟩ h
    · exact ⟨closedPoint _, PrimeSpectrum.ext ((k₁ _).trans h₀.symm)⟩
end SpecialFibreClosedSubscheme
open SpecialFibreClosedSubscheme
theorem opGen2 (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (v : TrVal) : ForallTraits l fun O K _ _ _ _ =>
    ∀ (A : IntegralModel₂ O K) [Smooth A.f], SpecialFibreRestrictionInjective Λ A → ∀ b, Function.Injective (dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b) := by
  intro O K _ _ _ _ _ hl hL A _ hS b
  obtain ⟨h₁, -, h₃, -⟩ := a O K hl hL
  obtain ⟨-, -, hge, hp, -⟩ := h₁ A
  have hb : Bdd (A.Ψ Λ) := ⟨0, hge⟩
  obtain ⟨η, hη⟩ := (hp 0 0 (add_zero 0) _).2 (DerivedArrowOver.u A.g)
  have hηc : η.IsCartesianOfDegree := by
    have : Smooth (𝟙 A.M ≫ A.f) := by rw [Category.id_comp]; infer_instance
    have c : IsIsoAfterPullback η (𝟙 A.M) := h₃ A (𝟙 _) η hη
    have := (res_comp_iff c (DerivedArrowOver.id _)).1 (DerivedArrowOver.id_isCartesianOfDegree _)
    rwa [DerivedArrowOver.id_comp] at this
  obtain ⟨As, i, fs, sq, _, hi⟩ := exists_specialFibre_closedImmersion (v O K hL).2 A
  obtain ⟨e, ec, he⟩ := p.cut (ClosedPair.univ A.M) hb
  obtain ⟨e', ec', he'⟩ := p.cut (spP A) hb
  obtain ⟨r, hr, -, er⟩ := ex_res (ClosedPair.univ A.M) rfl (A.Ψ Λ)
  obtain ⟨r', hr', ic', er'⟩ := ex_res (spP A) rfl (A.Ψ Λ)
  have hle : (spP A).ClosedPairMapsTo (𝟙 A.M) (ClosedPair.univ A.M) := ⟨fun _ _ => trivial, fun _ h => h.elim⟩
  have k := cut_lo p hle (DerivedArrowOver.id (A.Ψ Λ)) hb hb he' ec he
  have k' : (lo hle (DerivedArrowOver.id (A.Ψ Λ))).comp r (𝟙 _) 0 = r' := by
    obtain ⟨ψ₁, e₁, e₂⟩ := lo_spec hle (DerivedArrowOver.id (A.Ψ Λ))
    exact k_abs ic' e₁ e₂ er er'
  have hR : IsRes (Set.range i) (r'.comp η (𝟙 _) 0) := by
    rw [hi]
    exact ⟨hr'.1, fun y hy => (cartesianAlong_comp_iff (cp_of_isCartesian hηc y.x)).1 (hr'.2 y hy)⟩
  obtain ⟨φ, -, -, hφ⟩ := hR.exists_push i (DerivedArrowOver.cst_isCartesianOfDegree (f := i) (ModuleCat.of Λ Λ))
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨x₁, rfl⟩ := (acyc ec b).2 x
  obtain ⟨x₂, rfl⟩ := (acyc (LocalisedArrowCompatibility.res_univ_isCartesianOfDegree hr) b).2 x₁
  obtain ⟨y, rfl⟩ := (acyc hηc b).2 x₂
  have hx' : (TruncationPiece.lo (TruncationPiece.cut (spP A)) (TruncationPiece.cut (ClosedPair.univ A.M)) (DerivedArrowOver.id (A.Ψ Λ))).act (e.act (r.act (η.act y b) b) b) b = 0 := hx
  rw [aa, k, ← aa, aa (lo hle _), k', aa r'] at hx'
  have z : (r'.comp η (𝟙 _) 0).act y b = 0 := (acyc ec' b).1 (hx'.trans (e'.actLinearMap b b (zero_add b)).map_zero.symm)
  have y0 : y = 0 := hS i fs sq b (by
    rw [map_zero]
    show (DerivedArrowOver.u i).act y b = 0
    rw [show DerivedArrowOver.u i = _ from hφ.symm, ← aa, z]
    exact (φ.actLinearMap b b (zero_add b)).map_zero)
  subst y0
  show e.actLinearMap b b (zero_add b) (r.actLinearMap b b (zero_add b) (η.actLinearMap b b (zero_add b) 0)) = 0
  rw [map_zero, map_zero, map_zero]
theorem opGen3 (p : PieceCalculus Λ) (a : ModelBasicProperties Λ l) (v : TrVal) : ForallTraits l fun O K _ _ _ _ =>
    ∀ (A : IntegralModel₂ O K) (n : ℕ) (s : TruncationPiece A.M) [Smooth (s.Y.ι ≫ A.f)], A.spᶜ ⊆ s.Y → s.F = (s.Y : Set A.M)ᶜ → s.t = spP A →
    ExtensionByZeroVanishingBelow Λ n A s.Y → ∀ b : ℤ, b < n → Subsingleton (HS Λ A s b) := by
  intro O K _ _ _ _ _ hl hL A n s _ _ hF ht hE b hbn
  obtain ⟨h₁, -, h₃, -⟩ := a O K hl hL
  obtain ⟨-, -, hge, hp, -⟩ := h₁ A
  have hb : Bdd (A.Ψ Λ) := ⟨0, hge⟩
  obtain ⟨η, hη⟩ := (hp 0 0 (add_zero 0) _).2 (DerivedArrowOver.u A.g)
  have c : IsIsoAfterPullback η s.Y.ι := h₃ A s.Y.ι η hη
  obtain ⟨As, i, fs, sq, _, hi⟩ := exists_specialFibre_closedImmersion (v O K hL).2 A
  let t : ClosedPair A.M := ⟨s.t.T, s.t.T' ∪ s.F, s.t.cT, s.t.cT'.union s.cF⟩
  have tT : t.T = Set.range i := by rw [hi]; exact congrArg ClosedPair.T ht
  have tT' : t.T' = (s.Y : Set A.M)ᶜ := by
    show s.t.T' ∪ s.F = _
    rw [ht, hF]; exact Set.empty_union _
  obtain ⟨-, c₁⟩ := p.isoF s t hb (by rw [hF, compl_compl]) rfl rfl
  obtain ⟨e, ec, -⟩ := p.cut t hb
  have hle : t.ClosedPairMapsTo (𝟙 A.M) t := ⟨fun _ h => h, fun _ h => h⟩
  have c₂ : (lo hle η).IsCartesianOfDegree := cut_arrow_cartesian_of_stalks t hle η fun y _ hy => by
    rw [tT', Set.notMem_compl_iff] at hy
    have hr : Set.range y.x ⊆ Set.range s.Y.ι := by
      rintro _ ⟨q, rfl⟩
      obtain rfl : q = closedPoint y.Ω := Subsingleton.elim _ _
      rw [Scheme.Opens.range_ι]; exact hy
    have w := IsOpenImmersion.lift_fac s.Y.ι y.x hr
    refine cartesianAlong_of_comp_cartesian ((DerivedArrowOver.cartesianArrow (IsOpenImmersion.lift s.Y.ι y.x hr) _).comp (DerivedArrowOver.cartesianArrow s.Y.ι (A.Ψ Λ)) y.x 0 w)
      (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) ?_
    rw [DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow s.Y.ι (A.Ψ Λ)) η w (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) c _ _
  have hR : IsRes (Set.range i) (lc (Λ := Λ) t (done Λ A.M)).ρ := tT ▸ (lc t _).hρ
  obtain ⟨φ, -, φc, -⟩ := hR.exists_push i (DerivedArrowOver.cst_isCartesianOfDegree (f := i) (ModuleCat.of Λ Λ))
  have hP : (DerivedArrowOver.cartesianArrow i (LocalisedObject t (done Λ A.M))).IsPush :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).isPush_closed fun y hy => isZero_stalk_cutObject t _ y (Or.inl (tT ▸ hy))
  obtain ⟨ι, hs⟩ := sub_pull i (show IsSub (s.Y : Set A.M)ᶜ (lc (Λ := Λ) t (done Λ A.M)).ι from tT' ▸ (lc t _).hι) φc
  have s₁ : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ i).obj (LocalisedObject t (done Λ A.M))) b) := hE i fs sq ι hs b hbn
  have s₂ := (hP.acyc b b (zero_add b)).1.subsingleton
  have s₃ := (acyc c₂ b).2.subsingleton
  have s₄ := (acyc ec b).2.subsingleton
  exact (acyc c₁ b).1.subsingleton
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowCriterion
open MiddleDegreeVanishing LocalisedArrowCompatibility
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def IsCompatibleCutArrowOnOpens {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (gY : (s'.Y : SmallScheme₂) ⟶ s.Y) (φY : DerivedArrowOver gY m (s'.inn K') (s.inn K)) : Prop :=
  ∀ ⦃V : SmallScheme₂⦄ (v' : V ⟶ s'.Y) (v : V ⟶ s.Y) (_ : IsOpenImmersion v') (e : v' ≫ gY = v)
    (hv : v ≫ s.Y.ι = (v' ≫ s'.Y.ι) ≫ g) (h : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo (v ≫ s.Y.ι) s.t)
    (a' : DerivedArrowOver v' 0 (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s'.inn K'))
    (a : DerivedArrowOver v m (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s.inn K)),
    a'.comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) (v' ≫ s'.Y.ι) 0 =
      lo (s' := s'.t.pre (v' ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K') →
    a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (v ≫ s.Y.ι) m =
      lo h ((DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K').comp φ (v ≫ s.Y.ι) m hv.symm) →
    a'.comp φY v m e = a
theorem crit {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (gY : (s'.Y : SmallScheme₂) ⟶ s.Y) (hgY : gY ≫ s.Y.ι = s'.Y.ι ≫ g)
    (φY : DerivedArrowOver gY m (s'.inn K') (s.inn K)) (μ : DerivedArrowOver g m (s'.mid K') (s.mid K))
    (hμ : (derivedPushArrow s'.Y.ι (s'.inn K')).comp μ (s'.Y.ι ≫ g) m = φY.comp (derivedPushArrow s.Y.ι (s.inn K)) (s'.Y.ι ≫ g) m hgY)
    (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) (hψ : (s'.out K').comp ψ g m = μ.comp (s.out K) g m)
    (hP : IsCompatibleCutArrowOnOpens φ gY φY) : TruncationPiece.IsLo φ ψ := by
  intro V v' v _ hv h a' a ha' ha
  have e : v' ≫ gY = v := (cancel_mono s.Y.ι).1 (by rw [Category.assoc, hgY, hv, Category.assoc])
  have key : (s'.res K').comp ψ (s'.Y.ι ≫ g) m = φY.comp (s.res K) (s'.Y.ι ≫ g) m hgY := by
    have e1 := DerivedArrowOver.comp_assoc (derivedPushArrow s'.Y.ι (s'.inn K')) (s'.out K') ψ (Category.comp_id _) (Category.id_comp g)
      (rfl : s'.Y.ι ≫ g = _) (add_zero 0) (zero_add m) (zero_add m)
    have e2 := congrArg (fun z ↦ (derivedPushArrow s'.Y.ι (s'.inn K')).comp z (s'.Y.ι ≫ g) m) hψ
    have e3 := DerivedArrowOver.comp_assoc (derivedPushArrow s'.Y.ι (s'.inn K')) μ (s.out K) rfl (Category.comp_id g) (Category.comp_id _)
      (zero_add m) (add_zero m) (add_zero m)
    have e4 := congrArg (fun z ↦ z.comp (s.out K) (s'.Y.ι ≫ g) m) hμ
    have e5 := DerivedArrowOver.comp_assoc φY (derivedPushArrow s.Y.ι (s.inn K)) (s.out K) hgY (Category.comp_id _) (Category.comp_id _)
      (add_zero m) (add_zero 0) (add_zero m)
    exact e1.trans (e2.trans (e3.symm.trans (e4.trans e5)))
  have hv' : v' ≫ s'.Y.ι ≫ g = v ≫ s.Y.ι := by rw [hv, Category.assoc]
  have f1 := DerivedArrowOver.comp_assoc a' (s'.res K') ψ rfl rfl hv.symm (add_zero 0) (zero_add m) (zero_add m)
  have f2 := congrArg (fun z ↦ a'.comp z (v ≫ s.Y.ι) m hv') key
  have f3 := DerivedArrowOver.comp_assoc a' φY (s.res K) e hgY rfl (zero_add m) (add_zero m) (add_zero m)
  have f4 := congrArg (fun z ↦ z.comp (s.res K) (v ≫ s.Y.ι) m) (hP v' v inferInstance e hv h a' a ha' ha)
  exact f1.trans (f2.trans (f3.symm.trans f4))
theorem isCompatibleCutArrowOnOpens_of_le {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (gY : (s'.Y : SmallScheme₂) ⟶ s.Y) (hgY : gY ≫ s.Y.ι = s'.Y.ι ≫ g) (ht : s'.t.ClosedPairMapsTo g s.t)
    (φY : DerivedArrowOver gY m (s'.inn K') (s.inn K))
    (hY : φY.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (s'.Y.ι ≫ g) m hgY =
      (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')).comp (lo ht φ) (s'.Y.ι ≫ g) m) : IsCompatibleCutArrowOnOpens φ gY φY := by
  intro V v' v _ e hv h a' a ha' ha
  have hc : DerivedArrowOver.IsCartesianOfDegree (K := s.inn K) (L := LocalisedObject s.t K) (f := s.Y.ι) (n := 0) (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) :=
    DerivedArrowOver.cart_isCartesianOfDegree _ _
  apply hm_comp_right_cancel hc (e := v) (ef := v ≫ s.Y.ι) rfl (add_zero m)
  erw [ha, DerivedArrowOver.comp_assoc _ _ _ e hgY rfl (zero_add m) (add_zero m) (add_zero m), hY,
    ← DerivedArrowOver.comp_assoc _ _ _ rfl rfl hv.symm (add_zero 0) (zero_add m) (zero_add m), ha']
  exact lo_comp' (v ≫ s.Y.ι) hv.symm _ ht h (zero_add m) _ _
end LocalisedArrowCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedPushforward
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowCriterion
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem le_pre (s : TruncationPiece X) (g : Y ⟶ X) : (s.pre g).TruncationPieceLeOver g s := fun _ ↦ ⟨fun h ↦ h, fun hy _ ↦ ⟨hy, fun h ↦ h, fun h ↦ h⟩⟩
theorem hF_pre (s : TruncationPiece X) (g : Y ⟶ X) : (pairUnivClosed (s.pre g).F (s.pre g).cF).ClosedPairMapsTo g (pairUnivClosed s.F s.cF) :=
  ⟨fun _ _ ↦ trivial, subset_rfl⟩
theorem ht_pre (s : TruncationPiece X) (g : Y ⟶ X) : (s.pre g).t.ClosedPairMapsTo g s.t := ⟨subset_rfl, subset_rfl⟩
theorem lo_eq (b : PieceMapLinearity Λ) (s : TruncationPiece X) {g : Y ⟶ X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (hK' : Bdd K') (hK : Bdd K) (φY : DerivedArrowOver (g ∣_ s.Y) m ((s.pre g).inn K') (s.inn K))
    (hY : φY.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) ((s.pre g).Y.ι ≫ g) m (morphismRestrict_ι g s.Y) =
      (DerivedArrowOver.cartesianArrow (s.pre g).Y.ι (LocalisedObject (s.pre g).t K')).comp (lo (ht_pre s g) φ) ((s.pre g).Y.ι ≫ g) m)
    (μ : DerivedArrowOver g m ((s.pre g).mid K') (s.mid K))
    (hμ : (derivedPushArrow (s.pre g).Y.ι ((s.pre g).inn K')).comp μ ((s.pre g).Y.ι ≫ g) m =
      φY.comp (derivedPushArrow s.Y.ι (s.inn K)) ((s.pre g).Y.ι ≫ g) m (morphismRestrict_ι g s.Y)) :
    TruncationPiece.lo (s.pre g) s φ = lo (hF_pre s g) μ := by
  have hc : IsCompatibleCutArrowOnOpens (s' := s.pre g) (s := s) φ (g ∣_ s.Y) φY :=
    isCompatibleCutArrowOnOpens_of_le (s' := s.pre g) (s := s) φ (g ∣_ s.Y) (morphismRestrict_ι g s.Y) (ht_pre s g) φY hY
  have ho := out_comp (s' := s.pre g) (s := s) (K' := K') (K := K) (hF_pre s g) μ
  have hl : TruncationPiece.IsLo (s' := s.pre g) (s := s) φ (lo (hF_pre s g) μ) :=
    crit (s' := s.pre g) (s := s) φ (g ∣_ s.Y) (morphismRestrict_ι g s.Y) φY μ hμ _ ho hc
  exact ((b.isLo φ (le_pre s g) hK' hK _).1 hl).symm
theorem push_lo (b : PieceMapLinearity Λ) {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) (hg : UniversalPushforwardBaseChange Λ g) (hK' : Bdd K') (hφ : φ.IsPush) : (TruncationPiece.lo (s.pre g) s φ).IsPush := by
  have hK := hφ.bdd hK'
  have pt : (lo (ht_pre s g) φ).IsPush := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.2.1 s.t φ hg hK' hφ
  have sq : IsPullback (s.pre g).Y.ι (g ∣_ s.Y) g s.Y.ι := (isPullback_morphismRestrict g s.Y).flip
  obtain ⟨φY, hbc⟩ := exists_isBC sq (lo (ht_pre s g) φ) (DerivedArrowOver.cartesianArrow (s.pre g).Y.ι (LocalisedObject (s.pre g).t K'))
    (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pY : φY.IsPush := baseChangeAlong_etale g s.Y.ι φY _ _ _ hbc (bounded_cutObject _ hK') pt
  have pr' := derivedPushArrow_push (s.pre g).Y.ι (bounded_piece_inner (s.pre g) hK')
  have pr := derivedPushArrow_push s.Y.ι (bounded_piece_inner s hK)
  obtain ⟨μ, hμ⟩ := (pr'.bij g ((s.pre g).Y.ι ≫ g) rfl m m (zero_add m) (s.mid K)).2
    (φY.comp (derivedPushArrow s.Y.ι (s.inn K)) ((s.pre g).Y.ι ≫ g) m (morphismRestrict_ι g s.Y))
  have pμ : μ.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp rfl (zero_add m) ?_ pr'
    exact (congrArg DerivedArrowOver.IsPush hμ).mpr (pY.comp pr (morphismRestrict_ι g s.Y) (add_zero m))
  rw [lo_eq b s φ hK' hK φY hbc.w μ hμ]
  exact (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.2.1 (pairUnivClosed s.F s.cF) μ hg (bdd_mid _ hK') pμ
end LocalisedPushforward
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedCartesian
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowCriterion LocalisedPushforward
variable {Λ : Type} [CommRing Λ]
theorem isCartesian_lo_pre_of_bounded (b : PieceMapLinearity Λ) {X Y : SmallScheme₂} {g : Y ⟶ X} [Etale g] (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X}
    (φ : DerivedArrowOver g m K' K) (hK : Bdd K) (hφ : φ.IsCartesianOfDegree) : (TruncationPiece.lo (s.pre g) s φ).IsCartesianOfDegree := by
  have hK' := hφ.bdd hK
  have ct : (lo (ht_pre s g) φ).IsCartesianOfDegree := (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 s.t φ hφ
  have sq : IsPullback (s.pre g).Y.ι (g ∣_ s.Y) g s.Y.ι := (isPullback_morphismRestrict g s.Y).flip
  obtain ⟨φY, hbc⟩ := exists_isBC sq (lo (ht_pre s g) φ) (DerivedArrowOver.cartesianArrow (s.pre g).Y.ι (LocalisedObject (s.pre g).t K'))
    (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have cY : φY.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp sq.w.symm (add_zero m) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree hbc.w).mpr ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ct rfl (zero_add m))
  have sq2 : IsPullback (g ∣_ s.Y) (s.pre g).Y.ι s.Y.ι g := isPullback_morphismRestrict g s.Y
  obtain ⟨φ', hbc2⟩ := exists_isBC sq2 (derivedPushArrow s.Y.ι (s.inn K)) (DerivedArrowOver.cartesianArrow (g ∣_ s.Y) (s.inn K))
    (DerivedArrowOver.cartesianArrow g (s.mid K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p' : φ'.IsPush := baseChangeAlong_etale s.Y.ι g φ' _ _ _ hbc2 (bounded_piece_inner s hK) (derivedPushArrow_push _ (bounded_piece_inner s hK))
  obtain ⟨c, hc⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (g ∣_ s.Y) (s.inn K)).bij (𝟙 _) (g ∣_ s.Y) (Category.id_comp _) m m
    (add_zero m) ((s.pre g).inn K')).2 φY
  have cc : c.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero m) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree hc).mpr cY
  have pr' := derivedPushArrow_push (s.pre g).Y.ι (bounded_piece_inner (s.pre g) hK')
  obtain ⟨μ₁, hμ₁⟩ := (pr'.bij (𝟙 Y) (s.pre g).Y.ι (Category.comp_id _) m m (zero_add m) _).2
    (c.comp φ' (s.pre g).Y.ι m (Category.id_comp _) (add_zero m))
  have pμ₁ : μ₁.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp (Category.comp_id _) (zero_add m) ?_ pr'
    exact (congrArg DerivedArrowOver.IsPush hμ₁).mpr (cc.isPush.comp p' (Category.id_comp _) (add_zero m))
  have cμ₁ : μ₁.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree μ₁).1 pμ₁
  have hμ : (derivedPushArrow (s.pre g).Y.ι ((s.pre g).inn K')).comp (μ₁.comp (DerivedArrowOver.cartesianArrow g (s.mid K)) g m) ((s.pre g).Y.ι ≫ g) m =
      φY.comp (derivedPushArrow s.Y.ι (s.inn K)) ((s.pre g).Y.ι ≫ g) m (morphismRestrict_ι g s.Y) := by
    have e1 := DerivedArrowOver.comp_assoc (derivedPushArrow (s.pre g).Y.ι ((s.pre g).inn K')) μ₁ (DerivedArrowOver.cartesianArrow g (s.mid K)) (Category.comp_id _)
      (Category.id_comp g) (rfl : (s.pre g).Y.ι ≫ g = _) (zero_add m) (add_zero m) (add_zero m)
    have e2 := congrArg (fun z ↦ z.comp (DerivedArrowOver.cartesianArrow g (s.mid K)) ((s.pre g).Y.ι ≫ g) m) hμ₁
    have e3 := DerivedArrowOver.comp_assoc c φ' (DerivedArrowOver.cartesianArrow g (s.mid K)) (Category.id_comp _) sq2.w.symm rfl (add_zero m) (add_zero 0)
      (add_zero m)
    have e4 := congrArg (fun z ↦ c.comp z ((s.pre g).Y.ι ≫ g) m (by rw [Category.id_comp]; exact morphismRestrict_ι g s.Y) (add_zero m)) hbc2.w
    have e5 := DerivedArrowOver.comp_assoc c (DerivedArrowOver.cartesianArrow (g ∣_ s.Y) (s.inn K)) (derivedPushArrow s.Y.ι (s.inn K)) (Category.id_comp _) rfl
      (morphismRestrict_ι g s.Y) (add_zero m) (add_zero 0) (add_zero m)
    have e6 := congrArg (fun z ↦ z.comp (derivedPushArrow s.Y.ι (s.inn K)) ((s.pre g).Y.ι ≫ g) m (morphismRestrict_ι g s.Y)) hc
    exact e1.symm.trans (e2.trans (e3.trans (e4.trans (e5.symm.trans e6))))
  rw [lo_eq b s φ hK' hK φY hbc.w _ hμ]
  exact (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 (pairUnivClosed s.F s.cF) _ (cμ₁.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (Category.id_comp _) (add_zero m))
end LocalisedCartesian
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowCriterionReduction
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowCriterion
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem le_comp_pre {V U : SmallScheme₂} (t : ClosedPair Y) (v' : V ⟶ U) (u : U ⟶ Y) : (t.pre (v' ≫ u)).ClosedPairMapsTo v' (t.pre u) :=
  ⟨fun x hx ↦ by simp [ClosedPair.pre] at hx ⊢; exact hx, fun x hx ↦ by simp [ClosedPair.pre] at hx ⊢; exact hx⟩
theorem isCompatibleCutArrowOnOpens_reduction {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (gY : (s'.Y : SmallScheme₂) ⟶ s.Y) (hgY : gY ≫ s.Y.ι = s'.Y.ι ≫ g) (φY : DerivedArrowOver gY m (s'.inn K') (s.inn K))
    (h0 : (s'.t.pre s'.Y.ι).ClosedPairMapsTo (gY ≫ s.Y.ι) s.t)
    (a0' : DerivedArrowOver (𝟙 (s'.Y : SmallScheme₂)) 0 (LocalisedObject (s'.t.pre s'.Y.ι) ((derivedEtalePullback Λ s'.Y.ι).obj K')) (s'.inn K'))
    (ha0' : a0'.comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) s'.Y.ι 0 =
      lo (s' := s'.t.pre s'.Y.ι) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow s'.Y.ι K'))
    (a0 : DerivedArrowOver gY m (LocalisedObject (s'.t.pre s'.Y.ι) ((derivedEtalePullback Λ s'.Y.ι).obj K')) (s.inn K))
    (ha0 : a0.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (gY ≫ s.Y.ι) m =
      lo h0 ((DerivedArrowOver.cartesianArrow s'.Y.ι K').comp φ (gY ≫ s.Y.ι) m hgY.symm))
    (H : a0'.comp φY gY m = a0) : IsCompatibleCutArrowOnOpens φ gY φY := by
  intro V v' v _ e hv h a' a ha' ha
  have hb := le_comp_pre s'.t v' s'.Y.ι
  have hc' : DerivedArrowOver.IsCartesianOfDegree (K := s'.inn K') (L := LocalisedObject s'.t K') (f := s'.Y.ι) (n := 0) (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) :=
    DerivedArrowOver.cart_isCartesianOfDegree _ _
  have hc : DerivedArrowOver.IsCartesianOfDegree (K := s.inn K) (L := LocalisedObject s.t K) (f := s.Y.ι) (n := 0) (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) :=
    DerivedArrowOver.cart_isCartesianOfDegree _ _
  have c1 : a' = (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)).comp a0' v' 0 := by
    apply hm_comp_right_cancel hc' (e := v') (ef := v' ≫ s'.Y.ι) rfl (add_zero 0)
    have e1 := DerivedArrowOver.comp_assoc (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)) a0' (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K'))
      (Category.comp_id v') (Category.id_comp _) rfl (add_zero 0) (add_zero 0) (add_zero 0)
    have e2 := congrArg (fun z ↦ (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)).comp z (v' ≫ s'.Y.ι) 0) ha0'
    have e3 := lo_comp' (v' ≫ s'.Y.ι) rfl hb (⟨subset_rfl, subset_rfl⟩ : (s'.t.pre s'.Y.ι).ClosedPairMapsTo s'.Y.ι s'.t)
      (⟨subset_rfl, subset_rfl⟩ : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo (v' ≫ s'.Y.ι) s'.t) (add_zero 0)
      (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl) (DerivedArrowOver.cartesianArrow s'.Y.ι K')
    have e4 := congrArg (fun z ↦ lo (⟨subset_rfl, subset_rfl⟩ : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo (v' ≫ s'.Y.ι) s'.t) z)
      (DerivedArrowOver.tr_comp_cart_eq_cart K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)
    exact (ha'.trans (e4.symm.trans (e3.symm.trans (e2.symm.trans e1.symm))))
  have hv2 : v' ≫ gY ≫ s.Y.ι = v ≫ s.Y.ι := by rw [← Category.assoc, e]
  have c2 : a = (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)).comp a0 v m e := by
    apply hm_comp_right_cancel hc (e := v) (ef := v ≫ s.Y.ι) rfl (add_zero m)
    have e1 := DerivedArrowOver.comp_assoc (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)) a0 (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K))
      e rfl rfl (zero_add m) (add_zero m) (add_zero m)
    have e2 := congrArg (fun z ↦ (lo hb (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)).comp z (v ≫ s.Y.ι) m hv2) ha0
    have e3 := lo_comp' (v ≫ s.Y.ι) hv2 hb h0 h (zero_add m) (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)
      ((DerivedArrowOver.cartesianArrow s'.Y.ι K').comp φ (gY ≫ s.Y.ι) m hgY.symm)
    have e4 := DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl) (DerivedArrowOver.cartesianArrow s'.Y.ι K') φ rfl hgY.symm hv.symm
      (add_zero 0) (zero_add m) (zero_add m)
    have e5 := congrArg (fun z ↦ lo h (z.comp φ (v ≫ s.Y.ι) m hv.symm)) (DerivedArrowOver.tr_comp_cart_eq_cart K' v' s'.Y.ι (v' ≫ s'.Y.ι) rfl)
    exact ha.trans (e5.symm.trans ((congrArg (lo h) e4).trans (e3.symm.trans (e2.symm.trans e1.symm))))
  rw [c1, c2, ← H]
  exact DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id v') (Category.id_comp gY) e (add_zero 0) (zero_add m) (zero_add m)
end LocalisedArrowCriterionReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowStalk
open MiddleDegreeVanishing LocalisedArrowCompatibility
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem at_iff {y : W ⟶ Y} {g : Y ⟶ Z} {yg : W ⟶ Z} (hyg : y ≫ g = yg) {P : D Λ Y} {M : D Λ Z} {ρ : DerivedArrowOver g 0 P M}
    (hρ : ((DerivedArrowOver.cartesianArrow y P).comp ρ yg 0 hyg).IsCartesianOfDegree) {A : D Λ W} (α : DerivedArrowOver y 0 A P) :
    (α.comp ρ yg 0 hyg).IsCartesianOfDegree ↔ α.IsCartesianOfDegree := by
  obtain ⟨w, hw⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y P).bij (𝟙 W) y (Category.id_comp y) 0 0 (add_zero 0) A).2 α
  simp only at hw
  subst hw
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp y) hyg hyg (add_zero 0) (add_zero 0) (add_zero 0)]
  constructor
  · intro h
    exact (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h hρ).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  · intro h
    exact (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h (DerivedArrowOver.cart_isCartesianOfDegree _ _)).comp hρ _ _
theorem swap_iff {y : W ⟶ Y} {g : Y ⟶ Z} {yg : W ⟶ Z} (hyg : y ≫ g = yg) {J : D Λ Y} {M : D Λ Z} {A : D Λ W}
    {β : DerivedArrowOver y 0 A J} (hβ : β.IsCartesianOfDegree) (χ : DerivedArrowOver g 0 J M) :
    ((DerivedArrowOver.cartesianArrow y J).comp χ yg 0 hyg).IsCartesianOfDegree ↔ (β.comp χ yg 0 hyg).IsCartesianOfDegree := by
  obtain ⟨u, hu⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree y J).bij (𝟙 W) y (Category.id_comp y) 0 0 (add_zero 0) A).2 β
  simp only at hu
  subst hu
  have cu : u.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hβ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp y) hyg hyg (add_zero 0) (add_zero 0) (add_zero 0)]
  exact ⟨fun h ↦ cu.comp h _ _, fun h ↦ DerivedArrowOver.IsCartesianOfDegree.of_comp_left cu h⟩
theorem isZero_stalk_cutObject_of_notMem_or_mem (t : ClosedPair X) (K : D Λ X) (y : GPt X) (hy : y.pt ∉ t.T ∨ y.pt ∈ t.T') :
    IsZero ((derivedEtalePullback Λ y.x).obj (LocalisedObject t K)) := by
  by_cases h' : y.pt ∈ t.T'
  · exact (lc t K).hι.1 y h'
  · have h : y.pt ∉ t.T := hy.resolve_right h'
    exact ((lc t K).hι.2 y h').isZero ((lc t K).hρ.1 y h)
theorem lo_stalk {s' : ClosedPair Y} {f : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo f s) {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver f 0 K' K)
    (x : GPt Y) (H : (x.pt ∈ s'.T ∧ x.pt ∉ s'.T' ∧ f x.pt ∈ s.T ∧ f x.pt ∉ s.T' ∧
      ((DerivedArrowOver.cartesianArrow x.x K').comp φ (x.x ≫ f) 0).IsCartesianOfDegree) ∨
      ((x.pt ∉ s'.T ∨ x.pt ∈ s'.T') ∧ (f x.pt ∉ s.T ∨ f x.pt ∈ s.T'))) :
    ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject s' K')).comp (lo h φ) (x.x ≫ f) 0).IsCartesianOfDegree := by
  rcases H with ⟨a1, a2, a3, a4, a5⟩ | ⟨b1, b2⟩
  · obtain ⟨ψ₁, h1, h2⟩ := lo_spec h φ
    have y3 : (x.map f).pt ∈ s.T := by rw [GPt.res_map_pt]; exact a3
    have y4 : (x.map f).pt ∉ s.T' := by rw [GPt.res_map_pt]; exact a4
    have A1 := (lc s' K').hρ.2 x a1
    have A2 := (lc s' K').hι.2 x a2
    have A3 := (lc s K).hρ.2 (x.map f) y3
    have A4 := (lc s K).hι.2 (x.map f) y4
    have s1 : ((DerivedArrowOver.cartesianArrow x.x (lc s' K').P).comp ψ₁ (x.x ≫ f) 0).IsCartesianOfDegree := by
      refine (at_iff (yg := x.x ≫ f) (Category.comp_id _) A3 _).1 ?_
      have e1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x (lc s' K').P) ψ₁ (lc s K).ρ rfl (Category.comp_id f) (Category.comp_id _)
        (add_zero 0) (add_zero 0) (add_zero 0)
      have e2 := congrArg (fun z ↦ (DerivedArrowOver.cartesianArrow x.x (lc s' K').P).comp z (x.x ≫ f) 0) h1
      have e3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x (lc s' K').P) (lc s' K').ρ φ (Category.comp_id x.x) (Category.id_comp f) rfl
        (add_zero 0) (add_zero 0) (add_zero 0)
      exact (congrArg DerivedArrowOver.IsCartesianOfDegree (e1.trans (e2.trans e3.symm))).mpr ((at_iff rfl a5 _).2 A1)
    refine (swap_iff (yg := x.x ≫ f) rfl A2 (lo h φ)).2 ?_
    have f1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x (lc s' K').P) (lc s' K').ι (lo h φ) (Category.comp_id x.x) (Category.id_comp f) rfl
      (add_zero 0) (add_zero 0) (add_zero 0)
    have f2 := congrArg (fun z ↦ (DerivedArrowOver.cartesianArrow x.x (lc s' K').P).comp z (x.x ≫ f) 0) h2
    have f3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x (lc s' K').P) ψ₁ (lc s K).ι rfl (Category.comp_id f) (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree (f1.trans (f2.trans f3.symm))).mpr ((at_iff (Category.comp_id _) A4 _).2 s1)
  · refine res_isCartesianOfDegree_of_isZero _ (isZero_stalk_cutObject_of_notMem_or_mem s' K' x b1) ?_
    have := isZero_stalk_cutObject_of_notMem_or_mem s K (x.map f) (by rw [GPt.res_map_pt]; exact b2)
    exact this
end LocalisedArrowStalk
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowIsoCriterion
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowCriterion LocalisedArrowCriterionReduction LocalisedArrowStalk
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem isZero_stalk_cutObject_of_isZero (t : ClosedPair X) {K : D Λ X} (y : GPt X) (hy : IsZero ((derivedEtalePullback Λ y.x).obj K)) :
    IsZero ((derivedEtalePullback Λ y.x).obj (LocalisedObject t K)) := by
  have hP : IsZero ((derivedEtalePullback Λ y.x).obj (lc t K).P) := by
    by_cases h : y.pt ∈ t.T
    · exact Loc.isZero_of_cartesian_of_isZero_pullback ((lc t K).hρ.2 y h) hy
    · exact (lc t K).hρ.1 y h
  by_cases h' : y.pt ∈ t.T'
  · exact (lc t K).hι.1 y h'
  · exact ((lc t K).hι.2 y h').isZero hP
theorem hgY_le {s' s : TruncationPiece X} (hYle : s'.Y ≤ s.Y) : X.homOfLE hYle ≫ s.Y.ι = s'.Y.ι ≫ 𝟙 X := by
  rw [Scheme.homOfLE_ι, Category.comp_id]
theorem pair_pre_le_of_piece_le {s' s : TruncationPiece X} (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hYle : s'.Y ≤ s.Y) :
    (s'.t.pre s'.Y.ι).ClosedPairMapsTo (X.homOfLE hYle ≫ s.Y.ι) s.t := by
  have key : ∀ u : (s'.Y : SmallScheme₂), s'.Y.ι u ∈ s'.Y ∧ s'.Y.ι u ∉ s.F := fun u ↦
    ⟨u.2, fun hF ↦ Set.disjoint_left.1 s.dj hF (hYle u.2)⟩
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · change (X.homOfLE hYle ≫ s.Y.ι) u ∈ s.t.T
    rw [Scheme.homOfLE_ι]
    exact ((hle (s'.Y.ι u)).2 (key u).1 (key u).2).2.1 hu
  · change (X.homOfLE hYle ≫ s.Y.ι) u ∈ s.t.T'
    rw [Scheme.homOfLE_ι]
    exact ((hle (s'.Y.ι u)).2 (key u).1 (key u).2).2.2 hu
theorem hF_le {s' s : TruncationPiece X} (hF : s'.F = s.F) : (pairUnivClosed s'.F s'.cF).ClosedPairMapsTo (𝟙 X) (pairUnivClosed s.F s.cF) :=
  ⟨fun _ _ ↦ trivial, fun x hx ↦ show x ∈ s.F from hF ▸ hx⟩
theorem iso_of (b : PieceMapLinearity Λ) {s' s : TruncationPiece X} {K : D Λ X} (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K) (hF : s'.F = s.F)
    (hYle : s'.Y ≤ s.Y)
    (hc0 : ∀ x : GPt (s'.Y : SmallScheme₂), x.Small → ((DerivedArrowOver.cartesianArrow x.x (LocalisedObject (s'.t.pre s'.Y.ι) ((derivedEtalePullback Λ s'.Y.ι).obj K))).comp
      (lo (pair_pre_le_of_piece_le hle hYle) ((DerivedArrowOver.cartesianArrow s'.Y.ι K).comp (DerivedArrowOver.id K) (X.homOfLE hYle ≫ s.Y.ι) 0 (hgY_le hYle).symm))
      (x.x ≫ X.homOfLE hYle ≫ s.Y.ι) 0).IsCartesianOfDegree)
    (hpush : ∀ φY : DerivedArrowOver (X.homOfLE hYle) 0 (s'.inn K) (s.inn K), φY.IsCartesianOfDegree → φY.IsPush) :
    (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree := by
  obtain ⟨a0', ha0'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K)).bij (𝟙 _) s'.Y.ι (Category.id_comp _) 0 0 (add_zero 0)
    (LocalisedObject (s'.t.pre s'.Y.ι) ((derivedEtalePullback Λ s'.Y.ι).obj K))).2
    (lo (s' := s'.t.pre s'.Y.ι) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow s'.Y.ι K))
  simp only at ha0'
  have ca0' : a0'.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree ha0').mpr ((MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 s'.t (DerivedArrowOver.cartesianArrow s'.Y.ι K) (DerivedArrowOver.cart_isCartesianOfDegree _ _))
  obtain ⟨a0, ha0⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij (X.homOfLE hYle) (X.homOfLE hYle ≫ s.Y.ι) rfl 0 0
    (add_zero 0) (LocalisedObject (s'.t.pre s'.Y.ι) ((derivedEtalePullback Λ s'.Y.ι).obj K))).2
    (lo (pair_pre_le_of_piece_le hle hYle) ((DerivedArrowOver.cartesianArrow s'.Y.ι K).comp (DerivedArrowOver.id K) (X.homOfLE hYle ≫ s.Y.ι) 0 (hgY_le hYle).symm))
  simp only at ha0
  have ca0 : a0.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact (congrArg DerivedArrowOver.IsCartesianOfDegree ha0).mpr (DerivedArrowOver.isCartesianOfDegree_of_small _ fun x hx ↦ hc0 x hx)
  obtain ⟨d, cd, hd1, -⟩ := ca0'.exists_inv 0 (add_zero 0)
  have H : a0'.comp (d.comp a0 (X.homOfLE hYle) 0 (Category.id_comp _)) (X.homOfLE hYle) 0 = a0 := by
    have e1 := DerivedArrowOver.comp_assoc a0' d a0 (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (add_zero 0) (add_zero 0)
    exact e1.symm.trans ((congrArg (fun z ↦ z.comp a0 (X.homOfLE hYle) 0) hd1).trans (DerivedArrowOver.id_comp a0))
  have hc := isCompatibleCutArrowOnOpens_reduction (DerivedArrowOver.id K) (X.homOfLE hYle) (hgY_le hYle) _ (pair_pre_le_of_piece_le hle hYle) a0' ha0' a0 ha0 H
  have cY : (d.comp a0 (X.homOfLE hYle) 0 (Category.id_comp _)).IsCartesianOfDegree := cd.comp ca0 _ _
  have pY := hpush _ cY
  have pr' := derivedPushArrow_push s'.Y.ι (bounded_piece_inner s' hK)
  have pr := derivedPushArrow_push s.Y.ι (bounded_piece_inner s hK)
  obtain ⟨μ, hμ⟩ := (pr'.bij (𝟙 X) (s'.Y.ι ≫ 𝟙 X) rfl 0 0 (zero_add 0) (s.mid K)).2
    ((d.comp a0 (X.homOfLE hYle) 0 (Category.id_comp _)).comp (derivedPushArrow s.Y.ι (s.inn K)) (s'.Y.ι ≫ 𝟙 X) 0 (hgY_le hYle))
  simp only at hμ
  have pμ : μ.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp rfl (zero_add 0) ?_ pr'
    exact (congrArg DerivedArrowOver.IsPush hμ).mpr (pY.comp pr (hgY_le hYle) (add_zero 0))
  have cμ : μ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree μ).1 pμ
  have ho := out_comp (s' := s') (s := s) (K' := K) (K := K) (hF_le hF) μ
  have hl : TruncationPiece.IsLo (s' := s') (s := s) (DerivedArrowOver.id K) (lo (hF_le hF) μ) :=
    crit (s' := s') (s := s) (DerivedArrowOver.id K) (X.homOfLE hYle) (hgY_le hYle) _ μ hμ _ ho hc
  rw [← (b.isLo (DerivedArrowOver.id K) hle hK hK _).1 hl]
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ ↦ ?_
  refine lo_stalk (hF_le hF) μ x ?_
  by_cases hx : x.pt ∈ s'.F
  · exact Or.inr ⟨Or.inr hx, Or.inr (show x.pt ∈ s.F from hF ▸ hx)⟩
  · exact Or.inl ⟨trivial, hx, trivial, fun h ↦ hx (show x.pt ∈ s'.F from hF ▸ h),
      (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp cμ _ _⟩
end LocalisedArrowIsoCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowIsoLocal
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowStalk LocalisedArrowIsoCriterion
variable {Λ : Type} [CommRing Λ]
theorem inducedArrow_id_cartesian_of_support (b : PieceMapLinearity Λ) {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (S : Set X) (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K)
    (hF : s'.F = s.F) (hY : s'.Y = s.Y) (hS : VanOn K Sᶜ) (hL : s'.L ∩ S = s.L ∩ S) :
    (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree := by
  refine iso_of b hle hK hF hY.le (fun x _ ↦ ?_) (fun φY cY ↦ ?_)
  · have ez : (X.homOfLE hY.le ≫ s.Y.ι) x.pt = s'.Y.ι x.pt := by rw [Scheme.homOfLE_ι]
    have zY : s'.Y.ι x.pt ∈ s'.Y := x.pt.2
    have zY' : s'.Y.ι x.pt ∈ s.Y := hY ▸ zY
    by_cases hz : s'.Y.ι x.pt ∈ S
    · have hL' : (s'.Y.ι x.pt ∈ s'.t.T ∧ s'.Y.ι x.pt ∉ s'.t.T') ↔ (s'.Y.ι x.pt ∈ s.t.T ∧ s'.Y.ι x.pt ∉ s.t.T') := by
        have := Set.ext_iff.1 hL (s'.Y.ι x.pt)
        simp only [TruncationPiece.L, Set.mem_inter_iff, Set.mem_sdiff] at this
        constructor
        · intro h
          exact (this.1 ⟨⟨zY, h⟩, hz⟩).1.2
        · intro h
          exact (this.2 ⟨⟨zY', h⟩, hz⟩).1.2
      apply lo_stalk
      by_cases hin : s'.Y.ι x.pt ∈ s'.t.T ∧ s'.Y.ι x.pt ∉ s'.t.T'
      · refine Or.inl ⟨hin.1, hin.2, ?_, ?_, ?_⟩
        · rw [ez]; exact (hL'.1 hin).1
        · rw [ez]; exact (hL'.1 hin).2
        · exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.id_isCartesianOfDegree _) _ _) _ _
      · have hin' : ¬ (s'.Y.ι x.pt ∈ s.t.T ∧ s'.Y.ι x.pt ∉ s.t.T') := fun h ↦ hin (hL'.2 h)
        refine Or.inr ⟨(not_and_or.1 hin).imp id not_not.1, ?_⟩
        rw [ez]
        exact (not_and_or.1 hin').imp id not_not.1
    · refine res_isCartesianOfDegree_of_isZero _ (isZero_stalk_cutObject_of_isZero _ x ((DerivedArrowOver.tr_isCartesianOfDegree K x.x s'.Y.ι (x.x ≫ s'.Y.ι) rfl).isZero
        (hS (x.map s'.Y.ι) (by rw [GPt.res_map_pt]; exact hz)))) ?_
      exact isZero_stalk_cutObject_of_isZero s.t (x.map (X.homOfLE hY.le ≫ s.Y.ι)) (hS _ (by rw [GPt.res_map_pt, ez]; exact hz))
  · obtain ⟨F', cF', Y', dj', t'⟩ := s'
    dsimp only at hY
    subst hY
    have e : X.homOfLE (le_refl s.Y) = 𝟙 _ := Scheme.homOfLE_rfl X s.Y
    have : IsIso (X.homOfLE (le_refl s.Y)) := by rw [e]; infer_instance
    exact (DerivedArrowOver.isPush_iff_isCartesianOfDegree φY).2 cY
end LocalisedArrowIsoLocal
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushOfZeroObjects
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowStalk LocalisedArrowIsoCriterion
variable {Λ : Type} [CommRing Λ]
theorem tgt_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (hK : IsZero K) (φ : DerivedArrowOver f n K L) : φ = 0 :=
  ((shiftFunctor (D Λ X) n).map_isZero hK).eq_of_tgt (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) 0
theorem push_of_zero {X S : SmallScheme₂} {p : X ⟶ S} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p 0 K L) (hKb : Bdd K) (hK : IsZero K)
    (hL : IsZero L) : φ.IsPush := by
  have h0 := derivedPushArrow_push p hKb
  have hz : IsZero (chosenDerivedPush p K) := by
    apply Loc.isZero_of_id
    apply (h0.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) (chosenDerivedPush p K)).1
    exact (tgt_zero hK _).trans (tgt_zero hK _).symm
  obtain ⟨e, he⟩ := (h0.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) L).2 φ
  have ce : e.IsCartesianOfDegree := res_isCartesianOfDegree_of_isZero e hz ((derivedEtalePullback Λ (𝟙 S)).map_isZero hL)
  rw [← he]
  exact h0.comp ce.isPush _ _
theorem isPush_of_isCart_homOfLE {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K) (hYle : s'.Y ≤ s.Y)
    (hT : (s.Y : Set X) ∩ s.t.T ⊆ s'.Y) (φY : DerivedArrowOver (X.homOfLE hYle) 0 (s'.inn K) (s.inn K)) (cY : φY.IsCartesianOfDegree) :
    φY.IsPush := by
  refine DerivedArrowOver.isPush_of_cover φY (bounded_piece_inner s' hK) fun y ↦ ?_
  by_cases hy : y ∈ Set.range (X.homOfLE hYle)
  · exact ⟨s'.Y, s'.Y, X.homOfLE hYle, inferInstance, 𝟙 _, 𝟙 _, s'.inn K, s'.inn K, DerivedArrowOver.id _, DerivedArrowOver.id _, φY, hy,
      ⟨IsKernelPair.id_of_mono _, DerivedArrowOver.id_isCartesianOfDegree _, cY, rfl⟩, (DerivedArrowOver.id_isCartesianOfDegree _).isPush⟩
  let U : (s.Y : SmallScheme₂).Opens := ⟨s.Y.ι.base ⁻¹' s.t.Tᶜ, s.Y.ι.base.hom.continuous.isOpen_preimage _ s.t.cT.isOpen_compl⟩
  have hyU : y ∈ U := by
    show s.Y.ι y ∉ s.t.T
    intro hTy
    apply hy
    have hm : s.Y.ι y ∈ s'.Y := hT ⟨y.2, hTy⟩
    refine ⟨⟨s.Y.ι y, hm⟩, s.Y.ι.isOpenEmbedding.injective ?_⟩
    exact congrArg (fun h ↦ h.base ⟨s.Y.ι y, hm⟩) (Scheme.homOfLE_ι X hYle)
  have sq := (isPullback_morphismRestrict (X.homOfLE hYle) U).flip
  obtain ⟨φ', bc⟩ := exists_isBC sq φY (DerivedArrowOver.cartesianArrow _ (s'.inn K)) (DerivedArrowOver.cartesianArrow U.ι (s.inn K)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨U, _, U.ι, inferInstance, _, _, _, _, φ', _, _, ⟨⟨y, hyU⟩, rfl⟩, bc, ?_⟩
  refine push_of_zero φ' ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_piece_inner s' hK)) ?_ ?_
  · refine isZero_of_small _ fun x _ ↦ ?_
    have hw : (X.homOfLE hYle ⁻¹ᵁ U).ι x.pt ∈ X.homOfLE hYle ⁻¹ᵁ U := x.pt.2
    have hw' : s.Y.ι (X.homOfLE hYle ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt)) ∉ s.t.T := hw
    have e1 : s.Y.ι (X.homOfLE hYle ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt)) = s'.Y.ι ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt) :=
      congrArg (fun h ↦ h.base ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt)) (Scheme.homOfLE_ι X hYle)
    have hp : s'.Y.ι ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt) ∈ s'.Y := ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt).2
    have hnF : s'.Y.ι ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt) ∉ s.F := fun hF ↦ Set.disjoint_left.1 s.dj hF (hYle hp)
    have hn : s'.Y.ι ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt) ∉ s'.t.T := fun h ↦
      hw' (e1 ▸ ((hle (s'.Y.ι ((X.homOfLE hYle ⁻¹ᵁ U).ι x.pt))).2 hp hnF).2.1 h)
    have z3 := isZero_stalk_cutObject_of_notMem_or_mem (Λ := Λ) s'.t K { Ω := x.Ω, x := (x.x ≫ (X.homOfLE hYle ⁻¹ᵁ U).ι) ≫ s'.Y.ι } (Or.inl hn)
    have z2 := (DerivedArrowOver.tr_isCartesianOfDegree (LocalisedObject s'.t K) (x.x ≫ (X.homOfLE hYle ⁻¹ᵁ U).ι) s'.Y.ι _ rfl).isZero z3
    exact (DerivedArrowOver.tr_isCartesianOfDegree (s'.inn K) x.x (X.homOfLE hYle ⁻¹ᵁ U).ι _ rfl).isZero z2
  · refine isZero_of_small _ fun x _ ↦ ?_
    have hw0 : U.ι x.pt ∈ U := x.pt.2
    have hw : s.Y.ι (U.ι x.pt) ∉ s.t.T := hw0
    have z3 := isZero_stalk_cutObject_of_notMem_or_mem (Λ := Λ) s.t K { Ω := x.Ω, x := (x.x ≫ U.ι) ≫ s.Y.ι } (Or.inl hw)
    have z2 := (DerivedArrowOver.tr_isCartesianOfDegree (LocalisedObject s.t K) (x.x ≫ U.ι) s.Y.ι _ rfl).isZero z3
    exact (DerivedArrowOver.tr_isCartesianOfDegree (s.inn K) x.x U.ι _ rfl).isZero z2
end PushOfZeroObjects
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LocalisedArrowIsoOpen
open MiddleDegreeVanishing LocalisedArrowCompatibility LocalisedArrowStalk LocalisedArrowIsoCriterion PushOfZeroObjects
variable {Λ : Type} [CommRing Λ]
theorem inducedArrow_id_cartesian_of_open_le (b : PieceMapLinearity Λ) {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hK : Bdd K)
    (hF : s'.F = s.F) (hYle : s'.Y ≤ s.Y) (hT : (s.Y : Set X) ∩ s.t.T ⊆ s'.Y) (hL : s'.L = s.L) :
    (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree := by
  refine iso_of b hle hK hF hYle (fun x _ ↦ ?_) (fun φY cY ↦ isPush_of_isCart_homOfLE hle hK hYle hT φY cY)
  have ez : (X.homOfLE hYle ≫ s.Y.ι) x.pt = s'.Y.ι x.pt := by rw [Scheme.homOfLE_ι]
  have zY : s'.Y.ι x.pt ∈ s'.Y := x.pt.2
  have zY' : s'.Y.ι x.pt ∈ s.Y := hYle zY
  have hL' : (s'.Y.ι x.pt ∈ s'.t.T ∧ s'.Y.ι x.pt ∉ s'.t.T') ↔ (s'.Y.ι x.pt ∈ s.t.T ∧ s'.Y.ι x.pt ∉ s.t.T') := by
    have := Set.ext_iff.1 hL (s'.Y.ι x.pt)
    simp only [TruncationPiece.L, Set.mem_inter_iff, Set.mem_sdiff] at this
    constructor
    · intro h
      exact (this.1 ⟨zY, h⟩).2
    · intro h
      exact (this.2 ⟨zY', h⟩).2
  apply lo_stalk
  by_cases hin : s'.Y.ι x.pt ∈ s'.t.T ∧ s'.Y.ι x.pt ∉ s'.t.T'
  · refine Or.inl ⟨hin.1, hin.2, ?_, ?_, ?_⟩
    · rw [ez]; exact (hL'.1 hin).1
    · rw [ez]; exact (hL'.1 hin).2
    · exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.id_isCartesianOfDegree _) _ _) _ _
  · have hin' : ¬ (s'.Y.ι x.pt ∈ s.t.T ∧ s'.Y.ι x.pt ∉ s.t.T') := fun h ↦ hin (hL'.2 h)
    refine Or.inr ⟨(not_and_or.1 hin).imp id not_not.1, ?_⟩
    rw [ez]
    exact (not_and_or.1 hin').imp id not_not.1
end LocalisedArrowIsoOpen
end NearbyCycles
end
end
