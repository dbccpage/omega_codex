import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.ChangeOfRing
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.EigensystemFrobeniusTraces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.GeneralLemmas
import Mathlib.RingTheory.Support
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter MvPolynomial Topology NormFunctor

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {𝒢 Γ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type}
  (a₀ : (ArithmeticGroupCohomology.Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (U : Ultrafilter ℕ) (j : ℕ) {PP : ℕ → Type} [∀ n, CommRing (PP n)]
  (β : ∀ n, PP n →+* MvPolynomial I₀ (OE E))

def evS : Subring (∀ n, PP n) where
  carrier := {f | ∃ t, ∀ᶠ n in (U : Filter ℕ), β n (f n) = t}
  mul_mem' := fun ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t * t', (ht.and ht').mono fun n h => by
    simp only [Pi.mul_apply, map_mul, h.1, h.2]⟩
  one_mem' := ⟨1, Eventually.of_forall fun n => by simp⟩
  add_mem' := fun ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t + t', (ht.and ht').mono fun n h => by
    simp only [Pi.add_apply, map_add, h.1, h.2]⟩
  zero_mem' := ⟨0, Eventually.of_forall fun n => by simp⟩
  neg_mem' := fun ⟨t, ht⟩ => ⟨-t, ht.mono fun n h => by simp only [Pi.neg_apply, map_neg, h]⟩

theorem evUniq {f : ∀ n, PP n} {t t' : MvPolynomial I₀ (OE E)} (h : ∀ᶠ n in (U : Filter ℕ), β n (f n) = t)
    (h' : ∀ᶠ n in (U : Filter ℕ), β n (f n) = t') : t = t' := by
  obtain ⟨n, h1, h2⟩ := (h.and h').exists
  rw [← h1, h2]

def evVal : evS U β →+* MvPolynomial I₀ (OE E) where
  toFun f := f.2.choose
  map_one' := evUniq U β (evS U β).one_mem.choose_spec (Eventually.of_forall fun n => by simp)
  map_mul' f g := evUniq U β (f * g).2.choose_spec ((f.2.choose_spec.and g.2.choose_spec).mono fun n h => by
    show β n (f.1 n * g.1 n) = _
    rw [map_mul, h.1, h.2])
  map_zero' := evUniq U β (evS U β).zero_mem.choose_spec (Eventually.of_forall fun n => by simp)
  map_add' f g := evUniq U β (f + g).2.choose_spec ((f.2.choose_spec.and g.2.choose_spec).mono fun n h => by
    show β n (f.1 n + g.1 n) = _
    rw [map_add, h.1, h.2])

theorem evSpec (f : evS U β) : ∀ᶠ n in (U : Filter ℕ), β n (f.1 n) = evVal U β f := f.2.choose_spec

theorem limUp (σ : OE E →+* ∀ n, PP n) (hσ : ∀ c n, β n (σ c n) = C c)
    (hfg : ∃ (m : ℕ) (g : Fin m → MvPolynomial I₀ (OE E)),
      ∀ t, ∃ c : Fin m → OE E, ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (t - ∑ i, MvPolynomial.C (c i) * g i))
    (y : (∀ n, PP n) →+* Ql l) (hy : ∀ c, y (σ c) = c)
    (ho : ∀ b : ∀ n, PP n, (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (β n (b n))) → y b = 0) :
    ∃ θ : MvPolynomial I₀ (OE E) →+* Ql l, (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) ∧
      ∀ f t, (∀ᶠ n in (U : Filter ℕ), β n (f n) = t) → θ t = y f := by
  obtain ⟨m, g, hg⟩ := hfg
  have hψ : Module.Finite (OE E) (MvPolynomial I₀ (OE E) ⧸ OccurrenceKernelIdeal.kA a₀ ι W j) := by
    refine ⟨(Submodule.fg_def).2 ⟨Set.range fun i => Ideal.Quotient.mk (OccurrenceKernelIdeal.kA a₀ ι W j) (g i), Set.finite_range _, ?_⟩⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hg t
    refine (Submodule.mem_span_range_iff_exists_fun (OE E)).2 ⟨c, ?_⟩
    have h1 : t - ∑ i, MvPolynomial.C (c i) * g i ∈ OccurrenceKernelIdeal.kA a₀ ι W j := (OccurrenceKernelIdeal.mem_kA_iff_forall_killH a₀ ι W j).2 hc
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    rfl
  let cst : OE E →+* evS U β := σ.codRestrict (evS U β) fun o => ⟨C o, Eventually.of_forall fun n => hσ o n⟩
  have hc : ∀ o, evVal U β (cst o) = C o := fun o =>
    evUniq U β (evSpec U β (cst o)) (Eventually.of_forall fun n => hσ o n)
  obtain ⟨θ, h1, h2⟩ := OccurrenceKernelIdeal.ext_gen (evS U β) (evVal U β) (OccurrenceKernelIdeal.kA a₀ ι W j) cst
    (fun o => by rw [hc]; rfl) y (fun f hf => ho f.1 fun r => (evSpec U β f).mono fun n h => by
      rw [h]; exact (OccurrenceKernelIdeal.mem_kA_iff_forall_killH a₀ ι W j).1 hf r)
  refine ⟨θ, fun o => ?_, fun f hf => h1 f ((OccurrenceKernelIdeal.mem_kA_iff_forall_killH a₀ ι W j).2 hf), fun f t ht => ?_⟩
  · rw [← hc o, h2]
    exact hy o
  · have hf : f ∈ evS U β := ⟨t, ht⟩
    rw [show t = evVal U β ⟨f, hf⟩ from evUniq U β ht (evSpec U β ⟨f, hf⟩), h2]

theorem limDown (fd : FiniteDimensional ℚ_[l] E) (hfg : ∃ (m : ℕ) (g : Fin m → MvPolynomial I₀ (OE E)),
      ∀ t, ∃ c : Fin m → OE E, ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (t - ∑ i, MvPolynomial.C (c i) * g i))
    (θ : MvPolynomial I₀ (OE E) →+* OE E) (hθC : ∀ o, θ (C o) = o)
    (hθ : ∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) : ∃ y : (∀ n, PP n) →+* OE E,
      (∀ f, Tendsto (fun n => (θ (β n (f n)) : Ql l)) (U : Filter ℕ) (𝓝 (y f : Ql l))) ∧
      ∀ (N : ℕ) (b : ∀ n, PP n), (∀ r, ∀ᶠ n in (U : Filter ℕ),
        AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((l : MvPolynomial I₀ (OE E)) ^ N * β n (b n))) → y b = 0 := by
  obtain ⟨m, g, hg⟩ := hfg
  let Fm : (∀ n, PP n) →+* (ℕ → OE E) := RingHom.pi fun n => θ.comp ((β n).comp (Pi.evalRingHom PP n))
  have key : ∀ f : ∀ n, PP n, (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (β n (f n))) →
      (OccurrenceLimitExistence.ultrafilterLimitRingHom fd U).comp Fm f = 0 := by
    intro f hf
    choose c hc using fun n => hg (β n (f n))
    let cl : Fin m → OE E := fun i => OccurrenceLimitExistence.ultrafilterLimitRingHom fd U (fun n => c n i)
    have hθt : ∀ n, θ (β n (f n)) = ∑ i, c n i * θ (g i) := by
      intro n
      have h := hθ _ (hc n)
      rw [map_sub, sub_eq_zero, map_sum] at h
      rw [h]
      simp only [map_mul, hθC]
    have hkill : ∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (∑ i, C (cl i) * g i) := by
      intro r
      obtain ⟨n, h1, h2⟩ := ((hf r).and (eventually_all.2 fun i => OccurrenceLimitExistence.ev_mem fd U (fun n => c n i) r)).exists
      have e : ∑ i, C (cl i) * g i = β n (f n) - (β n (f n) - ∑ i, C (c n i) * g i) -
          ∑ i, C (c n i - cl i) * g i := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
      rw [e, ← NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH]
      refine sub_mem (sub_mem ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 h1) ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 (hc n r)))
        (sum_mem fun i _ => Ideal.mul_mem_right _ _ ((NormFunctor.OccurrenceScalarAnnihilation.mem_kI_iff_killH _ _ _ _ _).2 (NormFunctor.OccurrenceScalarAnnihilation.kill_C a₀ ι W r j (h2 i))))
    have h0 : ∑ i, cl i * θ (g i) = 0 := by
      have h := hθ _ hkill
      simpa only [map_sum, map_mul, hθC] using h
    have ht : Tendsto (fun n => (θ (β n (f n)) : Ql l)) (U : Filter ℕ)
        (𝓝 ((∑ i, cl i * θ (g i) : OE E) : Ql l)) := by
      simp_rw [hθt]
      push_cast
      exact tendsto_finsetSum _ fun i _ => (OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U _).mul tendsto_const_nhds
    have h3 := OccurrenceLimitExistence.lim_uniq U (OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U (Fm f)) ht
    rw [h0] at h3
    exact Subtype.ext h3
  refine ⟨(OccurrenceLimitExistence.ultrafilterLimitRingHom fd U).comp Fm, fun f => OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U (Fm f), fun N b hb => ?_⟩
  have h := key (((l : ℕ) : ∀ n, PP n) ^ N * b) fun r => (hb r).mono fun n hn => by
    simpa only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, map_mul, map_pow, map_natCast] using hn
  rw [map_mul, map_pow, map_natCast] at h
  refine (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ fun h0 => ?_)
  have h1 : ((l : ℕ) : Ql l) = 0 := by simpa using congrArg Subtype.val h0
  exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.1 h1)

theorem extAway {P T Kf : Type} [CommRing P] [CommRing T] [Field Kf] [IsAlgClosed Kf] (p : ℕ) (Ψ : P →+* T) (𝔞 : Ideal T)
    (hu : IsUnit (p : T)) (hp : (p : Kf) ≠ 0) (hint : QuotientIntegralAwayFrom Ψ 𝔞 p) (y : P →+* Kf) (hy : ∀ b, Ψ b ∈ 𝔞 → y b = 0) :
    ∃ z : T →+* Kf, (∀ b, z (Ψ b) = y b) ∧ 𝔞 ≤ RingHom.ker z := by
  let ψ : P →+* T ⧸ 𝔞 := (Ideal.Quotient.mk 𝔞).comp Ψ
  have hu' : IsUnit (ψ (p : P)) := by rw [map_natCast]; simpa using hu.map (Ideal.Quotient.mk 𝔞)
  have hy' : IsUnit (y (p : P)) := by rw [map_natCast]; exact hp.isUnit
  let φ : Localization.Away (p : P) →+* T ⧸ 𝔞 := IsLocalization.Away.lift (p : P) hu'
  let y' : Localization.Away (p : P) →+* Kf := IsLocalization.Away.lift (p : P) hy'
  have hφc : φ.comp (algebraMap P _) = ψ := IsLocalization.Away.lift_comp _ _
  have hφ : φ.IsIntegral := by
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨N, hN⟩ := hint t
    have h1 : φ.IsIntegralElem (Ideal.Quotient.mk 𝔞 ((p : T) ^ N * t)) := by
      have h2 : (φ.comp (algebraMap P _)).IsIntegralElem (Ideal.Quotient.mk 𝔞 ((p : T) ^ N * t)) := by
        rw [hφc]; exact hN
      exact RingHom.IsIntegralElem.of_comp h2
    have e : Ideal.Quotient.mk 𝔞 t =
        φ (IsLocalization.Away.invSelf (p : P) ^ N) * Ideal.Quotient.mk 𝔞 ((p : T) ^ N * t) := by
      have h3 : φ (IsLocalization.Away.invSelf (p : P)) * (p : T ⧸ 𝔞) = 1 := by
        rw [← map_natCast φ, ← map_mul, ← map_natCast (algebraMap P (Localization.Away (p : P))), mul_comm,
          IsLocalization.Away.mul_invSelf, map_one]
      rw [map_mul, map_pow, map_pow, map_natCast, ← mul_assoc, ← mul_pow, h3, one_pow, one_mul]
    rw [e]
    exact RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) h1
  obtain ⟨z, hz, -⟩ := NormFunctor.IntegralPointExtension.ext_pt φ hφ y' ⊥ (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (p : P)) x
    have h1 : ψ b = 0 := by
      rw [← hφc, RingHom.comp_apply, ← hb, map_mul, hx, zero_mul]
    have h2 : y b = 0 := hy b (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have h3 : y' x * y' (algebraMap P _ s.1) = 0 := by
      rw [← map_mul, hb, IsLocalization.Away.lift_eq, h2]
    exact ((IsLocalization.map_units (Localization.Away (p : P)) s).map y').mul_left_eq_zero.1 h3)
  refine ⟨z.comp (Ideal.Quotient.mk 𝔞), fun b => ?_, fun t ht => ?_⟩
  · show z (ψ b) = y b
    rw [← hφc, RingHom.comp_apply, ← RingHom.comp_apply z, hz, IsLocalization.Away.lift_eq]
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]

end KillingAfterLocalization
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Filter MvPolynomial Topology
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open NormFunctor

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

theorem killMem {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M]
    (h : lgP 𝔭 M ≠ 0) (f : T) (hf : ∀ v : M, f • v = 0) : f ∈ 𝔭 := by
  by_contra hn
  exact h ((FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt 𝔭 M).2 fun v => ⟨f, hn, hf v⟩)

theorem supOfAnn {T : Type} [CommRing T] (𝔭 : Ideal T) [hp : 𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M]
    [Module.Finite T M] (h : Module.annihilator T M ≤ 𝔭) : lgP 𝔭 M ≠ 0 := by
  intro h0
  have h1 : (⟨𝔭, hp⟩ : PrimeSpectrum T) ∈ Module.support T M := Module.mem_support_iff_of_finite.2 h
  exact Module.notMem_support_iff'.2 (fun v => (FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt 𝔭 M).1 h0 v) h1

theorem supportToBaseSystem_holds : ChangeOfWeight.T.SupportToBaseSystem := by
  intro l _ E T _ Ob 𝒦 M o 𝒢 Γ I₀ _ _ K a₀ ι d W U PP _ β σ Ψ D j z fd hF hc hz hs
  obtain ⟨hσ, hcst, hi, -⟩ := hc
  have hfg := NormFunctor.OccurrenceFiniteGeneration.fin_gen a₀ ι W (NormFunctor.C.patched_limit_complex NormFunctor.C.minimal_model_over_finite_local_quotient) NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds NormFunctor.C.coRedM fd D hF j
  refine limUp a₀ ι W U j β σ hσ hfg (z.comp Ψ) (fun c => ?_) (fun b hb => killMem _ _ hs _ (hi j b hb))
  have h := killMem _ _ hs _ (hcst c j)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hz] at h
  exact h

theorem occurrenceImplication_holds : ChangeOfWeight.T.InitialPointOccurrence := by
  intro h7 hA hC hF h8 hO hG l _ E m q k D U A Δ Tp _ _ _ _ F Φ aug I₀ L _ _ ι wt π' J S R' E₀ L₁ c d V _ _ ρC W a₀ aC
    PP _ β σ Ψ hm fd hseed hwt hlat ha₀ haC hsph hPsi hRint hspR hfin hint hker hcmp hrng
  have hgood := hseed.good
  obtain ⟨θ', hθ', j₀, x₀, hx₀, hx₀e⟩ := h7 hA L m l ι hm wt π' J S R' E V ρC aC hseed hwt hsph hRint
  have hFK := hF L m l ι hm J S E d W (levelAwayFromPrime l J) hgood fd le_rfl ⟨J, hgood.lev, le_rfl⟩
  let θa : MvPolynomial (IxS m S) (OE E) →+* OE E := (aeval θ').toRingHom
  have hkill0 : ∀ f, (∀ r', AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r') j₀ f) → θa f = 0 := by
    intro f hf
    have h0 := (hC L m l ι hm J S E d W V ρC a₀ aC (fun i => (θ' i : Ql l)) j₀ hgood fd hlat ha₀ haC).2
      ⟨x₀, hx₀, hx₀e⟩ f hf
    have e := EigensystemFrobeniusTraces.aeval_eq ((OE E).subtype.comp θa) (fun o => by simp [θa]) f
    have e2 : (fun i => ((OE E).subtype.comp θa) (X i)) = fun i => (θ' i : Ql l) := by
      funext i; simp [θa]
    rw [e2, h0] at e
    exact Subtype.ext e.symm
  have hfg := NormFunctor.OccurrenceFiniteGeneration.fin_gen a₀ (arithmeticSubgroupEmbedding l J) W (NormFunctor.C.patched_limit_complex NormFunctor.C.minimal_model_over_finite_local_quotient) NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds NormFunctor.C.coRedM fd _ hFK j₀
  obtain ⟨y, hy, hyk⟩ := limDown a₀ (arithmeticSubgroupEmbedding l J) W U j₀ β fd hfg θa (fun o => by simp [θa]) hkill0
  generalize hM : Φ (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug)) = M at hfin hker hcmp
  have hcmp' := hcmp
  obtain ⟨hσ, hcst, -, hii⟩ := hcmp'
  have hyσ : ∀ o, y (σ o) = o := by
    intro o
    have h1 := hy (σ o)
    simp only [hσ] at h1
    have h2 : θa (C o) = o := by simp [θa]
    rw [h2] at h1
    exact Subtype.ext (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hact : ∀ s j (v : F.𝒜.𝒦.K j M), (F.ιS s - Ψ (σ (aug s))) • v = 0 := by
    intro s j v
    have h1 := hker (s - algebraMap (OE E) F.S.R (aug s)) (by simp [RingHom.mem_ker]) j v
    have h2 := hcst (aug s) j v
    rw [map_sub] at h1
    have e : F.ιS s - Ψ (σ (aug s)) = (F.ιS s - F.ιS (algebraMap (OE E) F.S.R (aug s))) -
        (Ψ (σ (aug s)) - (F.ιS.comp (algebraMap (OE E) F.S.R)) (aug s)) := by
      rw [RingHom.comp_apply]; ring
    rw [e, sub_smul, h1, h2, sub_zero]
  let 𝔞 : Ideal (F.𝒜.𝔇.Tr l) := Module.annihilator _ (F.𝒜.𝒦.K j₀ M)
  have hI𝔞 : I₀ ≤ 𝔞 := fun f hf => Module.mem_annihilator.2 ((hfin.2 j₀).2 f hf)
  have hcomp : (Ideal.Quotient.factor hI𝔞).comp ((Ideal.Quotient.mk I₀).comp F.ιS) =
      ((Ideal.Quotient.mk 𝔞).comp Ψ).comp (σ.comp (aug : F.S.R →+* OE E)) := by
    refine RingHom.ext fun s => ?_
    exact Ideal.Quotient.eq.2 (Module.mem_annihilator.2 (hact s j₀))
  have hint' : QuotientIntegralAwayFrom Ψ 𝔞 l := by
    intro t
    obtain ⟨N, hN⟩ := hint t
    refine ⟨N, ?_⟩
    have h1 := RingHom.IsIntegralElem.map hN (Ideal.Quotient.factor hI𝔞)
    rw [hcomp] at h1
    exact RingHom.IsIntegralElem.of_comp h1
  have hu : IsUnit ((l : ℕ) : F.𝒜.𝔇.Tr l) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := F.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, F.𝒜.𝔇.H n)
    rwa [map_natCast] at h
  have hl0 : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨z, hzΨ, hz𝔞⟩ := extAway l Ψ 𝔞 hu hl0 hint' ((OE E).subtype.comp y) (fun b hb => by
    obtain ⟨N, hN⟩ := hii j₀ b (Module.mem_annihilator.1 hb)
    rw [RingHom.comp_apply, hyk N b hN, map_zero])
  have hzS : ∀ s, z (F.ιS s) = (aug s : Ql l) := by
    intro s
    have h1 := hz𝔞 (Module.mem_annihilator.2 (hact s j₀))
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, hzΨ, RingHom.comp_apply, hyσ] at h1
    exact h1
  have ht : ∀ b : ∀ n, PP n, Tendsto (fun n => ((aeval θ' (β n (b n)) : OE E) : Ql l)) (U : Filter ℕ) (𝓝 (z (Ψ b))) :=
    fun b => by rw [hzΨ]; exact hy b
  refine ⟨θ', hθ', z, ⟨?_, ?_, ?_⟩, hzS, ht⟩
  · ext s
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hzS]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  · rw [hM]
    have := (hfin.2 j₀).1
    exact ⟨j₀, supOfAnn _ _ hz𝔞⟩
  · rw [hM]
    intro j hj
    by_contra hne
    obtain ⟨θ, hθC, hθk, hθe⟩ := supportToBaseSystem_holds F.𝒜.𝒦 M _ a₀ (arithmeticSubgroupEmbedding l J) W U PP β σ Ψ _ j z fd hFK hcmp
      (fun o => by rw [RingHom.comp_apply, hzS, AlgHom.commutes]; rfl) hne
    have hirr := IrreducibleSpanTraces.irr_span R' (fun g hg => (Subgroup.mem_inf.1 hg).1) hspR
    have hr := (EigensystemFrobeniusTraces.endStep hC h8 hO hG ι hm W ρC a₀ aC wt R' E₀ L₁ c j θ hgood fd hlat ha₀ haC hsph hwt hPsi hseed.rep
      hirr hθC hθk (fun w hw hwS P φ hP hφ => by
        obtain ⟨b, hb⟩ := hrng w hw hwS
        refine ⟨(⟨w, hwS⟩, ⟨0, hm⟩), P, rfl, hP, hφ, ?_⟩
        rw [hθe b _ hb, ← IrreducibleSpanTraces.eq_trace_frobenius_inv_of_tVal hm (hθ' (⟨w, hwS⟩, ⟨0, hm⟩)) hP hφ]
        refine (tendsto_nhds_unique (ht b) (tendsto_const_nhds.congr' (hb.mono fun n hn => ?_))).symm
        simp only [hn, aeval_X])).1
    omega

end KillingAfterLocalization
end ChangeOfWeight

end
end
