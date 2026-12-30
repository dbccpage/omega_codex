import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.AdicEstimates
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.WeightChange.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.MonomialReduction
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.InitialPoint
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.SupportIntegralKilling

theorem norm_of_root {l : ℕ} [Fact l.Prime] {E : Cf l} {R : Type} [CommRing R] (P : Polynomial R)
    (hm : P.Monic) (ξ : R →+* OE E) (x : Ql l) (h : P.eval₂ ((OE E).subtype.comp ξ) x = 0) : ‖x‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  have hQ : (P.map ((OE E).subtype.comp ξ)).Monic := hm.map _
  have hd : (P.map ((OE E).subtype.comp ξ)).natDegree = P.natDegree := hm.natDegree_map _
  refine EichlerShimuraIwahori.AdicRootNormEstimates.ultra_root hQ (x := x) (fun i hi => ?_) (pow_pos (lt_trans one_pos h1) _)
    (by rwa [Polynomial.eval_map])
  rw [hd] at hi ⊢
  rw [Polynomial.coeff_map]
  calc ‖((OE E).subtype.comp ξ) (P.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := by
        gcongr
        exact LocalLiftingRing.nle (ξ (P.coeff i))
    _ = ‖x‖ ^ i := one_mul _
    _ < ‖x‖ ^ P.natDegree := pow_lt_pow_right₀ h1 hi

theorem intMon' {S T σ : Type} [CommRing S] [CommRing T] (ιS : S →+* T) (vars : σ → T) {K : ℕ → Type}
    [∀ i, AddCommGroup (K i)] [∀ i, Module T (K i)]
    (h : ∃ s : Finset (MvPolynomial σ S), ∀ g, ∃ c : MvPolynomial σ S → S,
      ∀ i (v : K i), MvPolynomial.eval₂Hom ιS vars (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0) (u : σ) :
    ∃ P : Polynomial S, P.Monic ∧ ∀ i (v : K i), P.eval₂ ιS (vars u) • v = 0 := by
  obtain ⟨s, hs⟩ := h
  let 𝔞 : Ideal T := ⨅ i, Module.annihilator T (K i)
  have hmem : ∀ f, f ∈ 𝔞 ↔ ∀ i (v : K i), f • v = 0 := by
    intro f
    simp only [𝔞, Submodule.mem_iInf, Module.mem_annihilator]
  letI : Algebra S (T ⧸ 𝔞) := ((Ideal.Quotient.mk 𝔞).comp ιS).toAlgebra
  let φ : MvPolynomial σ S →ₐ[S] T ⧸ 𝔞 :=
    { (Ideal.Quotient.mk 𝔞).comp (MvPolynomial.eval₂Hom ιS vars) with
      commutes' := fun r => by simp [RingHom.algebraMap_toAlgebra] }
  have hφ : ∀ g, φ g = Ideal.Quotient.mk 𝔞 (MvPolynomial.eval₂Hom ιS vars g) := fun g => rfl
  have hspan : Subalgebra.toSubmodule φ.range = Submodule.span S (φ '' (s : Set _)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨g, rfl⟩
      obtain ⟨c, hc⟩ := hs g
      have e : φ g = ∑ x ∈ s, c x • φ x := by
        have h1 : MvPolynomial.eval₂Hom ιS vars (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) ∈ 𝔞 := (hmem _).2 hc
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hφ, map_sub, sub_eq_zero] at h1
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
      show φ g ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
  have hfg : (Subalgebra.toSubmodule φ.range).FG := by
    rw [hspan]
    exact Submodule.fg_span ((Finset.finite_toSet s).image _)
  have hint : IsIntegral S (Ideal.Quotient.mk 𝔞 (vars u)) :=
    IsIntegral.of_mem_of_fg φ.range hfg _ ⟨MvPolynomial.X u, show φ _ = _ by rw [hφ]; simp⟩
  obtain ⟨P, hPm, hP⟩ := hint
  refine ⟨P, hPm, fun i v => ?_⟩
  have h2 : P.eval₂ ιS (vars u) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact hP
  exact (hmem _).1 h2 i v

theorem genMonA {O S A T σ : Type} [CommRing O] [CommRing S] [CommRing A] [CommRing T] [Algebra O S] [Algebra O A]
    (sA : S →ₐ[O] A) (alg : A →+* T) (vars : σ → T) {K : ℕ → Type} [∀ i, AddCommGroup (K i)] [∀ i, Module T (K i)]
    (h : ∃ s : Finset (MvPolynomial σ S), ∀ g, ∃ c : MvPolynomial σ S → S,
      ∀ i (v : K i), MvPolynomial.eval₂Hom (alg.comp (sA : S →+* A)) vars (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0)
    (u : σ) : ∃ P : Polynomial A, P.Monic ∧ ∀ i (v : K i), P.eval₂ alg (vars u) • v = 0 := by
  obtain ⟨P, hPm, hPk⟩ := intMon' (alg.comp (sA : S →+* A)) vars h u
  refine ⟨P.map (sA : S →+* A), hPm.map _, fun i v => ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPk i v

theorem genNorm {l : ℕ} [Fact l.Prime] {E : Cf l} {O S A Z T σ : Type} [CommRing O] [CommRing S] [CommRing A]
    [CommRing Z] [CommRing T] [Algebra O S] [Algebra O A] [Algebra O Z] [Algebra O (OE E)]
    (sA : S →ₐ[O] A) (sZ : S →ₐ[O] Z) (ξs : Z →ₐ[O] OE E) (alg : A →+* T) (vars : σ → T) {K : ℕ → Type}
    [∀ i, AddCommGroup (K i)] [∀ i, Module T (K i)]
    (h : ∃ s : Finset (MvPolynomial σ S), ∀ g, ∃ c : MvPolynomial σ S → S,
      ∀ i (v : K i), MvPolynomial.eval₂Hom (alg.comp (sA : S →+* A)) vars (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0)
    (z : T →+* Ql l) (hk : ∀ f : T, (∀ i (v : K i), f • v = 0) → z f = 0)
    (hξ : ∀ s, z (alg (sA s)) = ((ξs (sZ s) : OE E) : Ql l)) (u : σ) : ‖z (vars u)‖ ≤ 1 := by
  obtain ⟨P, hPm, hPk⟩ := intMon' (alg.comp (sA : S →+* A)) vars h u
  refine norm_of_root P hPm ((ξs.comp sZ : S →ₐ[O] OE E) : S →+* OE E) _ ?_
  have h0 := hk _ (hPk)
  rw [Polynomial.hom_eval₂] at h0
  have e : z.comp (alg.comp (sA : S →+* A)) = (OE E).subtype.comp ((ξs.comp sZ : S →ₐ[O] OE E) : S →+* OE E) :=
    RingHom.ext fun s => hξ s
  rw [e] at h0
  exact h0

theorem finiteAway_of_comp {S A T : Type} [CommRing S] [CommRing A] [CommRing T] (sA : S →+* A) (alg : A →+* T) (p : ℕ)
    (K : Type) [AddCommGroup K] [Module T K] (h : IsFiniteAfterInvertingP (alg.comp sA) p K) : IsFiniteAfterInvertingP alg p K := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun y => by
    obtain ⟨N, c, hc⟩ := hs y
    exact ⟨N, fun y' => sA (c y'), hc⟩⟩

theorem apply_powerSeries_C_eq {l : ℕ} [Fact l.Prime] {E : Cf l} {hA : ℕ} {S Z T : Type} [CommRing S] [CommRing Z] [CommRing T]
    [Algebra (OE E) S] [Algebra (OE E) Z] (sA : S →ₐ[OE E] PS E hA) (sZ : S →ₐ[OE E] Z) (ξs : Z →ₐ[OE E] OE E)
    (alg : PS E hA →+* T) (z : T →+* Ql l) (hξ : ∀ s, z (alg (sA s)) = ((ξs (sZ s) : OE E) : Ql l)) (o : OE E) :
    z (alg (MvPowerSeries.C o)) = (o : Ql l) := by
  have h1 := hξ (algebraMap (OE E) S o)
  rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [← h1]
  rfl

theorem apply_algebraMap_eq_coe {l : ℕ} [Fact l.Prime] {E : Cf l} {S Z A T : Type} [CommRing S] [CommRing Z] [CommRing A] [CommRing T]
    [Algebra (OE E) S] [Algebra (OE E) Z] [Algebra (OE E) A] (sA : S →ₐ[OE E] A) (sZ : S →ₐ[OE E] Z)
    (ξs : Z →ₐ[OE E] OE E) (alg : A →+* T) (z : T →+* Ql l) (hξ : ∀ s, z (alg (sA s)) = ((ξs (sZ s) : OE E) : Ql l))
    (o : OE E) : z (alg (algebraMap (OE E) A o)) = (o : Ql l) := by
  have h1 := hξ (algebraMap (OE E) S o)
  rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
  exact h1

theorem psRes {l : ℕ} [Fact l.Prime] {E : Cf l} (hA : ℕ) (inst : IsLocalRing (PS E hA))
    (hfd : FiniteDimensional ℚ_[l] E) : Finite (PS E hA ⧸ @IsLocalRing.maximalIdeal (PS E hA) _ inst) := by
  have h := PolarisedDeformation.ca2.fin_pow hfd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hfd (Fin hA)) 1
  rw [pow_one] at h
  exact h

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]

theorem intMon (F : FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)
    (h : ∃ s : Finset (MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R), ∀ g, ∃ c : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R → F.S.R,
      ∀ i (v : F.𝒜.𝒦.K i F.V), F.α Dn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0) (t : Tp) :
    ∃ P : Polynomial F.S.R, P.Monic ∧
      ∀ i (v : F.𝒜.𝒦.K i F.V), P.eval₂ F.ιS (F.𝒜.𝔇.utT l t) • v = 0 := by
  obtain ⟨s, hs⟩ := h
  let 𝔞 : Ideal (F.𝒜.𝔇.Tr l) := ⨅ i, Module.annihilator (F.𝒜.𝔇.Tr l) (F.𝒜.𝒦.K i F.V)
  have hmem : ∀ f, f ∈ 𝔞 ↔ ∀ i (v : F.𝒜.𝒦.K i F.V), f • v = 0 := by
    intro f
    simp only [𝔞, Submodule.mem_iInf, Module.mem_annihilator]
  letI : CommRing (F.𝒜.𝔇.Tr l ⧸ 𝔞) := Ideal.Quotient.commRing 𝔞
  letI : Algebra F.S.R (F.𝒜.𝔇.Tr l ⧸ 𝔞) := ((Ideal.Quotient.mk 𝔞).comp F.ιS).toAlgebra
  let φ : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →ₐ[F.S.R] F.𝒜.𝔇.Tr l ⧸ 𝔞 :=
    { (Ideal.Quotient.mk 𝔞).comp (F.α Dn) with
      commutes' := fun r => by
        simp [FixedWeightSetting.α, FixedWeightSetting.ιS, RingHom.algebraMap_toAlgebra] }
  have hφ : ∀ g, φ g = Ideal.Quotient.mk 𝔞 (F.α Dn g) := fun g => rfl
  have hspan : Subalgebra.toSubmodule φ.range = Submodule.span F.S.R (φ '' (s : Set _)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨g, rfl⟩
      obtain ⟨c, hc⟩ := hs g
      have e : φ g = ∑ x ∈ s, c x • φ x := by
        have h1 : F.α Dn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) ∈ 𝔞 := (hmem _).2 hc
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hφ, map_sub, sub_eq_zero] at h1
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
      show φ g ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
  have hfg : (Subalgebra.toSubmodule φ.range).FG := by
    rw [hspan]
    exact Submodule.fg_span ((Finset.finite_toSet s).image _)
  have hint : IsIntegral F.S.R (Ideal.Quotient.mk 𝔞 (F.𝒜.𝔇.utT l t)) :=
    IsIntegral.of_mem_of_fg φ.range hfg _ ⟨MvPolynomial.X (Sum.inr t), show φ _ = _ by
      rw [hφ]; simp [FixedWeightSetting.α]⟩
  obtain ⟨P, hPm, hP⟩ := hint
  refine ⟨P, hPm, fun i v => ?_⟩
  have h2 : P.eval₂ F.ιS (F.𝒜.𝔇.utT l t) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
    exact hP
  exact (hmem _).1 h2 i v
end

end ChangeOfWeight.SupportIntegralKilling
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.SupportIntegralKilling

theorem killOfSup {l : ℕ} [Fact l.Prime] {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (V : Ob) (z : T →+* Ql l)
    [(RingHom.ker z).IsPrime] (h : 𝒦.Sup (RingHom.ker z) V) (f : T) (hf : ∀ j (v : 𝒦.K j V), f • v = 0) :
    z f = 0 := by
  obtain ⟨j, hj⟩ := h
  by_contra hn
  exact hj ((ChangeOfWeight.FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt _ _).2 fun v => ⟨f, hn, hf j v⟩)

end ChangeOfWeight.SupportIntegralKilling

namespace ChangeOfWeight.InitialPointExistence

theorem sdUHolds (hU : ChangeOfWeight.T.UValuesNonzeroAtSupport) : ChangeOfWeight.InitialPointExistence.T.SdU := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB z hz
  have hN := hB.need
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have hok := hN.H.fo lam a x.c (by omega) hck.2
  have hzS : ∀ s, z (b.𝒜.𝔇.alg l (b.sA s)) = ((b.ξs (b.sZ s) : OE E) : Ql l) := hz.lk.2
  have hkill : ∀ f : Tr b, (∀ j (v : b.𝒜.𝒦₀.K j (b.Vμ (lam, a, true))), f • v = 0) → z f = 0 :=
    ChangeOfWeight.SupportIntegralKilling.killOfSup b.𝒜.𝒦₀ (b.Vμ (lam, a, true)) z hz.sup
  have hnorm : ∀ t, ‖z (b.𝒜.𝔇.utT l t)‖ ≤ 1 := fun t =>
    ChangeOfWeight.SupportIntegralKilling.genNorm b.sA b.sZ b.ξs (b.𝒜.𝔇.alg l)
      (Sum.elim (fun y : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n} × Fin Rank.r => b.𝒜.Th y.1.1 y.2) (b.𝒜.𝔇.utT l))
      (K := fun j => b.𝒜.𝒦₀.K j (b.Vμ (lam, a, true))) hok.intF z hkill hzS (Sum.inr t)
  have hfin : ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j (b.Vμ (lam, a, true))) := fun j =>
    ChangeOfWeight.SupportIntegralKilling.finiteAway_of_comp (b.sA : b.kS.A.R →+* b.A.R) (b.𝒜.𝔇.alg l) l _ (hok.finS j)
  have hlin : WeightChangeSteps.Lin b z := fun o => ChangeOfWeight.SupportIntegralKilling.apply_algebraMap_eq_coe b.sA b.sZ b.ξs (b.𝒜.𝔇.alg l) z hzS o
  have hmain := ChangeOfWeight.WeightStepBaseData.mulU_and_ne_zero_at_standard_module hU ChangeOfWeight.heckeOperatorMonomial_holds ChangeOfWeight.hGenHolds b x hN lam a hfin z hlin hz.sup
  exact ⟨hmain.1, fun t => ⟨hmain.2 t, hnorm t⟩⟩

theorem initialPointHeckeIntegral_holds : ChangeOfWeight.InitialPointExistence.T.SdU := sdUHolds ChangeOfWeight.heckeU_ne_zero_concrete_holds

end ChangeOfWeight.InitialPointExistence
end
end
