import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace IwahoriOrHyperspecialLevel

section
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem level_eq_levI_of_iwahori (I : PatchingInputRecord L n₀ mC l ι E) (h : I.iw) : I.J = PatchingLocalRings.iwahoriLevelAbove l I.J := by
  funext w
  unfold PatchingLocalRings.iwahoriLevelAbove
  split_ifs with hw
  · rw [I.lev w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_pos h]
  · rfl

theorem lev_hs (I : PatchingInputRecord L n₀ mC l ι E) (h : ¬ I.iw) : I.J = ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (PatchingLocalRings.iwahoriLevelAbove l I.J) := by
  funext w
  unfold ReciprocityAssembly.A.hyperspecialAtResidueCharLevel PatchingLocalRings.iwahoriLevelAbove
  split_ifs with hw
  · rw [I.lev w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_neg h]
  · rfl
theorem lev_or (I : PatchingInputRecord L n₀ mC l ι E) {X : Type*} (A B : X) :
    (I.J = PatchingLocalRings.iwahoriLevelAbove l I.J ∧ (if I.iw then A else B) = A) ∨
      (I.J = ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (PatchingLocalRings.iwahoriLevelAbove l I.J) ∧ (if I.iw then A else B) = B) := by
  by_cases h : I.iw
  · exact Or.inl ⟨level_eq_levI_of_iwahori I h, if_pos h⟩
  · exact Or.inr ⟨lev_hs I h, if_neg h⟩
end

theorem map_mvPolynomial_eval_eq_eval_algebraMap {l : ℕ} [Fact l.Prime] {E : Cf l} {T σ : Type} [CommRing T] (z : T →+* Ql l) (f : OE E →+* T)
    (hz : ∀ o, z (f o) = (o : Ql l)) (g : σ → T) (p : MvPolynomial σ (OE E)) :
    z (eval₂ f g p) = eval₂ (algebraMap (OE E) (Ql l)) (fun t => z (g t)) p := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext o
  exact hz o

end IwahoriOrHyperspecialLevel
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace SupportAndUnits

theorem mem_prime_of_annihilates_of_lgP_ne_zero {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (N : Type) [AddCommGroup N] [Module T N]
    (h : lgP P N ≠ 0) (f : T) (hf : ∀ v : N, f • v = 0) : f ∈ P := by
  by_contra hP
  exact h (EichlerShimuraIwahori.PatchedUnitActsTrivially.lgP_eq_zero_of_smul_eq_zero₂ P N f hP hf)

theorem sup_le {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (M : Ob) (hF : IsFiniteKilledBy 𝒦 I M)
    (P : Ideal T) [P.IsPrime] (hS : 𝒦.Sup P M) : I ≤ P := by
  intro f hf
  obtain ⟨j, hj⟩ := hS
  exact mem_prime_of_annihilates_of_lgP_ne_zero P _ hj f ((hF.2 j).2 f hf)

theorem unit_l {A : Type} [CommRing A] {Δ Tp : Type} [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (p : ℕ) : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
  have := IsLocalization.map_units (𝔇.Tr p)
    (⟨((p : ℕ) : ∀ n, 𝔇.H n), Submonoid.mem_powers _⟩ : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))
  simpa [map_natCast] using this

end SupportAndUnits
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open FramedDeformation (TaylorWilesPrimes BlockMatrix₃ GlobalLiftingData OPt)
open NormFunctor

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace DensityAnnihilation

theorem dens_kill {l : ℕ} [Fact l.Prime] {E : Cf l} (A' : CompleteNoetherianLocalAlgebra E) {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob)
    (s : A'.R →+* T) (V : Ob) (I₀ : Ideal T) (ge f : T) (hDens : ChangeOfWeight.T.LinearPointsDense) (fd : FiniteDimensional ℚ_[l] E)
    (hU : IsUnit (l : T)) (hFI : IsFiniteKilledBy 𝒦 I₀ V) (hIP : ChangeOfWeight.QuotientIntegralAwayFrom s I₀ l)
    (hKil : ∀ (j : ℕ) (z : T →+* Ql l), (∀ o : OE E, z (s (algebraMap (OE E) A'.R o)) = (o : Ql l)) →
      (∀ g : T, (∀ v : 𝒦.K j V, g • v = 0) → z g = 0) → z ge ≠ 0 → z f = 0)
    (z : T →+* Ql l) (hSup : 𝒦.Sup (RingHom.ker z) V) (hzge : z ge ≠ 0) : z f = 0 := by
  by_contra hne
  haveI := RingHom.ker_isPrime z
  have hfg : f * ge ∉ RingHom.ker z := fun h =>
    mul_ne_zero hne hzge ((map_mul z _ _).symm.trans (RingHom.mem_ker.1 h))
  obtain ⟨z', hle, hz', hlin⟩ := hDens l E A' T s I₀ (RingHom.ker z) _ fd
    (RingHom.ker_isPrime z) (SupportAndUnits.sup_le _ I₀ V hFI _ hSup) hU hIP hfg
  obtain ⟨jj, hjj⟩ := hSup
  rw [map_mul] at hz'
  have h0 := hKil jj z' hlin (fun g hg => hle (SupportAndUnits.mem_prime_of_annihilates_of_lgP_ne_zero _ _ hjj g hg)) (right_ne_zero_of_mul hz')
  exact hz' (by rw [h0, zero_mul])

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type}
  [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (Dn : ℕ → Set G)
  (V : ProfiniteCoefficientModule A'.R Δ) (ge : F.𝒜.𝔇.Tr l) (ξR : OPt F.Z.R) (L : Fld) [NumberField L] [IsCMField L]
  (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) (ν : HodgeTateWeightFamily l) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (c : ℕ)

theorem endIn_gen (hm : 0 < m) {d : ℕ} (wt : (L →+* ℂ) → Fin m → ℤ)
    (ρE : Representation ℂ (GLq L m) (Fin d → ℂ)) (WE : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ))
    (h1 : IsHyperspecialOutsideLevel l J S) (fd : FiniteDimensional ℚ_[l] E) (h3 : LatOf ι ρE WE) (h4 : IsSys aL (sphericalHeckeMultiset m S))
    (h5 : IsSys aC (sphericalHeckeMultiset m S)) (h6 : ∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) (h7 : AutomorphicCohomology.IsWt wt ρE)
    (h8 : T.WeightMatchesHodgeTate ι L (hf m) ν wt) (hDens : T.LinearPointsDense) (I₀ : Ideal (F.𝒜.𝔇.Tr l))
    (hU : IsUnit (l : F.𝒜.𝔇.Tr l)) (hFI : IsFiniteKilledBy F.𝒜.𝒦 I₀ V) (hIP : ChangeOfWeight.QuotientIntegralAwayFrom (F.𝒜.𝔇.alg l) I₀ l)
    {RW : Type} (th : RW → F.𝒜.𝔇.Tr l) (Ann : RW → Prop) (Ev : IxS m S → RW → Prop) (x₀ : RW)
    (hKil : ∀ (j : ℕ) (z : F.𝒜.𝔇.Tr l →+* Ql l),
      (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) →
      (∀ g : F.𝒜.𝔇.Tr l, (∀ v : F.𝒜.𝒦.K j V, g • v = 0) → z g = 0) → z ge ≠ 0 → ∀ x, Ann x → z (th x) = 0)
    (hOcc : ∀ z : F.𝒜.𝔇.Tr l →+* Ql l, (∀ x, Ann x → z (th x) = 0) →
      (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) →
      (∀ i b, z (F.𝒜.𝔇.alg l (F.𝒜.η i b)) = 0) →
      ∃ (j : ℕ) (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
        (∀ f, (∀ r, AnnihilatesLatticeCohomology aL (arithmeticSubgroupEmbedding l J) WE (IntegersModMaximalPow E r) j f) → θ f = 0) ∧ ∀ i x, Ev i x → θ (X i) = z (th x))
    (hFr : ∀ i : IxS m S, i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L → ∃ x, Ev i x ∧ (i.2.val = 0 → ∀ z : F.𝒜.𝔇.Tr l →+* Ql l,
      F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P → IsFrob L P φ → (gen R φ⁻¹).val.trace = z (th x))) :
    WeightChangeData.EndIn F Dn V ge ξR L ι R ν J S E₀ c := by
  have hx : ∀ i : IxS m S, ∃ x, i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L → Ev i x ∧ (i.2.val = 0 → ∀ z : F.𝒜.𝔇.Tr l →+* Ql l,
      F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P → IsFrob L P φ → (gen R φ⁻¹).val.trace = z (th x)) := by
    intro i
    by_cases h : i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L
    · obtain ⟨x, hx⟩ := hFr i h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨x₀, fun h' => absurd h' h⟩
  choose xx hxx using hx
  refine ⟨wt, Fin d → ℂ, inferInstance, inferInstance, ρE, d, WE, aL, aC, {f | ∃ x, Ann x ∧ f = th x},
    fun i => th (xx i), h1, fd, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩
  · intro P hP hSup hge f hf
    obtain ⟨z, h1, h2, -⟩ := hDens l E A' _ (F.𝒜.𝔇.alg l) I₀ P f fd hP (SupportAndUnits.sup_le _ I₀ V hFI P hSup) hU hIP hf
    exact ⟨z, h1, h2⟩
  · rintro z hSup hzge f ⟨x, hx, rfl⟩
    exact dens_kill A' F.𝒜.𝒦 (F.𝒜.𝔇.alg l) V I₀ ge (th x) hDens fd hU hFI hIP
      (fun j z' a b c => hKil j z' a b c x hx) z hSup hzge
  · intro z hH hη hlin
    obtain ⟨j, θ, a1, a2, a3⟩ := hOcc z (fun x hx => hH _ ⟨x, hx, rfl⟩) hlin hη
    exact ⟨j, θ, a1, a2, fun i hi => a3 i (xx i) (hxx i hi).1⟩
  · intro z hz w hw hwS P φ hO hF
    exact ⟨(⟨w, hwS⟩, ⟨0, hm⟩), P, rfl, hw, hO, hF, (hxx (⟨w, hwS⟩, ⟨0, hm⟩) hw).2 rfl z hz P φ hO hF⟩
end

end DensityAnnihilation
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace HeckeAnnihilator
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {J' : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)}

def AnnT (Tw : CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') (V₂ : ProfiniteCoefficientModule (PS E hA) Tw.P.Δ) (x : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) : Prop :=
  (fun n => Tw.φ n (C (x n))) ∈ Tw.𝔇.PatchedCohomologyAnnihilator₂ V₂

theorem killsPatchedAnnihilator_iff (Tw : CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') (V₂ : ProfiniteCoefficientModule (PS E hA) Tw.P.Δ) (z : 𝔇.Tr l →+* Ql l) :
    CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR W)) ↔ ∀ x, AnnT Tw V₂ x → z (CharpolyCoefficientIndex.thR W x) = 0 := by
  unfold CharpolyCoefficientIndex.KillsPatchedAnnihilator AnnT
  simp only [RingHom.comp_apply]
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

set_option maxHeartbeats 1600000 in
theorem endIn_of (ϖ : OE E) (bb N : ℕ) (A₀ : CompleteNoetherianLocalAlgebra E) (t : A₀.R) (jΛ : Λp.R →ₐ[OE E] A₀.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A₀.R)
    (ι : Ql l ≃+* ℂ) (R : Rep Rank.r (Ol l)) (ν : HodgeTateWeightFamily l) (E₀ : Fld) (cP : ℕ) (V : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (ge : Tr b)
    (fd : FiniteDimensional ℚ_[l] E) (hr : 0 < Rank.r) (hgood : IsHyperspecialOutsideLevel l J S)
    {K' : Subgroup (b.W.LA.G b.LocalRingAtRank.m)} (Tw : letI := b.kA.lr; CharpolyCoefficientIndex.AuxiliaryLevelData b.W J K') {d : ℕ}
    (Wm : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
    (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Tw.P.Δ)
    (hIsWt : AutomorphicCohomology.IsWt wt ρC) (hLat : LatOf ι ρC Wm) (hHT : T.WeightMatchesHodgeTate ι L (AutomorphyLifting.E.hf Rank.r) ν wt)
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS Rank.r S) (OE E))) (hsL : IsSys aL (sphericalHeckeMultiset Rank.r S))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS Rank.r S) ℂ)) (hsC : IsSys aC (sphericalHeckeMultiset Rank.r S))
    (hsph : ∀ x : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (I₀ : Ideal (Tr b)) (hFI : IsFiniteKilledBy b.𝒜.𝒦₀ I₀ V) (hIP : ChangeOfWeight.QuotientIntegralAwayFrom (b.𝒜.𝔇.alg l) I₀ l) (hDens : T.LinearPointsDense) (hU : IsUnit (l : Tr b))
    (hKil : letI := b.kA.lr; ∀ (j : ℕ) (z : Tr b →+* Ql l), Lin b z →
      (∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j V, f • v = 0) → z f = 0) → z ge ≠ 0 →
      CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)))
    (hOcc : letI := b.kA.lr; ∀ z : Tr b →+* Ql l, CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)) → Lin b z →
      (∀ i k, z (b.𝒜.𝔇.alg l (b.𝒜.η i k)) = 0) →
      ∃ (j : ℕ) (θ : MvPolynomial (IxS Rank.r S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
        (∀ f, (∀ k, AnnihilatesLatticeCohomology aL (arithmeticSubgroupEmbedding l J) Wm (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
        ∀ (i : IxS Rank.r S) (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
          (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) →
          θ (X i) = z (CharpolyCoefficientIndex.thR b.W x))
    (hFr : letI := b.kA.lr; ∀ i : IxS Rank.r S, i.1.1 ∈ heckeComparisonPlaces₂ l cP E₀ L →
      ∃ (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) ∧
        (i.2.val = 0 → ∀ z : Tr b →+* Ql l, (b.F ϖ bb N A₀ t jΛ).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P →
          IsFrob L P φ → (gen R φ⁻¹).val.trace = z (CharpolyCoefficientIndex.thR b.W x))) :
    WeightChangeData.EndIn (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence V ge b.ξR L ι R ν J S E₀ cP := by
  letI := b.kA.lr
  refine DensityAnnihilation.endIn_gen (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence V ge b.ξR L ι R ν J S E₀ cP hr wt ρC Wm aL aC hgood fd hLat hsL
    hsC hsph hIsWt hHT hDens I₀ hU hFI hIP (RW := ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n)
    (fun x => CharpolyCoefficientIndex.thR b.W x) (AnnT Tw V₂)
    (fun i x => ∃ c : ∀ n, b.𝒬.I n,
      ∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) 0 ?_ ?_ ?_
  · intro j z h1 h2 h3
    exact (killsPatchedAnnihilator_iff Tw V₂ z).1 (hKil j z h1 h2 h3)
  · intro z h1 h2 h3
    obtain ⟨j, θ, a1, a2, a3⟩ := hOcc z ((killsPatchedAnnihilator_iff Tw V₂ z).2 h1) h2 h3
    exact ⟨j, θ, a1, a2, fun i x hx => hx.elim fun c hc => a3 i c x hc⟩
  · intro i hi
    obtain ⟨c, x, a1, a2⟩ := hFr i hi
    exact ⟨x, ⟨c, a1⟩, a2⟩

end
end HeckeAnnihilator
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace TwinDatumConstruction
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem nonempty_twD_of_twin {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {ιb : ∀ n, 𝒬.I n → 𝒬b.I n}
    {J' : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)} (h : Twin W 𝒬b ιb J' K') : Nonempty (CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') := by
  obtain ⟨P', 𝔇', φ', ε', hK, hΔ, hat, hpat, hI', -⟩ := h.ex
  exact ⟨⟨P', 𝔇', φ', ε', hK, hΔ, hat, hpat, hI'⟩⟩

end
end TwinDatumConstruction
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace AnnihilationCriterion
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} [IsLocalRing O'] [Algebra O' (PS E hA)] {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

set_option maxHeartbeats 1600000 in
theorem killsPatchedAnnihilator_of_iwahori_or_generic (hKH : CharpolyCoefficientIndex.KillingIwahoriToHyperspecial) (hKI : CharpolyCoefficientIndex.KillingIwahoriToIwahori) (hIH : ChangeOfWeight.T.IwahoriHyperspecialComparison) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
    {J' : LvJ L Rank.r} (iw : Prop) (Tw : CharpolyCoefficientIndex.AuxiliaryLevelData W J' (if iw then W.LA.SemilocalIwahoriSubgroup LB.m else ReciprocityAssembly.A.hyperspecialSubgroup W.LA LB.m))
    (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (V₂ : ProfiniteCoefficientModule (PS E hA) Tw.P.Δ) (hLnk : CharpolyCoefficientIndex.IsActionExtension Tw lam V V₂) (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
    (hA0 : IsAnchoredToPlainComplexes 𝔇 l 𝒦₀) (j : ℕ) (z : 𝔇.Tr l →+* Ql l) (fd : FiniteDimensional ℚ_[l] E) (hr : 0 < Rank.r)
    (hI : 𝔇.I = maximalIdeal (PS E hA)) (halg : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x)
    (hk : ∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j V, f • v = 0) → z f = 0)
    (hlin : ∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o)
    (hg : iw ∨ IsGenericOperatorValues W lam fun s => z (𝔇.utT l s)) : CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR W)) := by
  by_cases h : iw
  · exact hKI l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' _ Tw lam V V₂ 𝒦₀ j z fd hr hI halg hlam hLnk hA0 hk hlin (if_pos h)
  · exact hKH hIH l E L q U Λ 𝒬 J hA O' LB 𝔇 W J' _ Tw lam V V₂ 𝒦₀ j z fd hr hI halg hlam hLnk hA0 hk hlin
      (if_neg h) (hg.resolve_left h)

end
end AnnihilationCriterion
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace FinitenessAndLattice
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} [IsLocalRing O'] [Algebra O' (PS E hA)] {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {J' : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)}

theorem fin_of (Tw : CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (V₂ : ProfiniteCoefficientModule (PS E hA) Tw.P.Δ) (I : Ideal (PS E hA)) {d : ℕ} (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E))
    (h1 : CharpolyCoefficientIndex.IsActionExtension Tw lam V V₂) (h2 : CharpolyCoefficientIndex.IsReducedLattice Tw I Wm V₂) : Module.Finite (PS E hA) V.X := by
  obtain ⟨V', ev, nv, e₂, -⟩ := h1
  obtain ⟨-, eV, -⟩ := h2
  exact Module.Finite.equiv ((ev.trans e₂).trans eV).symm
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

set_option maxHeartbeats 1600000 in
theorem lat_of (hWL : CharpolyCoefficientIndex.WtLat) (hSE : T.StdExt) (hSL : T.StdLat) (ι : Ql l ≃+* ℂ) (ϖ : OE E) (iw : Prop) (A₀ : ℕ)
    (fd : FiniteDimensional ℚ_[l] E) (lo : b.OkA ϖ iw A₀) (pl : b.PatchedComplexLaws ϖ)
    (hlev : ∀ {X : Type} (A B : X), (J = PatchingLocalRings.iwahoriLevelAbove l J ∧ (if iw then A else B) = A) ∨
      (J = ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (PatchingLocalRings.iwahoriLevelAbove l J) ∧ (if iw then A else B) = B))
    (Tw : letI := b.kA.lr; WeightDictionary.CompanionBaseAtLevel b iw) (lam : Dom b) (a : Fin r → ℕ) :
    letI := b.kA.lr
    ∃ (d : ℕ) (Wm : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
      (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Tw.P.Δ),
      AutomorphicCohomology.IsWt wt ρC ∧ LatOf ι ρC Wm ∧ CharpolyCoefficientIndex.IsReducedLattice Tw (patchingVariableIdeal q r b.sc a true) Wm V₂ ∧
      @CharpolyCoefficientIndex.IsActionExtension _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W J _ b.aO Tw lam.1
        (b.Vμ (lam, a, true)) V₂ ∧ WtIs b ι lam wt := by
  have hell : ∃ e : ℕ, 0 < e ∧ ∃ w : b.O'ˣ, ((l : ℕ) : b.O') = b.ϖ' ^ e * w := by
    obtain ⟨e, w, he, hw', -⟩ := lo.ell.2
    exact ⟨e, he, w, hw'⟩
  obtain ⟨d, Wm, ρC, wt, V₂, -, -, hIsWt, hLat, hLatV, hLnk, hwt⟩ := @hWL hSE hSL _ l _ E L _ _ q b.U b.Λ b.𝒬
    (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇 b.W J _ Tw b.s b.ϖ' b.hL b.eb ι lam.1 lam.2
    (PatchingLocalRings.patchingVariableIdeal q r b.sc a true) (b.Vμ (lam, a, true)) (b.Aμ (lam, a, true)) fd (hlev _ _)
    (fun w hw => by simp [PatchingLocalRings.iwahoriLevelAbove, hw]) lo.alg pl.eb hell (lo.std (lam, a, true))
    (lo.bnd (lam, a, true)).1
  exact ⟨d, Wm, ρC, wt, V₂, hIsWt, hLat, hLatV, hLnk, fun e i => (hwt e i).trans rfl⟩

end
end FinitenessAndLattice
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace InvariantRingOperators
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) [IsLocalRing (PS E (q + r + 1))]

def cst (n : ℕ) : OE E →+* b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n :=
  (b.𝒬.tW _ n).comp (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (PS E (q + r + 1)))))

def bt (n : ℕ) : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E) →+* b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n :=
  eval₂Hom (cst b n) (Sum.elim (fun a => b.𝒬.tW _ n (X a))
    fun v => (-1) ^ (v.2.val + 1) * b.levelwiseMap n ((Q n).φ v.1)⁻¹ (Rank.r - (v.2.val + 1)))

def dn {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) : b.𝒬.I n ⊕ Fin q × Fin Rank.r → IxS Rank.r S
  | Sum.inl a => (⟨(b.ix n a).1, (hL.ops n a).2.2.2.2.1⟩,
      ⟨(b.ix n a).2.1 - 1, by have h1 := (hL.ops n a).2.1; have h2 := (hL.ops n a).2.2.1; omega⟩)
  | Sum.inr v => (⟨b.Λ.w n v.1, (hL.twp.1 n v.1).1⟩, v.2)

omit [IsLocalRing (PS E (q + r + 1))] in
theorem dn_inl {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) (a : b.𝒬.I n) :
    b.ix n a = ((dn b hL n (Sum.inl a)).1.1, (dn b hL n (Sum.inl a)).2.val + 1, true) := by
  obtain ⟨h1, h2, -⟩ := hL.ops n a
  show b.ix n a = ((b.ix n a).1, (b.ix n a).2.1 - 1 + 1, true)
  rw [← h1, Nat.sub_add_cancel h2]

theorem isE_bt_and_dn_eq {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) {iw : Prop} {R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld}
    (hH : b.HeckeIdealLaws iw R' rad K0) (n : ℕ) :
    (∀ o, InvariantRing.val _ _ (bt b n (C o)) = b.𝒬.o _ n (algebraMap (OE E) (PS E (q + r + 1)) o)) ∧
    (∀ a, bt b n (X (Sum.inl a)) = b.𝒬.tW _ n (X a) ∧
      b.ix n a = ((dn b hL n (Sum.inl a)).1.1, (dn b hL n (Sum.inl a)).2.val + 1, true)) ∧
    ∀ v : Fin q × Fin Rank.r, b.𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (bt b n (X (Sum.inr v))) ∧
      (dn b hL n (Sum.inr v)).1.1 = b.Λ.w n v.1 ∧ (dn b hL n (Sum.inr v)).2 = v.2 := by
  refine ⟨fun o => by simp only [bt, coe_eval₂Hom, eval₂_C]; rfl, fun a => ⟨by simp [bt], dn_inl b hL n a⟩, fun v => ⟨?_, rfl, rfl⟩⟩
  have := (hH.thQ n v.1).1 v.2
  simpa [bt] using this

end InvariantRingOperators
end ChangeOfWeight
end
end
