import Gln.Reciprocity.RegularWeight.Statements.WeightChange.InitialPoint
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Algebra.Patching.PowerSeriesIdealPowers
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
section

open IsLocalRing

noncomputable section
namespace ChangeOfWeight.InitialPointModules

theorem mem_of_krull {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A) (hI : I ≠ ⊤) (a : A)
    (h : ∀ K : ℕ, a ∈ I ⊔ maximalIdeal A ^ K) : a ∈ I := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm : (maximalIdeal A).map (Ideal.Quotient.mk I) ≤ maximalIdeal (A ⧸ I) := by
    rw [Ideal.map_le_iff_le_comap]
    have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (K := maximalIdeal (A ⧸ I))
    exact (IsLocalRing.eq_maximalIdeal this).ge
  have hK : ∀ K : ℕ, Ideal.Quotient.mk I a ∈ maximalIdeal (A ⧸ I) ^ K := by
    intro K
    obtain ⟨i, hi, m, hm', he⟩ := Submodule.mem_sup.1 (h K)
    have e : Ideal.Quotient.mk I a = Ideal.Quotient.mk I m := by
      rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add]
    rw [e]
    have h1 : Ideal.Quotient.mk I m ∈ (maximalIdeal A ^ K).map (Ideal.Quotient.mk I) := Ideal.mem_map_of_mem _ hm'
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hm K h1
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (A ⧸ I)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h0 : Ideal.Quotient.mk I a ∈ (⊥ : Ideal (A ⧸ I)) := hbot ▸ Ideal.mem_iInf.2 hK
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot _).1 h0)

section
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem map_maximalIdeal_le_of_algHom {A : Type} [CommRing A] [IsLocalRing A] [Algebra (LocalLiftingRing.OE E) A] (Ω : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A →+* Ω.R)
    (hφ : ∀ o : LocalLiftingRing.OE E, φ (algebraMap (LocalLiftingRing.OE E) A o) = algebraMap (LocalLiftingRing.OE E) Ω.R o) :
    (maximalIdeal A).map φ ≤ maximalIdeal Ω.R := by
  have hsurj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal Ω.R)).comp φ) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨o, ho⟩ := Ω.res x
    refine ⟨algebraMap (LocalLiftingRing.OE E) A o, ?_⟩
    simp only [RingHom.comp_apply, hφ]
    exact (Ideal.Quotient.eq.2 ho).symm
  let _ := Ideal.Quotient.field (maximalIdeal Ω.R)
  have hmax : (RingHom.ker ((Ideal.Quotient.mk (maximalIdeal Ω.R)).comp φ)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have heq := IsLocalRing.eq_maximalIdeal hmax
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [← heq] at ha
  simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using ha

theorem locPow {A : Type} [CommRing A] [IsLocalRing A] [Algebra (LocalLiftingRing.OE E) A] (Ω : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : A →+* Ω.R)
    (hφ : ∀ o : LocalLiftingRing.OE E, φ (algebraMap (LocalLiftingRing.OE E) A o) = algebraMap (LocalLiftingRing.OE E) Ω.R o) (K : ℕ) {a : A}
    (ha : a ∈ maximalIdeal A ^ K) : φ a ∈ maximalIdeal Ω.R ^ K := by
  have h1 : φ a ∈ (maximalIdeal A ^ K).map φ := Ideal.mem_map_of_mem φ ha
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (map_maximalIdeal_le_of_algHom Ω φ hφ) K h1
end
end ChangeOfWeight.InitialPointModules
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem gen_eq (a : Fin r → ℕ) (i : Fin r) :
    (MvPowerSeries.X (iσ q r i) - MvPowerSeries.C (x.ϖ ^ x.c₁ * (a i : OE E)) : PS E (q + r + 1)) = σs b x a i := by
  show _ = b.σ i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (a i : OE E))
  rw [MvPowerSeries.algebraMap_apply]
  rfl

theorem σs_mem (a : Fin r → ℕ) (i : Fin r) : σs b x a i ∈ Iμ b x a true := by
  unfold Iμ patchingVariableIdeal
  rw [if_pos rfl, ← gen_eq b x a i]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)

theorem y_mem (a : Fin r → ℕ) : b.y ∈ Iμ b x a true := by
  unfold Iμ patchingVariableIdeal
  rw [if_pos rfl]
  exact Ideal.mem_sup_right (Ideal.subset_span rfl)

theorem psiEx (hA : RingAndLocalBaseConditions b x) (a : Fin r → ℕ) : ∃ ψ : b.A.R →ₐ[OE E] b.kS.A.R,
    ψ.comp b.sA = AlgHom.id (OE E) b.kS.A.R ∧ Iμ b x a true ≤ RingHom.ker ψ := by
  obtain ⟨ψ, h1, h2, h3⟩ := hA.univ a b.kS.A (AlgHom.id _ _) (fun _ => 0) 0 (fun _ => zero_mem _) (zero_mem _)
  refine ⟨ψ, h1, ?_⟩
  unfold Iμ patchingVariableIdeal
  rw [if_pos rfl]
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    show ψ (MvPowerSeries.X (iσ q r i) - MvPowerSeries.C (x.ϖ ^ x.c₁ * (a i : OE E))) = 0
    rw [gen_eq b x a i]
    exact h2 i
  · rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker]
    exact h3

theorem Iμ_ne (hA : RingAndLocalBaseConditions b x) (a : Fin r → ℕ) : Iμ b x a true ≠ ⊤ := by
  obtain ⟨ψ, h1, h2⟩ := psiEx b x hA a
  intro h
  have h0 : (1 : b.A.R) ∈ RingHom.ker ψ := h2 (h ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h0
  exact one_ne_zero h0

theorem sub_mem (hA : RingAndLocalBaseConditions b x) (hη : ∀ i, b.W.η i = MvPowerSeries.X (iη q r i) ∧ ∀ k, b.𝒜.η i k = b.W.η i)
    (a : Fin r → ℕ) (ψ : b.A.R →ₐ[OE E] b.kS.A.R) (h1 : ψ.comp b.sA = AlgHom.id (OE E) b.kS.A.R)
    (h2 : Iμ b x a true ≤ RingHom.ker ψ) (z : b.A.R) : z - b.sA (ψ z) ∈ Iμ b x a true := by
  have : IsNoetherianRing b.A.R := b.A.noeth
  refine mem_of_krull _ (Iμ_ne b x hA a) _ fun K => ?_
  obtain ⟨z', hz', hd⟩ := hA.adjoin_dense₂ a z K
  have hψ : ∀ s, ψ (b.sA s) = s := fun s => by rw [← AlgHom.comp_apply, h1]; rfl
  have hk : ∀ w ∈ Iμ b x a true, ψ w = 0 := fun w hw => h2 hw
  have hadj : z' - b.sA (ψ z') ∈ Iμ b x a true := by
    let f1 : b.A.R →ₐ[OE E] b.A.R ⧸ Iμ b x a true := Ideal.Quotient.mkₐ (OE E) _
    let f2 : b.A.R →ₐ[OE E] b.A.R ⧸ Iμ b x a true := f1.comp (b.sA.comp ψ)
    have hle : Algebra.adjoin (OE E) ((Set.range fun ib : Fin q × Fin 1 => b.𝒜.η ib.1 ib.2) ∪
        Set.range (σs b x a) ∪ {b.y}) ≤ AlgHom.equalizer f1 f2 := by
      refine Algebra.adjoin_le ?_
      rintro s ((⟨ib, rfl⟩ | ⟨i, rfl⟩) | hs)
      · have e : b.𝒜.η ib.1 ib.2 = b.sA (MvPowerSeries.X ib.1) := by
          rw [(hη ib.1).2, (hη ib.1).1, hA.sA]
        show f1 (b.𝒜.η ib.1 ib.2) = f1 (b.sA (ψ (b.𝒜.η ib.1 ib.2)))
        rw [e, hψ]
      · show f1 _ = f1 (b.sA (ψ _))
        rw [hk _ (σs_mem b x a i), map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (σs_mem b x a i)
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        show f1 _ = f1 (b.sA (ψ _))
        rw [hk _ (y_mem b x a), map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (y_mem b x a)
    have he : f1 z' = f2 z' := hle hz'
    exact Ideal.Quotient.eq.1 he
  have hm : (z - z') - b.sA (ψ (z - z')) ∈ maximalIdeal b.A.R ^ K :=
    Ideal.sub_mem _ hd (locPow b.A ((b.sA.comp ψ : b.A.R →ₐ[OE E] b.A.R) : b.A.R →+* b.A.R)
      (fun o => (b.sA.comp ψ).commutes o) K hd)
  have e : z - b.sA (ψ z) = (z' - b.sA (ψ z')) + ((z - z') - b.sA (ψ (z - z'))) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  exact Submodule.add_mem_sup hadj hm

theorem quotient_comp_structureMap_bijective (hA : RingAndLocalBaseConditions b x) (hη : ∀ i, b.W.η i = MvPowerSeries.X (iη q r i) ∧ ∀ k, b.𝒜.η i k = b.W.η i)
    (a : Fin r → ℕ) :
    Function.Bijective ((Ideal.Quotient.mk (Iμ b x a true)).comp (b.sA : b.kS.A.R →+* b.A.R)) := by
  obtain ⟨ψ, h1, h2⟩ := psiEx b x hA a
  have hψ : ∀ s, ψ (b.sA s) = s := fun s => by rw [← AlgHom.comp_apply, h1]; rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun w => ?_⟩
  · have hm : b.sA s ∈ Iμ b x a true := Ideal.Quotient.eq_zero_iff_mem.1 hs
    have h0 := h2 hm
    rw [RingHom.mem_ker, hψ] at h0
    exact h0
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨ψ z, ?_⟩
    show Ideal.Quotient.mk _ (b.sA (ψ z)) = Ideal.Quotient.mk _ z
    refine Ideal.Quotient.eq.2 ?_
    rw [← neg_sub]
    exact neg_mem (sub_mem b x hA hη a ψ h1 h2 z)
end ChangeOfWeight.InitialPointModules
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem aug_eq (fd : FiniteDimensional ℚ_[l] E) (hsZ : ∀ i, b.sZ (MvPowerSeries.X i) = b.Z.η i 0)
    (hx : ∀ i k, b.ξs (b.Z.η i k) = 0) (s : b.kS.A.R) : ChangeOfWeight.InitialPointExistence.aug b s = MvPowerSeries.constantCoeff s := by
  let cc : b.kS.A.R →ₐ[OE E] b.kS.A.R :=
    { (algebraMap (OE E) b.kS.A.R).comp MvPowerSeries.constantCoeff with
      commutes' := fun o => by simp [MvPowerSeries.algebraMap_apply] }
  let ca : b.kS.A.R →ₐ[OE E] b.kS.A.R := (Algebra.ofId (OE E) b.kS.A.R).comp (ChangeOfWeight.InitialPointExistence.aug b)
  have h : ca = cc := (ReciprocityAssembly.T.powerSeries_map_existsUnique q fd b.kS.A).2 ca cc fun i => by
    show algebraMap (OE E) b.kS.A.R (b.ξs (b.sZ (MvPowerSeries.X i))) =
      algebraMap (OE E) b.kS.A.R (MvPowerSeries.constantCoeff (MvPowerSeries.X i : PS E q))
    rw [hsZ, hx, MvPowerSeries.constantCoeff_X]
  have h2 := congrArg (fun f : b.kS.A.R →ₐ[OE E] b.kS.A.R => MvPowerSeries.constantCoeff (f s)) h
  simpa [ca, cc, MvPowerSeries.algebraMap_apply] using h2

theorem ker_aug (fd : FiniteDimensional ℚ_[l] E) (hsZ : ∀ i, b.sZ (MvPowerSeries.X i) = b.Z.η i 0)
    (hx : ∀ i k, b.ξs (b.Z.η i k) = 0) :
    RingHom.ker (ChangeOfWeight.InitialPointExistence.aug b) = Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X i : PS E q)) := by
  ext s
  rw [RingHom.mem_ker, aug_eq b fd hsZ hx]
  constructor
  · intro h
    exact NormFunctor.FiB.mem_span_X_of_constantCoeff_eq_zero h
  · intro h
    have hle : Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X i : PS E q)) ≤
        RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin q) (R := OE E)) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact MvPowerSeries.constantCoeff_X i)
    exact hle h

theorem ptS (hA : RingAndLocalBaseConditions b x) (hη : ∀ i, b.W.η i = MvPowerSeries.X (iη q r i) ∧ ∀ k, b.𝒜.η i k = b.W.η i)
    (a : Fin r → ℕ) : ∃ f : b.A.R →ₐ[OE E] OE E, f.comp b.sA = ChangeOfWeight.InitialPointExistence.aug b ∧
      RingHom.ker f = Iμ b x a true ⊔ (RingHom.ker (ChangeOfWeight.InitialPointExistence.aug b)).map b.sA := by
  obtain ⟨ψ, h1, h2⟩ := psiEx b x hA a
  have hψ : ∀ s, ψ (b.sA s) = s := fun s => by rw [← AlgHom.comp_apply, h1]; rfl
  refine ⟨(ChangeOfWeight.InitialPointExistence.aug b).comp ψ, by rw [AlgHom.comp_assoc, h1, AlgHom.comp_id], le_antisymm ?_ ?_⟩
  · intro z hz
    rw [RingHom.mem_ker, AlgHom.comp_apply] at hz
    have e : z = (z - b.sA (ψ z)) + b.sA (ψ z) := by ring
    rw [e]
    exact Submodule.add_mem_sup (sub_mem b x hA hη a ψ h1 h2 z) (Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 hz))
  · refine sup_le (fun z hz => ?_) (Ideal.map_le_iff_le_comap.2 fun s hs => ?_)
    · rw [RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.1 (h2 hz), map_zero]
    · rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, hψ]
      exact hs
end ChangeOfWeight.InitialPointModules

namespace ChangeOfWeight.InitialPointExistence
theorem sdRingHolds : T.SdRing := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB
  have hA := hB.need.A
  refine ⟨InitialPointModules.quotient_comp_structureMap_bijective b x hA hB.okH.eta a, InitialPointModules.ker_aug b hA.fd hB.sZ hB.xs.2, ?_, InitialPointModules.ptS b x hA hB.okH.eta a⟩
  have h := PolarisedDeformation.ca2.fin_pow hA.fd b.A 1
  rwa [pow_one] at h
end ChangeOfWeight.InitialPointExistence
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
open ChangeOfWeight.FiniteLengthDegreeBounds ChangeOfWeight.FiniteExactDegreeBounds

theorem exists_not_vanishesElementwiseAt_of_supported {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
    {Φ : ModuleCat.{0} S → Ob} (hs : FunctorExactFinite 𝒦 Φ) (hk : HKillF 𝒦 ι Φ) (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ) {𝔫 : Ideal S}
    {m : Ideal T} [m.IsPrime]
    (hreg : ∃ l : List S, Ideal.ofList l = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular S l)
    (hsup : 𝒦.Sup m (Φ (ModuleCat.of S (S ⧸ 𝔫)))) :
    ∃ j, ¬ VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S S))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl, hr⟩ := hreg
  have hv := van_regularF hs hk hx m l S hr hcon
  obtain ⟨j, hj⟩ := hsup
  apply (localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj
  have e : (S ⧸ 𝔫) ≃ₗ[S] (S ⧸ (Ideal.ofList l • ⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top, hl])
  exact van_equivF ι hs hk m e j (hv j)

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]

theorem supported_of_quotient_supported (F : FixedWeightSetting E m q k D U A Δ Tp) (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ) (I : Ideal (F.𝒜.𝔇.Tr l))
    (𝔫 : Ideal F.S.R) (P : Ideal (F.𝒜.𝔇.Tr l)) (hP : P.IsPrime) (hΦ : F.CoefficientFunctorLaws Φ I)
    (hreg : ∃ s : List F.S.R, Ideal.ofList s = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular F.S.R s)
    (hsup : F.𝒜.𝒦.Sup P (Φ (ModuleCat.of F.S.R (F.S.R ⧸ 𝔫)))) : F.𝒜.𝒦.Sup P F.V := by
  obtain ⟨hses, hkill, hsx, -, -, hV⟩ := hΦ
  obtain ⟨j, hj⟩ := exists_not_vanishesElementwiseAt_of_supported (ι := F.ιS) hses hkill hsx hreg hsup
  exact ⟨j, (localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mpr fun h0 => hj (h0.of_equiv (hV j).some.symm)⟩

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
namespace ChangeOfWeight.InitialPointExistence

theorem sdSupHolds : ChangeOfWeight.InitialPointExistence.T.SdSup := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB I a' l₀ z hΦ hreg hocc
  exact ChangeOfWeight.SupportIntegralKilling.supported_of_quotient_supported (InitialSetting b x lam a) _ I _ (RingHom.ker z) (RingHom.ker_isPrime z) hΦ hreg hocc.2.1

end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.RootListBlocks

theorem galBot (g : G) : g ∈ Gal (⊥ : Fld) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact g.commutes q

theorem galLe {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_le h

theorem gal_le_gal_realSubfield₂ (L : Fld) : Gal L ≤ Gal (kp L) := galLe inf_le_left

theorem conjMem {K : Fld} (hK : GalOver ⊥ K) (σ h : G) (hh : h ∈ Gal K) : σ * h * σ⁻¹ ∈ Gal K :=
  hK.2 σ (galBot σ) h hh

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem ptVal (b : WeightChangeBaseData E L D Q J S r Λp) (y : b.Z.R.R) :
    (OPt.pt b.ξs : b.Z.R.R →+* Ql l) y = ((b.ξs y : OE E) : Ql l) := rfl

theorem limConst (b : WeightChangeBaseData E L D Q J S r Λp)
    (hxs : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j)))
    (g : G) (hg : g ∈ Gal D.F) (i j) : b.ξs (b.Z.r (fun _ => g) i j) = D.R' g i j := by
  have h := hxs (fun _ => g) (fun _ => hg) i j
  unfold IsUltrafilterLimit at h
  exact Subtype.ext (tendsto_nhds_unique h tendsto_const_nhds)

theorem blkEq (b : WeightChangeBaseData E L D Q J S r Λp) (R' : Rep Rank.r (Ol l))
    (hxs : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j)))
    (hblk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    (hLF : Gal L ≤ Gal D.F) (g : G) (hg : g ∈ Gal L) :
    (b.Z.r fun _ => g).toBlocks₁₁.map (OPt.pt b.ξs : b.Z.R.R →+* Ql l) = (gen R' g).val := by
  rw [← hblk g hg]
  ext i j
  simp only [Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.of_apply, ptVal]
  rw [limConst b hxs g (hLF hg)]

theorem gamEq (b : WeightChangeBaseData E L D Q J S r Λp) {iw : Prop} {R' : Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld}
    (hH : b.HeckeIdealLaws iw R' rad K0) (hLF : Gal L ≤ Gal D.F) (i : b.𝒜.Ig) (c : Fin b.𝒜.dL) :
    b.Z.r (b.𝒜.γg i c) = b.Z.r (fun _ => b.σk c * b.g₀ i * (b.σk c)⁻¹) := by
  apply hH.lv
  · intro n
    obtain ⟨h, hh, he⟩ := (hH.gam i c n).1
    rw [he]
    apply hLF
    have e1 : b.σk c * (b.g₀ i * h) * (b.σk c)⁻¹ =
        (b.σk c * b.g₀ i * (b.σk c)⁻¹) * (b.σk c * h * (b.σk c)⁻¹) := by group
    rw [e1]
    exact mul_mem (hH.tr.2.2 i _) (galLe (hH.fn n).2.2.1 (conjMem (hH.fn n).2.1 _ _ hh))
  · exact fun _ => hLF (hH.tr.2.2 i _)
  · intro n
    obtain ⟨h, hh, he⟩ := (hH.gam i c n).1
    rw [he]
    have e2 : (b.σk c * (b.g₀ i * h) * (b.σk c)⁻¹)⁻¹ * (b.σk c * b.g₀ i * (b.σk c)⁻¹) =
        b.σk c * h⁻¹ * (b.σk c)⁻¹ := by group
    rw [e2]
    exact conjMem (hH.fn n).2.1 _ _ (inv_mem hh)

end ChangeOfWeight.RootListBlocks
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.LatticeTopCoefficient

def zeroMod (A Δ : Type) [CommRing A] [Monoid Δ] : ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F := fun _ => ⊤
  anti := fun _ _ _ => le_rfl
  stab := fun _ _ _ _ => Submodule.mem_top
  fin := fun _ => Finite.of_surjective _ (Submodule.mkQ_surjective _)


theorem latSelf {A Δ : Type} [CommRing A] [Monoid Δ] (p : ℕ) (V : ProfiniteCoefficientModule A Δ) : LatIn p V V := by
  have : Subsingleton (zeroMod A Δ).X := inferInstanceAs (Subsingleton PUnit)
  refine ⟨zeroMod A Δ, 0, ⟨⟨LinearMap.id, fun _ _ => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨0, fun _ _ => Subsingleton.elim _ _, fun i => ⟨0, fun _ _ => trivial⟩⟩, ?_⟩,
    fun _ => Subsingleton.elim _ _⟩
  refine ⟨Function.injective_id, fun w => ⟨0, Subsingleton.elim _ _⟩, ?_, fun i => ⟨i, fun v hv => hv⟩,
    fun i => ⟨0, fun w _ => ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩⟩⟩
  rw [LinearMap.range_id, LinearMap.ker_zero]

theorem linGen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (z : F.𝒜.𝔇.Tr l →+* Ql l)
    (ξ : OPt F.Z.R) (h : ∀ s, z (F.𝒜.𝔇.alg l (F.sA s)) = OPt.pt ξ (F.sZ s)) (o : OE E) :
    z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l) := by
  have h1 := h (algebraMap (OE E) F.S.R o)
  rw [AlgHom.commutes, AlgHom.commutes] at h1
  rw [h1]
  show algebraMap (OE E) (Ql l) (ξ (algebraMap (OE E) F.Z.R.R o)) = (o : Ql l)
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem etaGen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (z : F.𝒜.𝔇.Tr l →+* Ql l)
    (ξ : OPt F.Z.R) (h : ∀ s, z (F.𝒜.𝔇.alg l (F.sA s)) = OPt.pt ξ (F.sZ s)) (i : Fin q) (j : Fin k)
    (hs : F.sZ (F.ηS i j) = F.Z.η i j ∧ F.sA (F.ηS i j) = F.𝒜.η i j) :
    z (F.𝒜.𝔇.alg l (F.𝒜.η i j)) = ((ξ (F.Z.η i j) : OE E) : Ql l) := by
  rw [← hs.2, ← hs.1]; exact h _

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem operator_top_coeff (hN : Need b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (n : ℕ) :
    b.levelwiseMap n (γ n) e = if e = Rank.r then 1 else 0 := by
  have key : b.levelwiseMap n (γ n) Rank.r = 1 ∧ ∀ e > Rank.r, b.levelwiseMap n (γ n) e = 0 := by
    rcases hN.H.hkD n (γ n) (hγ n) with ⟨i, hi⟩ | ⟨a, -, ⟨k, -, -, h1, h2⟩⟩
    · rw [hi]; exact ⟨(hN.H.hkQ n i).2.1, (hN.H.hkQ n i).2.2⟩
    · exact ⟨h1, h2⟩
  split_ifs with h
  · rw [h]; exact key.1
  · exact key.2 e (lt_of_le_of_ne he (Ne.symm h))

theorem thTop (hN : Need b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) :
    b.𝒜.Th γ e = if e = Rank.r then 1 else 0 := by
  rw [hN.H.th]
  simp only [operator_top_coeff b x hN γ e he hγ]
  by_cases h : e = Rank.r
  · simp only [h, if_true, map_one]
    exact map_one _
  · simp only [h, if_false, map_zero]
    exact map_zero _

theorem linOf {lam : Dom b} {a : Fin r → ℕ} {z : Tr b →+* Ql l} (hz : InitialPointExistence.SdPt b x lam a z) : Lin b z := by
  intro o
  exact linGen (InitialPointExistence.InitialSetting b x lam a) z b.ξs hz.lk.2 o

end ChangeOfWeight.LatticeTopCoefficient
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.StandardFibreOccurrence
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

def bt (n : ℕ) : MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E) →+* b.𝒬.WeylInvariantLevelRing (@maximalIdeal _ _ b.kA.lr) n :=
  eval₂Hom ((b.𝒬.tW _ n).comp (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (PS E (q + r + 1))))))
    (Sum.elim (fun a => b.𝒬.tW _ n (X a)) fun v => (-1) ^ (v.2.val + 1) * b.levelwiseMap n ((Q n).φ v.1)⁻¹ (Rank.r - (v.2.val + 1)))

def dn {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (n : ℕ) : b.𝒬.I n ⊕ Fin q × Fin Rank.r → IxS Rank.r S :=
  Sum.elim (fun a => (⟨(b.ix n a).1, (hL.ops n a).2.2.2.2.1⟩,
      ⟨(b.ix n a).2.1 - 1, by have := (hL.ops n a).2.2.1; have := (hL.ops n a).2.1; omega⟩))
    fun v => (⟨b.Λ.w n v.1, (hL.twp.1 n v.1).1⟩, v.2)

theorem bt_X_inl_eq_tW (n : ℕ) (a : b.𝒬.I n) : bt b n (X (Sum.inl a)) = b.𝒬.tW _ n (X a) := by
  simp [bt]

theorem bt_X_inr_eq_neg_one_pow_mul (n : ℕ) (v : Fin q × Fin Rank.r) :
    bt b n (X (Sum.inr v)) = (-1) ^ (v.2.val + 1) * b.levelwiseMap n ((Q n).φ v.1)⁻¹ (Rank.r - (v.2.val + 1)) := by
  simp [bt]

theorem isE_bt_X_inr_and_dn_eq {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) {iw : Prop} {R' : Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld}
    (hH : b.HeckeIdealLaws iw R' rad K0) (n : ℕ) :
    (∀ o, InvariantRing.val _ _ (bt b n (C o)) = b.𝒬.o _ n (algebraMap (OE E) (PS E (q + r + 1)) o)) ∧
    (∀ a, bt b n (X (Sum.inl a)) = b.𝒬.tW _ n (X a) ∧
      b.ix n a = ((dn b hL n (Sum.inl a)).1.1, (dn b hL n (Sum.inl a)).2.val + 1, true)) ∧
    ∀ v : Fin q × Fin Rank.r, b.𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (bt b n (X (Sum.inr v))) ∧
      (dn b hL n (Sum.inr v)).1.1 = b.Λ.w n v.1 ∧ (dn b hL n (Sum.inr v)).2 = v.2 := by
  refine ⟨fun o => ?_, fun a => ⟨bt_X_inl_eq_tW b n a, ?_⟩, fun v => ⟨?_, rfl, rfl⟩⟩
  · simp only [bt, eval₂Hom_C, RingHom.comp_apply]
    rfl
  · have h1 := (hL.ops n a).1
    have h2 := (hL.ops n a).2.1
    simp only [dn, Sum.elim_inl]
    ext
    · rfl
    · simp only; omega
    · exact h1
  · rw [bt_X_inr_eq_neg_one_pow_mul]
    exact (hH.thQ n v.1).1 v.2

def InitialPointLimitLink : Prop := ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (ι : Ql l ≃+* ℂ) (R' : Rep Rank.r (Ol l)) (π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r))
  (wt' : (L →+* ℂ) → Fin Rank.r → ℤ) (E₀ K0 : Fld) (rad : ℝ → ℝ) (lam : Dom b)
  (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (θ' : IxS Rank.r S → OE E),
  (∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) → ∀ z : Tr b →+* Ql l,
  (∀ bb : ∀ n, MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E),
    Tendsto (fun n => ((aeval θ' ((rename (dn b hB.okL n)).toRingHom (bb n)) : OE E) : Ql l)) (b.U : Filter ℕ)
      (nhds (z (upP b.𝒜.𝔇 l b.W.φ (bt b) bb)))) →
  ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ i : Fin Rank.r,
    z ((PlainSetting b x).𝒜.Th γ i) = OPt.pt b.ξs (((PlainSetting b x).Z.r γ).toBlocks₁₁.charpoly.coeff i)

end ChangeOfWeight.StandardFibreOccurrence
end
end
