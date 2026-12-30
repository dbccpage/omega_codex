import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.AnnihilatedModules
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace LeviSectionProjectionLevel
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem ent (x : UUa L) (w : Pl L) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    AutomorphicRepresentationsGL.ev w (UnitaryLift.mat x i j) = (unitaryLocalComponent w x).val (IwahoriModel.VH.ix4 i) (IwahoriModel.VH.ix4 j) := by
  simp [IwahoriModel.VH.unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, UnitaryLift.mat, localComponentGL, ArithmeticGroupCohomology.localComponentGL]

theorem cmpGL_entry (g : GLa L Rank.r) (w : Pl L) (i j : Fin Rank.r) : (localComponentGL w g).val i j = AutomorphicRepresentationsGL.ev w (g.val i j) := by
  simp [localComponentGL, ArithmeticGroupCohomology.localComponentGL]

theorem cutEnt (e : UUa L →* UUa L) (S₀ : Finset (Pl L)) (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (x : UUa L) (w : Pl L) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (x * (e x)⁻¹) i j) = if w ∈ S₀ then (if i = j then 1 else 0) else AutomorphicRepresentationsGL.ev w (UnitaryLift.mat x i j) := by
  rw [ent, ent, map_mul, map_inv, he]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_ne (fun e => h2 (IwahoriModel.VH.ix4.injective e))]
  · rw [inv_one, mul_one]

theorem cut_blk (e : UUa L →* UUa L) (S₀ : Finset (Pl L)) (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (x : UUa L) (a b : Fin Rank.r → UnitaryLift.EvenUnitaryIndex Rank.r) (hab : ∀ i j, a i ≠ b j) (hx : ∀ i j, UnitaryLift.mat x (a i) (b j) = 0) (i j : Fin Rank.r) :
    UnitaryLift.mat (x * (e x)⁻¹) (a i) (b j) = 0 :=
  AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [cutEnt e S₀ he, map_zero]
    split_ifs with h1 h2
    · exact absurd h2 (hab i j)
    · rfl
    · rw [hx, map_zero]

theorem cut_siegel (e : UUa L →* UUa L) (S₀ : Finset (Pl L)) (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (x : UUa L) (hx : x ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : x * (e x)⁻¹ ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
  have h0 : (UnitaryLift.mat x).toBlocks₂₁ = 0 := hx
  show (UnitaryLift.mat (x * (e x)⁻¹)).toBlocks₂₁ = 0
  exact Matrix.ext fun i j => cut_blk e S₀ he x Sum.inr Sum.inl (fun _ _ h => Sum.inr_ne_inl h) (fun i j => congrFun (congrFun h0 i) j) i j

theorem cut_cmp (e : UUa L →* UUa L) (S₀ : Finset (Pl L)) (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (x : UUa L) (w : Pl L) : unitaryLocalComponent w (x * (e x)⁻¹) = if w ∈ S₀ then 1 else unitaryLocalComponent w x := by
  rw [map_mul, map_inv, he]; split_ifs <;> simp

theorem uniq {A : Type} [CommRing A] [StarRing A] (prA : siegel A →* GL (Fin Rank.r) A) (hpr : WeightedShifting.IsSiegelProjection prA) (a b : siegel A)
    (ha : (UnitaryLift.mat a.1).toBlocks₁₂ = 0) (hb : (UnitaryLift.mat b.1).toBlocks₁₂ = 0) (hab : prA a = prA b) : a = b := by
  have ua : UnitaryLift.mat a.1 * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := a.1.2
  have ub : UnitaryLift.mat b.1 * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat b.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := b.1.2
  have sa : (UnitaryLift.mat a.1).toBlocks₂₁ = 0 := a.2
  have sb : (UnitaryLift.mat b.1).toBlocks₂₁ = 0 := b.2
  have h11 : (UnitaryLift.mat a.1).toBlocks₁₁ = (UnitaryLift.mat b.1).toBlocks₁₁ := Matrix.ext fun i j => by
    have h1 := hpr a i j
    have h2 := hpr b i j
    rw [hab] at h1
    exact h1.symm.trans h2
  have eM : UnitaryLift.mat a.1 = fromBlocks (UnitaryLift.mat a.1).toBlocks₁₁ 0 0 (UnitaryLift.mat a.1).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat a.1)]
    rw [ha, sa]
  have eN : UnitaryLift.mat b.1 = fromBlocks (UnitaryLift.mat b.1).toBlocks₁₁ 0 0 (UnitaryLift.mat b.1).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat b.1)]
    rw [hb, sb]
  rw [eM] at ua
  rw [eN] at ub
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add, conjTranspose_zero] at ua ub
  have ua2 := (Matrix.fromBlocks_inj.1 ua).2.1
  have ub2 := (Matrix.fromBlocks_inj.1 ub).2.1
  rw [h11] at ua2
  have hc : (UnitaryLift.mat a.1).toBlocks₂₂ᴴ * (UnitaryLift.mat b.1).toBlocks₁₁ = 1 := mul_eq_one_comm.1 ua2
  have hD : (UnitaryLift.mat a.1).toBlocks₂₂ᴴ = (UnitaryLift.mat b.1).toBlocks₂₂ᴴ := by
    calc (UnitaryLift.mat a.1).toBlocks₂₂ᴴ = (UnitaryLift.mat a.1).toBlocks₂₂ᴴ * ((UnitaryLift.mat b.1).toBlocks₁₁ * (UnitaryLift.mat b.1).toBlocks₂₂ᴴ) := by
          rw [ub2, Matrix.mul_one]
      _ = (UnitaryLift.mat b.1).toBlocks₂₂ᴴ := by rw [← Matrix.mul_assoc, hc, Matrix.one_mul]
  have hD' : (UnitaryLift.mat a.1).toBlocks₂₂ = (UnitaryLift.mat b.1).toBlocks₂₂ := by
    rw [← conjTranspose_conjTranspose (UnitaryLift.mat a.1).toBlocks₂₂, hD, conjTranspose_conjTranspose]
  have hMN : UnitaryLift.mat a.1 = UnitaryLift.mat b.1 := by rw [eM, eN, h11, hD']
  exact Subtype.ext (Subtype.ext (Units.ext hMN))

theorem mem_prodUU_iff {J : ∀ w : Pl L, Subgroup (GL (Fin (2 * Rank.r)) (Fv L w))} (x : UUa L) : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := by
  unfold IwahoriModel.VH.unitaryProductLevel₂; simp only [Subgroup.mem_iInf, Subgroup.mem_comap]

theorem mem_prodGL {J : ∀ w : Pl L, Subgroup (GL (Fin Rank.r) (Fv L w))} (x : GLa L Rank.r) : x ∈ prodGL J ↔ ∀ w, localComponentGL w x ∈ J w := by
  unfold ArithmeticGroupCohomology.prodGL; simp only [Subgroup.mem_iInf, Subgroup.mem_comap]

theorem mem_levelFullAtPrime₂ {l : ℕ} {Jt : AutomorphicCohomology.LocalLevelFamily L} (x : UUa L) : x ∈ levelFullAtPrime l Jt ↔ ∀ w, w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w x ∈ Jt w := by
  unfold Classicality.levelFullAtPrime; rw [mem_prodUU_iff]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  split_ifs with hw
  · exact Subgroup.mem_top _
  · exact h w hw

theorem mem_hU_iff {l : ℕ} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (x : UUa L) :
    x ∈ hU l S Jt ↔ ∀ w, w ∈ S → w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w x ∈ Jt w := by
  unfold Classicality.hU; rw [mem_prodUU_iff]
  refine ⟨fun h w hS hw => by simpa [hS, hw] using h w, fun h w => ?_⟩
  split_ifs with hw
  · exact h w hw.1 hw.2
  · exact Subgroup.mem_top _

theorem mem_levP_iff {l : ℕ} {J : LvJ L Rank.r} (x : GLa L Rank.r) : x ∈ levelAwayFromPrime l J ↔ ∀ w, w ∉ UnitaryTraceFormula.ovP L l → localComponentGL w x ∈ J w := by
  unfold NormFunctor.levelAwayFromPrime; rw [mem_prodGL]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  split_ifs with hw
  · exact Subgroup.mem_top _
  · exact h w hw
end
end LeviSectionProjectionLevel

theorem leviProjectionRespectsLevel_holds : LeviProjectionRespectsLevel := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 p hp hpH
  obtain ⟨S₀, hS₀, hsh⟩ := h7.shp
  have hmem : ∀ w, w ∈ S₀ ↔ w ∈ UnitaryTraceFormula.ovP L l := fun w => by rw [← hS₀]; rfl
  obtain ⟨e, he, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.unitarySPartExists_holds₂ _ S₀ hsh.cj
  have hy := LeviSectionProjectionLevel.cut_siegel e S₀ he p.1 p.2
  have hyJ : p.1 * (e p.1)⁻¹ ∈ unitaryProductLevel₂ Jt := by
    rw [LeviSectionProjectionLevel.mem_prodUU_iff]
    intro w
    rw [LeviSectionProjectionLevel.cut_cmp e S₀ he]
    split_ifs with hw
    · exact (Jt w).one_mem
    · exact (LeviSectionProjectionLevel.mem_levelFullAtPrime₂ _).1 hp w ((hmem w).not.1 hw)
  have key := h7.pr ⟨_, hy⟩ hyJ
  rw [LeviSectionProjectionLevel.mem_levP_iff]
  intro w hw
  have hw' : w ∉ S₀ := (hmem w).not.2 hw
  have : localComponentGL w (𝒢.prA p) = localComponentGL w (𝒢.prA ⟨_, hy⟩) := Units.ext (Matrix.ext fun i j => by
    rw [LeviSectionProjectionLevel.cmpGL_entry, LeviSectionProjectionLevel.cmpGL_entry, 𝒢.isSiegelProjectionA, 𝒢.isSiegelProjectionA]
    show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat p.1 _ _) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (p.1 * (e p.1)⁻¹) _ _)
    rw [LeviSectionProjectionLevel.cutEnt e S₀ he, if_neg hw'])
  rw [this]
  exact (LeviSectionProjectionLevel.mem_prodGL _).1 key w

theorem rmSec : LeviSectionRespectsLevel := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 h1 h2 h3 h4 h5 h6 h7 h8 k hk
  obtain ⟨S₀, hS₀, hsh⟩ := h7.shp
  have hmem : ∀ w, w ∈ S₀ ↔ w ∈ UnitaryTraceFormula.ovP L l := fun w => by rw [← hS₀]; rfl
  obtain ⟨e, he, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.unitarySPartExists_holds₂ _ S₀ hsh.cj
  have hy := LeviSectionProjectionLevel.cut_siegel e S₀ he (𝒢.sA k).1 (𝒢.sA k).2
  have hk'' : 𝒢.prA ⟨_, hy⟩ ∈ prodGL Jl := by
    rw [LeviSectionProjectionLevel.mem_prodGL]
    intro w
    by_cases hw : w ∈ S₀
    · have : localComponentGL w (𝒢.prA ⟨_, hy⟩) = 1 := Units.ext (Matrix.ext fun i j => by
        rw [LeviSectionProjectionLevel.cmpGL_entry, 𝒢.isSiegelProjectionA]
        show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat ((𝒢.sA k).1 * (e (𝒢.sA k).1)⁻¹) _ _) = _
        rw [LeviSectionProjectionLevel.cutEnt e S₀ he, if_pos hw]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (fun h => hij (Sum.inl_injective h)), Units.val_one, Matrix.one_apply_ne hij])
      rw [this]
      exact (Jl w).one_mem
    · have : localComponentGL w (𝒢.prA ⟨_, hy⟩) = localComponentGL w k := Units.ext (Matrix.ext fun i j => by
        rw [LeviSectionProjectionLevel.cmpGL_entry, LeviSectionProjectionLevel.cmpGL_entry, 𝒢.isSiegelProjectionA]
        show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat ((𝒢.sA k).1 * (e (𝒢.sA k).1)⁻¹) _ _) = _
        rw [LeviSectionProjectionLevel.cutEnt e S₀ he, if_neg hw, ← 𝒢.isSiegelProjectionA, (𝒢.hsA k).1])
      rw [this]
      exact (LeviSectionProjectionLevel.mem_levP_iff _).1 hk w ((hmem w).not.1 hw)
  have hsec := h7.sec _ hk''
  have hb12 : (UnitaryLift.mat ((𝒢.sA k).1 * (e (𝒢.sA k).1)⁻¹)).toBlocks₁₂ = 0 :=
    Matrix.ext fun i j => LeviSectionProjectionLevel.cut_blk e S₀ he _ Sum.inl Sum.inr (fun _ _ h => Sum.inl_ne_inr h)
      (fun i j => congrFun (congrFun (𝒢.hsA k).2 i) j) i j
  have hu : 𝒢.sA (𝒢.prA ⟨_, hy⟩) = ⟨_, hy⟩ := LeviSectionProjectionLevel.uniq 𝒢.prA 𝒢.isSiegelProjectionA _ _ (𝒢.hsA _).2 hb12 ((𝒢.hsA _).1)
  rw [hu] at hsec
  have hx : ∀ w, w ∉ S₀ → unitaryLocalComponent w (𝒢.sA k).1 ∈ Jt w := fun w hw => by
    have := (LeviSectionProjectionLevel.mem_prodUU_iff _).1 hsec w
    rwa [LeviSectionProjectionLevel.cut_cmp e S₀ he, if_neg hw] at this
  exact ⟨(LeviSectionProjectionLevel.mem_levelFullAtPrime₂ _).2 fun w hw => hx w ((hmem w).not.2 hw),
    (LeviSectionProjectionLevel.mem_hU_iff _).2 fun w _ hw => hx w ((hmem w).not.2 hw)⟩
theorem rmB_of_siegelIwasawaDecomposition (hT1 : SiegelRestrictionAgreement) (hIw : SiegelIwasawaDecomposition) : Classicality.SectionRestrictionMapDefs.RmB := rmB_of_siegelAgreement_of_leviBijective hT1 (leviRestrictionBijective_of hIw rmSec leviProjectionRespectsLevel_holds)
end IntegralDuality

end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UOperatorLinearity
open IntegralDuality.RestrictionEquivariance IntegralDuality.DiamondLinearity IntegralDuality.SatakeOperatorLinearity
theorem doubleCoset_one_singleton {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : NormFunctor.HyperspecialFactorData w m 𝒢 K) (J : Subgroup (NormFunctor.GQ w m)) : D.IsDoubleCosetList J 1 {1} := by
  refine ⟨{1}, by simp [map_one], fun z hz => ⟨1, J.one_mem, 1, J.one_mem, by simpa using hz⟩, fun c hc => ⟨1, ⟨Finset.mem_singleton_self 1, by simpa using hc⟩, ?_⟩⟩
  rintro z ⟨hz, -⟩
  simpa using hz
theorem cancel_u {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (u : Rˣ) {a b : M} (h : (u : R) • a = (u : R) • b) :
    a = b := by
  have := congrArg (fun v => ((u⁻¹ : Rˣ) : R) • v) h
  simpa [← mul_smul] using this
theorem nsmul_eq_self_quotient_pow_smul_top {A : Type} [CommRing A] (J : Ideal A) (X : Type) [AddCommGroup X] [Module A X] (l n k N : ℕ)
    (hl : k = 0 ∨ (l : A) ^ n ∈ J ^ k) (hN : l ^ n ∣ N - 1) (hN1 : 1 ≤ N) (v : X ⧸ (J ^ k • ⊤ : Submodule A X)) : N • v = v := by
  have h0 : (l ^ n) • v = 0 := by
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Nat.cast_smul_eq_nsmul A, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Nat.cast_pow]
      rcases hl with h | h
      · subst h; simp
      · exact Submodule.smul_mem_smul h trivial
  obtain ⟨t, ht⟩ := hN
  have : N = 1 + l ^ n * t := by omega
  rw [this, add_smul, one_smul, mul_comm, mul_smul, h0, smul_zero, add_zero]
theorem nsmul_eq_self_redF_pow {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A) (l n k N : ℕ)
    (hl : k = 0 ∨ (l : A) ^ n ∈ J ^ k) (hN : l ^ n ∣ N - 1) (hN1 : 1 ≤ N) (v : (moduleReductionFunctor (J ^ k)).obj X) : N • v = v :=
  nsmul_eq_self_quotient_pow_smul_top J X l n k N hl hN hN1 v
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
theorem good_of (hm : 0 < m) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) : Classicality.HeckeValueSums.Good 𝒬 J := by
  refine ⟨hm, fun n => ?_⟩
  have hmem : ((l ^ n : ℕ) : A) ∈ J ^ Λ.κ n := by
    rcases hl n with h | h
    · rw [h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rwa [Nat.cast_pow]
  have h : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (J ^ Λ.κ n)), Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  show ((l ^ n : ℕ) : MvPolynomial (𝒬.I n) (A ⧸ J ^ Λ.κ n)) = 0
  rw [← map_natCast MvPolynomial.C, h, map_zero]
end
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
theorem cosetSystem_acts_prod (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : Classicality.HeckeValueSums.Good 𝒬 J) (n : ℕ) (i : Fin q) (c : ℕ) (hc : c ≤ m) :
    ∃ Y : Multiset ℋ, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m c)) Y ∧
      ∀ X, Acts (e n X) (∏ a ∈ TameTaylorWilesSystems.firstS m c, (𝒬.t J n (i, a) : 𝒬.R J n)) Y := by
  cases c with
  | zero =>
    have h0 : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext a; simp [TameTaylorWilesSystems.firstS]
    refine ⟨{1}, ?_, fun X => ?_⟩
    · rw [h0, NormFunctor.DiagonalPermutationIdentities.uniformizerElement_empty]; exact doubleCoset_one_singleton _ _
    · rw [h0, Finset.prod_empty]; exact acts_one _
  | succ j =>
    obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (Classicality.WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m (j + 1))))
    exact ⟨Y, hY, fun X x z => hC.upOperator n X (i, ⟨j, hc⟩) x z Y hY⟩
end
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)
  (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
  (π : siegel L →* GLq L Rank.r) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (hN : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, b (x • z) = b z)
set_option maxHeartbeats 1000000 in
theorem lhs_uOperator (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (g : AdelicGLBiSet L Rank.r) (cc u : 𝒬t.R J n) (c₂' : 𝒬₂.R J n)
    (Y : Multiset (hU l S Jt)) (Yc : Multiset (GLa L Rank.r)) (hY : Acts (Pk₁.e n X) u Y) (hYc : Acts (Pk₂.e n X) c₂' Yc) :
    Pk₂.e n X (c₂' • (rC Pk₁ Pk₂ sA b hκ hb hL π n X (u • x) : ((Pk₂.𝒞.F n).obj X).V)) g =
      castPowQuotient J X (congrFun hκ n).symm
        ((Yc.map fun h' => (Y.map fun k => Pk₁.e n X x (b (k⁻¹ • siegelSectionPoint sA (hU l S Jt) (gv g * h')))).sum).sum) := by
  refine (hYc _ g).trans ?_
  rw [castPowQuotient_sum]
  refine congrArg _ (Multiset.map_congr rfl fun h' _ => ?_)
  refine (congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X (u • x)) (h'⁻¹ • g)).trans ?_
  refine congrArg (castPowQuotient J X (congrFun hκ n).symm) ((hY x _).trans (congrArg _ (Multiset.map_congr rfl fun k _ => ?_)))
  refine congrArg (Pk₁.e n X x) ((hb _ _).symm.trans (congrArg (fun z => b (k⁻¹ • siegelSectionPoint sA (hU l S Jt) z)) ?_))
  rw [gv_smul₂, inv_inv]
set_option maxHeartbeats 1000000 in
theorem rhs_uOperator (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk₁.𝒞.F n).obj X).V) (g : AdelicGLBiSet L Rank.r) (uA uB : 𝒬₂.R J n)
    (YA YB : Multiset (GLa L Rank.r)) (hA : Acts (Pk₂.e n X) uA YA) (hB : Acts (Pk₂.e n X) uB YB) :
    Pk₂.e n X ((uA * uB) • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) g =
      castPowQuotient J X (congrFun hκ n).symm
        ((YA.map fun h₁ => (YB.map fun h₂ => Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) (gv g * h₁ * h₂)))).sum).sum) := by
  refine (acts_mul (Pk₂.e n X) hA hB _ g).trans ?_
  rw [castPowQuotient_sum]
  refine congrArg _ (Multiset.map_congr rfl fun h₁ _ => ?_)
  rw [castPowQuotient_sum]
  refine congrArg _ (Multiset.map_congr rfl fun h₂ _ => ?_)
  refine (congrFun (rC_val Pk₁ Pk₂ sA b hκ hb hL π n X x) _).trans ?_
  exact congrArg (fun z => castPowQuotient J X (congrFun hκ n).symm (Pk₁.e n X x (b (siegelSectionPoint sA (hU l S Jt) z)))) (gv_inv_smul_inv_smul g h₁ h₂)
end
theorem cancel_prod {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] (s : Finset ι) (f : ι → Rˣ) {a b : M}
    (h : (∏ i ∈ s, (f i : R)) • a = (∏ i ∈ s, (f i : R)) • b) : a = b :=
  cancel_u (∏ i ∈ s, f i) (by rw [Units.coe_prod]; exact h)
theorem absNorm_pos {L : Type} [Field L] [NumberField L] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    1 ≤ Ideal.absNorm w.asIdeal :=
  Nat.one_le_iff_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)
  (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
  (π : siegel L →* GLq L Rank.r) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (hN : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, b (x • z) = b z)
set_option maxHeartbeats 1000000 in
include hN in
theorem aux_level_invariant_function (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (hTr : ∀ n (i : Fin q) (k : ℕ), k ≤ 2 * Rank.r →
      (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) =
        (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) *
          ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n))
    (hUc : ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
      (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
      ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
        (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum)
    (n : ℕ) (X : ModuleCat.{0} A) (i : Fin q) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 * Rank.r) (x : ((Pk₁.𝒞.F n).obj X).V)
    (Y : Multiset (hU l S Jt)) (Yc YA YB : Multiset (GLa L Rank.r))
    (hY : (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y)
    (hYc : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc)
    (hYA : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA)
    (hYB : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB)
    (hYa : Acts (Pk₁.e n X) (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) Y)
    (hYca : Acts (Pk₂.e n X) (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) Yc)
    (hYAa : Acts (Pk₂.e n X) (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) YA)
    (hYBa : Acts (Pk₂.e n X) (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) YB)
    (hq : ∀ v : CoefficientReduction Λ J n X, Ideal.absNorm (Λ.w n i).asIdeal • v = v) (g : AdelicGLBiSet L Rank.r) :
    Pk₂.e n X ((∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) •
      (rC Pk₁ Pk₂ sA b hκ hb hL π n X ((∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) • x) :
        ((Pk₂.𝒞.F n).obj X).V)) g =
      Pk₂.e n X (((∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n))) •
        (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) g := by
  refine (lhs_uOperator Pk₁ Pk₂ sA b hκ hb hL π n X x g 0 _ _ Y Yc hYa hYca).trans (Eq.trans ?_
    ((congrArg (fun r => Pk₂.e n X (r • (rC Pk₁ Pk₂ sA b hκ hb hL π n X x : ((Pk₂.𝒞.F n).obj X).V)) g) (hTr n i k hk)).trans
      (rhs_uOperator Pk₁ Pk₂ sA b hκ hb hL π n X x g _ _ YA YB hYAa hYBa)).symm)
  exact congrArg (castPowQuotient J X (congrFun hκ n).symm) (hUc n i k (CoefficientReduction Λ J n X) (fun z => Pk₁.e n X x (b z)) Y Yc YA YB hk1 hk hq
    (f_uni Pk₁ b prA hN n X x) (f_lev Pk₁ b hb n X x) hY hYc hYA hYB (gv g))
include hκ in
theorem good₂ [Fact l.Prime] (hr : 0 < Rank.r) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) : Classicality.HeckeValueSums.Good 𝒬₂ J :=
  good_of hr fun n => by rw [hκ]; exact hl n
set_option maxHeartbeats 1000000 in
include hN in
theorem lin_u [Fact l.Prime] (hr : 0 < Rank.r) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (hTr : ∀ n (i : Fin q) (k : ℕ), k ≤ 2 * Rank.r →
      (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) =
        (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) *
          ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n))
    (hUc : ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
      (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
      ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
        (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum)
    (n : ℕ) (X : ModuleCat.{0} A) (i : Fin q) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2 * Rank.r) (x : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X ((∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) • x) =
      ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) • rC Pk₁ Pk₂ sA b hκ hb hL π n X x := by
  have hq : ∀ v : CoefficientReduction Λ J n X, Ideal.absNorm (Λ.w n i).asIdeal • v = v := fun v =>
    nsmul_eq_self_redF_pow J X l n (Λ.κ n) _ (hl n) (Λ.tw n i).dvd (absNorm_pos _) v
  have hg₁ : Classicality.HeckeValueSums.Good 𝒬t J := good_of (by omega) hl
  have hg₂ : Classicality.HeckeValueSums.Good 𝒬₂ J := good₂ hκ hr hl
  have e1 := cosetSystem_acts_prod Pk₁.hC hg₁ n i k hk
  have e2 := cosetSystem_acts_prod Pk₂.hC hg₂ n (Fin.natAdd q i) Rank.r le_rfl
  have e3 := cosetSystem_acts_prod Pk₂.hC hg₂ n (Fin.castAdd q i) (min k Rank.r) (min_le_right _ _)
  have e4 := cosetSystem_acts_prod Pk₂.hC hg₂ n (Fin.natAdd q i) (2 * Rank.r - max k Rank.r) (by omega)
  exact e1.elim fun Y hY => e2.elim fun Yc hYc => e3.elim fun YA hYA => e4.elim fun YB hYB =>
    cancel_prod _ (fun a => 𝒬₂.t J n (Fin.natAdd q i, a)) ((Pk₂.hC.inj n X (funext (aux_level_invariant_function Pk₁ Pk₂ sA b hκ hb hL π prA hN ρ hTr hUc
      n X i k hk1 hk x Y Yc YA YB hY.1 hYc.1 hYA.1 hYB.1 (hY.2 X) (hYc.2 X) (hYA.2 X) (hYB.2 X) hq))).trans (mul_smul _ _ _))
end
end UOperatorLinearity
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace GeneratorSemilinearity
open NormFunctor
section
variable {σ K R₂ M₁ M₂ : Type} [CommRing K] [CommRing R₂] {q m M : ℕ} [NeZero M]
  [AddCommGroup M₁] [hM : Module (LevelLaurentRing (MvPolynomial σ K) q m M) M₁] [AddCommGroup M₂] [Module R₂ M₂]
  (ρ : LevelLaurentRing (MvPolynomial σ K) q m M →+* R₂) (τ : M₁ →+ M₂)
theorem lin_gen
    (hC : ∀ (s : K) (x : M₁), τ (algebraMap (MvPolynomial σ K) (LevelLaurentRing (MvPolynomial σ K) q m M) (MvPolynomial.C s) • x) =
      ρ (algebraMap (MvPolynomial σ K) _ (MvPolynomial.C s)) • τ x)
    (hX : ∀ (i : σ) (x : M₁), τ (algebraMap (MvPolynomial σ K) (LevelLaurentRing (MvPolynomial σ K) q m M) (MvPolynomial.X i) • x) =
      ρ (algebraMap (MvPolynomial σ K) _ (MvPolynomial.X i)) • τ x)
    (hd : ∀ z (x : M₁), τ ((laurentDeltaUnit (MvPolynomial σ K) q m M z : LevelLaurentRing (MvPolynomial σ K) q m M) • x) =
      ρ (laurentDeltaUnit (MvPolynomial σ K) q m M z : LevelLaurentRing (MvPolynomial σ K) q m M) • τ x)
    (hu : ∀ (i : Fin q) (k : ℕ), 1 ≤ k → k ≤ m → ∀ x : M₁,
      τ ((∏ a ∈ TameTaylorWilesSystems.firstS m k, (levelLaurentUnit (MvPolynomial σ K) q m M (i, a) : LevelLaurentRing (MvPolynomial σ K) q m M)) • x) =
        ρ (∏ a ∈ TameTaylorWilesSystems.firstS m k, (levelLaurentUnit (MvPolynomial σ K) q m M (i, a) : LevelLaurentRing (MvPolynomial σ K) q m M)) • τ x)
    (r : LevelLaurentRing (MvPolynomial σ K) q m M) (x : M₁) : τ (r • x) = ρ r • τ x := by
  let S : Subalgebra (MvPolynomial σ K) (LevelLaurentRing (MvPolynomial σ K) q m M) :=
    { carrier := {r | ∀ x, τ (r • x) = ρ r • τ x}
      mul_mem' := fun {r s} hr hs x => by rw [mul_smul, hr, hs, ← mul_smul, map_mul]
      add_mem' := fun {r s} hr hs x => by rw [add_smul, map_add, hr, hs, map_add, add_smul]
      algebraMap_mem' := fun c => by
        induction c using MvPolynomial.induction_on with
        | C s => exact hC s
        | add p p' hp hp' => intro x; rw [map_add, add_smul, map_add, hp, hp', map_add, add_smul]
        | mul_X p i hp => intro x; rw [map_mul, mul_smul, hp, hX, ← mul_smul, ← map_mul, map_mul] }
  have hinv : ∀ v : (LevelLaurentRing (MvPolynomial σ K) q m M)ˣ, v.val ∈ S → (v⁻¹).val ∈ S := fun v hv x => by
    have h1 := hv ((v⁻¹).val • x)
    rw [← mul_smul, v.mul_inv, one_smul] at h1
    rw [h1, ← mul_smul, ← map_mul, v.inv_mul, map_one, one_smul]
  have hU : ∀ (i : Fin q) (k : ℕ), k ≤ m →
      (∏ a ∈ TameTaylorWilesSystems.firstS m k, levelLaurentUnit (MvPolynomial σ K) q m M (i, a)).val ∈ S := fun i k hk => by
    rcases Nat.eq_zero_or_pos k with h0 | h1
    · subst h0
      have : TameTaylorWilesSystems.firstS m 0 = ∅ := by ext a; simp [TameTaylorWilesSystems.firstS]
      rw [this, Finset.prod_empty]; exact S.one_mem
    · rw [Units.coe_prod]; exact hu i k h1 hk
  have ht : ∀ z, (levelLaurentUnit (MvPolynomial σ K) q m M z).val ∈ S := fun z => by
    have h1 := S.mul_mem (hU z.1 (z.2.val + 1) z.2.2) (hinv _ (hU z.1 z.2.val z.2.2.le))
    rwa [← Units.val_mul, DiagonalPermutationIdentities.firstS_succ _ z.2.2, Finset.prod_insert (DiagonalPermutationIdentities.notMem_firstS _ z.2.2), mul_inv_cancel_right] at h1
  have hS : S = ⊤ := DiamondLaurentRing.sub_top (T := MvPolynomial σ K) (ι := PlaceRankIndex q m) (M := M) S (fun z => hd z) ht fun z => hinv _ (ht z)
  have : r ∈ S := hS ▸ Algebra.mem_top
  exact this x
end
theorem posB_cases {m : ℕ} (c : Fin (2 * m)) : ∃ a : Fin m, c = posB m false a ∨ c = posB m true a := by
  by_cases h : c.val < m
  · exact ⟨⟨c.val, h⟩, Or.inl (Fin.ext (by simp [posB]))⟩
  · exact ⟨⟨c.val - m, by omega⟩, Or.inr (Fin.ext (by simp [posB]; omega))⟩
theorem quot_all {A : Type} [CommRing A] (I : Ideal A) (P : A ⧸ I → Prop) (h : ∀ a, P (Ideal.Quotient.mk I a)) (s : A ⧸ I) : P s := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s; exact h a
end GeneratorSemilinearity
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.SectionRestrictionMapDefs Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace HeckeSemilinearityAssembly
open IntegralDuality.RestrictionEquivariance IntegralDuality.DiamondLinearity IntegralDuality.SatakeOperatorLinearity IntegralDuality.UOperatorLinearity IntegralDuality.GeneratorSemilinearity
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂)
  (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (hκ : Λ₂.κ = Λ.κ)
  (hb : ∀ (k : hU l S Jt) z, b (k • z) = k • b z)
  (hL : ∀ n, ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)),
    ∃ k' ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), k'.1 = (sA k).1)
  (π : siegel L →* GLq L Rank.r) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (hN : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, b (x • z) = b z)
  {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
set_option maxHeartbeats 1000000 in
theorem lin_del (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hDia : ∀ n (i : Fin q) (a : Fin Rank.r),
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q i, a)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ false a))).1 ∧
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q i, a.rev)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ true a)))⁻¹.1)
    (n : ℕ) (X : ModuleCat.{0} A) (z : PlaceRankIndex q (2 * Rank.r)) (x : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X ((𝒬t.δ J n z : 𝒬t.R J n) • x) = ρ n (𝒬t.δ J n z : 𝒬t.R J n) • rC Pk₁ Pk₂ sA b hκ hb hL π n X x := by
  obtain ⟨i, c⟩ := z
  rcases posB_cases c with ⟨a, rfl | rfl⟩
  · exact (rC_delta_smul Pk₁ Pk₂ sA b hκ hb hL π n X x (i, posB _ false a) (Fin.castAdd q i, a) (hDia n i a).1).trans
      (congrArg (fun r => r • rC Pk₁ Pk₂ sA b hκ hb hL π n X x) (hR.fst n i a).1.symm)
  · exact (rC_delta_smul_eq_inv_smul Pk₁ Pk₂ sA b hκ hb hL π n X x (i, posB _ true a) (Fin.natAdd q i, a.rev) (hDia n i a).2).trans
      (congrArg (fun r => r • rC Pk₁ Pk₂ sA b hκ hb hL π n X x) (Units.mul_eq_one_iff_eq_inv.1 (hR.snd n i a).1).symm)
set_option maxHeartbeats 1000000 in
include hN in
theorem lin_all [Fact l.Prime] (hr : 0 < Rank.r) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hDia : ∀ n (i : Fin q) (a : Fin Rank.r),
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q i, a)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ false a))).1 ∧
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q i, a.rev)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ true a)))⁻¹.1)
    (hTr : ∀ n (i : Fin q) (k : ℕ), k ≤ 2 * Rank.r →
      (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) =
        (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) *
          ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n))
    (hUc : ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
      (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
      ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
        (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum)
    (hSat : ∀ (n : ℕ) (i : 𝒬t.I n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V),
      (∀ a ≤ Rank.r, (a = 0 ∧ X₁ a = {1}) ∨ ∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true) ∧ X₁ a = 𝒬₂.X n j) →
      (∀ a ≤ Rank.r, (a = 0 ∧ X₂ a = {1}) ∨ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false) ∧ X₂ a = 𝒬₂.X n j) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      ∀ g : GLa L Rank.r, ((𝒬t.X n i).map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) g)).sum =
        ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
          Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal ^ (a * (Rank.r - b)) •
            ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum else 0)
    (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬t.R J n) (x : ((Pk₁.𝒞.F n).obj X).V) :
    rC Pk₁ Pk₂ sA b hκ hb hL π n X (r • x) = ρ n r • rC Pk₁ Pk₂ sA b hκ hb hL π n X x := by
  haveI : NeZero (l ^ n) := ⟨(pow_pos (Fact.out : l.Prime).pos n).ne'⟩
  exact lin_gen (ρ n) (rC Pk₁ Pk₂ sA b hκ hb hL π n X)
    (quot_all _ (fun s => ∀ x, rC Pk₁ Pk₂ sA b hκ hb hL π n X (algebraMap (𝒬t.T J n) (𝒬t.R J n) (MvPolynomial.C s) • x) =
        ρ n (algebraMap (𝒬t.T J n) (𝒬t.R J n) (MvPolynomial.C s)) • rC Pk₁ Pk₂ sA b hκ hb hL π n X x)
      fun a x => (lin_o Pk₁ Pk₂ sA b hκ hb hL π n X a x).trans
        (congrArg (fun r => r • rC Pk₁ Pk₂ sA b hκ hb hL π n X x) (hR.o n a).symm))
    (fun i x => lin_op Pk₁ Pk₂ sA b hκ hb hL π prA hN ρ hR hSat n X i x)
    (fun z x => lin_del Pk₁ Pk₂ sA b hκ hb hL π ρ hR hDia n X z x)
    (fun i k hk1 hk x => lin_u Pk₁ Pk₂ sA b hκ hb hL π prA hN hr hl ρ hTr hUc n X i k hk1 hk x) r x
set_option maxHeartbeats 1000000 in
include hκ hb hL hN in
theorem rmC_iwahoriPowerLevel [Fact l.Prime] (hr : 0 < Rank.r) (hl : ∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) (hZ : IsUnipotentQuotient _ prA Z₁ b)
    (hsA : ∀ g, prA (sA g) = g) (hpr : ∀ γ, prA (siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L Rank.r (π γ)) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ)
    (hDia : ∀ n (i : Fin q) (a : Fin Rank.r),
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q i, a)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ false a))).1 ∧
      (sA ((𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.natAdd q i, a.rev)))).1 = ((𝒬t.D n).j (diamondElementPi (Λ.u n) (i, posB _ true a)))⁻¹.1)
    (hTr : ∀ n (i : Fin q) (k : ℕ), k ≤ 2 * Rank.r →
      (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r Rank.r, (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n)) *
          ρ n (∏ a ∈ TameTaylorWilesSystems.firstS (2 * Rank.r) k, (𝒬t.t J n (i, a) : 𝒬t.R J n)) =
        (∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (min k Rank.r), (𝒬₂.t J n (Fin.castAdd q i, a) : 𝒬₂.R J n)) *
          ∏ a ∈ TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r), (𝒬₂.t J n (Fin.natAdd q i, a) : 𝒬₂.R J n))
    (hUc : ∀ (n : ℕ) (i : Fin q) (k : ℕ) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V) (Y : Multiset (hU l S Jt))
      (Yc YA YB : Multiset (GLa L Rank.r)), 1 ≤ k → k ≤ 2 * Rank.r → (∀ v : V, Ideal.absNorm (Λ.w n i).asIdeal • v = v) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      (𝒬t.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS (2 * Rank.r) k)) Y →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r Rank.r)) Yc →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q i) (TameTaylorWilesSystems.firstS Rank.r (min k Rank.r))) YA →
      (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) Rank.r (l ^ n)) (piQ (Λ₂.π n) (Fin.natAdd q i) (TameTaylorWilesSystems.firstS Rank.r (2 * Rank.r - max k Rank.r))) YB →
      ∀ g : GLa L Rank.r, (Yc.map fun h' => (Y.map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) (g * h'))).sum).sum =
        (YA.map fun h₁ => (YB.map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum)
    (hSat : ∀ (n : ℕ) (i : 𝒬t.I n) (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (V : Type) [AddCommGroup V] (f : OpenSiegelOrbit (hU l S Jt) → V),
      (∀ a ≤ Rank.r, (a = 0 ∧ X₁ a = {1}) ∨ ∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true) ∧ X₁ a = 𝒬₂.X n j) →
      (∀ a ≤ Rank.r, (a = 0 ∧ X₂ a = {1}) ∨ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false) ∧ X₂ a = 𝒬₂.X n j) →
      (∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) →
      (∀ h ∈ (𝒬t.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)), ∀ z, f (h • z) = f z) →
      ∀ g : GLa L Rank.r, ((𝒬t.X n i).map fun h => f (h⁻¹ • siegelSectionPoint sA (hU l S Jt) g)).sum =
        ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = (twistedPlaceIndex n i).2 then
          Ideal.absNorm (twistedPlaceIndex n i).1.asIdeal ^ (a * (Rank.r - b)) •
            ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => f (siegelSectionPoint sA (hU l S Jt) (g * h₁ * h₂))).sum).sum else 0) :
    ∃ rC, IsSectionRestrictionMap Pk₁ Pk₂ π sA b ρ rC :=
  ⟨rC Pk₁ Pk₂ sA b hκ hb hL π,
    ⟨⟨fun n X Y f v => rC_nat Pk₁ Pk₂ sA b hκ hb hL π n f v,
      fun n X γ v => rC_rho Pk₁ Pk₂ sA b hκ hb hL prA hZ hsA π hpr n X γ v,
      fun n X r r' v hr' => by
        subst hr'
        exact lin_all Pk₁ Pk₂ sA b hκ hb hL π prA hN hr hl ρ hR hDia hTr hUc hSat n X r v⟩,
    fun n X x g => rC_heq Pk₁ Pk₂ sA b hκ hb hL π n X x g⟩⟩
end
end HeckeSemilinearityAssembly
end IntegralDuality
end
end
