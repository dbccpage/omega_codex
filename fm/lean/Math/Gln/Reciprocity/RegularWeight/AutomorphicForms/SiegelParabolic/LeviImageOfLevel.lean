import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section
open scoped NumberField Matrix
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel unitaryLocalComponent unitaryProductLevel₂ reindexGL₃ ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryLevelLeviImage
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem mem_levU {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {g : UUa F} :
    g ∈ (hyperspecialUnitaryLevel p S).K ↔ ∀ w, w ∉ S → unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  show g ∈ unitaryProductLevel₂ _ ↔ _
  simp only [unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem cmpUU_val_ix4 (w : Pl F) (g : UUa F) (x y : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (unitaryLocalComponent w g).val (ix4 x) (ix4 y) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g x y) := by
  simp [unitaryLocalComponent, reindexGL₃, UnitaryLift.mat, BlockDiagonalLevel.cmp_ent]
theorem unitaryComponent_mem_integralGL_iff_norm_entries_le_one (w : Pl F) (g : UUa F) : unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ↔
    (∀ x y, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g x y)‖ ≤ 1) ∧ ∀ x y, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g⁻¹ x y)‖ ≤ 1 := by
  rw [SymplecticTransfer.mem_integralGLSubgroup, ← map_inv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y => by rw [← cmpUU_val_ix4]; exact h1 _ _, fun x y => by rw [← cmpUU_val_ix4]; exact h2 _ _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · obtain ⟨x, rfl⟩ := ix4.surjective i
      obtain ⟨y, rfl⟩ := ix4.surjective j
      rw [cmpUU_val_ix4]; exact h1 x y
    · obtain ⟨x, rfl⟩ := ix4.surjective i
      obtain ⟨y, rfl⟩ := ix4.surjective j
      rw [cmpUU_val_ix4]; exact h2 x y
theorem star_norm (w : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ‖AutomorphicRepresentationsGL.ev w (star x)‖ ≤ 1 ↔ ‖AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x‖ ≤ 1 := by
  rw [ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff, ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff]
  have h := (UnitaryLift.cA F).val x (UnitaryLift.cP w)
  rw [AutomorphyLiftingStatement.cPl_cPl] at h
  exact Iff.of_eq (congrArg (· ≤ 1) h)
theorem norm_ev_mat_mH_le_one (w : Pl F) (k : GLa F Rank.r) (h1 : SymplecticTransfer.IsIntegralMatrix₃ w (localComponentGL w k).val)
    (h2 : SymplecticTransfer.IsIntegralMatrix₃ (UnitaryLift.cP w) ((localComponentGL (UnitaryLift.cP w) k)⁻¹).val) (x y : UnitaryLift.EvenUnitaryIndex Rank.r) :
    ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (UnitaryLift.mH k) x y)‖ ≤ 1 := by
  show ‖AutomorphicRepresentationsGL.ev w (fromBlocks k.val 0 0 (k⁻¹).valᴴ x y)‖ ≤ 1
  rcases x with i | i <;> rcases y with j | j
  · rw [fromBlocks_apply₁₁, ← BlockDiagonalLevel.cmp_ent]; exact h1 i j
  · rw [fromBlocks_apply₁₂]; simp
  · rw [fromBlocks_apply₂₁]; simp
  · rw [fromBlocks_apply₂₂, conjTranspose_apply, star_norm]
    have := h2 j i
    rwa [← map_inv, BlockDiagonalLevel.cmp_ent] at this
theorem ugK : SatakeGeneratorStatements.UgK := by
  intro _ F _ _ p _ S pr hU hS hpr
  have hSc : ∀ w, w ∉ S → UnitaryLift.cP w ∉ S := fun w hw hc => hw (by
    have := (hS _ hc).2
    rwa [UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl] at this)
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    rw [BlockDiagonalLevel.mem_sphericalLevel_iff]
    intro w hw
    obtain ⟨h1, h2⟩ := (unitaryComponent_mem_integralGL_iff_norm_entries_le_one w g.1).1 ((mem_levU (p := p)).1 hg w hw)
    rw [SymplecticTransfer.mem_integralGLSubgroup, ← map_inv, ← map_inv]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [BlockDiagonalLevel.cmp_ent, hpr]; exact h1 _ _
    · rw [BlockDiagonalLevel.cmp_ent, hpr]; exact h2 _ _
  · intro k hk
    have hmem : UnitaryLift.mH k ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      show (UnitaryLift.mat (UnitaryLift.mH k)).toBlocks₂₁ = 0
      refine Matrix.ext fun i j => ?_
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inr i) (Sum.inl j) = 0
      rw [fromBlocks_apply₂₁]; rfl
    refine ⟨⟨UnitaryLift.mH k, hmem⟩, ?_, ?_⟩
    · show UnitaryLift.mH k ∈ (hyperspecialUnitaryLevel p S).K
      rw [mem_levU]
      intro w hw
      have hkw := SymplecticTransfer.mem_integralGLSubgroup.1 ((BlockDiagonalLevel.mem_sphericalLevel_iff (p := p)).1 hk w hw)
      have hkc := SymplecticTransfer.mem_integralGLSubgroup.1 ((BlockDiagonalLevel.mem_sphericalLevel_iff (p := p)).1 hk (UnitaryLift.cP w) (hSc w hw))
      rw [unitaryComponent_mem_integralGL_iff_norm_entries_le_one, ← map_inv]
      refine ⟨norm_ev_mat_mH_le_one w k hkw.1 hkc.2, norm_ev_mat_mH_le_one w k⁻¹ (by rw [map_inv]; exact hkw.2) (by rw [map_inv, inv_inv]; exact hkc.1)⟩
    · refine Units.ext (Matrix.ext fun i j => ?_)
      rw [hpr]
      show fromBlocks k.val 0 0 (k⁻¹).valᴴ (Sum.inl i) (Sum.inl j) = _
      rw [fromBlocks_apply₁₁]
end UnitaryLevelLeviImage
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLatticeAssembly
open SiegelDataStatements
theorem assemble (hY : SgY) (hM : SgM) (hS : RationalSiegelMapsToAdelic) (hC : SiegelProjectionCompatible) (hU : SiegelProjectionSurjective) (hT : SiegelUnipotentPowerMem) (hD : SiegelRadicalStrongApproximation)
    (hL : PLatSub) : SiegDat := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hk hunr hspl hov hw hfs htop hmc hkm hdeep hpr hprq
  have H : Hy F p k S w₀ m J lam X pr prq := ⟨hk, hunr, hspl, hov, hw, hfs, htop, hmc, hkm, hdeep, hpr, hprq⟩
  obtain ⟨R, hR, y, hRe, hy, hy0, hpl⟩ := hY F p k S w₀ m J lam X pr prq H
  obtain ⟨ΓM, π, hπ, hπs, hle, hnorm, hdeepM⟩ := hM F p k S w₀ m J lam X pr prq H
  let ιP : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    ((rationalToAdelicUnitary₂ F).comp (unitaryCongruenceSubgroup S J ⊓ siegel F).subtype).codRestrict _ (fun γ => hS F γ.1 γ.2.2)
  have hker : π.ker = siegelUnipotentKernel S J prq := by
    ext γ
    rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, hπ]
    exact Iff.rfl
  refine ⟨R, hR, ιP, ΓM, π, y, hRe, fun γ => rfl, hπ, hy, hy0, ?_, hle, hnorm, hdeepM⟩
  refine ⟨fun γ => ?_, ⟨hπs, hU _ pr hpr⟩, hker ▸ hpl, fun g => ?_, fun g x hx => ?_⟩
  · show pr ⟨rationalToAdelicUnitary₂ F γ.1, _⟩ = rationalToAdelicGL₅ F Rank.r (π γ).1
    rw [hπ]
    exact hC F pr prq hpr hprq γ.1 γ.2.2 _
  · refine hL _ p k R π.ker _ y (Fact.out) (hker ▸ hpl) inf_le_left (fun a ha => ?_)
    have ha' : a ∈ siegelUnipotentKernel S J prq := hker ▸ ha
    obtain ⟨e, he, hm⟩ := hT F p k S w₀ m J lam X pr prq H g.1 g.2 a ha'
    refine ⟨e, he, pow_mem ha e, ?_⟩
    show ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) ∈ (hyperspecialUnitaryLevel p S).K
    have ee : ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) = (g : UUa F)⁻¹ * rationalToAdelicUnitary₂ F (a ^ e).1 * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; rfl
    rw [ee]; exact hm
  · obtain ⟨γ, hγ, h⟩ := hD F p k S w₀ m J lam X pr prq H g.1 g.2 x.1 x.2 hx
    refine ⟨γ, hker ▸ hγ, ?_⟩
    show ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) ∈ (hyperspecialUnitaryLevel p S).K
    have ee : ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) =
        (g : UUa F)⁻¹ * ((rationalToAdelicUnitary₂ F γ.1)⁻¹ * x.1) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rfl
    rw [ee]; exact h
end SiegelLatticeAssembly
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ siegel)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelMapSurjectivity
open SiegelDataStatements
theorem rationalSiegelMapsToAdelic_holds : RationalSiegelMapsToAdelic := by
  intro _ F _ _ γ h
  show (UnitaryLift.mat (rationalToAdelicUnitary₂ F γ)).toBlocks₂₁ = 0
  refine Matrix.ext fun i j => ?_
  have e : UnitaryLift.mat γ (.inr i) (.inl j) = 0 := congrFun (congrFun h i) j
  show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UnitaryLift.mat γ (.inr i) (.inl j)) = 0
  rw [e, map_zero]
theorem siegelProjectionCompatible_holds : SiegelProjectionCompatible := by
  intro _ F _ _ pr prq hpr hprq γ h h'
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [hpr]
  show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UnitaryLift.mat γ (.inl i) (.inl j)) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((prq ⟨γ, h⟩).val i j)
  rw [hprq]
theorem siegelProjectionSurjective_holds : SiegelProjectionSurjective := by
  intro _ A _ _ pr hpr a
  have hm : UnitaryLift.mH (n := Rank.r) a ∈ siegel A := by
    show (UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) a)).toBlocks₂₁ = 0
    simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
  refine ⟨⟨_, hm⟩, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [hpr]
  simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
end SiegelMapSurjectivity
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParabolicLatticeSubgroup
open SiegelDataStatements
theorem map_pow_eq_nsmul_of_additive_on {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] (N : Subgroup Γ) (y : Γ → V)
    (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a ∧ y (a * b) = y a + y b) (a : Γ) (ha : a ∈ N) (n : ℕ) :
    y (a ^ n) = n • y a := by
  induction n with
  | zero =>
    have h := (hc 1 N.one_mem 1 N.one_mem).2
    rw [mul_one] at h
    simpa using h
  | succ n ih =>
    rw [pow_succ, (hc _ (N.pow_mem ha n) _ ha).2, ih, succ_nsmul]
theorem pLatSub_holds : PLatSub := by
  intro Γ _ p k R N N' y hp ⟨hc, ht, N₀, hN₀, ⟨r, e, B, hB⟩, hpow⟩ hle hN'
  refine ⟨fun a ha b hb => hc a (hle ha) b (hle hb), fun a ha => ht a (hle ha), ?_⟩
  have hex : ∀ i : Fin r, ∃ c : ℕ, c.Coprime p ∧
      ((e (Multiplicative.ofAdd (Pi.single i 1)) : N₀) : Γ) ^ c ∈ N' := fun i => hN' _ (hN₀ (e _).2)
  choose c hcp hcN using hex
  set C := ∏ i, c i with hCdef
  have hC : C.Coprime p := Nat.Coprime.prod_left (fun i _ => hcp i)
  have hC0 : C ≠ 0 := by
    rintro h0
    rw [h0, Nat.coprime_zero_left] at hC
    exact hp.one_lt.ne' hC
  let f : Multiplicative (Fin r → ℤ) →* Γ := N₀.subtype.comp (e.toMonoidHom.comp (powMonoidHom C))
  have hf : ∀ v, f v = ((e v : N₀) : Γ) ^ C := fun v => by
    show ((e (v ^ C) : N₀) : Γ) = _
    rw [map_pow, Subgroup.coe_pow]
  have hinj : Function.Injective f := by
    intro v w h
    have h1 : v ^ C = w ^ C := e.injective (Subtype.ext h)
    have h2 : C • Multiplicative.toAdd v = C • Multiplicative.toAdd w := by
      rw [← toAdd_pow, ← toAdd_pow, h1]
    exact Multiplicative.toAdd.injective (smul_right_injective _ hC0 h2)
  have hgen : ∀ i : Fin r, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ∈ N'.comap f := by
    intro i
    show f _ ∈ N'
    rw [hf]
    have hd : c i ∣ C := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have := N'.pow_mem (hcN i) (C / c i)
    rwa [← pow_mul, Nat.mul_div_cancel' hd] at this
  have hall : ∀ v : Fin r → ℤ, Multiplicative.ofAdd v ∈ N'.comap f := by
    intro v
    have hv : v = ∑ i, v i • Pi.single i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, ofAdd_sum]
    exact Subgroup.prod_mem _ (fun i _ => by rw [ofAdd_zsmul]; exact Subgroup.zpow_mem _ (hgen i) _)
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime C (Nat.Coprime.pow_right k hC)
  refine ⟨f.range, ?_, ⟨r, MonoidHom.ofInjective hinj, B.unitsSMul (fun _ => u), fun i => ?_⟩, ?_⟩
  · rintro x ⟨v, rfl⟩
    exact hall (Multiplicative.toAdd v)
  · rw [Module.Basis.unitsSMul_apply, MonoidHom.ofInjective_apply, hf, map_pow_eq_nsmul_of_additive_on N y hc _ (hN₀ (e _).2), ← hB i]
    show ((C : ℕ) : ZMod (p ^ k)) • B i = C • B i
    rw [Nat.cast_smul_eq_nsmul]
  · intro a ha
    obtain ⟨e1, he1, hm⟩ := hpow a (hle ha)
    refine ⟨e1 * C, Nat.Coprime.mul_left he1 hC, e.symm ⟨a ^ e1, hm⟩, ?_⟩
    rw [hf, MulEquiv.apply_symm_apply, pow_mul]
end ParabolicLatticeSubgroup
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem siegDat_holds (hY : SiegelDataStatements.SgY) (hM : SiegelDataStatements.SgM) (hT : SiegelDataStatements.SiegelUnipotentPowerMem) (hD : SiegelDataStatements.SiegelRadicalStrongApproximation) : SiegDat :=
  SiegelLatticeAssembly.assemble hY hM SiegelMapSurjectivity.rationalSiegelMapsToAdelic_holds SiegelMapSurjectivity.siegelProjectionCompatible_holds SiegelMapSurjectivity.siegelProjectionSurjective_holds hT hD ParabolicLatticeSubgroup.pLatSub_holds
end WeightedShifting
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentShapeNormBounds

section blk
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem unip_shape (h : UnitaryLift.EvenUnitaryGroup n A) (h21 : (UnitaryLift.mat h).toBlocks₂₁ = 0) (h11 : (UnitaryLift.mat h).toBlocks₁₁ = 1) :
    (UnitaryLift.mat h).toBlocks₂₂ = 1 ∧ (UnitaryLift.mat h).toBlocks₁₂ + ((UnitaryLift.mat h).toBlocks₁₂)ᴴ = 0 := by
  have e : UnitaryLift.mat h * UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat h)ᴴ = UnitaryLift.EvenFormMatrix n A := h.2
  have hm : UnitaryLift.mat h = fromBlocks 1 (UnitaryLift.mat h).toBlocks₁₂ 0 (UnitaryLift.mat h).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat h)]
    rw [h11, h21]
  generalize (UnitaryLift.mat h).toBlocks₁₂ = b at hm ⊢
  generalize (UnitaryLift.mat h).toBlocks₂₂ = d at hm ⊢
  have e' : fromBlocks 1 b 0 d * fromBlocks (0 : Matrix (Fin n) (Fin n) A) 1 1 0 * (fromBlocks 1 b 0 d)ᴴ =
      fromBlocks 0 1 1 0 := by rw [← hm]; exact e
  clear e hm
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at e'
  have e := e'
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    conjTranspose_one, conjTranspose_zero] at e
  obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 e
  exact ⟨e3, e1⟩
theorem nil_sq (h : UnitaryLift.EvenUnitaryGroup n A) (h21 : (UnitaryLift.mat h).toBlocks₂₁ = 0) (h11 : (UnitaryLift.mat h).toBlocks₁₁ = 1) :
    (UnitaryLift.mat h - 1) * (UnitaryLift.mat h - 1) = 0 := by
  obtain ⟨h22, -⟩ := unip_shape h h21 h11
  have hm : UnitaryLift.mat h - 1 = fromBlocks 0 (UnitaryLift.mat h).toBlocks₁₂ 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat h)]
    rw [h11, h21, h22]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hm, fromBlocks_multiply]; simp
end blk
section pw
variable {A : Type} [Ring A] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pow_unip (u : Matrix ι ι A) (hu : u * u = 0) (e : ℕ) : (1 + u) ^ e = 1 + (e : A) • u := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, hu, smul_zero, add_zero]
    rw [Nat.cast_succ, add_smul, one_smul]; abel
end pw

section intg
variable {F : Type} [Field F] [NumberField F]
theorem int_in {p : ℕ} (hpp : p.Prime) (w : Pl F) (hp : (p : 𝓞 F) ∉ w.asIdeal) :
    ∃ b : ℕ, b.Coprime p ∧ (b : 𝓞 F) ∈ w.asIdeal := by
  have ha0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have ham : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 F) ∈ w.asIdeal := Ideal.absNorm_mem _
  obtain ⟨k, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 p hpp.ne_one
  refine ⟨b, ((Nat.Prime.coprime_iff_not_dvd hpp).2 hb).symm, ?_⟩
  rw [hab, Nat.cast_mul, Nat.cast_pow] at ham
  rcases w.isPrime.mem_or_mem ham with h | h
  · exact absurd (w.isPrime.mem_of_pow_mem _ h) hp
  · exact h
theorem nat_norm_le (w : Pl F) (c : ℕ) : ‖(c : Fv F w)‖ ≤ 1 := by
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (c : 𝓞 F)
  simpa using this
theorem nat_norm_half (w : Pl F) (c : ℕ) (h : (c : 𝓞 F) ∈ w.asIdeal) : ‖(c : Fv F w)‖ ≤ 1 / 2 := by
  have h1 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (c : 𝓞 F)).2 h
  have h2 := (SymplecticTransfer.norm_lt_one_iff _).1 h1
  have h3 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
  simpa using h2.trans h3
theorem small_mul (p : ℕ) (hpp : p.Prime) {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    ∃ e : ℕ, e.Coprime p ∧ ∀ w : Pl F, (p : 𝓞 F) ∉ w.asIdeal → ∀ i, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u i)‖ ≤ 1 := by
  have hev : ∀ᶠ w in Filter.cofinite, ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (u i)
  have hT : {w : Pl F | ¬ ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1}.Finite := hev
  choose! b hbc hbm using fun (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) => int_in hpp w hw
  let T := hT.toFinset.filter (fun w => (p : 𝓞 F) ∉ w.asIdeal)
  let c := ∏ w ∈ T, b w
  let M : ℝ := ∑ w ∈ hT.toFinset, ∑ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  refine ⟨c ^ n, Nat.Coprime.pow_left n (Nat.Coprime.prod_left fun w hw => hbc w (Finset.mem_filter.1 hw).2),
    fun w hw i => ?_⟩
  rw [map_mul, map_natCast, norm_mul]
  by_cases hg : ∀ j, ‖AutomorphicRepresentationsGL.ev w (u j)‖ ≤ 1
  · exact mul_le_one₀ (nat_norm_le w _) (norm_nonneg _) (hg i)
  have hwT : w ∈ hT.toFinset := hT.mem_toFinset.2 hg
  have hcw : (c : 𝓞 F) ∈ w.asIdeal := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b (show w ∈ T from Finset.mem_filter.2 ⟨hwT, hw⟩)
    rw [show c = b w * k from hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (hbm w hw)
  have hc := nat_norm_half w c hcw
  have hM : ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ M :=
    (Finset.single_le_sum (f := fun j => ‖AutomorphicRepresentationsGL.ev w (u j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ j, ‖AutomorphicRepresentationsGL.ev v (u j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hwT)
  rw [Nat.cast_pow, norm_pow]
  calc ‖(c : Fv F w)‖ ^ n * ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ (1 / 2) ^ n * 2 ^ n :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc n) (hM.trans hn.le) (norm_nonneg _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
end intg
end UnipotentShapeNormBounds
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelUnipotentPowers
open UnipotentShapeNormBounds
section loc
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem mem_integralGL_of_norm_entries_le_one (w : Pl F) (z : UUa F) (h1 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat z i j)‖ ≤ 1)
    (h2 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat z⁻¹ i j)‖ ≤ 1) : unitaryLocalComponent w z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  apply Subgroup.subset_closure
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact h1 _ _
  · rw [← map_inv]; exact h2 _ _
theorem ent_le (w : Pl F) (e : ℕ) (v : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hv : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * v i j)‖ ≤ 1) (i j) :
    ‖AutomorphicRepresentationsGL.ev w ((1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • v) i j)‖ ≤ 1 := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  refine SymplecticTransfer.norm_add_le_of_le_local ?_ (hv i j)
  rw [Matrix.one_apply]; split_ifs <;> simp
end loc

section main
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem mat_mul (a b : UUa F) : UnitaryLift.mat (a * b) = UnitaryLift.mat a * UnitaryLift.mat b := rfl
theorem mat_one : UnitaryLift.mat (1 : UUa F) = 1 := rfl
theorem mat_pow (a : UUa F) (e : ℕ) : UnitaryLift.mat (a ^ e) = UnitaryLift.mat a ^ e := by
  induction e with
  | zero => rfl
  | succ k ih => rw [pow_succ, mat_mul, ih, pow_succ]
theorem pow_mats (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hy : UnitaryLift.mat y = 1 + u)
    (hu : u * u = 0) (e : ℕ) :
    UnitaryLift.mat (y ^ e) = 1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • u ∧ UnitaryLift.mat (y ^ e)⁻¹ = 1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (-u) := by
  have hinv : UnitaryLift.mat y⁻¹ = 1 + -u := by
    have h1 : (1 + u) * UnitaryLift.mat y⁻¹ = 1 := by rw [← hy, ← mat_mul, mul_inv_cancel]; rfl
    calc UnitaryLift.mat y⁻¹ = (1 + -u) * ((1 + u) * UnitaryLift.mat y⁻¹) := by
          rw [← Matrix.mul_assoc, add_mul, mul_add, mul_add]; simp [hu]
      _ = 1 + -u := by rw [h1, Matrix.mul_one]
  refine ⟨by rw [mat_pow, hy, pow_unip u hu], ?_⟩
  rw [← inv_pow, mat_pow, hinv, pow_unip (-u) (by rw [neg_mul_neg, hu])]
end main
theorem siegelUnipotentPowerMem_holds : SiegelDataStatements.SiegelUnipotentPowerMem := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy g hg γ hγ
  have hq : prq ⟨γ.1, γ.2.2⟩ = 1 := hγ
  have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := γ.2.2
  have h11 : (UnitaryLift.mat γ.1).toBlocks₁₁ = 1 := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [← hy.isSiegelProjection_rational ⟨γ.1, γ.2.2⟩ i j, hq]; rfl
  set N := UnitaryLift.mat γ.1 - 1 with hNdef
  have hN : N * N = 0 := nil_sq _ h21 h11
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  set y : UUa F := g⁻¹ * rationalToAdelicUnitary₂ F γ.1 * g with hydef
  set u := UnitaryLift.mat g⁻¹ * N.map f * UnitaryLift.mat g with hudef
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  have hrat : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ.1) = 1 + N.map f := by
    have : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ.1) = (UnitaryLift.mat γ.1).map f := rfl
    rw [this, show UnitaryLift.mat γ.1 = 1 + N by rw [hNdef]; abel, Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)]
  have hy1 : UnitaryLift.mat y = 1 + u := by
    rw [hydef, mat_mul, mat_mul, hrat, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hudef]
  have hu : u * u = 0 := by
    have hNf : N.map f * N.map f = 0 := by rw [← Matrix.map_mul, hN]; simp
    rw [hudef]
    calc _ = UnitaryLift.mat g⁻¹ * N.map f * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * N.map f * UnitaryLift.mat g := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g⁻¹), hNf]; simp
  obtain ⟨e, he, hsm⟩ := small_mul p (Fact.out) (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => u ij.1 ij.2)
  refine ⟨e, he, ?_⟩
  have hpow : g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e).1 * g = y ^ e := by
    have := conj_pow (a := g⁻¹) (b := rationalToAdelicUnitary₂ F γ.1) (i := e)
    rw [inv_inv] at this
    rw [hydef, this, ← map_pow]; rfl
  rw [hpow]
  change y ^ e ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  split_ifs with hwS
  · trivial
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hwS (hy.ovp (show w ∈ UnitaryTraceFormula.ovP F p from h))
  obtain ⟨m1, m2⟩ := pow_mats y u hy1 hu e
  apply SiegelUnipotentPowers.mem_integralGL_of_norm_entries_le_one
  · intro i j; rw [m1]; exact ent_le w e u (fun a b => hsm w hpw (a, b)) i j
  · intro i j; rw [m2]
    refine ent_le w e (-u) (fun a b => ?_) i j
    rw [Matrix.neg_apply, mul_neg, map_neg, norm_neg]; exact hsm w hpw (a, b)
end SiegelUnipotentPowers
end WeightedShifting
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugatePlaceApproximation
variable {F : Type} [Field F] [NumberField F]
theorem norm_le_inv_residueCard_pow_iff_of_valuation_eq {w u : Pl F} (a : Fv F w) (b : Fv F u) (h : Valued.v a = Valued.v b) (M : ℕ) :
    ‖a‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M ↔ ‖b‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ M := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha, map_zero] at h; exact (Valuation.zero_iff _).1 h.symm
    simp only [ha, hb, norm_zero]
    constructor <;> intro _ <;> exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ _).le) _
  have hva : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  set k := WithZero.log (Valued.v a)
  have e1 : Valued.v a = WithZero.exp k := (WithZero.exp_log hva).symm
  have e2 : Valued.v b = WithZero.exp k := h ▸ e1
  rw [SymplecticTransfer.norm_of_val w e1, SymplecticTransfer.norm_of_val u e2, ← zpow_natCast, ← zpow_natCast, _root_.inv_zpow', _root_.inv_zpow',
    zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w), zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ u)]

section cm
variable [IsCMField F]
theorem v_star (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (w : Pl F) : Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (cP w) x) := by
  have h := (UnitaryLift.cA F).val x (cP w)
  have e := AutomorphyLiftingStatement.cPl_cPl w
  change Valued.v ((UnitaryLift.cA F).c x w) = _
  revert h
  generalize AutomorphyLiftingStatement.conjPlace F (AutomorphyLiftingStatement.conjPlace F w) = w' at e ⊢
  subst e
  intro h; exact h
theorem star_le (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (w : Pl F) (M : ℕ) (h : ‖AutomorphicRepresentationsGL.ev (cP w) x‖ ≤ (SymplecticTransfer.qv (cP w))⁻¹ ^ M) :
    ‖AutomorphicRepresentationsGL.ev w (star x)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M :=
  (norm_le_inv_residueCard_pow_iff_of_valuation_eq _ _ (v_star x w) M).2 h
theorem conjugatePlace_conjugatePlace (w : Pl F) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
end cm

section apx
variable [IsCMField F]
theorem approx {n : ℕ} (Xb : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hX : Xb + Xbᴴ = 0) (S T : Finset (Pl F))
    (hS : ∀ w ∈ S, cP w ∈ S) (M : ℕ) :
    ∃ B : Matrix (Fin n) (Fin n) F, B + Bᴴ = 0 ∧
      (∀ w ∈ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (B i j))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M) ∧
      (∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Xb i j - algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (B i j))‖ ≤
        if w ∈ T then (SymplecticTransfer.qv w)⁻¹ ^ M else 1) := by
  have hSc : ∀ w, cP w ∈ S ↔ w ∈ S := fun w => ⟨fun h => conjugatePlace_conjugatePlace w ▸ hS _ h, hS w⟩
  set T' := S ∪ T ∪ T.image cP with hT'
  have hTc : ∀ w, cP w ∈ T' → w ∈ T' := by
    intro w h
    simp only [hT', Finset.mem_union, Finset.mem_image] at h ⊢
    rcases h with (h | h) | ⟨t, ht, e⟩
    · exact Or.inl (Or.inl ((hSc w).1 h))
    · exact Or.inr ⟨cP w, h, conjugatePlace_conjugatePlace w⟩
    · have : t = w := by rw [← conjugatePlace_conjugatePlace t, e, conjugatePlace_conjugatePlace]
      exact Or.inl (Or.inr (this ▸ ht))
  have hTc' : ∀ w, cP w ∈ T' ↔ w ∈ T' := fun w => ⟨hTc w, fun h => hTc (cP w) (by rwa [conjugatePlace_conjugatePlace])⟩
  let Mw : Pl F → ℕ := fun w => if w ∈ T' then M else 0
  have hMw : ∀ w, Mw (cP w) = Mw w := fun w => by simp only [Mw, hTc']
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  let h2 : AutomorphicRepresentationsGL.FiniteAdeles₄ F := f (2⁻¹ : F)
  have h22 : h2 + h2 = 1 := by
    simp only [h2]; rw [← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hs2 : star h2 = h2 := by
    simp only [h2, f]; rw [← ArithmeticGroupCohomology.alg_star]; congr 1; simp
  let t : Fin n → Fin n → (v : Pl F) → Fv F v := fun i j w => if w ∈ S then 0 else AutomorphicRepresentationsGL.ev w (h2 * Xb i j)
  have ht : ∀ i j, ∀ᶠ w in cofinite, ‖t i j w‖ ≤ 1 := fun i j =>
    (AutomorphicRepresentationsGL.ev_int (h2 * Xb i j)).mono fun w hw => by
      simp only [t]; split_ifs
      · simp
      · exact hw
  have hq1 : ∀ w : Pl F, 0 ≤ (SymplecticTransfer.qv w)⁻¹ := fun w => inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq2 : ∀ w : Pl F, (SymplecticTransfer.qv w)⁻¹ ≤ 1 := fun w => inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  let ε : ℝ := ∏ w ∈ T', (SymplecticTransfer.qv w)⁻¹ ^ M
  have hε : 0 < ε := Finset.prod_pos fun w _ => pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) M
  have hεw : ∀ w ∈ T', ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ M := fun w hw => by
    simp only [ε]
    rw [← Finset.mul_prod_erase T' _ hw]
    exact mul_le_of_le_one_right (pow_nonneg (hq1 w) M)
      (Finset.prod_le_one₀ (fun v _ => pow_nonneg (hq1 v) M) fun v _ => pow_le_one₀ (hq1 v) (hq2 v))
  choose c hc1 hc2 using fun i j => SymplecticTransfer.IteratedFiniteDifferences.strong_approx (t i j) (ht i j) T' hε
  let D : Fin n → Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ F := fun i j => h2 * Xb i j - f (c i j)
  have bD : ∀ i j w, w ∉ S → ‖AutomorphicRepresentationsGL.ev w (D i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ Mw w := by
    intro i j w hw
    have e : AutomorphicRepresentationsGL.ev w (D i j) = t i j w - AdelicSymplecticBasics.toV w (c i j) := by
      simp only [D, t, if_neg hw, map_sub]; rfl
    rw [e]
    by_cases hwT : w ∈ T'
    · simp only [Mw, if_pos hwT]; exact (hc1 i j w hwT).trans (hεw w hwT)
    · simp only [Mw, if_neg hwT, pow_zero]; exact hc2 i j w hwT
  have bc : ∀ i j w, w ∈ S → ‖AutomorphicRepresentationsGL.ev w (f (c i j))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M := by
    intro i j w hw
    have hwT : w ∈ T' := by simp [hT', hw]
    have := hc1 i j w hwT
    simp only [t, if_pos hw, zero_sub, norm_neg] at this
    exact this.trans (hεw w hwT)
  refine ⟨Matrix.of c - (Matrix.of c)ᴴ, ?_, ?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_conjTranspose]; abel
  · intro w hw i j
    have e : f ((Matrix.of c - (Matrix.of c)ᴴ) i j) = f (c i j) - star (f (c j i)) := by
      simp only [Matrix.sub_apply, conjTranspose_apply, of_apply, map_sub, f, ArithmeticGroupCohomology.alg_star]
    rw [e, map_sub]
    exact SymplecticTransfer.norm_sub_le_of_le_local (bc i j w hw) (star_le _ w M (bc j i (cP w) (hS w hw)))
  · intro w hw i j
    have hX' : star (Xb j i) = - Xb i j := by
      have := congrFun (congrFun hX i) j
      simp only [Matrix.add_apply, conjTranspose_apply, Matrix.zero_apply] at this
      linear_combination this
    have e : Xb i j - f ((Matrix.of c - (Matrix.of c)ᴴ) i j) = D i j - star (D j i) := by
      simp only [D, star_sub, star_mul', hs2, hX', Matrix.sub_apply, conjTranspose_apply, of_apply, map_sub,
        f, ArithmeticGroupCohomology.alg_star]
      linear_combination (-(Xb i j)) * h22
    rw [e, map_sub]
    have b1 := bD i j w hw
    have b2 : ‖AutomorphicRepresentationsGL.ev w (star (D j i))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ Mw w := by
      have := bD j i (cP w) (fun h => hw ((hSc w).1 h))
      rw [hMw] at this
      exact star_le _ w _ this
    have b := SymplecticTransfer.norm_sub_le_of_le_local b1 b2
    split_ifs with hwT
    · have : w ∈ T' := by simp [hT', hwT]
      simpa [Mw, this] using b
    · exact b.trans (pow_le_one₀ (hq1 w) (hq2 w))
end apx
end ConjugatePlaceApproximation
end WeightedShifting
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugateEntryBounds
variable {F : Type} [Field F] [NumberField F]
theorem exists_finset_adele_bound {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    ∃ (T : Finset (Pl F)) (C : ℝ), 1 ≤ C ∧ ∀ w i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ if w ∈ T then C else 1 := by
  have hev : ∀ᶠ w in Filter.cofinite, ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (u i)
  have hT : {w : Pl F | ¬ ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1}.Finite := hev
  refine ⟨hT.toFinset, 1 + ∑ w ∈ hT.toFinset, ∑ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖, ?_, fun w i => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  split_ifs with hw
  · refine le_add_of_nonneg_of_le zero_le_one ?_
    exact (Finset.single_le_sum (f := fun j => ‖AutomorphicRepresentationsGL.ev w (u j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ j, ‖AutomorphicRepresentationsGL.ev v (u j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hw)
  · by_contra h
    exact hw (hT.mem_toFinset.2 fun h' => h (h' i))
theorem ent_conj {ι : Type} [Fintype ι] (w : Pl F) (G' Z G : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (C : ℝ) (hC : 0 ≤ C)
    (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G' i j)‖ ≤ C) (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G i j)‖ ≤ C)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ * (C * C) ≤ 1) (i j : ι) : ‖AutomorphicRepresentationsGL.ev w ((G' * Z * G) i j)‖ ≤ 1 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun l _ => SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖AutomorphicRepresentationsGL.ev w (G' i k)‖ * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * ‖AutomorphicRepresentationsGL.ev w (G l j)‖ ≤ C * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * C := by
        gcongr
        · exact hG' i k
        · exact hG l j
    _ = ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * (C * C) := by ring
    _ ≤ 1 := hZ k l
theorem principalCongruence_antitone₂ (w : Pl F) (n : ℕ) {a b : ℕ} (h : a ≤ b) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n a := by
  apply Subgroup.closure_mono
  rintro g ⟨h1, h2⟩
  refine ⟨h1, fun i j => (h2 i j).trans (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) h)⟩
theorem principalCongruence_le_integralGL₂ (w : Pl F) (n b : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  Subgroup.closure_le _ |>.2 fun g hg => hg.1

section U
variable [Rank] [IsCMField F]
open SiegelUnipotentPowers UnipotentShapeNormBounds
theorem integralGL_unip (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (hu : u * u = 0) (hb : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u i j)‖ ≤ 1) :
    unitaryLocalComponent w y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  obtain ⟨m1, m2⟩ := pow_mats y u hy hu 1
  rw [pow_one] at m1 m2
  apply mem_integralGL_of_norm_entries_le_one
  · intro i j; rw [m1]; exact ent_le w 1 u (fun a b => by rw [Nat.cast_one, one_mul]; exact hb a b) i j
  · intro i j; rw [m2]
    exact ent_le w 1 (-u) (fun a b => by
      rw [Nat.cast_one, one_mul, Matrix.neg_apply, map_neg, norm_neg]; exact hb a b) i j
theorem cmp_sub (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (a b : Fin (2 * Rank.r)) :
    ((unitaryLocalComponent w y).val - 1) a b = AutomorphicRepresentationsGL.ev w (u (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b)) := by
  rw [← Units.val_one, ← map_one (unitaryLocalComponent w)]
  show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat y _ _) - AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (1 : UUa F) _ _) = _
  rw [← map_sub, hy, mat_one, Matrix.add_apply, add_sub_cancel_left]
theorem mem_principalCongruence_of_one_add_squareZero (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (hu : u * u = 0) (N : ℕ) (hb : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N) :
    unitaryLocalComponent w y ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) N := by
  apply Subgroup.subset_closure
  refine ⟨integralGL_unip w y u hy hu fun i j => (hb i j).trans (pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)), fun a b => ?_⟩
  rw [cmp_sub w y u hy]; exact hb _ _
end U
end ConjugateEntryBounds
end WeightedShifting
end
end
