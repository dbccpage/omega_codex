import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.Factorisation
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open Classicality (LocalDataAtPrime posB)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section blk
variable {R : Type} [CommRing R] {m : ℕ}
def blk (b b' : Bool) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => M (posB m b i) (posB m b' j)
def eqB (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
theorem blockEquiv_inl (i : Fin m) : eqB m (.inl i) = posB m false i := by ext; simp [eqB, posB]
theorem blockEquiv_inr (i : Fin m) : eqB m (.inr i) = posB m true i := by ext; simp [eqB, posB]; omega
theorem sum_fin2 {M : Type} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ k, f k = ∑ k, f (posB m false k) + ∑ k, f (posB m true k) := by
  rw [← (eqB m).sum_comp, Fintype.sum_sum_type]
  simp only [blockEquiv_inl, blockEquiv_inr]
theorem blk_mul (b b' : Bool) (M N : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blk b b' (M * N) = blk b false M * blk false b' N + blk b true M * blk true b' N := by
  ext i j
  simp only [blk, of_apply, mul_apply, Matrix.add_apply]
  exact sum_fin2 _
theorem posB_inj {b b' : Bool} {i j : Fin m} : posB m b i = posB m b' j ↔ b = b' ∧ i = j := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    cases b <;> cases b' <;> simp [posB] at h' ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩; rfl
theorem blk_one (b b' : Bool) : blk b b' (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R) = if b = b' then 1 else 0 := by
  ext i j
  simp only [blk, of_apply, one_apply, posB_inj]
  split_ifs <;> simp_all [one_apply]
theorem blk_inv_low (g : GL (Fin (2 * m)) R) (h : blk true false g.val = 0) : blk true false (g⁻¹).val = 0 := by
  have e1 := congrArg (blk true true) g.mul_inv
  have e2 := congrArg (blk true false) g.mul_inv
  rw [blk_mul, blk_one, h, Matrix.zero_mul, zero_add] at e1
  rw [blk_mul, blk_one, h, Matrix.zero_mul, zero_add] at e2
  simp only [if_true] at e1
  simp only [Bool.true_eq_false, if_false] at e2
  have e3 : blk true true (g⁻¹).val * blk true true g.val = 1 := mul_eq_one_comm.1 e1
  calc blk true false (g⁻¹).val = (blk true true (g⁻¹).val * blk true true g.val) * blk true false (g⁻¹).val := by rw [e3, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, e2, Matrix.mul_zero]
theorem blk_diag (b : Bool) (M N : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hM : blk true false M = 0) (hN : blk true false N = 0) :
    blk b b (M * N) = blk b b M * blk b b N := by
  rw [blk_mul]; cases b
  · rw [hN, Matrix.mul_zero, add_zero]
  · rw [hM, Matrix.zero_mul, zero_add]
end blk
section par
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {Lc : LocalDataAtPrime p O E} {m : ℕ}
theorem blk_mul_low {R : Type} [CommRing R] (M N : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hM : blk true false M = 0)
    (hN : blk true false N = 0) : blk true false (M * N) = 0 := by
  rw [blk_mul, hM, hN, Matrix.zero_mul, Matrix.mul_zero, add_zero]
theorem mem_par (g : Lc.G (2 * m)) : g ∈ Lc.Par m ↔ ∀ v, blk true false (g v).val = 0 := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact fun v => Matrix.ext fun i j => hx v i j
    | one =>
      intro v
      show blk true false (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) (Lc.K v)) = 0
      rw [blk_one]; rfl
    | mul x y _ _ hx hy => exact fun v => blk_mul_low _ _ (hx v) (hy v)
    | inv x _ hx => exact fun v => blk_inv_low (x v) (hx v)
  · intro h
    exact Subgroup.subset_closure fun v i j => congrFun (congrFun (h v) i) j
theorem par_low (g : Lc.Par m) (v) : blk true false (g.1 v).val = 0 := (mem_par g.1).1 g.2 v
variable (Lc m)
def prL : Lc.Par m →* Lc.dbl.G m where
  toFun g v := ⟨blk v.2 v.2 (g.1 v.1).val, blk v.2 v.2 (g⁻¹.1 v.1).val,
    by rw [← blk_diag _ _ _ (par_low g v.1) (par_low g⁻¹ v.1)]; show blk _ _ ((g * g⁻¹).1 v.1).val = 1; rw [mul_inv_cancel, show ((1 : Lc.Par m).1 v.1).val = 1 from rfl, blk_one]; simp,
    by rw [← blk_diag _ _ _ (par_low g⁻¹ v.1) (par_low g v.1)]; show blk _ _ ((g⁻¹ * g).1 v.1).val = 1; rw [inv_mul_cancel, show ((1 : Lc.Par m).1 v.1).val = 1 from rfl, blk_one]; simp⟩
  map_one' := funext fun v => Units.ext (by show blk _ _ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) (Lc.K v.1)) = 1; rw [blk_one]; simp)
  map_mul' g h := funext fun v => Units.ext (blk_diag _ _ _ (par_low g v.1) (par_low h v.1))
theorem isPr_prL : Classicality.IsPr (prL Lc m) := fun g v i j => rfl
end par
section glob
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E]
theorem siegelIndex_inl_eq_blockPos (i : Fin Rank.r) : IwahoriModel.VH.ix4 (.inl i) = posB Rank.r false i := by
  ext; simp [IwahoriModel.VH.ix4, posB]
theorem siegelIndex_inr_rev_eq_blockPos (i : Fin Rank.r) : IwahoriModel.VH.ix4 (.inr i.rev) = posB Rank.r true i := by
  ext; simp [IwahoriModel.VH.ix4, posB]; omega
theorem cmp_ent (w : Pl L) (x : UUa L) (a b) : (unitaryLocalComponent w x).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat x a b) := by
  simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, localComponentGL, UnitaryLift.mat]
variable (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
def transportedLocalComponents : UUa L →* Lc.G (2 * Rank.r) :=
  MonoidHom.pi fun v => (Units.map ((κ v).symm.toRingHom.mapMatrix : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv L (pv v)) →+* _).toMonoidHom).comp (unitaryLocalComponent (pv v))
theorem jUc_val (g : UUa L) (v) : (transportedLocalComponents Lc pv κ g v).val = (unitaryLocalComponent (pv v) g).val.map (κ v).symm := rfl
theorem jUc_par (x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) : transportedLocalComponents Lc pv κ x.1 ∈ Lc.Par Rank.r := by
  refine (mem_par _).2 fun v => Matrix.ext fun i j => ?_
  have h : UnitaryLift.mat x.1 (.inr i.rev) (.inl j) = 0 := congrFun (congrFun x.2 i.rev) j
  simp only [blk, of_apply, jUc_val, map_apply, ← siegelIndex_inr_rev_eq_blockPos, ← siegelIndex_inl_eq_blockPos, cmp_ent, h, map_zero]
  rfl
def parU : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* Lc.Par Rank.r :=
  ((transportedLocalComponents Lc pv κ).comp (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).subtype).codRestrict _ (jUc_par Lc pv κ)
def siegelLeviSection (A : Type) [CommRing A] [StarRing A] : GL (Fin Rank.r) A →* siegel A :=
  (UnitaryLift.mH (n := Rank.r)).codRestrict _ fun a => by
    show (UnitaryLift.mat (UnitaryLift.mH a)).toBlocks₂₁ = 0
    simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
theorem mat_siegelLeviSection (A : Type) [CommRing A] [StarRing A] (a : GL (Fin Rank.r) A) :
    UnitaryLift.mat (siegelLeviSection A a).1 = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
end glob
section globC
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
theorem rational_siegelLeviSection (γ : GLq L Rank.r) : rationalToAdelicUnitary₂ L (siegelLeviSection L γ).1 = (siegelLeviSection (AutomorphicRepresentationsGL.FiniteAdeles₄ L) (rationalToAdelicGL₅ L Rank.r γ)).1 := by
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (rationalToAdelicUnitary₂ L (siegelLeviSection L γ).1) = UnitaryLift.mat (siegelLeviSection (AutomorphicRepresentationsGL.FiniteAdeles₄ L) (rationalToAdelicGL₅ L Rank.r γ)).1
  refine Matrix.ext fun i j => ?_
  rw [mat_siegelLeviSection, ← map_inv]
  show ((UnitaryLift.mat (siegelLeviSection L γ).1).map (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L))) i j = _
  rw [mat_siegelLeviSection]
  rcases i with i | i <;> rcases j with j | j
  · simp [rationalToAdelicGL₅]
  · simp
  · simp
  · simp only [fromBlocks_apply₂₂, conjTranspose_apply, Matrix.map_apply]
    rw [ArithmeticGroupCohomology.alg_star]; rfl
def siegelGlobalDatum : Classicality.Glob Lc pv κ where
  jU := transportedLocalComponents Lc pv κ
  hjU g v := rfl
  prA := WeightedShifting.SiegelProjection.prj (AutomorphicRepresentationsGL.FiniteAdeles₄ L)
  isSiegelProjectionA := WeightedShifting.SiegelProjection.prj_isSiegelProjection _
  π := WeightedShifting.SiegelProjection.prj L
  hπ := WeightedShifting.SiegelProjection.prj_isSiegelProjection _
  sA := siegelLeviSection (AutomorphicRepresentationsGL.FiniteAdeles₄ L)
  hsA g := ⟨Units.ext (Matrix.ext fun i j => by simp [WeightedShifting.SiegelProjection.prj, WeightedShifting.SiegelProjection.upperLeftBlock₂, mat_siegelLeviSection]), by rw [mat_siegelLeviSection]; simp⟩
  s := siegelLeviSection L
  hs := rational_siegelLeviSection
  jG := (prL Lc Rank.r).comp ((parU Lc pv κ).comp (siegelLeviSection (AutomorphicRepresentationsGL.FiniteAdeles₄ L)))
  hjG g v i j := rfl
  ιP := (parU Lc pv κ).comp (Classicality.siegelRationalToAdelic L)
  hιP γ := rfl
end globC
end SiegelParabolicBlockCalculus
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open Classicality (LocalDataAtPrime posB)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
variable [Rank]
theorem lr_eq {A : Type} [CommRing A] [StarRing A] (x : siegel A) (g : GL (Fin Rank.r) A)
    (hg : ∀ i j, g.val i j = UnitaryLift.mat x.1 (.inl i) (.inl j)) (i j : Fin Rank.r) :
    UnitaryLift.mat x.1 (.inr i) (.inr j) = star ((g⁻¹).val j i) := by
  have h21 : (UnitaryLift.mat x.1).toBlocks₂₁ = 0 := x.2
  have hu : UnitaryLift.mat x.1 * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat x.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := x.1.2
  rw [← fromBlocks_toBlocks (UnitaryLift.mat x.1), h21] at hu
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add, conjTranspose_zero] at hu
  obtain ⟨-, h12, -, -⟩ := fromBlocks_inj.1 hu
  have hA : g.val = (UnitaryLift.mat x.1).toBlocks₁₁ := Matrix.ext hg
  have hD : (g⁻¹).val = ((UnitaryLift.mat x.1).toBlocks₂₂)ᴴ := by
    calc (g⁻¹).val = (g⁻¹).val * (g.val * ((UnitaryLift.mat x.1).toBlocks₂₂)ᴴ) := by rw [hA, h12, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hD, conjTranspose_apply, star_star]; rfl
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section ent
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
theorem jU_val_apply (x : UUa L) (v) (a b) : (𝒢.jU x v).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (UnitaryLift.mat x a b)) := by
  rw [𝒢.hjU, Matrix.map_apply, cmp_ent]
theorem adelicLeviSection_upperLeft (g : GLa L Rank.r) (i j) : UnitaryLift.mat (𝒢.sA g).1 (.inl i) (.inl j) = g.val i j := by
  rw [← 𝒢.isSiegelProjectionA]; rw [(𝒢.hsA g).1]
theorem adelicLeviSection_upperRight (g : GLa L Rank.r) (i j) : UnitaryLift.mat (𝒢.sA g).1 (.inl i) (.inr j) = 0 :=
  congrFun (congrFun (𝒢.hsA g).2 i) j
theorem sA_lr (g : GLa L Rank.r) (i j) : UnitaryLift.mat (𝒢.sA g).1 (.inr i) (.inr j) = star ((g⁻¹).val j i) :=
  lr_eq _ g (fun i j => (adelicLeviSection_upperLeft 𝒢 g i j).symm) i j
theorem leviComponent_false_apply (g : GLa L Rank.r) (v i j) : (𝒢.jG g (v, false)).val i j = (κ v).symm ((localComponentGL (pv v) g).val i j) := by
  rw [𝒢.hjG]
  show (𝒢.jU (𝒢.sA g).1 v).val (posB Rank.r false i) (posB Rank.r false j) = _
  rw [← siegelIndex_inl_eq_blockPos, ← siegelIndex_inl_eq_blockPos, jU_val_apply, adelicLeviSection_upperLeft]; rfl
theorem map_leviComponent_true_apply (g : GLa L Rank.r) (v i j) :
    κ v ((𝒢.jG g (v, true)).val i j) = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((localComponentGL (cP (pv v)) g⁻¹).val j.rev i.rev) := by
  rw [𝒢.hjG]
  show κ v ((𝒢.jU (𝒢.sA g).1 v).val (posB Rank.r true i) (posB Rank.r true j)) = _
  rw [← siegelIndex_inr_rev_eq_blockPos, ← siegelIndex_inr_rev_eq_blockPos, jU_val_apply, sA_lr, RingEquiv.apply_symm_apply]
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA L) (UnitaryLift.conjPlace_conjPlace₆ (pv v)) _
end ent
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section rat
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
theorem rat_inj : Function.Injective (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) := (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).injective
theorem rat_ent (x : UUq L) (a b) : UnitaryLift.mat (rationalToAdelicUnitary₂ L x) a b = algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) (UnitaryLift.mat x a b) := rfl
theorem pi_s (g : GLq L Rank.r) : 𝒢.π (𝒢.s g) = g := Units.ext (Matrix.ext fun i j => by
  rw [𝒢.hπ]; apply rat_inj; rw [← rat_ent, 𝒢.hs, adelicLeviSection_upperLeft]; rfl)
theorem adelicProjection_rational (γ : siegel L) : 𝒢.prA (Classicality.siegelRationalToAdelic L γ) = rationalToAdelicGL₅ L _ (𝒢.π γ) := Units.ext (Matrix.ext fun i j => by
  rw [𝒢.isSiegelProjectionA]; show UnitaryLift.mat (rationalToAdelicUnitary₂ L γ.1) _ _ = algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) ((𝒢.π γ).val i j); rw [𝒢.hπ]; rfl)
theorem section_projection_upperLeft (γ : siegel L) (i j) : UnitaryLift.mat (𝒢.s (𝒢.π γ)).1 (.inl i) (.inl j) = UnitaryLift.mat γ.1 (.inl i) (.inl j) := by
  rw [← 𝒢.hπ, pi_s, 𝒢.hπ]
theorem s_lr (γ : siegel L) (i j) : UnitaryLift.mat (𝒢.s (𝒢.π γ)).1 (.inr i) (.inr j) = UnitaryLift.mat γ.1 (.inr i) (.inr j) := by
  rw [lr_eq _ (𝒢.π γ) (fun a b => by rw [section_projection_upperLeft, 𝒢.hπ]), lr_eq _ (𝒢.π γ) (fun a b => 𝒢.hπ γ a b)]
theorem leviComponent_rational_projection (γ : siegel L) (v i j) : (𝒢.jG (rationalToAdelicGL₅ L _ (𝒢.π γ)) v).val i j = ((𝒢.ιP γ).1 v.1).val (posB _ v.2 i) (posB _ v.2 j) := by
  rw [𝒢.hjG, ← 𝒢.hs, 𝒢.hιP]
  obtain ⟨v, b⟩ := v
  cases b
  · show (𝒢.jU _ v).val (posB Rank.r false i) (posB Rank.r false j) = (𝒢.jU _ v).val (posB Rank.r false i) (posB Rank.r false j)
    rw [← siegelIndex_inl_eq_blockPos, ← siegelIndex_inl_eq_blockPos, jU_val_apply, jU_val_apply, rat_ent, rat_ent, section_projection_upperLeft]
  · show (𝒢.jU _ v).val (posB Rank.r true i) (posB Rank.r true j) = (𝒢.jU _ v).val (posB Rank.r true i) (posB Rank.r true j)
    rw [← siegelIndex_inr_rev_eq_blockPos, ← siegelIndex_inr_rev_eq_blockPos, jU_val_apply, jU_val_apply, rat_ent, rat_ent, s_lr]
theorem ιP_s (γ : GLq L Rank.r) (v i j) : ((𝒢.ιP (𝒢.s γ)).1 v).val (posB _ false i) (posB _ true j) = 0 := by
  rw [𝒢.hιP, 𝒢.hs, ← siegelIndex_inl_eq_blockPos, ← siegelIndex_inr_rev_eq_blockPos, jU_val_apply, adelicLeviSection_upperRight, map_zero, map_zero]
end rat
end SiegelParabolicBlockCalculus
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open Classicality (LocalDataAtPrime posB)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
theorem map_list_prod_eq_ite_of_nodup {G H V : Type} [Monoid G] [Monoid H] [DecidableEq V] (f : V → G) (φ : G →* H) (v : V) (l : List V)
    (hl : l.Nodup) (h : ∀ u, u ≠ v → φ (f u) = 1) : φ (l.map f).prod = if v ∈ l then φ (f v) else 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, map_mul, ih hl.2]
    by_cases ha : a = v
    · subst ha; simp [hl.1]
    · rw [h a ha, one_mul]; simp [Ne.symm ha]
section jU
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
def glK (v : Lc.V) (n : ℕ) : GL (Fin n) (Lc.K v) →* GL (Fin n) (Fv L (pv v)) :=
  Units.map ((κ v).toRingHom.mapMatrix : Matrix (Fin n) (Fin n) (Lc.K v) →+* _).toMonoidHom
theorem glK_val (v : Lc.V) {n : ℕ} (y : GL (Fin n) (Lc.K v)) : ((glK (κ := κ) v n y).val.map (κ v).symm) = y.val := by
  ext a b; simp [glK]
theorem jU_surjective (hL : Classicality.IsLoc Lc pv κ) : Function.Surjective 𝒢.jU := by
  classical
  intro y
  have hw : ∀ v, cP (pv v) ≠ pv v := fun v => hL.sep v v
  let j : ∀ v, GL (Fin (2 * Rank.r)) (Fv L (pv v)) →* UUa L := fun v => (IwahoriModel.VC.localUnitaryEmbedding_exists L (pv v) (hw v)).exists.choose
  have hj : ∀ v, IwahoriModel.VH.IsLocalUnitaryEmbedding (pv v) (j v) := fun v => (IwahoriModel.VC.localUnitaryEmbedding_exists L (pv v) (hw v)).exists.choose_spec
  refine ⟨((Finset.univ.toList).map fun v => j v (glK (κ := κ) v _ (y v))).prod, ?_⟩
  funext v
  apply Units.ext
  rw [𝒢.hjU, map_list_prod_eq_ite_of_nodup (fun v => j v (glK (κ := κ) v _ (y v))) (unitaryLocalComponent (pv v)) v _ (Finset.nodup_toList _) fun u hu =>
    (hj u).other _ _ (fun e => hu (hL.inj e).symm) (fun e => hL.sep u v e.symm)]
  simp only [Finset.mem_toList, Finset.mem_univ, if_true, (hj v).self, glK_val]
theorem jU_eq_one_iff (g : UUa L) : 𝒢.jU g = 1 ↔ ∀ v, unitaryLocalComponent (pv v) g = 1 := by
  constructor
  · intro h v
    have e : (unitaryLocalComponent (pv v) g).val.map (κ v).symm = 1 := by rw [← 𝒢.hjU]; exact congrArg Units.val (congrFun h v)
    refine Units.ext (Matrix.ext fun a b => (κ v).symm.injective ?_)
    have := congrFun (congrFun e a) b
    rw [Matrix.map_apply] at this
    rw [this]; by_cases hab : a = b <;> simp [hab, one_apply]
  · intro h
    refine funext fun v => Units.ext ?_
    rw [𝒢.hjU, h v]; ext a b; by_cases hab : a = b <;> simp [hab, one_apply]
theorem jU_eq_one_iff_ovP (hL : Classicality.IsLoc Lc pv κ) (g : UUa L) : 𝒢.jU g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1 := by
  rw [jU_eq_one_iff]
  constructor
  · intro h w hw
    obtain ⟨v, rfl | rfl⟩ := (hL.mem w).1 hw
    · exact h v
    · exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_eq_one (h v)
  · intro h v
    exact h _ ((hL.mem _).2 ⟨v, .inl rfl⟩)
end jU
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section jG
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
theorem jG_eq_one_iff (g : GLa L Rank.r) : 𝒢.jG g = 1 ↔ ∀ v, localComponentGL (pv v) g = 1 ∧ localComponentGL (cP (pv v)) g = 1 := by
  constructor
  · intro h v
    constructor
    · refine Units.ext (Matrix.ext fun a b => (κ v).symm.injective ?_)
      have := congrArg (fun M : Lc.dbl.G Rank.r => (M (v, false)).val a b) h
      simp only at this
      rw [leviComponent_false_apply] at this
      rw [this]; by_cases hab : a = b <;> simp [hab, one_apply]
    · rw [← inv_eq_one, ← map_inv]
      refine Units.ext (Matrix.ext fun a b => (UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v))).injective ?_)
      have := congrArg (fun M : Lc.dbl.G Rank.r => κ v ((M (v, true)).val b.rev a.rev)) h
      simp only at this
      rw [map_leviComponent_true_apply, Fin.rev_rev, Fin.rev_rev] at this
      rw [this]; by_cases hab : a = b
      · simp [hab, one_apply]
      · simp [hab, one_apply, Fin.rev_inj, Ne.symm hab]
  · intro h
    funext ⟨v, b⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    cases b
    · rw [leviComponent_false_apply, (h v).1]; by_cases hij : i = j <;> simp [hij, one_apply]
    · apply (κ v).injective
      rw [map_leviComponent_true_apply, map_inv, (h v).2, inv_one]; by_cases hij : i = j
      · simp [hij, one_apply]
      · simp [hij, one_apply, Fin.rev_inj, Ne.symm hij]
theorem jG_eq_one_iff_ovP (hL : Classicality.IsLoc Lc pv κ) (g : GLa L Rank.r) : 𝒢.jG g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1 := by
  rw [jG_eq_one_iff]
  constructor
  · intro h w hw
    obtain ⟨v, rfl | rfl⟩ := (hL.mem w).1 hw
    · exact (h v).1
    · exact (h v).2
  · intro h v
    exact ⟨h _ ((hL.mem _).2 ⟨v, .inl rfl⟩), h _ ((hL.mem _).2 ⟨v, .inr rfl⟩)⟩
def reversedTransposeUnit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : GL (Fin Rank.r) R) : GL (Fin Rank.r) S :=
  Matrix.nonsingInvUnit (((y.val.map f)ᵀ).submatrix Fin.revPerm Fin.revPerm) (by
    rw [det_submatrix_equiv_self, det_transpose]
    have := RingHom.map_det f y.val
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (Matrix.isUnits_det_units y).map f)
theorem reversedTransposeUnit_val {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : GL (Fin Rank.r) R) (a b) :
    (reversedTransposeUnit f y).val a b = f (y.val b.rev a.rev) := rfl
theorem jG_surjective (hL : Classicality.IsLoc Lc pv κ) : Function.Surjective 𝒢.jG := by
  classical
  intro y
  let A : Lc.V → GLa L Rank.r := fun v => localToAdelicGL (pv v) (glK (κ := κ) v _ (y (v, false)))
  let B : Lc.V → GLa L Rank.r := fun v =>
    localToAdelicGL (cP (pv v)) (reversedTransposeUnit ((UnitaryLift.cL (rfl : cP (pv v) = cP (pv v))).comp (κ v).toRingHom) (y (v, true)))⁻¹
  have hcc : ∀ u v, cP (pv v) = cP (pv u) → u = v := fun u v e => by
    have := congrArg cP e; rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this; exact (hL.inj this).symm
  refine ⟨((Finset.univ.toList).map fun v => A v * B v).prod, ?_⟩
  have hA : ∀ v, localComponentGL (pv v) (((Finset.univ.toList).map fun v => A v * B v).prod) = glK (κ := κ) v _ (y (v, false)) := by
    intro v
    rw [map_list_prod_eq_ite_of_nodup (fun v => A v * B v) (localComponentGL (pv v)) v _ (Finset.nodup_toList _) fun u hu => by
      simp only [A, B]
      rw [map_mul, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (fun e => hu (hL.inj e).symm), IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (fun e => hL.sep u v e.symm), one_mul]]
    simp only [Finset.mem_toList, Finset.mem_univ, if_true, A, B]
    rw [map_mul, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (hL.sep v v).symm, mul_one]
  have hB : ∀ v, localComponentGL (cP (pv v)) (((Finset.univ.toList).map fun v => A v * B v).prod) =
      (reversedTransposeUnit ((UnitaryLift.cL (rfl : cP (pv v) = cP (pv v))).comp (κ v).toRingHom) (y (v, true)))⁻¹ := by
    intro v
    rw [map_list_prod_eq_ite_of_nodup (fun v => A v * B v) (localComponentGL (cP (pv v))) v _ (Finset.nodup_toList _) fun u hu => by
      simp only [A, B]
      rw [map_mul, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (hL.sep v u), IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (fun e => hu (hcc u v e)), one_mul]]
    simp only [Finset.mem_toList, Finset.mem_univ, if_true, A, B]
    rw [map_mul, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc, IwahoriModel.VC.UnitaryInvolutionComparison.cmp_loc_ne (hL.sep v v), one_mul]
  funext ⟨v, b⟩
  refine Units.ext (Matrix.ext fun i j => ?_)
  cases b
  · rw [leviComponent_false_apply, hA]; simp [glK]
  · apply (κ v).injective
    rw [map_leviComponent_true_apply, map_inv, hB, inv_inv, reversedTransposeUnit_val, Fin.rev_rev, Fin.rev_rev]
    exact DefiniteUnitaryGroup.localConj_localConj₂ (UnitaryLift.cA L) rfl (UnitaryLift.conjPlace_conjPlace₆ (pv v)) _
end jG
end SiegelParabolicBlockCalculus
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open Classicality (LocalDataAtPrime posB)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section unip
variable [Rank] {A : Type} [CommRing A] [StarRing A]
def unM (X : Matrix (Fin Rank.r) (Fin Rank.r) A) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A := fromBlocks 1 X 0 1
theorem unipotentMatrix_preserves_form_of_skewHermitian (X : Matrix (Fin Rank.r) (Fin Rank.r) A) (hX : X + Xᴴ = 0) :
    unM X * UnitaryLift.EvenFormMatrix Rank.r A * (unM X)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := by
  simp [unM, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, hX]
def unS (X : Matrix (Fin Rank.r) (Fin Rank.r) A) (hX : X + Xᴴ = 0) : siegel A :=
  ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (unM X) (unipotentMatrix_preserves_form_of_skewHermitian X hX), by show (unM X).toBlocks₂₁ = 0; simp [unM]⟩
theorem mat_siegelUnipotent (X : Matrix (Fin Rank.r) (Fin Rank.r) A) (hX) : UnitaryLift.mat (unS X hX).1 = unM X := rfl
theorem siegelUnipotent_mul (X Y : Matrix (Fin Rank.r) (Fin Rank.r) A) (hX hY) (hXY : (X + Y) + (X + Y)ᴴ = 0) :
    unS X hX * unS Y hY = unS (X + Y) hXY :=
  Subtype.ext (Subtype.ext (Units.ext (by
    show unM X * unM Y = unM (X + Y)
    simp [unM, fromBlocks_multiply, add_comm])))
theorem ker_form (γ : siegel A) (h1 : ∀ i j, UnitaryLift.mat γ.1 (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) A) i j) :
    ∃ hX, γ = unS (UnitaryLift.mat γ.1).toBlocks₁₂ hX := by
  have h22 : (UnitaryLift.mat γ.1).toBlocks₂₂ = 1 := Matrix.ext fun i j => by
    rw [toBlocks₂₂, of_apply, lr_eq γ 1 (fun a b => (h1 a b).symm), inv_one, Units.val_one, one_apply, one_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have h11 : (UnitaryLift.mat γ.1).toBlocks₁₁ = 1 := Matrix.ext fun i j => h1 i j
  have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := γ.2
  have hM : UnitaryLift.mat γ.1 = unM (UnitaryLift.mat γ.1).toBlocks₁₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat γ.1), h11, h21, h22]
    rfl
  have hu : UnitaryLift.mat γ.1 * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat γ.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := γ.1.2
  rw [hM] at hu
  simp only [unM, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, conjTranspose_zero, conjTranspose_one] at hu
  obtain ⟨h, -, -, -⟩ := fromBlocks_inj.1 hu
  exact ⟨h, Subtype.ext (Subtype.ext (Units.ext hM))⟩
end unip
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section phi
variable [Rank]
def skewHermitianBlock {T : Type} [CommRing T] (d : T) (z : Fin Rank.r → Fin Rank.r → T) : Matrix (Fin Rank.r) (Fin Rank.r) T :=
  Matrix.of fun i j => if i < j then z i j + d * z j i else if j < i then -z j i + d * z i j else d * z i i
theorem skewHermitianBlock_add {T : Type} [CommRing T] (d : T) (z z' : Fin Rank.r → Fin Rank.r → T) :
    skewHermitianBlock d (z + z') = skewHermitianBlock d z + skewHermitianBlock d z' := by
  ext i j; simp only [skewHermitianBlock, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
theorem map_skewHermitianBlock {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (d : T) (z : Fin Rank.r → Fin Rank.r → T) (i j) :
    f (skewHermitianBlock d z i j) = skewHermitianBlock (f d) (fun a b => f (z a b)) i j := by
  simp only [skewHermitianBlock, of_apply]; split_ifs <;> simp
variable {F : Type} [Field F] [StarRing F] [CharZero F]
theorem skewHermitianBlock_add_conjTranspose (d : F) (hd : star d = -d) (z : Fin Rank.r → Fin Rank.r → F) (hz : ∀ i j, star (z i j) = z i j) :
    skewHermitianBlock d z + (skewHermitianBlock d z)ᴴ = 0 := by
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, skewHermitianBlock, of_apply, Matrix.zero_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h, star_add, star_mul, hd, hz]; ring
  · simp [star_mul, hd, hz]; ring
  · simp [h, not_lt_of_gt h, star_add, star_mul, hd, hz]; ring
def zOf (d : F) (X : Matrix (Fin Rank.r) (Fin Rank.r) F) (i j : Fin Rank.r) : F :=
  if i < j then (X i j + star (X i j)) / 2 else if j < i then (X j i - star (X j i)) / (2 * d) else X i i / d
theorem zOf_star (d : F) (hd : star d = -d) (X : Matrix (Fin Rank.r) (Fin Rank.r) F) (hX : X + Xᴴ = 0) (i j) :
    star (zOf d X i j) = zOf d X i j := by
  have hs : ∀ a b, star (X b a) = -X a b := fun a b => by
    have := congrFun (congrFun hX a) b
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.zero_apply] at this
    exact eq_neg_of_add_eq_zero_right this
  have h2 : star (2 : F) = 2 := by simp
  simp only [zOf]
  split_ifs
  · rw [star_div₀, star_add, star_star, h2, add_comm]
  · rw [star_div₀, star_sub, star_star, star_mul, h2, hd]
    rw [show (X j i - star (X j i)) / (2 * d) = (star (X j i) - X j i) / (d * -2) by
      rw [neg_mul_eq_mul_neg .. |>.symm, mul_comm d, div_neg, ← neg_div, neg_sub] ]
    ring_nf
  · rw [star_div₀, hd, hs i i, neg_div_neg_eq]
theorem skewHermitianBlock_coords_of_skewHermitian (d : F) (hd0 : d ≠ 0) (X : Matrix (Fin Rank.r) (Fin Rank.r) F) (hX : X + Xᴴ = 0) : skewHermitianBlock d (zOf d X) = X := by
  have hs : ∀ a b, star (X b a) = -X a b := fun a b => by
    have := congrFun (congrFun hX a) b
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.zero_apply] at this
    exact eq_neg_of_add_eq_zero_right this
  ext i j
  simp only [skewHermitianBlock, zOf, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, if_true, not_lt_of_gt h, if_false]
    field_simp; ring
  · simp only [lt_irrefl, if_false]; field_simp
  · simp only [h, if_true, not_lt_of_gt h, if_false, hs i j]
    field_simp; ring
end phi
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section eU
variable [Rank] {F : Type} [Field F] [StarRing F] [CharZero F]
def finTripleProdEquiv₂ (r c : ℕ) : Fin r × Fin r × Fin c ≃ Fin (r ^ 2 * c) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans (finProdFinEquiv.trans (finCongr (by ring))))
def zq {c : ℕ} (b : Fin c → F) (x : Fin (Rank.r ^ 2 * c) → ℚ) (i j : Fin Rank.r) : F := ∑ k, x (finTripleProdEquiv₂ _ _ (i, j, k)) • b k
theorem rationalCoordCombination_add {c : ℕ} (b : Fin c → F) (x y : Fin (Rank.r ^ 2 * c) → ℚ) : zq b (x + y) = zq b x + zq b y := by
  funext i j; simp [zq, add_smul, Finset.sum_add_distrib]
theorem zq_zero_right {c : ℕ} (b : Fin c → F) : zq b 0 = 0 := by funext i j; simp [zq]
theorem star_zq_apply {c : ℕ} (b : Fin c → F) (hb : ∀ k, star (b k) = b k) (x) (i j) : star (zq b x i j) = zq b x i j := by
  simp [zq, star_sum, hb]
theorem skewHermitianBlock_zero {T : Type} [CommRing T] (d : T) : skewHermitianBlock d (0 : Fin Rank.r → Fin Rank.r → T) = 0 := by
  ext i j; simp only [skewHermitianBlock, of_apply, Pi.zero_apply]; split_ifs <;> simp
variable {c : ℕ} (δ : F) (hδ : star δ = -δ) (b : Fin c → F) (hb : ∀ k, star (b k) = b k)
def eU : Multiplicative (Fin (Rank.r ^ 2 * c) → ℚ) →* siegel F where
  toFun x := unS (skewHermitianBlock δ (zq b x.toAdd)) (skewHermitianBlock_add_conjTranspose δ hδ _ (star_zq_apply b hb _))
  map_one' := Subtype.ext (Subtype.ext (Units.ext (by
    show unM (skewHermitianBlock δ (zq b 0)) = 1
    rw [zq_zero_right, skewHermitianBlock_zero]; simp [unM])))
  map_mul' x y := by
    rw [siegelUnipotent_mul _ _ _ _ (by rw [← skewHermitianBlock_add, ← rationalCoordCombination_add]; exact skewHermitianBlock_add_conjTranspose δ hδ _ (star_zq_apply b hb _))]
    congr 1
    rw [← skewHermitianBlock_add, ← rationalCoordCombination_add]; rfl
theorem mat_eU (x) : UnitaryLift.mat (eU δ hδ b hb x).1 = unM (skewHermitianBlock δ (zq b x.toAdd)) := rfl
theorem range_eU_eq_ker (hδ0 : δ ≠ 0) (hq : ∀ x : F, star x = x → ∃! c : Fin c → ℚ, x = ∑ i, c i • b i) (π : siegel F →* GL (Fin Rank.r) F)
    (hπ : WeightedShifting.IsSiegelProjection π) : (eU δ hδ b hb).range = π.ker := by
  ext γ
  constructor
  · rintro ⟨x, rfl⟩
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [hπ, mat_eU]; simp [unM]
  · intro hγ
    have h1 : ∀ i j, UnitaryLift.mat γ.1 (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j := fun i j => by
      rw [← hπ, hγ]; rfl
    obtain ⟨hX, hγe⟩ := ker_form γ h1
    set X := (UnitaryLift.mat γ.1).toBlocks₁₂
    have hz := fun i j => (hq _ (zOf_star δ hδ X hX i j)).exists
    let cz : Fin Rank.r → Fin Rank.r → Fin c → ℚ := fun i j => (hz i j).choose
    let x : Fin (Rank.r ^ 2 * c) → ℚ := fun n => cz ((finTripleProdEquiv₂ _ _).symm n).1 ((finTripleProdEquiv₂ _ _).symm n).2.1 ((finTripleProdEquiv₂ _ _).symm n).2.2
    have hzx : zq b x = zOf δ X := by
      funext i j
      simp only [zq, x, Equiv.symm_apply_apply]
      exact (hz i j).choose_spec.symm
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    rw [hγe]
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    show unM (skewHermitianBlock δ (zq b x)) = unM X
    rw [hzx, skewHermitianBlock_coords_of_skewHermitian δ hδ0 X hX]
end eU
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section zP
variable [Rank] {T : Type} [CommRing T]
def skewHermitianBlockInv (d di hf : T) (Φ : Fin Rank.r → Fin Rank.r → T) (i j : Fin Rank.r) : T :=
  if i < j then hf * (Φ i j - Φ j i) else if j < i then hf * di * (Φ j i + Φ i j) else di * Φ i i
theorem skewHermitianBlock_skewHermitianBlockInv (d di hf : T) (hd : d * di = 1) (h2 : 2 * hf = 1) (Φ : Fin Rank.r → Fin Rank.r → T) :
    skewHermitianBlock d (skewHermitianBlockInv d di hf Φ) = Matrix.of Φ := by
  ext i j
  simp only [skewHermitianBlock, skewHermitianBlockInv, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, if_true, not_lt_of_gt h, if_false]
    linear_combination (hf * (Φ i j + Φ j i)) * hd + (Φ i j) * h2
  · simp only [lt_irrefl, if_false]; linear_combination (Φ i i) * hd
  · simp only [h, if_true, not_lt_of_gt h, if_false]
    linear_combination (hf * (Φ j i + Φ i j)) * hd + (Φ i j) * h2
theorem skewHermitianBlockInv_skewHermitianBlock (d di hf : T) (hd : d * di = 1) (h2 : 2 * hf = 1) (z : Fin Rank.r → Fin Rank.r → T) :
    skewHermitianBlockInv d di hf (fun i j => skewHermitianBlock d z i j) = z := by
  funext i j
  simp only [skewHermitianBlock, skewHermitianBlockInv, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, if_true, not_lt_of_gt h, if_false]
    linear_combination (z i j) * h2
  · simp only [lt_irrefl, if_false]; linear_combination (z i i) * hd
  · simp only [h, if_true, not_lt_of_gt h, if_false]
    linear_combination (2 * hf * z i j) * hd + (z i j) * h2
theorem skewHermitianBlock_smul {S : Type} [CommRing S] [Algebra S T] (a : S) (d : T) (z : Fin Rank.r → Fin Rank.r → T) :
    skewHermitianBlock d (a • z) = a • skewHermitianBlock d z := by
  ext i j; simp only [skewHermitianBlock, of_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp [smul_add, smul_neg]
end zP
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section latB
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
def fv (v : Lc.V) : L →+* Lc.K v := (κ v).symm.toRingHom.comp ((AutomorphicRepresentationsGL.ev (pv v)).comp (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)))
def fP : L →+* (∀ v, Lc.K v) := RingHom.pi fun v => fv κ v
variable {c : ℕ} (b : Fin c → L)
def zl (y : Fin (Rank.r ^ 2 * c) → ℚ_[l]) (i j : Fin Rank.r) : ∀ v, Lc.K v := ∑ k, y (finTripleProdEquiv₂ _ _ (i, j, k)) • fP κ (b k)
def localCoordLinearMap : (Fin (Rank.r ^ 2 * c) → ℚ_[l]) →ₗ[ℚ_[l]] (Fin Rank.r → Fin Rank.r → ∀ v, Lc.K v) where
  toFun := zl κ b
  map_add' y y' := by funext i j; simp [zl, add_smul, Finset.sum_add_distrib]
  map_smul' a y := by funext i j; simp [zl, Finset.smul_sum, smul_smul]
variable (d : L)
def localSkewBlockLinearMap : (Fin Rank.r → Fin Rank.r → ∀ v, Lc.K v) →ₗ[ℚ_[l]] (∀ v, Matrix (Fin Rank.r) (Fin Rank.r) (Lc.K v)) where
  toFun z v := Matrix.of fun i j => skewHermitianBlock (fP κ d) z i j.rev v
  map_add' z z' := by funext v; ext i j; simp [skewHermitianBlock_add]
  map_smul' a z := by funext v; ext i j; show skewHermitianBlock _ (a • z) i j.rev v = _; rw [skewHermitianBlock_smul]; rfl
theorem two_ne (v : Lc.V) : (2 : Lc.K v) ≠ 0 := by
  have : (2 : Lc.K v) = algebraMap ℚ_[l] (Lc.K v) 2 := (map_ofNat (algebraMap ℚ_[l] (Lc.K v)) 2).symm
  rw [this, map_ne_zero]; norm_num
theorem localSkewBlockLinearMap_bijective (hd : d ≠ 0) : Function.Bijective (localSkewBlockLinearMap κ d) := by
  have hd' : fP κ d * (fun v => (fP κ d v)⁻¹) = 1 := funext fun v =>
    mul_inv_cancel₀ ((map_ne_zero (fv κ v)).2 hd)
  have h2 : (2 : ∀ v, Lc.K v) * (fun v => (2 : Lc.K v)⁻¹) = 1 := funext fun v => mul_inv_cancel₀ (two_ne v)
  constructor
  · intro z z' h
    have e : ∀ i j, skewHermitianBlock (fP κ d) z i j = skewHermitianBlock (fP κ d) z' i j := fun i j => funext fun v => by
      have := congrFun (congrFun (congrFun h v) i) j.rev
      simpa [localSkewBlockLinearMap] using this
    rw [← skewHermitianBlockInv_skewHermitianBlock _ _ _ hd' h2 z, ← skewHermitianBlockInv_skewHermitianBlock _ _ _ hd' h2 z']
    simp only [e]
  · intro T
    refine ⟨skewHermitianBlockInv (fP κ d) (fun v => (fP κ d v)⁻¹) (fun v => (2 : Lc.K v)⁻¹) (fun i j v => T v i j.rev), funext fun v => ?_⟩
    ext i j
    simp [localSkewBlockLinearMap, skewHermitianBlock_skewHermitianBlockInv _ _ _ hd' h2]
theorem localCoordLinearMap_bijective (hl : ∀ y : ∀ v, Lc.K v, ∃! c : Fin c → ℚ_[l], y = ∑ i, c i • fun v => (κ v).symm (algebraMap L _ (b i))) :
    Function.Bijective (localCoordLinearMap κ b) := by
  have hf : ∀ k, fP κ (b k) = fun v => (κ v).symm (algebraMap L _ (b k)) := fun k => rfl
  constructor
  · intro y y' h
    have e : ∀ i j, (fun k => y (finTripleProdEquiv₂ _ _ (i, j, k))) = fun k => y' (finTripleProdEquiv₂ _ _ (i, j, k)) := fun i j => by
      have := congrFun (congrFun h i) j
      simp only [localCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk, zl, hf] at this
      exact (hl _).unique rfl this.symm |>.trans rfl |> fun h' => by
        obtain ⟨c0, -, hu⟩ := hl (∑ k, y (finTripleProdEquiv₂ _ _ (i, j, k)) • fun v => (κ v).symm (algebraMap L _ (b k)))
        exact (hu _ rfl).trans (hu _ this).symm
    funext n
    have := congrFun (e ((finTripleProdEquiv₂ _ _).symm n).1 ((finTripleProdEquiv₂ _ _).symm n).2.1) ((finTripleProdEquiv₂ _ _).symm n).2.2
    simpa using this
  · intro z
    have hz := fun i j => (hl (z i j)).exists
    let cz : Fin Rank.r → Fin Rank.r → Fin c → ℚ_[l] := fun i j => (hz i j).choose
    refine ⟨fun n => cz ((finTripleProdEquiv₂ _ _).symm n).1 ((finTripleProdEquiv₂ _ _).symm n).2.1 ((finTripleProdEquiv₂ _ _).symm n).2.2, ?_⟩
    funext i j
    simp only [localCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk, zl, Equiv.symm_apply_apply, hf]
    exact (hz i j).choose_spec.symm
end latB
end SiegelParabolicBlockCalculus
end UnitaryCusps
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
section latF
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
theorem unipotentLattice_of_isLoc (hL : Classicality.IsLoc Lc pv κ) : Classicality.KernelSpansUnipotentBlocks 𝒢.π 𝒢.ιP (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) := by
  obtain ⟨b, hb, hq, hl⟩ := hL.bas
  obtain ⟨δ, hδ0, hδ⟩ := AutomorphicCohomology.ImaginaryElementMultiplication.exists_imag (F := L)
  refine ⟨eU δ hδ b hb, LinearEquiv.ofBijective ((localSkewBlockLinearMap κ δ).comp (localCoordLinearMap κ b)) ((localSkewBlockLinearMap_bijective κ δ hδ0).comp (localCoordLinearMap_bijective κ b hl)),
    range_eU_eq_ker δ hδ b hb hδ0 hq 𝒢.π 𝒢.hπ, fun x v i j => ?_⟩
  rw [𝒢.hιP, ← siegelIndex_inl_eq_blockPos, ← siegelIndex_inr_rev_eq_blockPos, jU_val_apply, rat_ent, mat_eU]
  show fv κ v (skewHermitianBlock δ (zq b x) i j.rev) = (skewHermitianBlock (fP κ δ) (zl κ b fun n => (x n : ℚ_[l])) i j.rev) v
  rw [map_skewHermitianBlock, show (skewHermitianBlock (fP κ δ) (zl κ b fun n => (x n : ℚ_[l])) i j.rev) v =
    (Pi.evalRingHom _ v) (skewHermitianBlock (fP κ δ) (zl κ b fun n => (x n : ℚ_[l])) i j.rev) from rfl, map_skewHermitianBlock]
  congr 1
  funext a a'
  simp only [zq, zl, map_sum, Pi.smul_apply, Pi.evalRingHom_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast, Algebra.smul_def, map_ratCast]; rfl
end latF
end SiegelParabolicBlockCalculus
end UnitaryCusps
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open Classicality (LocalDataAtPrime posB)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace SiegelParabolicBlockCalculus
theorem card_complexPlaces_pos₂ (L : Fld) [NumberField L] [IsCMField L] : 0 < Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace L))
  exact Fintype.card_pos_iff.2 ⟨⟨w, NumberField.IsTotallyComplex.isComplex w⟩⟩
section inj
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (𝒢 : Classicality.Glob Lc pv κ)
theorem V_ne (hL : Classicality.IsLoc Lc pv κ) : Nonempty Lc.V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  obtain ⟨b, -, -, hu⟩ := hL.bas
  obtain ⟨c, -, hc⟩ := hu 0
  have h1 := hc (fun _ => 1) (funext fun v => hV.elim v)
  have h0 := hc (fun _ => 0) (funext fun v => hV.elim v)
  exact one_ne_zero (congrFun (h1.trans h0.symm) ⟨0, card_complexPlaces_pos₂ L⟩)
theorem ιP_inj (hL : Classicality.IsLoc Lc pv κ) (γ : siegel L) (h : 𝒢.ιP γ = 1) : γ = 1 := by
  obtain ⟨v⟩ := V_ne hL
  let f : L →+* Lc.K v := (κ v).symm.toRingHom.comp ((AutomorphicRepresentationsGL.ev (pv v)).comp (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)))
  refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun a b => f.injective ?_)))
  have : ((𝒢.ιP γ).1 v).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = ((1 : Lc.Par Rank.r).1 v).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) := by rw [h]
  rw [𝒢.hιP, jU_val_apply, rat_ent] at this
  show (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (algebraMap L _ (UnitaryLift.mat γ.1 a b))) = f ((1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) L) a b)
  rw [this]
  by_cases hab : a = b
  · subst hab; simp [f]
  · simp [f, one_apply, hab, IwahoriModel.VH.ix4.injective.eq_iff]
end inj
end SiegelParabolicBlockCalculus
theorem globEx : Classicality.T.GlobEx := by
  intro _ L _ _ l _ O E _ _ _ _ Lc pv κ hL
  exact ⟨⟨SiegelParabolicBlockCalculus.siegelGlobalDatum Lc pv κ⟩, fun 𝒢 => ⟨⟨SiegelParabolicBlockCalculus.jU_surjective 𝒢 hL, SiegelParabolicBlockCalculus.jU_eq_one_iff_ovP 𝒢 hL⟩, ⟨SiegelParabolicBlockCalculus.jG_surjective 𝒢 hL, SiegelParabolicBlockCalculus.jG_eq_one_iff_ovP 𝒢 hL⟩,
    SiegelParabolicBlockCalculus.pi_s 𝒢, SiegelParabolicBlockCalculus.adelicProjection_rational 𝒢, SiegelParabolicBlockCalculus.leviComponent_rational_projection 𝒢, SiegelParabolicBlockCalculus.ιP_s 𝒢, fun γ _ h => SiegelParabolicBlockCalculus.ιP_inj 𝒢 hL γ h, SiegelParabolicBlockCalculus.unipotentLattice_of_isLoc 𝒢 hL,
    SiegelParabolicBlockCalculus.leviComponent_false_apply 𝒢, SiegelParabolicBlockCalculus.map_leviComponent_true_apply 𝒢⟩⟩
end UnitaryCusps
end
end
section

open ChangeOfWeight Filter
open scoped Classical

noncomputable section
namespace Classicality
namespace T
namespace SiegelParabolicTorusWeights
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (Lc : LocalDataAtPrime p O E)

theorem tor_add {N : ℕ} (a b : Lc.V → Fin N → ℤ) : Lc.tor (a + b) = Lc.tor a * Lc.tor b := by
  funext v
  apply Units.ext
  simp [LocalDataAtPrime.tor, Matrix.diagonal_mul_diagonal, zpow_add]

theorem tor_zero {N : ℕ} : Lc.tor (0 : Lc.V → Fin N → ℤ) = 1 := by
  funext v
  apply Units.ext
  simp [LocalDataAtPrime.tor]

theorem tor_list {N : ℕ} {X : Type} (e : X → Lc.V → Fin N → ℤ) (l : List X) :
    (l.map fun x => Lc.tor (e x)).prod = Lc.tor (l.map e).sum := by
  induction l with
  | nil => simp [tor_zero]
  | cons x l ih => simp [List.prod_cons, List.sum_cons, tor_add, ih]

theorem card_eq_sum (n : ℕ) (f : Fin n → (∀ v, Lc.K v)) (hb : ∀ y : ∀ v, Lc.K v, ∃! c : Fin n → ℚ_[p], y = ∑ i, c i • f i) :
    n = ∑ v, Lc.d v := by
  have hli : LinearIndependent ℚ_[p] f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨c, -, hc⟩ := hb 0
    have h1 := hc g hg.symm
    have h2 := hc 0 (by simp)
    intro i; rw [h1, ← h2]; rfl
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range f) := by
    intro y _
    obtain ⟨c, hc, -⟩ := hb y
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : ∀ v, Module.Free ℚ_[p] (Lc.K v) := fun v => Module.Free.of_basis (Lc.bs v)
  have : ∀ v, Module.Finite ℚ_[p] (Lc.K v) := fun v => Module.Finite.of_basis (Lc.bs v)
  have e1 := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  rw [Module.finrank_pi_fintype ℚ_[p], Fintype.card_fin] at e1
  rw [← e1]
  exact Finset.sum_congr rfl fun v _ => by rw [Module.finrank_eq_card_basis (Lc.bs v), Fintype.card_fin]
end

def exS {V : Type} {m : ℕ} : Multiset (IxG V m) →+ (V × Bool → Fin m → ℤ) :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom exG)

theorem exS_single {V : Type} {m : ℕ} (x : IxG V m) : exS ({x} : Multiset (IxG V m)) = exG x := by
  simp [exS]

def imageIndexMultiset {V : Type} [Fintype V] {m : ℕ} (v₀ : V) (o : V → Bool) : IxU m → Multiset (IxG V m)
  | .inl _ => {.inl ()} + ∑ v : V × Bool, (if o v.1 then (if v.2 then m - 1 else m) else if v.2 then 2 * m - 1 else 0) •
      {.inr (.inl (v, Fin.last m))}
  | .inr k => {.inr (.inl ((v₀, false), ⟨min k.val m, by omega⟩))} + {.inr (.inl ((v₀, true), ⟨k.val - m, by omega⟩))}

theorem toFinsupp_imageIndexMultiset {V : Type} [Fintype V] {m : ℕ} (v₀ : V) (o : V → Bool) (a : IxU m) :
    Multiset.toFinsupp (imageIndexMultiset v₀ o a) = monomialImages v₀ o a := by
  cases a with
  | inl _ =>
    simp only [imageIndexMultiset, monomialImages, centralExponent, map_add, map_sum, Multiset.toFinsupp_singleton]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [map_nsmul, Multiset.toFinsupp_singleton, Finsupp.smul_single]
  | inr k => simp only [imageIndexMultiset, monomialImages, map_add, Multiset.toFinsupp_singleton]

theorem exponent_imageIndexMultiset {V : Type} [Fintype V] {m : ℕ} (v₀ : V) (o : V → Bool) (ho : o v₀ = true) (a : IxU m) :
    exS (imageIndexMultiset v₀ o a) = fun v i => exU v₀ a v.1 (cellBlockPosition m (o v.1) v.2 i) := by
  funext v i
  obtain ⟨v, b⟩ := v
  have hi := i.2
  cases a with
  | inl _ =>
    simp only [imageIndexMultiset, map_add, map_sum, map_nsmul, exS_single, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single (v, b)]
    · cases hv : o v <;> cases b <;> simp [exG, exU, cellBlockPosition, posB, hv] <;> omega
    · intro x _ hx; simp [exG, Ne.symm hx]
    · simp
  | inr k =>
    simp only [imageIndexMultiset, map_add, exS_single, Pi.add_apply]
    by_cases hv : v = v₀
    · subst hv; cases b <;> simp [exG, exU, cellBlockPosition, posB, ho] <;> split_ifs <;> omega
    · simp [exG, exU, hv]
end SiegelParabolicTorusWeights
end T
end Classicality
end
end
