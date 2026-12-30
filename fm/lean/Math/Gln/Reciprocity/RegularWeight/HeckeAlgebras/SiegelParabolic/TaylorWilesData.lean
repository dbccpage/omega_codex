import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL localComponentGL prodGL dbl)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel HyperspecialFactorData IsSys)

set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

variable {L : Fld} [NumberField L] {m : ℕ}

def tb (v : Pl L) (m k : ℕ) (b : Bool) : GL (Fin m) (Fv L v) := if b then UnitaryTraceFormula.tk v m k else (UnitaryTraceFormula.tk v m k)⁻¹

theorem torusElement_offDiagonal_eq_zero (v : Pl L) (k : ℕ) (b : Bool) : ∀ i j, i ≠ j → (tb v m k b).val i j = 0 := by
  cases b
  · intro i j h
    show Matrix.diagonal _ i j = 0
    exact Matrix.diagonal_apply_ne _ h
  · exact NormFunctor.LocalComponentCommutation.tk_apply_eq_zero_of_ne v k

def opX (v : Pl L) (m : ℕ) (δ : GL (Fin m) (Fv L v)) : Multiset (GLa L m) :=
  if h : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (δ : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))).Finite then
    h.toFinset.val.map fun c => localToAdelicGL v c.out else 0

theorem sum_localCosetReps_eq_doubleCoset (A : Type) [CommRing A] (v : Pl L) (δ : GL (Fin m) (Fv L v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    opS A (opX v m δ) = dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ := by
  have hf := NormFunctor.LocalComponentCommutation.orb_fin (m := m) v δ hd
  rw [opX, dif_pos hf, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, opS, Multiset.map_map]
  rfl

theorem exists_eq_locGL_of_mem_localCosetReps {v : Pl L} {δ : GL (Fin m) (Fv L v)} {y : GLa L m} (hy : y ∈ opX v m δ) : ∃ c, y = localToAdelicGL v c := by
  unfold opX at hy
  split_ifs at hy with h
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨_, rfl⟩
  · simp at hy

theorem pairC (A : Type) [CommRing A] {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (u u' : Pl L)
    (hu : J u = SymplecticTransfer.IntegralGLSubgroup u (Fin m)) (δ : GL (Fin m) (Fv L u)) (δ' : GL (Fin m) (Fv L u'))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl A (localToAdelicGL u) (SymplecticTransfer.IntegralGLSubgroup u (Fin m)) δ * dbl A (localToAdelicGL u') (SymplecticTransfer.IntegralGLSubgroup u' (Fin m)) δ' -
      dbl A (localToAdelicGL u') (SymplecticTransfer.IntegralGLSubgroup u' (Fin m)) δ' * dbl A (localToAdelicGL u) (SymplecticTransfer.IntegralGLSubgroup u (Fin m)) δ ∈ (Level.triv A (prodGL J)).ideal := by
  by_cases e : u = u'
  · subst e
    exact (NormFunctor.HeckeLevelIdeal.place A u hu δ δ' hd hd').2
  · rw [NormFunctor.HeckeLevelIdeal.dbl_map A _ _ _ (NormFunctor.LocalComponentCommutation.orb_fin u δ hd), NormFunctor.HeckeLevelIdeal.dbl_map A _ _ _ (NormFunctor.LocalComponentCommutation.orb_fin u' δ' hd'),
      NormFunctor.HeckeLevelIdeal.mapDomain_mul_mapDomain_comm _ _ (fun a b => NormFunctor.LocalComponentCommutation.loc_comm (Ne.symm e) a b), sub_self]
    exact zero_mem _


section gl
variable [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {J : LvJ L m} {S : Finset (Pl L)}
  (hG : IsHyperspecialOutsideLevel l J S) (hw : ∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S) {Sn : ℕ → Finset (Pl L)}
  (hSn : ∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n)

def xG (Sn : ℕ → Finset (Pl L)) (n : ℕ) (x : WeightedShifting.IxG m (Sn n)) : Multiset (GLa L m) :=
  opX x.1.1 m (tb x.1.1 m x.2.1.val x.2.2)

include hG hSn in
theorem bottomLevel_eq_integralGL_of_not_mem (n : ℕ) (u : Pl L) (hu : u ∉ Sn n) :
    NormFunctor.BottomLevelSystem.jBot (NormFunctor.FullLevelAbovePrime.levelTopAbove l J) (Λ.w n) u = SymplecticTransfer.IntegralGLSubgroup u (Fin m) := by
  rw [NormFunctor.BottomLevelSystem.jBot, if_neg (by rintro ⟨i, e⟩; exact hu (e ▸ (hSn n).2 i))]
  exact NormFunctor.FullLevelAbovePrime.levelTopAbove_eq_integralGL_of_notMem hG u (fun h => hu ((hSn n).1 h))

include hG hw hSn in
theorem exists_heckeSystem_generalLinear (n : ℕ) (A : Type) [CommRing A] :
    ∃ a : (Level.triv A ((NormFunctor.LocalProductEmbedding.productLevelFactors (hw n).1 (NormFunctor.FullLevelAbovePrime.levelTopAbove l J) (NormFunctor.FullLevelAbovePrime.levelTopAbove_eq_Kx hG (hw n).2)).lev ⊥)).Act
      (MvPolynomial (WeightedShifting.IxG m (Sn n)) A), IsSys a (xG Sn n) := by
  rw [NormFunctor.BottomLevelSystem.lev_bot]
  refine NormFunctor.LevelIdealCriterion.sysOf_mem _ (fun x => ?_) fun x y => ?_
  · rw [xG, sum_localCosetReps_eq_doubleCoset A _ _ (torusElement_offDiagonal_eq_zero _ _ _)]
    exact (NormFunctor.HeckeLevelIdeal.place A x.1.1 (bottomLevel_eq_integralGL_of_not_mem hG hSn n _ x.1.2.1) _ _ (torusElement_offDiagonal_eq_zero _ _ _) (torusElement_offDiagonal_eq_zero _ 0 true)).1
  · rw [xG, xG, sum_localCosetReps_eq_doubleCoset A _ _ (torusElement_offDiagonal_eq_zero _ _ _), sum_localCosetReps_eq_doubleCoset A _ _ (torusElement_offDiagonal_eq_zero _ _ _)]
    exact pairC A _ _ (bottomLevel_eq_integralGL_of_not_mem hG hSn n _ x.1.2.1) _ _ (torusElement_offDiagonal_eq_zero _ _ _) (torusElement_offDiagonal_eq_zero _ _ _)

def taylorWilesLevelDataGL : Classicality.GlobalLevelData Λ m (GLa L m) where
  K := levelAwayFromPrime l J
  D n := NormFunctor.FullLevelAbovePrime.levelTopAboveFactors hG (hw n).1 (hw n).2
  I n := WeightedShifting.IxG m (Sn n)
  X := xG Sn
  away n x y hy := by
    obtain ⟨c, rfl⟩ := exists_eq_locGL_of_mem_localCosetReps hy
    funext i
    exact NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun (e : Λ.w n i = x.1.1) => x.1.2.1 (by rw [← e]; exact (hSn n).2 i)) c
  sys n A _ := exists_heckeSystem_generalLinear hG hw hSn n A

theorem glD : Classicality.GeneralLinearGlobalData (taylorWilesLevelDataGL hG hw hSn) J fun n x => (x.1.1, x.2.1.val, x.2.2) where
  K := rfl
  proj n g i := rfl
  emb n g w' h := NormFunctor.LocalProductEmbedding.cmpGL_localProductEmbedding_of_ne (hw n).1 h g
  inj n := (hw n).1
  off n i := ⟨fun h => (hw n).2 i (hG.ell _ h), hG.off _ ((hw n).2 i)⟩
  ops n x := ⟨fun h => x.1.2.1 ((hSn n).1 (hG.ell _ h)), hG.off _ (fun h => x.1.2.1 ((hSn n).1 h)),
    fun a e => x.1.2.1 (by rw [show x.1.1 = Λ.w n a from e]; exact (hSn n).2 a), Nat.lt_succ_iff.1 x.2.1.2, by
      show opS ℤ (opX x.1.1 m (tb x.1.1 m x.2.1.val x.2.2)) - dbl ℤ _ _ (tb x.1.1 m x.2.1.val x.2.2) ∈ _
      rw [sum_localCosetReps_eq_doubleCoset ℤ _ _ (torusElement_offDiagonal_eq_zero _ _ _), sub_self]
      exact zero_mem _⟩

include hG hw hSn in
theorem exG : ∃ (𝒬 : Classicality.GlobalLevelData Λ m (GLa L m)) (e : ∀ n, 𝒬.I n ≃ WeightedShifting.IxG m (Sn n)),
    Classicality.GeneralLinearGlobalData 𝒬 J fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2) :=
  ⟨taylorWilesLevelDataGL hG hw hSn, fun n => Equiv.refl _, glD hG hw hSn⟩
end gl

theorem tame_free {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U} {ℋ Z : Type}
    [Group ℋ] [MulAction ℋ Z] (𝒬 : Classicality.GlobalLevelData Λ m ℋ) (hf : ∀ (a b : ℋ) (z : Z), a • z = b • z → a = b) : 𝒬.Tame Z := by
  intro n z k hk x hx e
  have h1 := hf _ _ _ e
  have hp : (𝒬.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have : k = 1 := by rw [← (𝒬.D n).pj k, h1, hp]
  subst this
  refine ⟨1, Nat.coprime_one_left _, fun i a b => ?_⟩
  simp

theorem free_G (L : Fld) [NumberField L] (m : ℕ) : ∀ (a b : GLa L m) (z : Classicality.AdelicGLBiSet L m), a • z = b • z → a = b :=
  fun a b z e => inv_injective (mul_left_cancel (a := (show GLa L m from z)) e)

theorem comm_G (L : Fld) [NumberField L] (m : ℕ) : SMulCommClass (GLq L m) (GLa L m) (Classicality.AdelicGLBiSet L m) :=
  ⟨fun γ h z => (mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show GLa L m from z) h⁻¹).symm⟩

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
