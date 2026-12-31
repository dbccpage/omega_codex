import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.FrobeniusSequences
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalValues
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeepLevelFirstClause
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset PrincipalValueDefs ScalarNearOneLevel LocalComponentDiagonalMembership AuxiliaryPlaceUniformizer
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}
theorem cmp_t (v w : Pl L) : localComponentGL v (localToAdelicGL w (UnitaryTraceFormula.tk w Rank.r Rank.r)) =
    Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (SymplecticTransfer.unif v ^ (if w = v then 1 else 0 : ℤ)) := by
  have := component_loc_tk_eq_scalar_zpow (m := Rank.r) v w true
  by_cases h : v = w
  · subst h; simpa using this
  · rw [if_neg (Ne.symm h)]; simpa [h] using this
theorem component_loc_tk_inv_eq_scalar_zpow (v w : Pl L) : localComponentGL v (localToAdelicGL w (UnitaryTraceFormula.tk w Rank.r Rank.r)⁻¹) =
    Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (SymplecticTransfer.unif v ^ (if w = v then -1 else 0 : ℤ)) := by
  have := component_loc_tk_eq_scalar_zpow (m := Rank.r) v w false
  by_cases h : v = w
  · subst h; simpa using this
  · rw [if_neg (Ne.symm h)]; simpa [h] using this
theorem not_mem_S_of_not_mem_Sn [IsDiscreteValuationRing (OE E)] {n : ℕ} {x : Pl L} (hx : x ∉ F.PlacesWithAuxiliary n) : x ∉ F.S :=
  fun h => hx (by simp [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, h])
theorem notΛ [IsDiscreteValuationRing (OE E)] (hF : F.Ok) {n : ℕ} {x : Pl L} (hx : x ∉ F.PlacesWithAuxiliary n) (a : Fin (q + q)) :
    x ≠ F.Λ₂.w n a :=
  fun h => hx (h ▸ double_place_mem_Sn hF.dbl n a)
theorem cl1 [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (h𝒢 : 𝒢.Ok) {ex : Pl L → ℕ}
    (hnear : ∀ v (u : (Fv L v)ˣ), ‖u.val - 1‖ ≤ ‖(SymplecticTransfer.unif v).val‖ ^ ex v → Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ F.J v)
    {e : Pl L → ℕ} (he1 : ∀ v, 1 ≤ e v) (hex : ∀ v, v ∉ UnitaryTraceFormula.ovP L l → e v = ex v + 1)
    (n : ℕ) (w w' : Pl L) (i : F.𝒬₂.I n) (γ : Lˣ) (hw : w ∉ F.PlacesWithAuxiliary n) (hw' : w' ∉ F.PlacesWithAuxiliary n) (hi : F.ix₂ n i = (w, Rank.r, true))
    (hc : cP w' ≠ w') (hP : IsPrincipalWithDivisor (modulusPlaces 𝒢) e 1 (Finsupp.single w 1 - Finsupp.single w' 1) γ) :
    ∃ (j' : F.𝒬₂.I n) (b : Fin (q + q) → ℤ), F.ix₂ n j' = (w', Rank.r, false) ∧ ScalarProductMemLevel F n γ [i, j'] 0 b := by
  obtain ⟨j', hj'⟩ := hF.all₂ n w' Rank.r false (not_mem_S_of_not_mem_Sn hw') hc (notΛ hF hw') le_rfl
  have hdv : ∀ v, (Finsupp.single w 1 - Finsupp.single w' 1 : Pl L →₀ ℤ) v =
      (if w = v then 1 else 0) + (if w' = v then -1 else 0) := fun v => by
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hd0 : ∀ v, v ∈ F.S → (Finsupp.single w 1 - Finsupp.single w' 1 : Pl L →₀ ℤ) v = 0 := fun v hv => by
    rw [hdv, if_neg (fun h => not_mem_S_of_not_mem_Sn hw (by rw [h]; exact hv)), if_neg (fun h => not_mem_S_of_not_mem_Sn hw' (by rw [h]; exact hv))]; rfl
  have hdΛ : ∀ a, (Finsupp.single w 1 - Finsupp.single w' 1 : Pl L →₀ ℤ) (F.Λ₂.w n a) = 0 := fun a => by
    rw [hdv, if_neg (fun h => notΛ hF hw a h), if_neg (fun h => notΛ hF hw' a h)]; rfl
  have h1 : ∀ v, localComponentGL v ([i, j'].map fun i => localToAdelicGL (F.ix₂ n i).1 (if (F.ix₂ n i).2.2 then
      UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r else (UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r)⁻¹)).prod =
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (SymplecticTransfer.unif v ^ (Finsupp.single w 1 - Finsupp.single w' 1 : Pl L →₀ ℤ) v) := by
    intro v
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, hi, hj']
    simp only [if_true, Bool.false_eq_true, if_false, cmp_t, component_loc_tk_inv_eq_scalar_zpow]
    rw [← map_mul, ← zpow_add, hdv, hi, hj']
  have h2 := fun v (hv : v ∉ UnitaryTraceFormula.ovP L l) (_ : ∀ a, v ≠ F.Λ₂.w n a) => jAt hF h𝒢 hnear hex hP v hv (hd0 v)
  have h3 : ∀ a, Valued.v ((tq F n γ 0 a : (Fv L (F.Λ₂.w n a))ˣ) : Fv L (F.Λ₂.w n a)) = 1 := by
    intro a
    apply (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (Units.ne_zero _)).1
    have := norm_at hP (F.Λ₂.w n a) (fun h => ⟨he1 _, hd0 _ (Finset.mem_of_mem_erase h)⟩)
    rw [hdΛ] at this
    exact norm_mul_inv_unif_pow_eq_one _ (norm_pi (F.Λ₂.tw n a).unif) γ 0 this
  obtain ⟨b, hb⟩ := scalar_product_mem_level_of_components hF.generalLinearData n γ _ 0 _ h1 hdΛ h2 h3
  exact ⟨j', b, hj', hb⟩
end
end DeepLevelFirstClause
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeepLevelLaterClauses
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset PrincipalValueDefs ScalarNearOneLevel LocalComponentDiagonalMembership AuxiliaryPlaceUniformizer DeepLevelFirstClause
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}
theorem cl2 (n : ℕ) (w : Pl L) (i j : F.𝒬₂.I n) (hi : F.ix₂ n i = (w, Rank.r, true)) (hj : F.ix₂ n j = (w, Rank.r, false)) :
    ScalarProductMemLevel F n 1 [i, j] 0 0 := by
  have hP : ([i, j].map fun i => localToAdelicGL (F.ix₂ n i).1 (if (F.ix₂ n i).2.2 then
      UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r else (UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r)⁻¹)).prod = 1 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hi, hj, if_true, Bool.false_eq_true,
      if_false, map_inv]
    rw [hi, hj]; exact mul_inv_cancel _
  have hh : (fun k => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.π n k ^ (0 : Fin (q + q) → ℤ) k * F.Λ₂.u n k ^ (0 : Fin (q + q) → ℤ) k) (Finset.univ : Finset (Fin Rank.r))) = 1 := by
    funext k; apply Units.ext
    rw [PhiModuleTheory.DiagonalTwistFactorisation.diagonalPowerOnSet_univ, PhiModuleTheory.DiagonalTwistFactorisation.diagonalPow_val]
    simp
  unfold ScalarProductMemLevel
  rw [hP, hh]
  simp only [map_one, inv_one, mul_one]
  exact one_mem _
theorem cl3 [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (h𝒢 : 𝒢.Ok) {ex : Pl L → ℕ}
    (hnear : ∀ v (u : (Fv L v)ˣ), ‖u.val - 1‖ ≤ ‖(SymplecticTransfer.unif v).val‖ ^ ex v → Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ F.J v)
    {e : Pl L → ℕ} (he1 : ∀ v, 1 ≤ e v) (hex : ∀ v, v ∉ UnitaryTraceFormula.ovP L l → e v = ex v + 1)
    (n : ℕ) (w w' : Pl L) (i i' : F.𝒬₂.I n) (a : Fin q) (γ : Lˣ) (hw : w ∉ F.PlacesWithAuxiliary n) (hw' : w' ∉ F.PlacesWithAuxiliary n)
    (hi : F.ix₂ n i = (w, Rank.r, true)) (hi' : F.ix₂ n i' = (w', Rank.r, true))
    (hP : IsPrincipalWithDivisor (modulusPlaces 𝒢) e 1 (Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single (F.Λ.w n a) 1) γ) :
    ∃ b : Fin (q + q) → ℤ, ScalarProductMemLevel F n γ [i, i'] (ind a) b := by
  obtain ⟨hΛa, -⟩ := hF.dbl.fst n a
  have hΛS : F.Λ.w n a ∉ F.S := (hF.unitaryGlobal.off n a).1
  set d : Pl L →₀ ℤ := Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single (F.Λ.w n a) 1 with hd
  set c : Pl L →₀ ℤ := Finsupp.single w 1 + Finsupp.single w' 1 with hc
  have hcv : ∀ v, c v = (if w = v then 1 else 0) + (if w' = v then 1 else 0) := fun v => by
    rw [hc, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hdv : ∀ v, d v = c v + (if F.Λ.w n a = v then 1 else 0) := fun v => by
    rw [hd, hc, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  have hd0 : ∀ v ∈ F.S, d v = 0 := fun v hv => by
    rw [hdv, hcv, if_neg (fun h => not_mem_S_of_not_mem_Sn hw (by rw [h]; exact hv)), if_neg (fun h => not_mem_S_of_not_mem_Sn hw' (by rw [h]; exact hv)),
      if_neg (fun h => hΛS (by rw [h]; exact hv))]; rfl
  have hcΛ : ∀ j, c (F.Λ₂.w n j) = 0 := fun j => by
    rw [hcv, if_neg (fun h => notΛ hF hw j h), if_neg (fun h => notΛ hF hw' j h)]; rfl
  have hdΛ : ∀ j, d (F.Λ₂.w n j) = ind a j := fun j => by
    rw [hdv, hcΛ, zero_add, hΛa]; unfold ind
    by_cases hj : j = Fin.castAdd q a
    · subst hj; simp
    · rw [if_neg (fun h => hj ((hF.generalLinearData.inj n h).symm)), if_neg hj]
  have h1 : ∀ v, localComponentGL v ([i, i'].map fun i => localToAdelicGL (F.ix₂ n i).1 (if (F.ix₂ n i).2.2 then
      UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r else (UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r)⁻¹)).prod =
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (SymplecticTransfer.unif v ^ c v) := by
    intro v
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, hi, hi']
    simp only [if_true, cmp_t]
    rw [← map_mul, ← zpow_add, hcv, hi, hi']
  have h2 : ∀ v, v ∉ UnitaryTraceFormula.ovP L l → (∀ j, v ≠ F.Λ₂.w n j) →
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (Units.map (algebraMap L (Fv L v)).toMonoidHom γ * (SymplecticTransfer.unif v ^ c v)⁻¹) ∈ F.J v := by
    intro v hv hj
    have := jAt hF h𝒢 hnear hex hP v hv (hd0 v)
    rwa [hdv, if_neg (fun h => hj _ (h.symm.trans hΛa)), add_zero] at this
  have h3 : ∀ j, Valued.v ((tq F n γ (ind a) j : (Fv L (F.Λ₂.w n j))ˣ) : Fv L (F.Λ₂.w n j)) = 1 := by
    intro j
    apply (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (Units.ne_zero _)).1
    have := norm_at hP (F.Λ₂.w n j) (fun h => ⟨he1 _, hd0 _ (Finset.mem_of_mem_erase h)⟩)
    rw [hdΛ] at this
    exact norm_mul_inv_unif_pow_eq_one _ (norm_pi (F.Λ₂.tw n j).unif) γ (ind a j) this
  exact scalar_product_mem_level_of_components hF.generalLinearData n γ _ (ind a) _ h1 hcΛ h2 h3
end
end DeepLevelLaterClauses
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PlacesOverPrimeModulus
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset PrincipalValueDefs ScalarNearOneLevel
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}
theorem mem_modulus_of_lies_over [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (h𝒢 : 𝒢.Ok) {w : Pl L} (hw : w ∈ UnitaryTraceFormula.ovP L l) : w ∈ modulusPlaces 𝒢 := by
  refine Finset.mem_erase.2 ⟨fun h => h𝒢.q2.1 ?_, hF.lev.good.ell w hw⟩
  obtain ⟨v, hv | hv⟩ := (hF.loc.mem _).1 (h ▸ hw)
  · exact (hF.loc.mem _).2 ⟨v, Or.inr (by rw [← hv, UnitaryLift.conjPlace_conjPlace₆])⟩
  · have := congrArg cP hv
    rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
    exact (hF.loc.mem _).2 ⟨v, Or.inl this⟩
end
end PlacesOverPrimeModulus
open T UnitTorsionStatements CentralUnitDefs SatakeSubmultiset PrincipalValueDefs ScalarNearOneLevel PlacesOverPrimeModulus
theorem deepLevelExistsNonConjFixed_holds : DeepLevelDefs.DeepLevelExistsNonConjFixed := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨A, hA1, hAk⟩ := IwahoriComponentLimit.exA (F := F)
  have hg := hF.lev.good
  let ex : Pl L → ℕ := fun w => (near_sc (F.J w) (hg.lev.1 w).1).choose
  have hnear : ∀ v (u : (Fv L v)ˣ), ‖u.val - 1‖ ≤ ‖(SymplecticTransfer.unif v).val‖ ^ ex v →
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) u ∈ F.J v :=
    fun v => (near_sc (F.J v) (hg.lev.1 v).1).choose_spec
  let e : ℕ → Pl L → ℕ := fun n w => if w ∈ UnitaryTraceFormula.ovP L l then A * (n + 1) else ex w + 1
  have he1 : ∀ n v, 1 ≤ e n v := fun n v => by
    simp only [e]; split_ifs
    · nlinarith
    · omega
  have hex : ∀ n v, v ∉ UnitaryTraceFormula.ovP L l → e n v = ex v + 1 := fun n v hv => by simp only [e, if_neg hv]
  have hl : ∀ n (v : F.Lc.V), e n (F.pv v) = A * (n + 1) ∧ e n (cP (F.pv v)) = A * (n + 1) := fun n v => by
    have h1 : F.pv v ∈ UnitaryTraceFormula.ovP L l := (hF.loc.mem _).2 ⟨v, Or.inl rfl⟩
    have h2 : cP (F.pv v) ∈ UnitaryTraceFormula.ovP L l := (hF.loc.mem _).2 ⟨v, Or.inr rfl⟩
    simp only [e, if_pos h1, if_pos h2, and_self]
  refine ⟨e, fun n w w' i γ hw hw' hc hi hP => DeepLevelFirstClause.cl1 hF h𝒢 hnear (he1 n) (hex n) n w w' i γ hw hw' hi hc hP,
    fun n w i j hw hi hj => DeepLevelLaterClauses.cl2 n w i j hi hj,
    fun n w w' i i' a γ hw hw' hi hi' hP => DeepLevelLaterClauses.cl3 hF h𝒢 hnear (he1 n) (hex n) n w w' i i' a γ hw hw' hi hi' hP,
    fun γ hγ => ?_⟩
  have hT : ∀ v : F.Lc.V, F.pv v ∈ modulusPlaces 𝒢 ∧ cP (F.pv v) ∈ modulusPlaces 𝒢 := fun v =>
    ⟨mem_modulus_of_lies_over hF h𝒢 ((hF.loc.mem _).2 ⟨v, Or.inl rfl⟩), mem_modulus_of_lies_over hF h𝒢 ((hF.loc.mem _).2 ⟨v, Or.inr rfl⟩)⟩
  have hnr : ∀ n (v : F.Lc.V) b, ‖IwahoriComponentLimit.yb F.pv v b (γ n) - 1‖ ≤ ‖(SymplecticTransfer.unif (F.pv v) : Fv L (F.pv v))‖ ^ (A * (n + 1)) :=
    fun n v b => by
      obtain ⟨d, hd⟩ := hγ n
      exact IwahoriComponentLimit.norm_yb_sub_one_le hd v _ (hT v).1 (hT v).2 (hl n v).1 (hl n v).2 (by nlinarith) b
  refine ⟨IwahoriComponentLimit.lim_of hF A hAk γ hnr, fun n => IwahoriComponentLimit.scalar_mem_level_of_norm_eq_one hF (γ n) fun v b => ?_⟩
  exact AuxiliaryPlaceUniformizer.n1 _ ((hnr n v b).trans_lt (pow_lt_one₀ (norm_nonneg _) (AuxiliaryPlaceUniformizer.unif_lt _) (by nlinarith)))
theorem deepOf_holds : PrincipalValueDefs.DeepOf := by
  intro _ _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨e, h1, h2, h3, h4⟩ := deepLevelExistsNonConjFixed_holds l E L q U F Z hF hZ hZb 𝒢 h𝒢
  exact ⟨e, fun n w w' i γ hw hw' hi hc hP => h1 n w w' i γ hw hw' hc hi hP, h2, h3, h4⟩
end Classicality
end
end
