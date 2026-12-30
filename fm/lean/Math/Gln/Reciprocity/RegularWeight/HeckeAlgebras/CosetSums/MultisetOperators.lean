import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.LevelProjection
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.HeckeEigenvalues
section
open ArithmeticGroupCohomology (Level Fn)
open NormFunctor (opS)
noncomputable section
namespace WeightedShifting
namespace MultisetOperators
variable {S S' T T' 𝒢 N N' : Type} [CommRing S] [CommRing S'] [CommRing T] [CommRing T'] [Algebra S T] [Algebra S' T']
  [Group 𝒢] [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S' N'] {K : Subgroup 𝒢}

theorem translate_multisetOperator (X : Multiset 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N (opS S X) f g = (X.map fun x => f (g * x)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [opS]
  | cons x X ih =>
    have : opS S (x ::ₘ X) = MonoidAlgebra.single x 1 + opS S X := by simp [opS]
    rw [this, map_add, LinearMap.add_apply, Pi.add_apply, ih, ArithmeticGroupCohomology.transl_single, one_smul, Multiset.map_cons,
      Multiset.sum_cons]

theorem transl_coef (τ : N →+ N') (X : Multiset 𝒢) (f : 𝒢 → N) :
    ArithmeticGroupCohomology.transl N' (opS S' X) (fun g => τ (f g)) = fun g => τ (ArithmeticGroupCohomology.transl N (opS S X) f g) := by
  funext g
  rw [translate_multisetOperator, translate_multisetOperator, map_multiset_sum, Multiset.map_map]
  rfl

def ActsBy (a : (Level.triv S K).Act T) (N : Type) [AddCommGroup N] [Module S N] (t : T) (X : Multiset 𝒢) : Prop :=
  ∀ v : Fn a N, (t • v).val = ArithmeticGroupCohomology.transl N (opS S X) v.val

theorem val_mem {a : (Level.triv S K).Act T} (v : Fn a N) : v.val ∈ (Level.triv S K).sub N := v.2

theorem val_inv {a : (Level.triv S K).Act T} (v : Fn a N) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) : v.val (g * k) = v.val g := by
  have h := val_mem v ⟨k, hk⟩ g
  exact h.trans (one_smul _ _)

theorem actsBy_of {a : (Level.triv S K).Act T} {t : T} {X : Multiset 𝒢}
    (h : a.op t - opS S X ∈ (Level.triv S K).ideal) : ActsBy a N t X := fun v =>
  (Fn.smul_val N a t v).trans (Level.Act.congr N h (val_mem v))

theorem one_val {a : (Level.triv S K).Act T} (v : Fn a N) : ((1 : T) • v).val = v.val := by rw [one_smul]

variable {a : (Level.triv S K).Act T} {a' : (Level.triv S' K).Act T'} {e : Fn a N →+ Fn a' N'} {τ : N →+ N'}

theorem e_by (he : ∀ f g, (e f).val g = τ (f.val g)) {t : T} {X : Multiset 𝒢} (h : ActsBy a N t X) (v : Fn a N) :
    (e (t • v)).val = ArithmeticGroupCohomology.transl N' (opS S' X) (e v).val := by
  have h1 : (e v).val = fun g => τ (v.val g) := funext (he v)
  rw [h1, transl_coef (S := S) τ X v.val, ← h v]
  exact funext (he _)

theorem both (he : ∀ f g, (e f).val g = τ (f.val g)) {t : T} {t' : T'} {X : Multiset 𝒢} (h : ActsBy a N t X)
    (h' : ActsBy a' N' t' X) (v : Fn a N) : t' • e v = e (t • v) :=
  Fn.ext fun g => congrFun ((h' (e v)).trans (e_by he h v).symm) g

theorem bij_central {t : T} {z : 𝒢} (hz : ∀ g, z * g = g * z) (h : ∀ (v : Fn a N) g, (t • v).val g = v.val (g * z)) :
    Function.Bijective fun v : Fn a N => t • v := by
  constructor
  · intro v v' hv
    refine Fn.ext fun g => ?_
    have h1 := h v (g * z⁻¹)
    have h2 := h v' (g * z⁻¹)
    rw [inv_mul_cancel_right] at h1 h2
    have hv' : t • v = t • v' := hv
    rw [← h1, ← h2, hv']
  · intro v
    have hm : (fun g => v.val (g * z⁻¹)) ∈ (Level.triv S K).sub N := by
      intro k g
      have e1 : g * k.1 * z⁻¹ = g * z⁻¹ * k.1 := by
        have := hz k.1
        rw [mul_assoc, mul_assoc]; congr 1
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← this, inv_mul_cancel_left]
      show v.val (g * k.1 * z⁻¹) = _ • v.val (g * z⁻¹)
      rw [e1]; exact val_mem v k _
    let v' : Fn a N := ⟨_, hm⟩
    refine ⟨v', Fn.ext fun g => ?_⟩
    refine (h v' g).trans ?_
    show v.val (g * z * z⁻¹) = _
    rw [mul_inv_cancel_right]
end MultisetOperators
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL Level Fn)
open FramedDeformation (TaylorWilesPrimes)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding TwOf placesOverSplitPrimes AnnihilatesLatticeCohomology IntegersModPrimePow IsHyperspecialOutsideLevel AdmissibleFieldData latticeRepBaseChange opS sphX)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalLevelMembership
open MultisetOperators HeckeOperatorCoefficientChange
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} {Y : TaylorWilesLevelData₂ E J S q n} {Q : TaylorWilesPrimes q} {E₀ : Fld}

theorem loc_mem (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hJ : IsHyperspecialOutsideLevel l J S) {v : Pl L} (hv : v ∉ S) (hw : ∀ i, v ≠ Y.w i)
    {c : GL (Fin m) (Fv L v)} (hc : c ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) : localToAdelicGL v c ∈ KOne Y := by
  refine (IntegralDuality.TaylorWilesLevelProjection.mem_K1 hTw.proj).2 ⟨fun u hu => ?_, fun i => ?_⟩
  · by_cases h : u = v
    · subst h; rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc, hJ.off u hv]; exact hc
    · rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne h]; exact one_mem _
  · rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne (hw i).symm]; exact one_mem _

theorem minusculeDiagonal_zero (v : Pl L) : UnitaryTraceFormula.tk v m 0 = 1 := by
  apply Units.ext
  rw [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
  simp

theorem tY_zero_eq_one (v : Pl L) : tY Y v 0 = 1 := if_pos rfl

theorem acts_X (N : Type) [AddCommGroup N] [Module (OE E) N] (a : Y.I) :
    ActsBy Y.a₁ N (X (Sum.inl a)) (sphX m (Y.inj a).1.1 ((Y.inj a).2.val + 1)) :=
  actsBy_of (Y.sys₁ (Sum.inl a))

theorem actsBy_sphericalMultiset (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hJ : IsHyperspecialOutsideLevel l J S) (N : Type) [AddCommGroup N] [Module (OE E) N]
    {v : Pl L} (hv : v ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ v) (hw : ∀ i, v ≠ Y.w i) {k : ℕ} (hk : k ≤ m) :
    ActsBy Y.a₁ N (tY Y v k) (sphX m v k) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · intro f
    rw [tY_zero_eq_one, one_val, NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl, minusculeDiagonal_zero]
    funext x
    rw [IntegralDuality.DoubleCosetInverseOrbits.transl_central (localToAdelicGL v) f.val (fun x c hc => val_inv f (loc_mem hTw hJ hv hw hc) x)
      (fun y => Commute.one_left y), map_one, mul_one]
  · obtain ⟨a, h1, h2, h3⟩ := NormFunctor.HeckePointExtension.exists_tY_eq_X Y hTw hv hsp hw h0 hk
    have h4 := acts_X (Y := Y) N a
    rw [h1, h2] at h4
    rw [h3]; exact h4

theorem loc_central (v : Pl L) (g : GLa L m) : localToAdelicGL v (UnitaryTraceFormula.tk v m m) * g = g * localToAdelicGL v (UnitaryTraceFormula.tk v m m) := by
  refine IntegralDuality.ProjectionToPlacesOverL.gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases h : u = v
  · subst h; rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc]; exact IntegralDuality.DoubleCosetInverseOrbits.commute_tk_self u _
  · rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne h, one_mul, mul_one]

theorem centralOperatorsBijective_holds : CentralOperatorsBijective := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hE hJ hF hTw d b s hs
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨hsp, hw⟩ := (hTw.rng (Y.inj a)).1 ⟨a, rfl⟩
    have hv := (Y.inj a).1.2
    refine bij_central (loc_central (Y.inj a).1.1) fun f g => ?_
    rw [actsBy_sphericalMultiset hTw hJ _ hv hsp hw le_rfl f, NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl]
    exact IntegralDuality.DoubleCosetInverseOrbits.transl_central (localToAdelicGL _) f.val (fun x c hc => val_inv f (loc_mem hTw hJ hv hw hc) x)
      (IntegralDuality.DoubleCosetInverseOrbits.commute_tk_self _) g
  | one => simp only [one_smul]; exact Function.bijective_id
  | mul x y _ _ hx hy =>
    have := hx.comp hy
    convert this using 1
    funext v
    exact mul_smul x y v

theorem j_single (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hinj : Function.Injective Y.w) (i : Fin q) (δ : TameTaylorWilesSystems.Gv (Y.w i) m) :
    Y.D.j (Pi.mulSingle i δ) = localToAdelicGL (Y.w i) δ := by
  refine IntegralDuality.ProjectionToPlacesOverL.gl_ext fun u => ?_
  by_cases h : ∃ i', u = Y.w i'
  · obtain ⟨i', rfl⟩ := h
    rw [← hTw.proj, Y.D.pj]
    by_cases hi : i' = i
    · subst hi; rw [Pi.mulSingle_eq_same, IntegralDuality.ProjectionToPlacesOverL.cmp_loc]
    · rw [Pi.mulSingle_eq_of_ne hi, IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne (fun e => hi (hinj e))]
  · push Not at h
    rw [hTw.emb _ u h, IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne (h i)]

theorem iwahoriPowerSubgroup_le_maximalCompact (v : Pl L) (M : ℕ) : NormFunctor.IwahoriPowerSubgroup v m M ≤ TameTaylorWilesSystems.Kx v m :=
  le_trans inf_le_left (Subgroup.closure_mono fun g hg => ⟨hg.1, fun i j h => absurd h (lt_irrefl _)⟩)

theorem j_mem {k : NormFunctor.GQ Y.w m} (hk : k ∈ NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)) : Y.D.j k ∈ KOne Y := by
  refine Subgroup.mem_inf.2 ⟨Y.D.jK k fun i hi => iwahoriPowerSubgroup_le_maximalCompact _ _ (hk i hi), ?_⟩
  rw [Subgroup.mem_comap, Y.D.pj]; exact hk
end LocalLevelMembership
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL Level Fn)
open FramedDeformation (TaylorWilesPrimes)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding TwOf placesOverSplitPrimes AnnihilatesLatticeCohomology IntegersModPrimePow IsHyperspecialOutsideLevel AdmissibleFieldData latticeRepBaseChange opS sphX)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SphericalOperatorVariables
open MultisetOperators LocalLevelMembership HeckeOperatorCoefficientChange
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} {Y : TaylorWilesLevelData₂ E J S q n} {Q : TaylorWilesPrimes q} {E₀ : Fld} {S₂ : Finset (Pl L)}

theorem op_sph (z : IxG m (addTaylorWilesPlaces S₂ Y.w)) (hz : z.2.2 = true) :
    opJ Y S₂ (Sum.inl z) = opS (Ol l) (sphX m z.1.1 z.2.1) := by
  rw [NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl, opJ, Sum.elim_inl, if_pos hz]

theorem op_inv (z : IxG m (addTaylorWilesPlaces S₂ Y.w)) (hz : z.2.2 = false) :
    opJ Y S₂ (Sum.inl z) = ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL z.1.1) (SymplecticTransfer.IntegralGLSubgroup z.1.1 (Fin m)) (UnitaryTraceFormula.tk z.1.1 m z.2.1)⁻¹ := by
  rw [opJ, Sum.elim_inl, if_neg (by simp [hz])]

theorem operator_diamond_eq_multisetOperator (z : Fin q × Fin m) :
    opJ Y S₂ (Sum.inr (Sum.inl z)) = opS (Ol l) {localToAdelicGL (Y.w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (Y.u z.1) {z.2})} := by
  rw [opJ, Sum.elim_inr, Sum.elim_inl, opS, Multiset.map_singleton, Multiset.sum_singleton]

theorem op_U (z : Fin q × Fin m) :
    opJ Y S₂ (Sum.inr (Sum.inr (Sum.inl z))) = ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (Y.w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := Y.w z.1) m (l ^ n))
          (TameTaylorWilesSystems.diagonalPowerOnSet (Y.ϖ z.1) (TameTaylorWilesSystems.firstS m ((z.2 : ℕ) + 1))) := by
  rw [opJ, Sum.elim_inr, Sum.elim_inr, Sum.elim_inl]

theorem op_con (z : Fin q × Fin (m + 1)) :
    opJ Y S₂ (Sum.inr (Sum.inr (Sum.inr z))) = opS (Ol l) (sphX m (cP (Y.w z.1)) z.2) := by
  rw [NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl, opJ, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr]

theorem actsBy_eq {S T 𝒢 N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [AddCommGroup N] [Module S N]
    {K : Subgroup 𝒢} {a : (Level.triv S K).Act T} {t : T} {X : Multiset 𝒢} (h : a.op t = opS S X) : ActsBy a N t X :=
  actsBy_of (by rw [h, sub_self]; exact zero_mem _)

theorem notMem_and_ne_of_notMem_addAuxiliaryPlaces {v : Pl L} (hS : S ⊆ S₂) (hv : v ∉ addTaylorWilesPlaces S₂ Y.w) : v ∉ S ∧ ∀ i, v ≠ Y.w i := by
  refine ⟨fun h => hv ?_, fun i h => hv ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hS h))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩))

theorem actsBy_diamond (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hinj : Function.Injective Y.w) (N : Type) [AddCommGroup N]
    [Module (OE E) N] (z : Fin q × Fin m) :
    ActsBy Y.a₁ N (X (Sum.inr (Sum.inl z))) {localToAdelicGL (Y.w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (Y.u z.1) {z.2})} := by
  rw [← j_single hTw hinj]
  exact actsBy_of (Y.sys₁ (Sum.inr (Sum.inl z)))

theorem acts_U (N : Type) [AddCommGroup N] [Module (OE E) N] (z : Fin q × Fin m) :
    ActsBy Y.a₁ N (X (Sum.inr (Sum.inr z))) (Y.XU z) :=
  actsBy_of (Y.sys₁ (Sum.inr (Sum.inr z)))

theorem j_hom (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hinj : Function.Injective Y.w) (i : Fin q) :
    Y.D.j.comp (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (Y.w i) m) i) = localToAdelicGL (Y.w i) :=
  MonoidHom.ext fun δ => j_single hTw hinj i δ

theorem acts_U' (hTw : TwOf Y Q (placesOverSplitPrimes E₀ L)) (hinj : Function.Injective Y.w) {T : Type} [CommRing T] [Algebra (Ol l) T]
    (a' : (Level.triv (Ol l) (KOne Y)).Act T) (N : Type) [AddCommGroup N] [Module (Ol l) N] (z : Fin q × Fin m) (t : T)
    (ht : a'.op t = ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (Y.w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := Y.w z.1) m (l ^ n))
          (TameTaylorWilesSystems.diagonalPowerOnSet (Y.ϖ z.1) (TameTaylorWilesSystems.firstS m ((z.2 : ℕ) + 1)))) : ActsBy a' N t (Y.XU z) := by
  intro v
  rw [Fn.smul_val, ht, ← j_hom hTw hinj]
  exact (IntegralDuality.dcDbl L q m (l ^ n) Y.w _ _ Y.D (Ol l) N z.1 _ (Y.XU z) v.val (Y.hU z)
    (fun x k hk => val_inv v (j_mem hk) x)).symm

theorem cP_cP_eq_self (v : Pl L) : cP (cP v) = v := AutomorphyLiftingStatement.cPl_cPl v

theorem heckeVariablesCompatible_holds : HeckeVariablesCompatible := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hE hJ hF hTw S₂ d b a' e hS hcS hW hsp ho hE'
  obtain ⟨τ, -, hτ⟩ := hE'
  let τ' : (Fin d → IntegersModPrimePow E b) →+ (Fin d → quotientByPow (Ol l) l b) := τ.toAddMonoidHom.compLeft (Fin d)
  have he : ∀ f g, (e f).val g = τ' (f.val g) := fun f g => funext fun i => hτ f g i
  refine ⟨fun z hz ht v => ?_, fun z hz ht => ?_, fun z v => ?_, fun z v => ?_, fun z v => ?_⟩
  · obtain ⟨h1, h2⟩ := notMem_and_ne_of_notMem_addAuxiliaryPlaces hS z.1.2.1
    exact both he (actsBy_sphericalMultiset hTw hJ _ h1 hz h2 (Nat.lt_succ_iff.1 z.2.1.2)) (actsBy_eq ((ho _).trans (op_sph z ht))) v
  · obtain ⟨h1, h2⟩ := notMem_and_ne_of_notMem_addAuxiliaryPlaces hS z.1.2.1
    refine ⟨?_, fun v => ?_⟩
    · obtain ⟨a, h3, -, -⟩ := NormFunctor.HeckePointExtension.exists_tY_eq_X Y hTw h1 hz h2 hm le_rfl
      exact Submonoid.subset_closure ⟨a, by simp only [h3]⟩
    · refine Fn.ext fun g => congrFun ?_ g
      rw [Fn.smul_val, ho, op_inv z ht, e_by he (actsBy_sphericalMultiset hTw hJ _ h1 hz h2 le_rfl),
        e_by he (actsBy_sphericalMultiset hTw hJ _ h1 hz h2 (Nat.sub_le _ _))]
      exact IntegralDuality.hkInv L m z.1.1 z.2.1 (Ol l) _ (e v).val (Nat.lt_succ_iff.1 z.2.1.2)
        (fun x c hc => val_inv (e v) (loc_mem hTw hJ h1 h2 hc) x)
  · exact both he (actsBy_diamond hTw hW.inj _ z) (actsBy_eq ((ho _).trans (operator_diamond_eq_multisetOperator z))) v
  · exact both he (acts_U _ z) (acts_U' hTw hW.inj a' _ z _ ((ho _).trans (op_U z))) v
  · have h1 : cP (Y.w z.1) ∉ S := fun h => (hW.off z.1).1 (by have := hcS _ (hS h); rwa [cP_cP_eq_self] at this)
    have h2 : ∀ i, cP (Y.w z.1) ≠ Y.w i := fun i h => (hW.off z.1).2.2 ⟨i, h.symm⟩
    exact both he (actsBy_sphericalMultiset hTw hJ _ h1 (hsp z.1) h2 (Nat.lt_succ_iff.1 z.2.2)) (actsBy_eq ((ho _).trans (op_con z))) v
end SphericalOperatorVariables
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL Level Fn)
open FramedDeformation (TaylorWilesPrimes)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding TwOf placesOverSplitPrimes AnnihilatesLatticeCohomology IntegersModPrimePow IsHyperspecialOutsideLevel AdmissibleFieldData latticeRepBaseChange)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SplitOperatorCriterion
open HeckeOperatorCoefficientChange
theorem split_iff_forall_vars {L : Fld} [NumberField L] [IsCMField L] {m q : ℕ} {S₁ : Finset (Pl L)} {R : Type} [CommRing R]
    (E₀ : Fld) (t : MvPolynomial (TaylorWilesVariableIndexGL m q S₁) R) :
    HasOnlySplitSphericalVars E₀ t ↔ ∀ i ∈ t.vars, Sum.elim (fun z : IxG m S₁ => UnitarySimilitudeShimura.SplitE E₀ z.1.1) (fun _ => True) i := by
  constructor
  · intro h i hi
    rcases i with z | z
    · exact h z hi
    · trivial
  · intro h z hz
    exact h _ hz
end SplitOperatorCriterion
set_option maxHeartbeats 1600000 in
open HeckeOperatorCoefficientChange in
theorem cohomologyModelComparison_holds : CohomologyModelComparison := by
  intro L _ _ m l _ E J S E₀ q n Q Y h0 hE hG hF hT S₂ d b j W a' I hS hcP hTW hSp hop₀ hK' f hf x
  have hop : ∀ i, a'.op (X i) = opJ Y S₂ i := hop₀
  have hA := IntertwiningPolynomials₂.absE
  have hC := CoefficientExtension.coefficientChangeMaps_holds
  have hCen := LocalLevelMembership.centralOperatorsBijective_holds
  have hV := SphericalOperatorVariables.heckeVariablesCompatible_holds
  obtain ⟨e, r, hIsE, hre, he, hr, hCo⟩ := hC L m l E J S E₀ q n Q Y h0 hE hG hF hT S₂ d b W a'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hV L m l E J S E₀ q n Q Y h0 hE hG hF hT S₂ d b a' e hS hcP hTW hSp hop hIsE
  have key := hA (levelArithmeticSubgroup l J) (OE E) Y.T₁ (HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S₂ Y.w)) (TaylorWilesVariableIndexGL m q (addTaylorWilesPlaces S₂ Y.w)) (centralHeckeMonoid Y)
    (AutomorphicCohomology.coefficientModule Y.a₁ (latticeRepBaseChange W (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J)) (AutomorphicCohomology.coefficientModule a' (wRep l b d (latticeRepOverIntegers W)) (arithmeticSubgroupEmbedding l J)) e r
    (by exact extendHeckePoint Y (addTaylorWilesPlaces S₂ Y.w) (A := Localization (centralHeckeMonoid Y)) (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y))))
    (MvPolynomial.map (integersInclusion E))
    (Sum.elim (fun z => UnitarySimilitudeShimura.SplitE E₀ z.1.1) (fun _ => True)) I j hre he hr
    (fun s hs => hCen L m l E J S E₀ q n Q Y h0 hE hG hF hT d b s hs) ?_ ?_ hK'
  · have hset : {t : MvPolynomial (TaylorWilesVariableIndexGL m q (addTaylorWilesPlaces S₂ Y.w)) (OE E) | MvPolynomial.map (integersInclusion E) t ∈ I ∧
        ∀ i ∈ t.vars, Sum.elim (fun z : IxG m (addTaylorWilesPlaces S₂ Y.w) => UnitarySimilitudeShimura.SplitE E₀ z.1.1) (fun _ => True) i} =
        {t | t.map (integersInclusion E) ∈ I ∧ HasOnlySplitSphericalVars E₀ t} := by
      ext t; simp only [Set.mem_ofPred_eq, SplitOperatorCriterion.split_iff_forall_vars]
    rw [hset] at key
    exact key f hf x
  · intro o
    refine ⟨C o, ?_, fun v => ?_⟩
    · simp only [extendHeckePoint, eval₂Hom_C, RingHom.comp_apply]
    · rw [MvPolynomial.map_C]; exact hCo o v
  · intro i hi
    rcases i with z | z | z | z
    · have hz : UnitarySimilitudeShimura.SplitE E₀ z.1.1 := hi
      cases hb : z.2.2
      · have hs := (h2 z hz hb).1
        refine ⟨tY Y z.1.1 m, hs, tY Y z.1.1 (m - z.2.1), ?_, fun v => ?_⟩
        · have hu : IsUnit (algebraMap Y.T₁ (Localization (centralHeckeMonoid Y)) (tY Y z.1.1 m)) :=
            IsLocalization.map_units _ (⟨_, hs⟩ : centralHeckeMonoid Y)
          simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl, hb, Bool.false_eq_true, if_false]
          rw [mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
        · rw [map_X]; exact (h2 z hz hb).2 v
      · refine ⟨1, Submonoid.one_mem _, tY Y z.1.1 z.2.1, ?_, fun v => ?_⟩
        · simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inl, hb, if_true, map_one, one_mul]
        · rw [map_X, one_smul]; exact h1 z hz hb v
    · refine ⟨1, Submonoid.one_mem _, X (Sum.inr (Sum.inl z)), ?_, fun v => ?_⟩
      · simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, map_one, one_mul]
      · rw [map_X, one_smul]; exact h3 z v
    · refine ⟨1, Submonoid.one_mem _, X (Sum.inr (Sum.inr z)), ?_, fun v => ?_⟩
      · simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, map_one, one_mul]
      · rw [map_X, one_smul]; exact h4 z v
    · refine ⟨1, Submonoid.one_mem _, tY Y (cP (Y.w z.1)) z.2, ?_, fun v => ?_⟩
      · simp only [extendHeckePoint, eval₂Hom_X', Sum.elim_inr, map_one, one_mul]
      · rw [map_X, one_smul]; exact h5 z v
end WeightedShifting
end
end
