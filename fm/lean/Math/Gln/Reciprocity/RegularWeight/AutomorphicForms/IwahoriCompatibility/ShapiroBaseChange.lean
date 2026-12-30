import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.LocalEmbeddings
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.CompatibilityFromGenerators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace X
namespace P
open AutomorphicCohomology.TrivialLevelCharacterTwist AutomorphicCohomology.LevelCharacterRestriction NonPolarizableAndCovers.ComplexInducedScalars
theorem modelFinitenessBaseChange_holds : BcI := by
  intro Λ T' Γ G N Y V _ _ _ _ _ _ _ _ _ _ _ _ _ ι K Kp Γ' _ e 𝒮 n κ a σ s u b j hS hsurj hG hflat hbc hfree hfin
    hκ hσ hse hu hb hbeq hbl
  classical
  let ι' : Γ' →* G := ι.comp Γ'.subtype
  let ρ0 : Representation Λ Γ' N := κ.comp (eK hS)
  let σ' : Representation ℂ Γ' V := σ.comp Γ'.subtype
  obtain ⟨b₀, hb₀, hcoh⟩ := AutomorphicCohomology.shK_holds Λ Λ Λ Γ G N Y ι K Kp Γ' e κ (inducedRep ι κ) (inducedToFun ι κ) (Level.triv Λ Kp).scalarHeckeAction ρ0 𝒮
    hS hsurj (inducedRep_isInduced ι κ) hκ (fun γ h => rfl)
  obtain ⟨⟨β₀, hβ₀, hβ₀l⟩, -⟩ := hcoh j
  have hκC : ∀ k : K, e k.1 = 1 → (s.comp K.subtype) k = 1 := fun k hk => by
    show s k.1 = 1
    rw [← hse, hk, map_one]
  obtain ⟨b₁, hb₁, hcoh₁⟩ := AutomorphicCohomology.shK_holds ℂ T' ℂ Γ G V Y ι K Kp Γ' e (s.comp K.subtype) (AutomorphicCohomology.coefficientModule a σ ι) (untwistEval s a)
    (Level.triv ℂ Kp).scalarHeckeAction σ' 𝒮 hS hsurj (indM_untwistEval ι K a σ s hσ) hκC (fun γ h => by
      show σ γ.1 = s (e (ι γ.1))
      rw [hσ, hse])
  obtain ⟨⟨β₁, hβ₁, hβ₁l⟩, -⟩ := hcoh₁ j
  have compat : ∀ (γ : Γ') v, σ' γ (u v) = u (ρ0 γ v) := fun γ v => by
    show σ γ.1 (u v) = u (κ (eK hS γ) v)
    rw [hσ, hu, levelComponentHom_val, hse]
  let bcF := postcompTrivialLevel (S := Λ) (S' := ℂ) Kp u.toAddMonoidHom
  obtain ⟨βB, hβB, -, -⟩ := ArithmeticGroupCohomology.semiMap ℂ Λ Γ' Γ' (MonoidHom.id _) (AutomorphicCohomology.coefficientModule (Level.triv Λ Kp).scalarHeckeAction ρ0 ι')
    (AutomorphicCohomology.coefficientModule (Level.triv ℂ Kp).scalarHeckeAction σ' ι') bcF j
    (fun γ x => ArithmeticGroupCohomology.Fn.ext (a := (Level.triv ℂ Kp).scalarHeckeAction) (N := V) fun g => (compat γ _).symm)
  let 𝒮' : IntegralDuality.InvariantDownwardFamily Γ' Y := 𝒮.comap Γ'.subtype id fun _ _ => rfl
  have hG' : IntegralDuality.HasGeo ι' Kp 𝒮' n := IntegralDuality.pullS Γ G Y Y ι K Kp Γ' e 𝒮 𝒮' n id hS Function.bijective_id (fun γ y => rfl)
    (fun A => Iff.rfl) hG
  have hfi : (Level.triv Λ Kp).χ = 1 := rfl
  obtain ⟨hspan, hvan⟩ := IntegralDuality.baseCh_holds Λ Λ Γ' G N Y (Level.triv Λ Kp) (Level.triv Λ Kp).scalarHeckeAction ρ0 ι' 𝒮' n hG' hfi ℂ ℂ V
    (Level.triv ℂ Kp) (Level.triv ℂ Kp).scalarHeckeAction σ' u j βB hflat hbc hfree hfin rfl
    (fun _ _ _ => by show ((1 : ℂˣ) : ℂ) = algebraMap Λ ℂ ((1 : Λˣ) : Λ); simp) compat (fun b' hb' => by
      have e1 : b' = bcF := AddMonoidHom.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => hb' f g
      rw [e1]; exact hβB)
  have hβ₀s : ∀ (o : Λ) y, β₀ (o • y) = o • β₀ y := fun o => hβ₀l o o fun x =>
    ArithmeticGroupCohomology.Fn.ext (a := (Level.triv Λ Kp).scalarHeckeAction) (N := N) fun g => by
      simp only [hb₀, trivialLevel_smul_val]
      rfl
  have hβ₁s : ∀ (c : ℂ) y, β₁ (algebraMap ℂ T' c • y) = c • β₁ y := fun c => hβ₁l _ c fun x =>
    ArithmeticGroupCohomology.Fn.ext (a := (Level.triv ℂ Kp).scalarHeckeAction) (N := V) fun g => by
      rw [trivialLevel_smul_val, hb₁]
      show _ = c • (b₁ x).val g
      rw [hb₁]
      exact congrFun ((indM_untwistEval ι K a σ s hσ).sca c x) _
  have hfinT := ((IntegralDuality.finTop_holds Λ Λ Γ' G N Y (Level.triv Λ Kp) (Level.triv Λ Kp).scalarHeckeAction ρ0 ι' 𝒮' n hG' hfi j).2.2
    (IntegralDuality.cohV.2 Λ) hfree hfin).1
  let eL : groupCohomology (inducedRep ι κ) j ≃ₗ[Λ] RestrictScalars Λ Λ (AutomorphicCohomology.coefficientCohomology (Level.triv Λ Kp).scalarHeckeAction ρ0 ι' j) :=
    { toFun := fun y => (RestrictScalars.addEquiv Λ Λ _).symm (β₀ y)
      invFun := fun z => β₀.symm (RestrictScalars.addEquiv Λ Λ _ z)
      map_add' := fun y y' => map_add β₀ y y'
      map_smul' := fun o y => by
        show β₀ (o • y) = (algebraMap Λ Λ o) • β₀ y
        rw [hβ₀s]; rfl
      left_inv := fun y => β₀.symm_apply_apply y
      right_inv := fun z => β₀.apply_symm_apply z }
  refine ⟨Module.Finite.equiv eL.symm, ?_⟩
  obtain ⟨β, hβ, hβl, -⟩ := ArithmeticGroupCohomology.semiMap T' Λ Γ Γ (MonoidHom.id Γ) (inducedRep ι κ) (AutomorphicCohomology.coefficientModule a σ ι) b j (fun γ x => hbeq γ x)
  have hcmp : β₁.toAddMonoidHom.comp β = βB.comp β₀.toAddMonoidHom := by
    have h1 := AutomorphicCohomology.InducedMapUniqueness.ind_comp hβ hβ₁
    have h2 := AutomorphicCohomology.InducedMapUniqueness.ind_comp hβ₀ hβB
    exact AutomorphicCohomology.InducedMapUniqueness.ind_uniq h1 h2 (fun γ => rfl) (fun x => ArithmeticGroupCohomology.Fn.ext (a := (Level.triv ℂ Kp).scalarHeckeAction) (N := V) fun g => by
      show (b₁ (b x)).val g = u ((b₀ x).val g)
      rw [hb₁, hb₀, untwistEval_apply, hb, sInv])
  have hcmp' : ∀ z, β₁ (β z) = βB (β₀ z) := fun z => DFunLike.congr_fun hcmp z
  refine ⟨β, ⟨fun o y => hβl _ o (fun x => hbl o x) y, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨m, c, x, hx⟩ := hspan (β₁ y)
    refine ⟨m, c, fun i => β₀.symm (x i), β₁.injective ?_⟩
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ₁s, Algebra.algebraMap_self, RingHom.id_apply, hcmp', AddEquiv.apply_symm_apply]
  · intro m c x hsum
    have h2 : ∑ i, algebraMap ℂ ℂ (c i) • βB (β₀ (x i)) = 0 := by
      have h3 := congrArg β₁ hsum
      rw [map_sum, map_zero] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ₁s, hcmp', Algebra.algebraMap_self, RingHom.id_apply]
    obtain ⟨m', A, d, hc, hA⟩ := hvan m c (fun i => β₀ (x i)) h2
    refine ⟨m', A, d, hc, fun l => β₀.injective ?_⟩
    rw [map_sum, map_zero, ← hA l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ₀s, Algebra.algebraMap_self, RingHom.id_apply]
  · intro φ t ν hφ y
    have i1 := AutomorphicCohomology.InducedMapUniqueness.ind_comp (AutomorphicCohomology.InducedMapUniqueness.ind_comp (AutomorphicCohomology.ModelFunctoriality.indMap_holds Λ Γ _ _ φ j) hβ)
      (ind_smul (AutomorphicCohomology.coefficientModule a σ ι) (algebraMap ℂ T' ν) j)
    have i2 := AutomorphicCohomology.InducedMapUniqueness.ind_comp hβ (ind_smul (AutomorphicCohomology.coefficientModule a σ ι) t j)
    have e1 := AutomorphicCohomology.InducedMapUniqueness.ind_uniq i1 i2 (fun γ => rfl) (fun x => hφ x)
    exact DFunLike.congr_fun e1 y
end P
end X
end NonPolarizableAndCovers
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LevelEvaluationMap
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : NonPolarizableAndCovers.X.UltrafilterLevelFrame l E L J S)

theorem restrict_annihilated_at_level (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) :
    (maximalIdeal (PS E 0) ^ b.Λ.κ n • ⊤ : Submodule (PS E 0) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a).X) = ⊥ := h

def evalAtLevel (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V →+ (GLa L Rank.r → a.X) :=
  if h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a then IntegralDuality.FunctionModelKernelOperator.ev b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
    (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (restrict_annihilated_at_level b n a h)) b.W.j else 0

theorem evalAtLevel_eq (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) : evalAtLevel b n a = IntegralDuality.FunctionModelKernelOperator.ev b.W.P (b.W.Pk.𝒟.F n)
    (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (restrict_annihilated_at_level b n a h)) b.W.j := dif_pos h

end

theorem pow_smul_reduction_eq_zero {A : Type} [CommRing A] (I : Ideal A) (κ n p : ℕ) (hk : κ = 0 ∨ ((p : A)) ^ n ∈ I ^ κ) (X : ModuleCat.{0} A)
    (v : (Classicality.moduleReductionFunctor (I ^ κ)).obj X) : (p ^ n) • v = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  show (p ^ n) • (Submodule.Quotient.mk u : X ⧸ (I ^ κ • ⊤ : Submodule A X)) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]
  rcases hk with h | h
  · rw [h, pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
  · exact Submodule.smul_mem_smul h trivial

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : NonPolarizableAndCovers.X.UltrafilterLevelFrame l E L J S)

theorem exists_commuting_section {n₀ : ℕ → ℕ} (hb : b.Ok n₀) : ∃ sp : b.W.LA.G b.LB.m →* GLa L Rank.r, (∀ y, b.W.j (sp y) = y) ∧
    (∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1) ∧ ∀ y g, b.W.j g = 1 → Commute (sp y) g := by
  obtain ⟨e, hc0, -, -, -⟩ := IntegralDuality.partGL L Rank.r (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hb.gl.gj.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  obtain ⟨sp, h1, h2, -, h3⟩ := IntegralDuality.QuotientSection.secOf (fun w => localComponentGL (ι := Fin Rank.r) w)
    (fun g g' h => IntegralDuality.GeneralLinearInducedModel.glExt L Rank.r h) (UnitaryTraceFormula.ovP L l) e hc b.W.j b.W.generalLinearAtP₂.sur b.W.generalLinearAtP₂.ker
  exact ⟨sp, h1, h2, h3⟩
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : NonPolarizableAndCovers.X.UltrafilterLevelFrame l E L J S)


theorem indM_evalAtLevel {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) :
    AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L Rank.r) (prodGL J) (NonPolarizableAndCovers.X.P.levelGroupRep b a.act) (NonPolarizableAndCovers.X.P.levelInducedModule b n a) (evalAtLevel b n a) := by
  obtain ⟨sp, h1, h2, h3⟩ := exists_commuting_section b hb
  rw [evalAtLevel_eq b n a h]
  exact IntegralDuality.InducedEvaluationEquiv.inducedModule_of_annihilated b.W.Pk b.W.P J b.W.j hb.gl.gl.K b.W.generalLinearAtP₂.iot b.W.generalLinearAtP₂.lev sp h1 h2 h3 n
    (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (fun i => i.elim0) (restrict_annihilated_at_level b n a h)
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : NonPolarizableAndCovers.X.UltrafilterLevelFrame l E L J S)

theorem evalAtLevel_app (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V)
    (g : GLa L Rank.r) : evalAtLevel b n a x g = IntegralDuality.FunctionModelKernelOperator.ev b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
      (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (restrict_annihilated_at_level b n a h)) b.W.j x g := by
  rw [evalAtLevel_eq b n a h]; rfl

theorem evalAtLevel_C {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (c : PS E 0)
    (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) :
    evalAtLevel b n a ((C (b.W.Pk.𝒟.s n c) : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x) = c • evalAtLevel b n a x := by
  have := (indM_evalAtLevel b hb n a h).sca c x
  rwa [MvPolynomial.algebraMap_apply, IntegralDuality.GeneralLinearInducedModel.alg_eq b.W.Pk n c] at this

theorem evalAtLevel_nat (n : ℕ) (a a' : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (f : FiniteCoefficientModule.Hom a a') (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (h' : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a')
    (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) (g : GLa L Rank.r) :
    evalAtLevel b n a' ((Classicality.indMap b.W.P (b.W.Pk.𝒟.F n) (M := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
      (M' := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a') ⟨f.1, fun δ w => f.2 _ w⟩).hom x) g = f.1 (evalAtLevel b n a x g) := by
  refine (evalAtLevel_app b n a' h' _ g).trans ((IntegralDuality.InducedEvaluationEquiv.ev_nat b.W.Pk b.W.P b.W.j n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a')
    ⟨f.1, fun δ w => f.2 _ w⟩ (fun i => i.elim0) (fun i => i.elim0) (restrict_annihilated_at_level b n a h) (restrict_annihilated_at_level b n a' h') x g).trans
    (congrArg f.1 (evalAtLevel_app b n a h x g).symm))

theorem actionExtendZero_one {N : Type} [AddCommGroup N] [Module (PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (PS E 0) N) :
    NonPolarizableAndCovers.X.P.actionExtendZero b act 1 = 1 := by
  unfold NonPolarizableAndCovers.X.P.actionExtendZero
  rw [dif_pos (one_mem _), show (⟨1, one_mem _⟩ : b.W.P.Δ) = 1 from rfl, map_one, map_one]
end
end NonPolarizableAndCovers.LevelEvaluationMap
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IxS sphericalHeckeMultiset)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LevelEvaluationHeckeSums
open NonPolarizableAndCovers.LevelEvaluationMap

theorem multiset_sum_map_coe_eq_sum {G X : Type} [Monoid G] [AddCommMonoid X] {Δ : Submonoid G} (s : Finset Δ) (f : G → X) :
    (((s.val.map fun δ => (δ : G))).map f).sum = ∑ δ ∈ s, f δ := by
  have e : ∀ m : Multiset Δ, (do let a ← m; pure (a : G) : Multiset G) = m.map (fun a : Δ => (a : G)) := fun m => by
    simp only [Bind.bind, Pure.pure, Multiset.bind_singleton]
  rw [Multiset.map_map, e, Multiset.map_map]
  rfl

theorem X_val {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Algebra A R] [Group Γ] [Group 𝒢] (P : Classicality.HeckeMonoidDatum Γ 𝒢 σ)
    (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (t : σ) (f : (Classicality.indRep P F M).V) (y : 𝒢) :
    (show Classicality.IndS P F M from (X t : MvPolynomial σ R) • f).1 y =
      ∑ δ ∈ P.rep t, Classicality.fm F (M.act δ) ((show Classicality.IndS P F M from f).1 (y * δ)) := by
  rw [IntegralDuality.FunctionModelKernelOperator.smul_val, Classicality.indA_X]; rfl
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 0)] {L : Fld} [NumberField L]
  [IsCMField L] {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} (b : NonPolarizableAndCovers.X.UltrafilterLevelFrame l E L J S)

theorem actionExtendZero_of_mem {N : Type} [AddCommGroup N] [Module (PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (PS E 0) N)
    (δ : b.W.LA.G b.LB.m) (hδ : δ ∈ b.W.P.Δ) (v : N) : NonPolarizableAndCovers.X.P.actionExtendZero b act δ v = act (b.W.e ⟨δ, hδ⟩) v := by
  unfold NonPolarizableAndCovers.X.P.actionExtendZero; rw [dif_pos hδ]

theorem actionExtendZero_of_not_mem {N : Type} [AddCommGroup N] [Module (PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (PS E 0) N)
    (δ : b.W.LA.G b.LB.m) (hδ : δ ∉ b.W.P.Δ) (v : N) : NonPolarizableAndCovers.X.P.actionExtendZero b act δ v = 0 := by
  unfold NonPolarizableAndCovers.X.P.actionExtendZero; rw [dif_neg hδ]; rfl

theorem sph_one {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (n : ℕ) (i : b.𝒬.I n) (y : GLa L Rank.r) (hy : y ∈ sphericalHeckeMultiset Rank.r S (b.dn n i)) :
    b.W.j y = 1 := by
  have hw : ((b.dn n i).1 : AdelicSymplecticBasics.Pl L) ∉ UnitaryTraceFormula.ovP L l := (hb.gl.gl.ops n i).1
  obtain ⟨c, rfl⟩ := NormFunctor.DiamondCommutation₃.exists_eq_locGL_of_mem_sphX₂ hy
  exact (b.W.generalLinearAtP₂.ker _).2 fun w' hw' => NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun h => hw (by subst h; exact hw')) c

theorem evalAtLevel_T {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (i : b.𝒬.I n)
    (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) :
    evalAtLevel b n a ((C (b.𝒬.tW (maximalIdeal (PS E 0)) n (X i)) : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x) =
      NonPolarizableAndCovers.X.P.opF b a.act (sphericalHeckeMultiset Rank.r S (b.dn n i)) (evalAtLevel b n a x) := by
  refine funext fun g => ?_
  have hl := pow_smul_reduction_eq_zero (maximalIdeal (PS E 0)) (b.Λ.κ n) n l (hb.kap n) (ModuleCat.of (PS E 0) a.X)
  have hm : 0 < Rank.r := by have := hb.gl.two; omega
  have e2 := IntegralDuality.FunctionModelKernelOperator.C_val (σ := b.LB.IwahoriDoubleCoset₃) (P := b.W.P) (F := b.W.Pk.𝒟.F n) (a := Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
    (b.𝒬.tW (maximalIdeal (PS E 0)) n (X i)) x (b.W.j g)
  have e3 := IntegralDuality.InducedEquivOperators.valuesIdentification_X_smul b.W.Pk b.W.P n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
    (fun i => i.elim0) (restrict_annihilated_at_level b n a h) IntegralDuality.operatorActsAsMultiset_holds hm hl hb.gl.gl i _ _ rfl
    ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 (b.W.j g)) g
  refine (evalAtLevel_app b n a h _ g).trans ((IntegralDuality.FunctionModelKernelOperator.ev_apply _ _ _ _ _ _ g).trans ((congrArg
    (fun v => IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h) v g) e2).trans (e3.trans ?_)))
  unfold NonPolarizableAndCovers.X.P.opF NormFunctor.sphericalHeckeMultiset
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_)
  have hj := sph_one b hb n i y hy
  have h1 : NonPolarizableAndCovers.X.P.actionExtendZero b a.act (b.W.j y) = 1 := hj ▸ actionExtendZero_one b a.act
  refine Eq.trans ?_ (congrArg (fun T : Module.End (PS E 0) a.X => T (evalAtLevel b n a x (g * y))) h1.symm)
  show _ = evalAtLevel b n a x (g * y)
  refine Eq.trans ?_ ((evalAtLevel_app b n a h x (g * y)).trans (IntegralDuality.FunctionModelKernelOperator.ev_apply b.W.P (b.W.Pk.𝒟.F n)
    (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)) b.W.j x (g * y))).symm
  have hg : b.W.j (g * y) = b.W.j g := by rw [map_mul, hj, mul_one]
  exact congrArg (fun z => IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)
    ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 z) (g * y)) hg.symm

theorem mem_level_of_trivial_away {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (y : GLa L Rank.r) (hy : ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w y = 1) :
    y ∈ b.𝒬.K.map (MonoidHom.id (GLa L Rank.r)) := by
  refine Subgroup.mem_map.2 ⟨y, ?_, rfl⟩
  rw [hb.gl.gl.K]
  refine Subgroup.mem_iInf.2 fun w => ?_
  show localComponentGL w y ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
  split_ifs with hw
  · trivial
  · rw [hy w hw]; exact one_mem _


def uSum (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) (g : GLa L Rank.r)
    (δ : b.W.LA.G b.LB.m) : a.X :=
  if hδ : δ ∈ b.W.P.Δ then a.act (b.W.e ⟨δ, hδ⟩) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)
      ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 (b.W.j g * δ)) g) else 0

theorem uSum_pos (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) (g : GLa L Rank.r)
    (δ : b.W.LA.G b.LB.m) (hδ : δ ∈ b.W.P.Δ) : uSum b n a h x g δ = a.act (b.W.e ⟨δ, hδ⟩) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _
      (restrict_annihilated_at_level b n a h) ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 (b.W.j g * δ)) g) :=
  dif_pos hδ

theorem uSum_neg (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a) (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) (g : GLa L Rank.r)
    (δ : b.W.LA.G b.LB.m) (hδ : δ ∉ b.W.P.Δ) : uSum b n a h x g δ = 0 := dif_neg hδ

theorem evalAtLevel_U {n₀ : ℕ → ℕ} (hb : b.Ok n₀) (n : ℕ) (a : FiniteCoefficientModule (PS E 0) b.LB.IwahoriTorusMonoid) (h : NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a)
    (XU : b.LB.IwahoriDoubleCoset₃ → Multiset (GLa L Rank.r)) (hXU : b.LiftsDoubleCosetReps XU) (t : b.LB.IwahoriDoubleCoset₃) (x : (NonPolarizableAndCovers.X.P.levelInducedModule b n a).V) :
    evalAtLevel b n a ((X t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x) =
      NonPolarizableAndCovers.X.P.opF b a.act (XU t) (evalAtLevel b n a x) := by
  refine funext fun g => ?_
  have he := IntegralDuality.InducedEvaluationEquiv.valuesIdentification_functionModel b.W.Pk b.W.P n (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (fun i => i.elim0) (restrict_annihilated_at_level b n a h)
  have e1 : (show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from
      (X t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E 0)) n)) • x).1 (b.W.j g) =
      ∑ δ ∈ b.W.P.rep t, Classicality.fm (b.W.Pk.𝒟.F n) ((Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a).act δ)
        ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 (b.W.j g * δ)) := by
    exact X_val b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) t x (b.W.j g)
  refine (evalAtLevel_app b n a h _ g).trans ((IntegralDuality.FunctionModelKernelOperator.ev_apply b.W.P (b.W.Pk.𝒟.F n)
    (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)) b.W.j _ g).trans
    ((congrArg (fun v => IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h) v g) e1).trans ?_))
  rw [map_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun δ _ => he.nat _ _ _).trans ?_
  unfold NonPolarizableAndCovers.X.P.opF
  have hH : ∀ y ∈ XU t, NonPolarizableAndCovers.X.P.actionExtendZero b a.act (b.W.j y) (evalAtLevel b n a x (g * y)) = uSum b n a h x g (b.W.j y) := by
    intro y hy
    have hk := mem_level_of_trivial_away b hb y ((hXU t).2 y hy)
    by_cases hδ : b.W.j y ∈ b.W.P.Δ
    · refine (actionExtendZero_of_mem b a.act _ hδ _).trans (Eq.trans ?_ (uSum_pos b n a h x g _ hδ).symm)
      refine congrArg (a.act (b.W.e ⟨_, hδ⟩)) ?_
      refine (evalAtLevel_app b n a h x (g * y)).trans ((IntegralDuality.FunctionModelKernelOperator.ev_apply b.W.P (b.W.Pk.𝒟.F n)
        (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) (IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)) b.W.j x (g * y)).trans ?_)
      have hg : b.W.j (g * y) = b.W.j g * b.W.j y := map_mul _ _ _
      refine (congrArg (fun z => IntegralDuality.InducedEvaluationEquiv.valuesIdentification b.W.Pk b.W.P n _ (restrict_annihilated_at_level b n a h)
        ((show Classicality.IndS b.W.P (b.W.Pk.𝒟.F n) (Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a) from x).1 z) (g * y)) hg).trans ?_
      exact IntegralDuality.FunctionModelKernelOperator.e_K he _ g y hk
    · exact (actionExtendZero_of_not_mem b a.act _ hδ _).trans (uSum_neg b n a h x g _ hδ).symm
  refine Eq.trans ?_ (congrArg Multiset.sum (Multiset.map_congr rfl hH)).symm
  have e2 : (XU t).map (fun y => uSum b n a h x g (b.W.j y)) =
      ((b.W.P.rep t).val.map (fun δ => (δ : b.W.LA.G b.LB.m))).map (uSum b n a h x g) := by
    rw [← (hXU t).1, Multiset.map_map]; rfl
  refine Eq.trans ?_ (congrArg Multiset.sum e2).symm
  refine Eq.trans ?_ (multiset_sum_map_coe_eq_sum (b.W.P.rep t) (uSum b n a h x g)).symm
  exact Finset.sum_congr rfl fun δ _ => (uSum_pos b n a h x g δ.1 δ.2).symm
end
end NonPolarizableAndCovers.LevelEvaluationHeckeSums
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open IwahoriModel (Rank)
namespace NonPolarizableAndCovers.X.P

theorem levelModulesAsFunctions_holds : LevelModulesAsFunctions := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hb n
  refine ⟨fun a => NonPolarizableAndCovers.LevelEvaluationMap.evalAtLevel b n a, fun a h => ⟨(NonPolarizableAndCovers.LevelEvaluationMap.indM_evalAtLevel b hb n a h).inj,
    fun f => (NonPolarizableAndCovers.LevelEvaluationMap.indM_evalAtLevel b hb n a h).rng f, (NonPolarizableAndCovers.LevelEvaluationMap.indM_evalAtLevel b hb n a h).act, NonPolarizableAndCovers.LevelEvaluationMap.evalAtLevel_C b hb n a h,
    fun i x => NonPolarizableAndCovers.LevelEvaluationHeckeSums.evalAtLevel_T b hb n a h i x, fun XU hXU t x => NonPolarizableAndCovers.LevelEvaluationHeckeSums.evalAtLevel_U b hb n a h XU hXU t x,
    fun a' f h' x g => NonPolarizableAndCovers.LevelEvaluationMap.evalAtLevel_nat b n a a' f h h' x g⟩⟩

end NonPolarizableAndCovers.X.P
end
