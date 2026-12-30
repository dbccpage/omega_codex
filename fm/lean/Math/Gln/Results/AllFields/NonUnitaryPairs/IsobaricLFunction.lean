import Gln.Results.AllFields.NonUnitaryPairs.Statement
import Gln.Results.AllFields.NonUnitaryPairs.EpsilonIndependence
import Gln.Results.Clauses.LFunctions.Growth.Main
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model MainClauses.ArithmeticGeometry.Growth AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ epsAt globalEpsilon HasCompletedEulerProduct globalConductorNorm pol)

variable {k : Fld} [NumberField k] {A : Isob k} {u : Set ℝ} {x : ℝ}

theorem pol_edge (P : Multiset ℂ) (s : ℂ) : pol (edge P) s = (P.map (s - ·)).prod * (P.map (s - 1 - ·)).prod := by
  rw [pol, edge, Multiset.map_bind, Multiset.prod_bind, ← Multiset.prod_map_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ => by simp [sub_sub])

theorem untwist (x : ℝ) (π : CF k) : normTwist (-x : ℝ) (normTwist x π) = π := by rw [LFunctionPoles.twist_twist, ofReal_neg, add_neg_cancel, LFunctionPoles.twist_zero]
theorem normTwist_normTwist_neg (x : ℝ) (π : CF k) : normTwist x (normTwist (-x : ℝ) π) = π := by rw [LFunctionPoles.twist_twist, ofReal_neg, neg_add_cancel, LFunctionPoles.twist_zero]

theorem subset_iff : exponents A ⊆ u ↔ ∀ π ∈ A, ∃ x ∈ u, (normTwist (-x : ℝ) π).f.Unitary := by
  refine ⟨fun h π m => ?_, fun h x ⟨π, a, m⟩ => ?_⟩
  · obtain ⟨π, x, a, rfl⟩ := exists_twist π
    exact ⟨x, h ⟨π, a, m⟩, by rwa [untwist]⟩
  · obtain ⟨y, hy, b⟩ := h _ m
    rwa [exponent_unique a b (normTwist_normTwist_neg y _).symm]

theorem twist_split (z : ℂ) (π : CF k) : normTwist z π = normTwist z.re (normTwist (z.im * I) π) := by rw [LFunctionPoles.twist_twist, add_comm, re_add_im]

theorem pole_mem {z : ℂ} (h : z ∈ allPoles A) : -z.re ∈ exponents A := by
  rw [← Multiset.count_pos, count_allPoles, Multiset.count_pos, normPower, twist_split] at h
  exact ⟨_, LFunctionPoles.twist_unitary (π := AutomorphicTensorProduct.cf (Hecke.one k).cusp one_pos) LFunctionPoles.one_unitary _, h⟩

variable {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {ψ : Fam F n} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem conductorNorm_pos (ψ : Fam F n) : 0 < globalConductorNorm ψ := by
  refine mul_pos ?_ (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => pow_pos (one_pos.trans (CompletedLFunctionTheory.LocalConductor.q_gt v)) _)
  have := discr_ne_zero F
  positivity

theorem isXi (l : LocalFactors ε σ ψ A) (hu : exponents A ⊆ u) {Ξ f : ℂ → ℂ} (c : IsContinuation A Ξ f) (X : Aux F) : IsEntireXiFunction X ψ u (allPoles A) Ξ := by
  refine ⟨c.complete.1, c.complete.2.1, fun x y => (c.complete.2.2.1 x y).imp fun _ b s p q => by simpa using b s p q, fun s hs => ?_⟩
  obtain ⟨i, p⟩ := c.product s fun x m => hs x (hu m)
  have a : HasProd ((fun v => (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) (f s / ((allPoles A).map (s - 1 - ·)).prod) := by
    have := (plE σ).hasProd_iff.2 p
    exact (funext fun v => congrArg (fun f : ℂ → ℂ => (f s)⁻¹) (l.finite X v).1 : ((fun v => (InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) = _) ▸ this
  have b : ∏ w, (InverseLocalLFactor₂ X ψ (.inr w) s)⁻¹ = (inverseArchimedeanLFactor A s)⁻¹ :=
    (Finset.prod_inv_distrib fun w => InverseLocalLFactor₂ X ψ (.inr w) s).trans (congrArg (fun f : ℂ → ℂ => (f s)⁻¹) (l.infinite X).1)
  have n : ((allPoles A).map (s - 1 - ·)).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 m
    have lt := hs _ (hu (pole_mem hz))
    have := congrArg re e
    simp only [sub_re, one_re, zero_re] at this
    linarith
  refine ⟨_, hasProd_sum a, ?_⟩
  rw [b, pol_edge, eq_div_of_mul_eq i (c.gamma s)]
  field_simp

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

variable (σ) in
theorem forms : Forms rec σ := ((models.2.2.2.2 a ε rec L).1 k F σ).1

variable (h : Has σ ψ A)
include h

theorem factors : LocalFactors ε σ ψ A := (((models.2.2.2.2 a ε rec L).1 k F σ).2.2 n ψ A h).1

theorem global : (∀ X, (∀ᶠ v in cofinite, epsAt ε X ψ v = 1) ∧ globalEpsilon ε X ψ = epsilon A) ∧ (∀ᶠ v in cofinite, WeilDeligneDictionary.cond (ψ.fin v) = 0) ∧
    ∀ s, epsilon A s = epsilon A (1 / 2) * (globalConductorNorm ψ : ℂ) ^ (1 / 2 - s) := by
  have c (X : Aux F) := (CompletedLFunctionTheory.conductorComparison_holds compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ a ε rec L k F σ n ψ _ h).1 X (ind_all A _).1
  obtain ⟨X₀, one⟩ := (models.2.2.1 F).1 1
  have e : CompletedLFunctionTheory.eG 1 (family A) = epsilon A := ((c X₀).2.trans (ind_all A _).2).symm.trans
    (funext (eps_eq (factors L h) (result.2.2.1 k A).2.1 X₀ one))
  refine ⟨fun X => ⟨(c X).1, (c X).2.trans ((ind_all A _).2.trans e)⟩, ?_⟩
  rw [← e]
  refine CompletedLFunctionTheory.LocalConductor.global compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ CompletedLFunctionTheory.additiveCharacterUniqueness_holds L σ X₀ (Local.cOf_one one) ψ _ (fun v s => ?_) (ind_all A 1).1
  have := (CompletedLFunctionTheory.dFc compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ a ε rec L k F σ X₀ n ψ _ h v s).2
  rwa [Local.cOf_one one] at this

theorem eps_step : epsilon A (-(1 / 2)) = epsilon A (1 / 2) * globalConductorNorm ψ := by
  rw [(global L h).2.2, show (1 / 2 - -(1 / 2) : ℂ) = 1 by ring, cpow_one]

omit L h in
theorem eps_ne (A : Isob k) : epsilon A (1 / 2) ≠ 0 := by
  obtain ⟨C, η, -, ne, e⟩ := (result.2.2.1 k A).2.2.2
  rwa [e, sub_self, cpow_zero, mul_one]

theorem conductor : IsConductor A (globalConductorNorm ψ) := by
  obtain ⟨C, η, c, ne, e⟩ := (result.2.2.1 k A).2.2.2
  have := eps_step L h
  rw [e, e, sub_self, cpow_zero, mul_one, show (1 / 2 - -(1 / 2) : ℂ) = 1 by ring, cpow_one] at this
  exact ofReal_injective (mul_left_cancel₀ ne this) ▸ c

theorem riemann_of_has (hu : exponents A ⊆ u) : Riemann ε ψ u (allPoles A) ‖epsilon A (1 / 2)‖ := by
  have g := global L h
  refine ⟨fun z m => hu (pole_mem m), fun X ψ' d => ?_, ⟨fun X => (g.1 X).1, g.2.1⟩, _, rfl, fun X s => (congrFun (g.1 X).2 s).trans (g.2.2 s)⟩
  obtain ⟨Ξ, f, Ξ', f', c, c', fe⟩ := (result.2.2.1 k A).1
  obtain ⟨-, -, -, e, -, p⟩ := (result.2.1 k).2 A
  refine ⟨Ξ, Ξ', isXi (factors L h) hu c X, p ▸ isXi (factors L (((factors L h).dual ψ').1 d)) (e ▸ Set.neg_subset_neg.2 hu) c' X, fun s => ?_,
    fun s z => (c.zeros s z).imp fun _ b => ⟨hu b.1, b.2⟩⟩
  rw [(g.1 X).2, fe]

theorem isobaric_iff : Isobaric rec ψ u ↔ exponents A ⊆ u := by
  rw [(((forms σ L).isobaric n ψ).1 u).2, subset_iff]
  exact ⟨fun ⟨B, b, c⟩ => ((forms σ L).unique n ψ A h).2.2.1 B b ▸ c, fun c => ⟨A, h, c⟩⟩

theorem modulus (hx : exponents A ⊆ {x}) : ‖epsilon A (1 / 2)‖ = globalConductorNorm ψ ^ (-x) := by
  have unit : AutomorphicTensorProduct.Unit (A.map (normTwist (-x : ℝ))) := fun π m => by
    obtain ⟨π', m', rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨_, rfl, b⟩ := subset_iff.1 hx π' m'
    exact b
  obtain ⟨C, η, -, one, e⟩ := ((grand_riemann_hypothesis_holds.2.2.2.1 k _ unit).2.2.2 x).conductor
  rw [Multiset.map_map, show normTwist (k := k) x ∘ normTwist (-x : ℝ) = id from funext (normTwist_normTwist_neg x), Multiset.map_id] at e
  have := congrArg Norm.norm (((global L h).2.2 _).symm.trans (e (1 / 2 - x)))
  rw [sub_add_cancel, sub_self, cpow_zero, mul_one, one, sub_sub_cancel, norm_mul, norm_cpow_eq_rpow_re_of_pos (conductorNorm_pos ψ), ofReal_re] at this
  rw [Real.rpow_neg (conductorNorm_pos ψ).le]
  exact eq_inv_of_mul_eq_one_left this

omit h in
theorem classicalToAdelicEigenforms_holds : AutomorphicFormDictionary ε rec F := fun _ _ _ _ _ _ h =>
  ⟨fun X => ((global L h).1 X).2, conductor L h, fun _ => isobaric_iff L h, riemann_of_has L h subset_rfl⟩

end SectionsAndComplements.Close.NonUnitaryPairs
