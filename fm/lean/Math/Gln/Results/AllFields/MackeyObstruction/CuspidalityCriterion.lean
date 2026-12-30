import Gln.Results.AllFields.MackeyObstruction.Statement
import Gln.Results.AllFields.MackeyObstruction.PoleAtOne
import Gln.Results.AllFields.Descent.CuspFormsAlongModels
import Gln.Results.AllFields.NonUnitaryPairs.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.DescentOverNumberFields
open Model (Has inputs)
open NonUnitaryPairs (IsAbs Contra)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace Order
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {e : CF k ≃ CuspidalRepresentation F} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {A B : Isob k}

theorem pairing_map (A B : Isob k) : pairing (A.map e) (B.map e) = pairs A B := countP_map_map e e A B fun _ _ => e.injective.eq_iff

theorem lam {n} {ψ : AutomorphicRepresentation.Fam F n} (l : Model.LocalFactors ε σ ψ A) {Λ} (c : Rest.ZerosAndPoles.IsComplete A Λ) (X s) (h : ∀ x ∈ Growth.exponents A, 1 - x < s.re) : CompletedLFunctionResults.HasCompletedEulerProduct X ψ s (Λ s) := by
  obtain ⟨i, p⟩ := c.2 s h
  have a : HasProd ((fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) (Λ s * LocalLanglandsTheory.inverseArchimedeanLFactor A s) := by
    have := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 p
    exact (funext fun v => congrArg (fun f : ℂ → ℂ => (f s)⁻¹) (l.finite X v).1 : ((fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ X ψ v s)⁻¹) ∘ Sum.inl) = _) ▸ this
  have := Model.hasProd_sum a
  rwa [Finset.prod_inv_distrib, show ∏ w, CompletedLFunctionResults.InverseLocalLFactor₂ X ψ (.inr w) s = _ from congrFun (l.infinite X).1 s, mul_inv_cancel_right₀ i] at this

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (l : Along rec σ e)
include L l

theorem carries (π : CF k) : ∃ ρ c, e π = ⟨⟨π.rk, ρ⟩, c⟩ ∧ Model.Carries σ π.f ρ :=
  let ⟨ρ, d⟩ := Model.exists_rep σ inputs L π
  ⟨ρ, (d.link inputs L π.2).cusp, (l.carries _ π.2 π.f ρ _).2 d, d⟩

theorem expo (π : CF k) (x : ℝ) : (e π).1.2.HasCentralExponent₃ x ↔ x ∈ Growth.exponents {π} := by
  obtain ⟨ρ, c, i, d⟩ := carries L l π
  rw [i]
  exact (NonUnitaryPairs.exponent_iff_exponents_subset L d x).trans ⟨fun h => (NonUnitaryPairs.exponents_one h).superset rfl, fun h _ y => Rest.ZerosAndPoles.one_exponent y h⟩

theorem abs (π : CF k) (z : ℂ) : IsAbs (e π).1.2 z ↔ π = normPower k (-z) := by
  obtain ⟨ρ, c, i, d⟩ := carries L l π
  rw [i]
  exact NonUnitaryPairs.abs_iff L d z

theorem contra (π π' : CF k) (z : ℂ) : Contra (e π).1.2 (e π').1.2 z ↔ normTwist z π' = contragredient π := by
  obtain ⟨ρ, c, i, d⟩ := carries L l π
  obtain ⟨ρ', c', i', d'⟩ := carries L l π'
  rw [i, i']
  exact NonUnitaryPairs.contra_iff (d.link inputs L π.2) (d'.link inputs L π'.2) z

theorem exponents_map (A : Isob k) : exponents (A.map e) = Growth.exponents A := Set.ext fun x => by
  simp only [exponents, Set.mem_ofPred_eq, Multiset.mem_map, exists_exists_and_eq_and, expo L l, ← mem_exponents]

theorem powers_map (A : Isob k) (z : ℂ) : powers (A.map e) z = A.count (normPower k (-z)) := by
  rw [powers, Multiset.countP_map, Multiset.count_eq_card_filter_eq]
  exact congrArg _ (Multiset.filter_congr fun π _ => (abs L l π z).trans eq_comm)

theorem dual_iff : IsDual rec (A.map e) (B.map e) ↔ B = A.map contragredient := by
  simp only [IsDual, l.family]
  refine ⟨fun ⟨n, φ, ψ, x, y, d⟩ => (l.forms.unique n ψ _ (((NonUnitaryPairs.factors L x).dual ψ).1 d)).2.2.1 B y, fun i => ?_⟩
  obtain ⟨φ, x⟩ := l.forms.exist A
  obtain ⟨ψ, d⟩ := (models.2.2.1 F).2.1 _ φ
  exact ⟨_, φ, ψ, x, i ▸ ((NonUnitaryPairs.factors L x).dual ψ).1 d, d⟩

omit L in
theorem mul_iff {Y} : IsProduct rec (A.map e) (B.map e) (Multiset.map e Y) ↔ Y = A * B := (l.product A B Y).trans product_iff

theorem adjoint_iff : IsAdjoint rec (A.map e) (B.map e) ↔ normPower k 0 ::ₘ B = A * A.map contragredient := by
  simp only [IsAdjoint, (map_bijective e).2.exists, e.surjective.exists, ← Multiset.map_cons, dual_iff L l, abs L l, mul_iff l, neg_zero, exists_and_left, exists_eq_left]

theorem complete_iff {Λ₀ Λ} (c : Rest.ZerosAndPoles.IsComplete A Λ₀) : IsComplete rec (A.map e) Λ ↔ Rest.ZerosAndPoles.IsComplete A Λ := by
  simp only [IsComplete, l.family, exponents_map L l]
  refine ⟨fun ⟨m, n, ψ, X, x, p⟩ => ⟨m, fun s h => HasProd.unique (lam (NonUnitaryPairs.factors L x) c X s h) (p s h) ▸ c.2 s h⟩, fun c => ?_⟩
  obtain ⟨ψ, x⟩ := l.forms.exist A
  obtain ⟨X, -⟩ := (models.2.2.1 F).1 1
  exact ⟨c.1, _, ψ, X, x, lam (NonUnitaryPairs.factors L x) c X⟩

theorem isOrder {o ord} (O : Rest.ZerosAndPoles.IsOrder (k := k) o) (t : ∀ A, ord (A.map e) = o A) : IsOrder (F := F) rec ord := by
  have b := map_bijective e
  have D := duality (k := k)
  constructor <;> simp only [b.2.forall, e.surjective.forall, b.existsUnique_iff, t, dual_iff L l, adjoint_iff L l, mul_iff l, exponents_map L l, powers_map L l, pairing_map,
    Multiset.card_map, Multiset.filter_map]
  · intro A
    obtain ⟨Λ, c⟩ := (O.order A).1
    simpa only [complete_iff L l c] using O.order A
  · exact fun A s => (O.members A s).trans (congrArg _ (.symm ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun π _ => congrFun (t {π}) s))))
  · exact fun A => ⟨existsUnique_eq, fun h => D.adjoint (mt (congrArg _) h), fun B s i => i ▸ O.dual A s⟩
  · intro A s
    simp only [Function.comp_def, expo L l, neg_sub, sub_sub, ← Nat.cast_add]
    exact O.formula A s
  · exact fun A x => (O.zeros A x).1
  · exact fun π => (O.cancel.1 π).mono fun s h => ⟨e (normPower k (1 - s)), (abs L l _ _).2 (by rw [neg_sub]), (congrFun (t {_}) s).trans (O.cancel.2 s), h.trans_eq (congrFun (t {_, _}) s).symm⟩
  · rintro A B _ rfl
    exact ⟨exponents_mul A B, fun z => (count_mul A B z).trans (countP_map_map e e A B fun π π' => contra L l π π' z).symm⟩
  · rintro A B _ _ rfl rfl
    refine ⟨fun C _ i => i ▸ D.adjunction A B C, fun u => ?_⟩
    rw [order_one O (((Growth.result.2.1 k).2 _).2.2.1.1 fun π m => (l.unitary π).1 (u _ (Multiset.mem_map_of_mem e m))), D.count]
  · rintro A B X Z _ _ x z rfl rfl
    have := D.square x z
    refine ⟨?_, fun p q => ?_⟩
    · rw [Multiset.disjoint_map_map]
      simp only [e.injective.ne_iff, ← Multiset.disjoint_iff_ne, ← pairs_eq_zero, ← pairs_eq_one]
      omega
    · rw [order_one O (by simpa only [exponents_mul, Set.singleton_add_singleton, add_zero] using Set.add_subset_add (exponents_adjoint p x) (exponents_adjoint q z)), D.count_adjoint z]
      rw [← pairs_eq_one] at p q ⊢
      omega

end Order

theorem products : Products := fun a ε rec L F _ _ => by
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  obtain ⟨e, l⟩ := st_along a ε rec L k F σ
  obtain ⟨o, O, -⟩ := (NonUnitaryPairs.top.2 k).1
  exact ⟨st_sums a ε rec L F, fun A => o (A.map e.symm), Order.isOrder L l O fun A => by rw [Multiset.map_map, e.symm_comp_self, Multiset.map_id]⟩

end SectionsAndComplements.Close.Gu
