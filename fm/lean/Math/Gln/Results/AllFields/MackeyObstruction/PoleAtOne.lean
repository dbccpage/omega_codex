import Gln.Results.AllFields.MackeyObstruction.MultisetPairs
import Gln.Results.AllFields.ZerosAndPoles.CompletedOrders
import Gln.Results.Clauses.AutomorphicForms.Functoriality.IsobaricOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gu.Order
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Growth
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k]

def prod (A B : Isob k) : Isob k := (result.2.2.2.1 k A B).choose

theorem isProduct (A B : Isob k) : FunctorialOperations.IsProduct A B (prod A B) := let ⟨a, b, c⟩ := (result.2.2.2.1 k A B).choose_spec.1; ⟨a, b, c⟩

theorem product_iff {A B Y : Isob k} : FunctorialOperations.IsProduct A B Y ↔ Y = prod A B :=
  ⟨fun y => ((FunctorialOperations.products MainClauses.ArithmeticGeometry.pairs.1 k A).1 B).1.unique y (isProduct A B), fun y => y ▸ isProduct A B⟩

scoped instance instCommSemigroupIsob : CommSemigroup (Isob k) where
  mul := prod
  mul_comm A B := product_iff.1 (isProduct A B).symm
  mul_assoc A B C := product_iff.1 ((((FunctorialOperations.products MainClauses.ArithmeticGeometry.pairs.1 k A).1 _).2 _).1.2 (by
    filter_upwards [(isProduct (prod A B) C).weak, (isProduct A B).weak, (isProduct B C).weak] with v a b c
    exact a.trans (by rw [b, LFunctionPoles.tens_assoc, ← c]; rfl)))

theorem exponents_mul (A B : Isob k) : exponents (A * B) = exponents A + exponents B := (result.2.2.2.1 k A B).choose_spec.2.2.2.2.1

theorem count_mul (A B : Isob k) (z : ℂ) : (A * B).count (normPower k (-z)) = (A ×ˢ B).countP fun p => normTwist z p.2 = contragredient p.1 :=
  (count_allPoles _ z).symm.trans ((result.2.2.2.1 k A B).choose_spec.2.2.2.2.2 z)

theorem duality : Duality contragredient (normPower k 0) where
  invol := LFunctionPoles.dual_dual
  one := by rw [LFunctionPoles.dual_power, neg_zero]
  dual A B := let ⟨a, b, c⟩ := (result.2.2.2.1 k A B).choose_spec.2.1; product_iff.1 ⟨a, b, c⟩
  count A B := by
    rw [← neg_zero, count_mul, pairs, ← countP_map_map id contragredient A B (p := fun p => p.1 = p.2) fun a b => ?_, Multiset.map_id]
    rw [LFunctionPoles.twist_zero]
    exact ⟨fun e => (LFunctionPoles.dual_dual b).symm.trans (congrArg contragredient e.symm), fun e => (LFunctionPoles.dual_dual a).symm.trans (congrArg contragredient e.symm)⟩

theorem mem_exponents {A : Isob k} {x : ℝ} : x ∈ exponents A ↔ ∃ π ∈ A, x ∈ exponents {π} :=
  ⟨fun ⟨π, u, m⟩ => ⟨_, m, π, u, Multiset.mem_singleton_self _⟩, fun ⟨_, m, π, u, e⟩ => ⟨π, u, Multiset.mem_singleton.1 e ▸ m⟩⟩

theorem exponents_adjoint {A X : Isob k} {ν} (h : A.card = 1) (x : ν ::ₘ X = A * A.map contragredient) : exponents X ⊆ {0} := by
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 h
  obtain ⟨y, e⟩ := (result.2.1 k).1 π
  have : exponents (ν ::ₘ X) = {0} := by
    rw [x, exponents_mul, show exponents (Multiset.map contragredient {π}) = _ from ((result.2.1 k).2 {π}).2.2.2.1, e, Set.neg_singleton, Set.singleton_add_singleton, add_neg_cancel]
  exact fun _ ⟨ρ, u, m⟩ => this.subset ⟨ρ, u, Multiset.mem_cons_of_mem m⟩

theorem order_one {ord} (O : Rest.ZerosAndPoles.IsOrder (k := k) ord) {Y : Isob k} (u : exponents Y ⊆ {0}) : ord Y 1 = -Y.count (normPower k 0) := by
  have a : Rest.ZerosAndPoles.part Y (1 / 2 - (1 : ℂ).re) = 0 := Multiset.filter_eq_nil.2 fun π m h => by
    have := u (mem_exponents.2 ⟨π, m, h⟩)
    norm_num at this
  have b : Y.count (normPower k (-1)) = 0 := Multiset.count_eq_zero.2 fun m => by simpa using u (Rest.ZerosAndPoles.power_mem m)
  rw [(O.formula Y 1).2, a, O.members, Rest.ZerosAndPoles.polesAt, b, sub_self]
  simp

end SectionsAndComplements.Close.Gu.Order
