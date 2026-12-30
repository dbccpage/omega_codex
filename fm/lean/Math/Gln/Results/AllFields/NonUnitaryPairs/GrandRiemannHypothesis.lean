import Gln.Results.AllFields.NonUnitaryPairs.ProductsOverParts
import Gln.Results.AllFields.NonUnitaryPairs.SatakeTwistedContragredients
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model MainClauses.ArithmeticGeometry.Growth AutomorphicRepresentationsGL LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicRepComparison (IsRepresentationOfModelCuspForm)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n n' : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem has_tensor_of_isProduct {ψ : Fam F n} {ψ' : Fam F n'} {χ} {A B Y : Isob k} (h : Has σ ψ A) (h' : Has σ ψ' B) (p : IsProduct A B Y) (t : ψ.IsTensorFamily ψ' χ) : Has σ χ Y := by
  have e : family Y = CompletedLFunctionTheory.tenF (family A) (family B) := congr (congr (congrArg TotallyRealAndCMFunctoriality.Fam.mk (funext p.1)) (funext p.2.1)) (funext p.2.2)
  rw [Has, e]
  exact (CompletedLFunctionTheory.finiteFactors_statement_holds inputs.auxiliaryHypotheses₂ k F σ n ψ _ h).2.2.2 n' ψ' _ χ h' t

theorem exponents_contra {π : CF k} {x : ℝ} (h : exponents {π} ⊆ {x}) (z : ℂ) : exponents {normTwist (-z) (contragredient π)} ⊆ {-x - z.re} := by
  obtain ⟨π, y, u, rfl⟩ := exists_twist π
  obtain rfl : y = x := h ⟨π, u, Multiset.mem_singleton_self _⟩
  rw [dual_twist, LFunctionPoles.twist_twist, twist_split, exponents_single (LFunctionPoles.twist_unitary
    ((grand_riemann_hypothesis_holds.2.2.2.1 k _ (Pairs.unit u)).2.1 (contragredient π) (Multiset.mem_singleton_self _)) _)]
  simp [sub_eq_add_neg]

theorem exponents_one {π : CF k} {x : ℝ} (h : exponents {π} ⊆ {x}) : exponents {π} = {x} := by
  obtain ⟨y, e⟩ := (result.2.1 k).1 π
  rw [e] at h ⊢
  rw [Set.singleton_subset_singleton.1 h]

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem exponent_iff_exponents_subset {π : CF k} {ρ : Rep F π.rk} (c : Carries σ π.f ρ) (x : ℝ) : ρ.HasCentralExponent₃ x ↔ exponents {π} ⊆ {x} := by
  rw [((forms σ L).cuspidal _ π.2 _ ρ c).exponent, subset_iff]
  simp only [Multiset.mem_singleton, Set.mem_singleton_iff, forall_eq, exists_eq_left]
  rfl

theorem abs_iff {π : CF k} {ρ : Rep F π.rk} (c : Carries σ π.f ρ) (z : ℂ) : IsAbs ρ z ↔ π = normPower k (-z) := by
  obtain ⟨o, d⟩ := exists_rep σ inputs L (cf (Hecke.one k).cusp one_pos)
  have O := d.link inputs L one_pos
  refine isAbs_iff (c.link inputs L π.2) O (.of_forall fun v => (O.sat v _).2 ?_) z
  have := LFunctionPoles.sat_normPower compatibilityPrerequisites_holds.inn.glob 0 (plE σ v)
  rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero, neg_zero, cpow_zero] at this

variable (σ) in
theorem lift {r : ℕ} {m : Fin r → ℕ} {ρ : ∀ i, Rep F (m i)} {ψ : Fam F n} {x} {φ : ∀ i, Fam F (m i)} (s : ψ.IsIsobaricSum rec ρ x) (p : ∀ i, (ρ i).Rec rec (φ i)) :
    ∃ (h : ∀ i, 0 < m i) (π : ∀ i, Cusp k (Fin (m i))), Has σ ψ (∑ i, {cf (π i) (h i)}) ∧
      ∀ i, Carries σ (π i) (ρ i) ∧ Has σ (φ i) {cf (π i) (h i)} ∧ exponents {cf (π i) (h i)} = {x i} := by
  have c (i) : (ρ i).Cuspidal := s.1.elim fun _ h => (h.1 i).1
  choose π hπ using fun i => exists_form σ inputs L (ρ i) (c i)
  exact ⟨fun i => (c i).1, π, ((forms σ L).sums r m _ π ρ n ψ hπ).1 s.1, fun i => ⟨hπ i, (((forms σ L).cuspidal _ (c i).1 _ _ (hπ i)).parameters _).1 (p i),
    exponents_one ((exponent_iff_exponents_subset L (π := cf (π i) (c i).1) (hπ i) _).1 (s.2 i))⟩⟩

theorem grandRiemann : GrandRiemann ε rec F := fun n r m ρ ψ x φ s p => by
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  obtain ⟨h, π, has, one⟩ := lift σ L s p
  refine ⟨fun u => exponents_sum_eq (fun i => (one i).2.2) ▸ isobaric_iff L has, ⟨_, mixed L has (fun i => (one i).2.1) fun i => (one i).2.2.subset, fun i z => ?_⟩,
    fun n' r' m' ρ' ψ' x' φ' χ τ s' p' t t' => ?_⟩
  · rw [count_allPoles, Multiset.count_singleton]
    exact if_congr (eq_comm.trans (abs_iff L (π := cf (π i) (h i)) (one i).1 z).symm) rfl rfl
  obtain ⟨h', π', has', one'⟩ := lift σ L s' p'
  choose Y prod _ _ _ ex count using fun q : CF k × CF k => result.2.2.2.1 k {q.1} {q.2}
  have all := has_tensor_of_isProduct has has' (IsProduct.bind Y prod _ _) t
  rw [show ((∑ i, {cf (π i) (h i)} : Isob k) ×ˢ (∑ j, {cf (π' j) (h' j)} : Isob k)).bind Y = ∑ q : Fin r × Fin r', Y (cf (π q.1) (h q.1), cf (π' q.2) (h' q.2)) by
    show (Multiset.bind _ fun b => Multiset.map (Prod.mk b) _).bind Y = _
    rw [Multiset.bind_assoc]
    simp only [Multiset.bind_map, bind_sum, Fintype.sum_prod_type]] at all
  have part (q : Fin r × Fin r') := has_tensor_of_isProduct (one q.1).2.1 (one' q.2).2.1 (prod (_, _)) (t' q)
  have sub (q : Fin r × Fin r') : exponents (Y (cf (π q.1) (h q.1), cf (π' q.2) (h' q.2))) = {x q.1 + x' q.2} := by
    rw [ex, ← Set.singleton_add_singleton]
    exact congrArg₂ (· + ·) (one q.1).2.2 (one' q.2).2.2
  refine ⟨fun u => ?_, fun q => (isobaric_iff L (part q)).2 (sub q).subset, _, mixed L all part fun q => (sub q).subset, fun q z => ?_⟩
  · rw [isobaric_iff L all, exponents_sum_eq sub]
    refine ⟨fun b => ?_, fun b => ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact b ⟨(i, j), rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact b ⟨_, ⟨q.1, rfl⟩, _, ⟨q.2, rfl⟩, rfl⟩
  · rw [count, Multiset.product_singleton, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]
    exact if_congr (contra_iff (π := cf (π q.1) (h q.1)) (π' := cf (π' q.2) (h' q.2)) ((one q.1).1.link inputs L (h _)) ((one' q.2).1.link inputs L (h' _)) z).symm rfl rfl

theorem exist : Exist rec F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  have e (n) (ρ : Rep F n) (c : ρ.Cuspidal) : ∃! x, ρ.HasCentralExponent₃ x := by
    obtain ⟨π, d⟩ := exists_form σ inputs L ρ c
    obtain ⟨y, hy⟩ := (result.2.1 k).1 (cf π c.1)
    have iff (x) : ρ.HasCentralExponent₃ x ↔ y = x := (exponent_iff_exponents_subset L (π := cf π c.1) d x).trans (hy ▸ Set.singleton_subset_singleton)
    exact ⟨y, (iff y).2 rfl, fun x b => ((iff x).1 b).symm⟩
  refine ⟨e, fun r m ρ c => ?_, fun z => ?_, fun n ρ x z c b => ?_⟩
  · obtain ⟨ψ, s⟩ := ((inputs.more.2.2.2.1.2 a ε rec L).2 F).1 r m ρ c
    choose x hx using fun i => (e _ _ (c i)).exists
    obtain ⟨φ, p, -⟩ := id s
    exact ⟨ψ, x, φ, ⟨s, hx⟩, fun i => (p i).2⟩
  · obtain ⟨ρ, d⟩ := exists_rep σ inputs L (normPower k (-z))
    refine ⟨ρ, (d.link inputs L one_pos).cusp, (exponent_iff_exponents_subset L d _).2 ?_, (abs_iff L d z).2 rfl⟩
    rw [normPower, twist_split, exponents_single (LFunctionPoles.twist_unitary (π := cf (Hecke.one k).cusp one_pos) LFunctionPoles.one_unitary _), neg_re]
  · obtain ⟨π, d⟩ := exists_form σ inputs L ρ c
    obtain ⟨ρ', d'⟩ := exists_rep σ inputs L (normTwist (-z) (contragredient (cf π c.1)))
    refine ⟨ρ', (d'.link inputs L c.1).cusp, (exponent_iff_exponents_subset L d' _).2 (exponents_contra ((exponent_iff_exponents_subset L (π := cf π c.1) d x).1 b) z),
      (contra_iff (π := cf π c.1) (d.link inputs L c.1) (d'.link inputs L c.1) z).2 ?_⟩
    rw [LFunctionPoles.twist_twist, neg_add_cancel, LFunctionPoles.twist_zero]

omit L in
theorem main : Result := ⟨models, fun _ _ _ L _ _ _ => ⟨grandRiemann L, exist L, classicalToAdelicEigenforms_holds L⟩, result.2.1, result.2.2.1, result.2.2.2.1⟩

end SectionsAndComplements.Close.NonUnitaryPairs
