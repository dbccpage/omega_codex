import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Reciprocity.LocalLanglands.Induction.InducedRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Matrix Complex Topology
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
namespace LGroupRepresentations

variable {k K : Fld}

theorem exists_field {S : Set (Gal k)} (h : S ∈ 𝓝 (1 : Gal k)) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, g.1 ∈ Gal N → g ∈ S := by
  obtain ⟨U, hU, sub⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨N, fd, le⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  exact ⟨N, fd, fun g m => sub (le m)⟩

theorem smul_one_iff (g : Gal k) : g • ((1 : Gal k) : Emb k K) = (1 : Gal k) ↔ g.1 ∈ Gal K := by
  rw [MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq, inv_one, one_mul, smul_eq_mul, mul_one, Subgroup.mem_subgroupOf]

instance instFintypeEmbOfNumberFieldSubtypeQbMemFld [NumberField K] : Fintype (Emb k K) := @Fintype.ofFinite _ Ind.finite_emb

theorem exists_fix [NumberField K] : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, g.1 ∈ Gal N → ∀ t : Emb k K, g • t = t := by
  have : DiscreteTopology (Emb k K) := QuotientGroup.discreteTopology (K.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  refine exists_field (S := {g | ∀ t : Emb k K, g • t = t}) (eventually_all.2 fun t => ?_)
  have c : Continuous fun g : Gal k => g • t := continuous_id.smul continuous_const
  exact ((isOpen_discrete {t}).preimage c).mem_nhds (one_smul (Gal k) t)

theorem index_eq [NumberField k] (h : k ≤ K) : ((Gal K).subgroupOf (Gal k)).index = k.relfinrank K := by
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := {}
  have e := Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_antitone h)
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index, ← IntermediateField.finrank_eq_fixingSubgroup_index, ← IntermediateField.finrank_bot_mul_relfinrank h, mul_comm] at e
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos e

theorem card_emb [NumberField k] [NumberField K] (h : k ≤ K) : Fintype.card (Emb k K) = k.relfinrank K := Nat.card_eq_fintype_card.symm.trans (index_eq h)

variable {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ} (i : Fin s)

def ind : ComplexLGroup k E n →* Matrix (Emb k (E i) × Fin (n i)) (Emb k (E i) × Fin (n i)) ℂ where
  toFun a := of fun x y => if a.right • y.1 = x.1 then (a.left i x.1).val x.2 y.2 else 0
  map_one' := by
    ext ⟨t, p⟩ ⟨u, q⟩
    by_cases h : t = u <;> simp [one_apply, h, eq_comm]
  map_mul' a b := by
    ext ⟨t, p⟩ ⟨u, q⟩
    show (if (a.right * b.right) • u = t then ((a.left i t).val * (b.left i (a.right⁻¹ • t)).val) p q else 0) = _
    simp only [mul_apply, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a.right⁻¹ • t) (fun v _ ne => by simp only [ite_eq_right fun e => ne (eq_inv_smul_iff.2 e), zero_mul, Finset.sum_const_zero]) (by simp)]
    simp only [smul_inv_smul, ite_true, mul_smul, eq_inv_smul_iff]
    split_ifs <;> simp

def tens : ComplexLGroup k E n →* Matrix (Emb k (E i) → Fin (n i)) (Emb k (E i) → Fin (n i)) ℂ where
  toFun a := of fun p q => ∏ t, (a.left i t).val (p t) (q (a.right⁻¹ • t))
  map_one' := by
    ext p q
    simp [one_apply, Fintype.prod_boole, funext_iff]
  map_mul' a b := by
    ext p q
    show ∏ t, ((a.left i t).val * (b.left i (a.right⁻¹ • t)).val) (p t) (q ((a.right * b.right)⁻¹ • t)) = _
    simp only [mul_apply, of_apply]
    rw [← Equiv.prod_comp (MulAction.toPerm a.right), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Equiv.prod_comp (MulAction.toPerm a.right) fun t => (a.left i t).val (p t) (l (a.right⁻¹ • t)), ← Finset.prod_mul_distrib]
    simp only [MulAction.toPerm_apply, inv_smul_smul, _root_.mul_inv_rev, mul_smul]

def subgroupSign (K : Fld) (ε : ℤˣ) (g : Gal k) : ℂ := if g.1 ∈ Gal K then 1 else ((ε : ℤ) : ℂ)

theorem sgn_mul [NumberField k] (h : k ≤ K) {ε : ℤˣ} (c : ε = 1 ∨ k.relfinrank K = 2) (g g' : Gal k) : subgroupSign K ε (g * g') = subgroupSign K ε g * subgroupSign K ε g' := by
  rcases c with rfl | c
  · simp [subgroupSign]
  have e : (g * g').1 ∈ Gal K ↔ (g.1 ∈ Gal K ↔ g'.1 ∈ Gal K) := Subgroup.mul_mem_iff_of_index_two ((index_eq h).trans c)
  have sq : ((ε : ℤ) : ℂ) * (ε : ℤ) = 1 := by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  simp only [subgroupSign, e]
  by_cases a : g.1 ∈ Gal K <;> by_cases b : g'.1 ∈ Gal K <;> simp [a, b, sq]

theorem exists_rep {G X : Type} [Group G] [Fintype X] [DecidableEq X] (M : G →* Matrix X X ℂ) (h : Fintype.card X = m) :
    ∃ (r : G →* GL (Fin m) ℂ) (e : X ≃ Fin m), ∀ a x y, (r a).val (e x) (e y) = M a x y :=
  let e := Fintype.equivFinOfCardEq h
  ⟨((reindexAlgEquiv ℂ ℂ e).toMulEquiv.toMonoidHom.comp M).toHomUnits, e, fun a x y => by
    show M a (e.symm (e x)) (e.symm (e y)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]⟩

theorem eq_scalar {X : Type} [DecidableEq X] (e : X ≃ Fin m) {A : Matrix (Fin m) (Fin m) ℂ} {c : ℂ} (h : ∀ x y, A (e x) (e y) = if x = y then c else 0) : A = c • 1 := by
  ext p q
  obtain ⟨x, rfl⟩ := e.surjective p
  obtain ⟨y, rfl⟩ := e.surjective q
  simp [h, one_apply]

omit [∀ i, NumberField (E i)] in
theorem central_apply (x : Fin s → ℝ) (z : ℂ) (t p q) : ((central x z : ComplexLGroup k E n).left i t).val p q = if p = q then exp (z * x i) else 0 :=
  algebraMap_matrix_apply

theorem sum_two {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] {x y : T} (ne : x ≠ y) (all : ∀ t, t ≠ x → t = y) (f : F → F → ℂ) :
    ∑ p : T → F, f (p x) (p y) = ∑ a, ∑ b, f a b := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun p => (p x, p y)) ⟨fun p q h => funext fun t => ?_, fun c => ⟨fun t => if t = x then c.1 else c.2, by simp [ne.symm]⟩⟩ _ _ fun _ => rfl
  by_cases e : t = x
  · exact e ▸ congrArg Prod.fst h
  · exact all t e ▸ congrArg Prod.snd h

end LGroupRepresentations
open LGroupRepresentations

theorem representations : Representations := by
  intro k _ s E _ h n i d
  have card : Fintype.card (Emb k (E i)) = d := card_emb (h i)
  have c₁ : Fintype.card (Emb k (E i) × Fin (n i)) = n i * d := by rw [Fintype.card_prod, card, Fintype.card_fin, mul_comm]
  have c₂ : Fintype.card (Emb k (E i) → Fin (n i)) = n i ^ d := by rw [Fintype.card_fun, card, Fintype.card_fin]
  obtain ⟨N, fd, fix⟩ := exists_fix (k := k) (K := E i)
  refine ⟨?_, fun ε c => ?_, fun m r => ⟨fun ⟨e, he⟩ => ⟨?_, ⟨⟨N, fd, fun g mem => Units.ext ?_⟩, fun p q => ?_⟩, fun x z => ?_, fun a => ?_⟩,
    fun ε ⟨e, he⟩ => ⟨?_, ⟨⟨N, fd, fun g mem => Units.ext ?_⟩, fun p q => ?_⟩, fun x z => ?_, fun a => ⟨fun f => ?_, fun two off => ?_⟩⟩⟩⟩
  · obtain ⟨r, e, he⟩ := exists_rep (ind (n := n) i) c₁
    exact ⟨r, e, fun a t u p q => he a _ _⟩
  · obtain ⟨r, e, he⟩ := exists_rep (G := ComplexLGroup k E n)
      { toFun a := subgroupSign (E i) ε a.right • tens i a
        map_one' := by rw [map_one, subgroupSign, ite_eq_left (by exact one_mem _), one_smul]
        map_mul' a b := by rw [map_mul, SemidirectProduct.mul_right, sgn_mul (h i) c, smul_mul_smul_comm] } c₂
    exact ⟨r, e, fun a p q => by rw [he, finprod_eq_prod_of_fintype]; rfl⟩
  · rw [← c₁, Fintype.card_congr e, Fintype.card_fin]
  · refine (eq_scalar e (c := 1) fun ⟨t, p⟩ ⟨u, q⟩ => ?_).trans (one_smul _ _)
    rw [he]
    by_cases h : t = u <;> simp [fix g mem, one_apply, h, eq_comm]
  · obtain ⟨⟨t, p⟩, rfl⟩ := e.surjective p
    obtain ⟨⟨u, q⟩, rfl⟩ := e.surjective q
    simp only [he]
    split_ifs
    · exact Algebra.subset_adjoin ⟨i, t, p, q, .inl rfl⟩
    · exact zero_mem _
  · refine eq_scalar e fun ⟨t, p⟩ ⟨u, q⟩ => ?_
    rw [he, central_apply, show (central x z : ComplexLGroup k E n).right = 1 from rfl, one_smul]
    by_cases h : t = u <;> simp [h, eq_comm]
  · rw [finsum_eq_sum_of_fintype, Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [diag_apply, he]
    split_ifs
    exacts [rfl, Finset.sum_const_zero]
  · rw [← c₂, Fintype.card_congr e, Fintype.card_fin]
  · refine (eq_scalar e (c := 1) fun p q => ?_).trans (one_smul _ _)
    rw [he, ite_eq_left ((smul_one_iff g).1 (fix g mem _)), finprod_eq_prod_of_fintype]
    simp [fix g⁻¹ (inv_mem mem), one_apply, Fintype.prod_boole, funext_iff]
  · obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    simp only [he, finprod_eq_prod_of_fintype, OneMemClass.coe_one, one_mem, ite_true, one_mul]
    rw [← Finset.prod_fn]
    exact prod_mem fun t _ => Algebra.subset_adjoin ⟨i, t, _, _, .inl rfl⟩
  · refine eq_scalar e fun p q => ?_
    rw [he, show (central x z : ComplexLGroup k E n).right = 1 from rfl, ite_eq_left (by exact one_mem _), finprod_eq_prod_of_fintype]
    simp only [central_apply, inv_one, one_smul, one_mul, Fintype.prod_ite_zero, funext_iff, Finset.prod_const, Finset.card_univ, card, ← exp_nat_mul]
    push_cast
    rw [mul_left_comm]
  · have f' (t : Emb k (E i)) : a.right⁻¹ • t = t := inv_smul_eq_iff.2 (f t).symm
    simp only [finprod_eq_prod_of_fintype, Matrix.trace, diag_apply]
    rw [← e.sum_comp, Fintype.prod_sum]
    simp only [he, ite_eq_left ((smul_one_iff _).1 (f _)), f', one_mul, finprod_eq_prod_of_fintype]
  · let x : Emb k (E i) := (1 : Gal k)
    have ne : a.right⁻¹ • x ≠ x := fun e => off (inv_mem_iff.1 ((smul_one_iff _).1 e))
    have all (t) (ht : t ≠ x) : t = a.right⁻¹ • x := ((Nat.card_eq_two_iff' x).1 (Nat.card_eq_fintype_card.trans (card.trans two))).unique ht ne
    have back : a.right⁻¹ • a.right⁻¹ • x = x := by_contra fun c => ne (smul_left_cancel _ (all _ c))
    show _ = _ * ((a.left i x).val * (a.left i (a.right⁻¹ • x)).val).trace
    simp only [Matrix.trace, diag_apply, mul_apply]
    rw [← e.sum_comp, ← sum_two ne.symm all fun b c => (a.left i x).val b c * (a.left i (a.right⁻¹ • x)).val c b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [he, ite_eq_right off, finprod_eq_prod_of_fintype, Fintype.prod_eq_mul x _ ne.symm fun t ht => absurd (all t ht.1) ht.2, back]

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
