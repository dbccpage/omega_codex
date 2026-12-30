import Gln.Results.AllFields.BlockLifts.Main
import Gln.Results.Clauses.LFunctions.Growth.ExponentsAndPoles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.Growth
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

theorem map_eq {ι β : Type} [Fintype ι] (g : ι → β) : Finset.univ.val.map g = ∑ b, {g b} := (Multiset.bind_singleton _ g).symm

theorem exists_perm {n : ℕ} {ξ ξ' : Fin n → ℝ} (h : Finset.univ.val.map ξ = Finset.univ.val.map ξ') : ∃ P : GL (Fin n) ℂ, ∀ g : ℝ → ℂ,
    (diagonal fun b => g (ξ b)) * P.val = P.val * diagonal fun b => g (ξ' b) := by
  have card (y) : Fintype.card {b // ξ b = y} = Fintype.card {b // ξ' b = y} := by
    have := congrArg (Multiset.count y) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simpa only [Fintype.card_subtype, Finset.card, Finset.filter_val, eq_comm (a := y)] using this
  let e := Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (card y)
  have one : (1 : Mat n).submatrix e (Equiv.refl _) * (1 : Mat n).submatrix (Equiv.refl _) e = 1 := by
    rw [submatrix_mul_equiv, one_mul, submatrix_one_equiv]
  refine ⟨⟨_, _, one, mul_eq_one_comm.1 one⟩, fun g => Matrix.ext fun b c => ?_⟩
  rw [diagonal_mul, mul_diagonal]
  show g (ξ b) * (if e b = c then 1 else 0) = (if e b = c then 1 else 0) * g (ξ' c)
  split_ifs with q
  · rw [mul_comm, ← show ξ' c = ξ b from (congrArg ξ' q).symm.trans (Equiv.ofFiberEquiv_map _ b)]
  · rw [mul_zero, zero_mul]

variable {k : Fld} [NumberField k]

def expo (π : CF k) : ℝ := (exists_twist π).choose_spec.choose
def ex : Isob k →+ Multiset ℝ := ⟨⟨fun A => A.bind fun π => .replicate π.rk (expo π), Multiset.zero_bind _⟩, fun _ _ => Multiset.add_bind ..⟩

theorem ex_single {π : CF k} (u : π.f.Unitary) (x : ℝ) : ex {normTwist x π} = .replicate π.rk x :=
  have h := (exists_twist (normTwist x π)).choose_spec.choose_spec
  (Multiset.singleton_bind ..).trans (congrArg (Multiset.replicate π.rk) (exponent_unique u h.1 h.2).symm)

theorem ex_twist {f : Isob k} (u : AutomorphicTensorProduct.Unit f) (x : ℝ) : ex (f.map (normTwist x)) = .replicate (AutomorphicTensorProduct.rank f) x := by
  induction f using Multiset.induction_on with
  | empty => rfl
  | cons π f ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, map_add, ex_single (u π (Multiset.mem_cons_self ..)), ih fun p m => u p (Multiset.mem_cons_of_mem m), ← Multiset.replicate_add,
      AutomorphicTensorProduct.rank, AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons]

variable {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {Y : Isob k}

theorem weights {f : ∀ i, Isob (E i)} {x} {r : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin m) ℂ} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) (h : IsHolomorphic r)
    (b : IsComplexLift f x r Y) (z : ℂ) : (r (central x z)).val.trace = ((ex Y).map fun y : ℝ => exp (z * y)).sum := by
  obtain ⟨-, ⟨l⟩, all⟩ := grand_riemann_langlands_lFunctions_holds.2 k s E f hf
  obtain ⟨-, ⟨c, d, y, T, cT, -, e⟩, -⟩ := blocks x st_blocks h
  have lift (j) : ∃ X, Transfer.IsLift (T j) X ∧ AutomorphicTensorProduct.rank X = d j := by
    obtain ⟨F, X, -, -, -, -, o, -, -, -, -, -, -, u, n, a, b, c, -⟩ := all _ (T j) (cT j)
    exact ⟨X, ⟨u, F, o, a, b, c⟩, n⟩
  choose X hX n using lift
  have t := e 1 z
  rw [map_one, one_mul] at t
  rw [t, b.unique l (isComplexLift_sum hX e), map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun y : ℝ => exp (z * y))) _ _).symm
  rw [ex_twist (hX j).1, n, map_one]
  simp [mul_comm]

theorem split_weights {A : ∀ i, Isob (E i)} {n : Fin s → ℕ} (S : BlockLifts.Splitting k A n) {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (le : ∀ i, k ≤ E i) (h : IsHolomorphic r)
    (b : IsComplexLift S.f S.x (r.comp S.β) Y) {ξ : ∀ i, Fin (n i) → ℝ} (hξ : ∀ i, Finset.univ.val.map (ξ i) = ex (A i)) (z : ℂ) (a : ComplexLGroup k E n) (one : a.right = 1)
    (ha : ∀ i (u : Gal k), (a.left i u).val = diagonal fun b => exp (z * ξ i b)) : (r a).val.trace = ((ex Y).map fun y : ℝ => exp (z * y)).sum := by
  have al := lGroups.2.2.2.2.1
  rw [← weights (fun j => ⟨le _, S.isSplitting.1 j⟩) ((al k _ _ (fun _ => le _) _ m _).1 (S.isBlockEmbedding.algebraic ((al k s E le n m r).2 h))) b z]
  obtain ⟨e, he⟩ := S.isBlockEmbedding
  have same (i) : Finset.univ.val.map (ξ i) = Finset.univ.val.map fun b => S.x ((e i).symm b).1 := by
    rw [hξ, S.isSplitting.sum (fun _ => ex) (fun _ => map_zero _) fun _ => map_add _, map_eq, (e i).symm.sum_comp fun b => ({S.x b.1} : Multiset ℝ), Fintype.sum_sigma,
      Finset.sum_subtype (p := fun j => S.p j = i) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [ex_twist (S.isSplitting.1 j)]; simp [Multiset.nsmul_singleton]
  choose P hP using fun i => exists_perm (same i)
  let c : ComplexLGroup k E n := ⟨fun i _ => P i, 1⟩
  have comm : a * c = c * S.β (central S.x z) := by
    refine SemidirectProduct.ext (funext₂ fun i y => Units.ext ?_) ?_
    · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
      show (a.left i u).val * (P i).val = (P i).val * ((S.β (central S.x z)).left i ((1 : Gal k)⁻¹ • (u : Emb k (E i)))).val
      rw [show (1 : Gal k)⁻¹ = 1 from (mul_one _).symm.trans (inv_mul_cancel _), one_smul, ha, (he _).2, hP i fun y => exp (z * y)]
      simp only [central_val, smul_one_eq_diagonal, blockDiagonal'_diagonal, reindex_apply, submatrix_diagonal_equiv]
      rfl
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, one, (he _).1]
      rfl
  rw [eq_mul_inv_of_mul_eq comm, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  rfl

end SectionsAndComplements.Close.Gb
