import Gln.Results.AllFields.BlockLifts.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.BlockLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

variable {k : Fld} {s t : ℕ} {E : Fin s → Fld} {p : Fin t → Fin s} {n' : Fin t → ℕ} {n : Fin s → ℕ}

theorem card_blocks (i : Fin s) : Fintype.card (Σ j : {j // p j = i}, Fin (n' j)) = ∑ j with p j = i, n' j := by
  rw [Fintype.card_sigma, Finset.sum_subtype (p := fun j => p j = i) _ (by simp)]
  exact Finset.sum_congr rfl fun _ _ => Fintype.card_fin _

theorem exists_block (h : ∀ i, ∑ j with p j = i, n' j = n i) : ∃ β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n, IsBlockEmbedding p β := by
  let e (i) : (Σ j : {j // p j = i}, Fin (n' j)) ≃ Fin (n i) := Fintype.equivFinOfCardEq ((card_blocks i).trans (h i))
  let B (i) : (∀ j : {j // p j = i}, GL (Fin (n' j)) ℂ) →* GL (Fin (n i)) ℂ := MonoidHom.toHomUnits
    { toFun a := reindex (e i) (e i) (blockDiagonal' fun j => (a j).val)
      map_one' := (congrArg _ blockDiagonal'_one).trans (submatrix_one_equiv _)
      map_mul' a b := by
        rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, ← blockDiagonal'_mul]
        rfl }
  refine ⟨.mk' (fun a => ⟨fun i y => B i fun j => a.left j (y.out : Gal k), a.right⟩) fun a b => SemidirectProduct.ext (funext₂ fun i y => ?_) rfl,
    e, fun a => ⟨rfl, fun i u => ?_⟩⟩
  · refine (congrArg (B i) (funext fun j => ?_)).trans ((B i).map_mul (fun j => a.left j (y.out : Gal k)) fun j => b.left j ((a.right⁻¹ • y).out : Gal k))
    obtain ⟨j, rfl⟩ := j
    show a.left j (y.out : Gal k) * b.left j (a.right⁻¹ • ((y.out : Gal k) : Emb k (E (p j)))) = a.left j (y.out : Gal k) * b.left j ((a.right⁻¹ • y).out : Gal k)
    simp only [QuotientGroup.out_eq']
  · refine congrArg (fun Z => reindex (e i) (e i) (blockDiagonal' Z)) (funext fun j => ?_)
    obtain ⟨j, rfl⟩ := j
    exact congrArg (fun y => (a.left j y).val) (QuotientGroup.out_eq' _)

theorem block_id : IsBlockEmbedding (fun i => i) (MonoidHom.id (ComplexLGroup k E n)) :=
  ⟨fun i => Equiv.uniqueSigma fun j : {j // j = i} => Fin (n j), fun a => ⟨rfl, fun i u => Matrix.ext fun b c =>
    (blockDiagonal'_apply_eq (fun j : {j // j = i} => (a.left j u).val) default b c).symm⟩⟩

section
variable {β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n} (h : IsBlockEmbedding p β)
include h

theorem IsBlockEmbedding.ranks (i) : ∑ j with p j = i, n' j = n i :=
  (card_blocks i).symm.trans ((Fintype.card_congr (h.choose i)).trans (Fintype.card_fin _))

theorem IsBlockEmbedding.right (a) : (β a).right = a.right := (h.choose_spec a).1

theorem IsBlockEmbedding.trace_block (a i) (u : Gal k) : ((β a).left i u).val.trace = ∑ j with p j = i, (a.left j u).val.trace := by
  obtain ⟨e, h⟩ := h
  rw [(h a).2, Finset.sum_subtype (p := fun j => p j = i) _ (by simp), ← trace_blockDiagonal']
  exact Equiv.sum_comp (e i).symm fun b => blockDiagonal' (fun j : {j // p j = i} => (a.left j u).val) b b

theorem IsBlockEmbedding.entries (i b c) : (∀ a (u : Gal k), ((β a).left i u).val b c = 0) ∨
    ∃ j b' c', p j = i ∧ ∀ a (u : Gal k), ((β a).left i u).val b c = (a.left j u).val b' c' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨⟨j, b⟩, rfl⟩ := (e i).surjective b
  obtain ⟨⟨j', c⟩, rfl⟩ := (e i).surjective c
  simp only [fun a => (h a).2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  by_cases q : j = j'
  · subst q
    exact .inr ⟨j, b, c, j.2, fun a u => blockDiagonal'_apply_eq ..⟩
  · exact .inl fun a u => blockDiagonal'_apply_ne _ _ _ q

theorem IsBlockEmbedding.injective : Function.Injective β := fun a b q => by
  obtain ⟨e, h⟩ := h
  refine SemidirectProduct.ext (funext₂ fun j y => ?_) ((h a).1.symm.trans (q ▸ (h b).1))
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  have := (h a).2 (p j) u
  rw [q, (h b).2] at this
  exact Units.ext (congrFun (blockDiagonal'_injective ((reindex _ _).injective this)) ⟨j, rfl⟩).symm

theorem IsBlockEmbedding.galois (g : Gal k) : β ⟨1, g⟩ = ⟨1, g⟩ := by
  obtain ⟨e, h⟩ := h
  refine SemidirectProduct.ext (funext₂ fun i y => ?_) (h _).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  exact Units.ext (((h _).2 i u).trans ((congrArg _ blockDiagonal'_one).trans (submatrix_one_equiv _)))

theorem IsBlockEmbedding.algebraic {m : ℕ} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (alg : IsAlgebraicLGroupRep r) : IsAlgebraicLGroupRep (r.comp β) := by
  obtain ⟨⟨N, fd, one⟩, alg⟩ := alg
  refine ⟨⟨N, fd, fun g m => (congrArg r (h.galois g)).trans (one g m)⟩, fun b c => ?_⟩
  have inl (a) : β (.inl a) = .inl (β (.inl a)).left := SemidirectProduct.ext rfl (h.right _)
  have inv (a) : (β (.inl a)).left⁻¹ = (β (.inl a⁻¹)).left := by
    rw [map_inv, map_inv, inl a, ← map_inv]
    rfl
  let F : (ComplexDualGroup k E n → ℂ) →ₐ[ℂ] ComplexDualGroup k (fun j => E (p j)) n' → ℂ := AlgHom.pi fun a => Pi.evalAlgHom ℂ _ (β (.inl a)).left
  have : F (fun a => (r ⟨a, 1⟩).val b c) = fun a => (r.comp β ⟨a, 1⟩).val b c := funext fun a => congrArg (fun z => (r z).val b c) (inl a).symm
  rw [← this]
  refine (Subalgebra.mem_comap _ F _).1 (Algebra.adjoin_le ?_ (alg b c))
  rintro φ ⟨i, y, b, c, q⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  refine (Subalgebra.mem_comap _ F φ).2 ?_
  replace q : (F φ = fun a => ((β (.inl a)).left i u).val b c) ∨ F φ = fun a => ((β (.inl a⁻¹)).left i u).val b c :=
    q.imp (congrArg F) fun q => (congrArg F q).trans (funext fun a => congrArg (fun y : ComplexDualGroup k E n => (y i u).val b c) (inv a))
  obtain z | ⟨j, b', c', -, z⟩ := h.entries i b c
  · rw [show F φ = 0 from q.elim (·.trans (funext fun a => z _ u)) (·.trans (funext fun a => z _ u))]
    exact zero_mem _
  · exact Algebra.subset_adjoin ⟨j, u, b', c', q.imp (·.trans (funext fun a => z _ u)) (·.trans (funext fun a => z _ u))⟩
end

theorem embeddings : Embeddings := fun _ _ _ _ _ _ _ => ⟨block_id, fun _ _ _ => ⟨⟨fun ⟨_, h⟩ => h.ranks, exists_block⟩, fun _ h => ⟨h.injective, fun _ _ => h.algebraic⟩⟩⟩

variable [∀ i, NumberField (E i)] {A : ∀ i, Isob (E i)} {f : ∀ j, Isob (E (p j))} {x : Fin t → ℝ}

theorem IsSplitting.sum (h : IsSplitting p A f x) {M : Type} [AddCommMonoid M] (Φ : ∀ i, Isob (E i) → M) (zero : ∀ i, Φ i 0 = 0) (add : ∀ i B C, Φ i (B + C) = Φ i B + Φ i C) (i) :
    Φ i (A i) = ∑ j with p j = i, Φ (p j) ((f j).map (normTwist (x j))) := by
  rw [h.2, Finset.sum_apply, Finset.sum_filter]
  refine (map_sum (⟨⟨Φ i, zero i⟩, add i⟩ : _ →+ M) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  split_ifs with q
  · subst q
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm q), map_zero]

theorem IsSplitting.ranks (h : IsSplitting p A f x) (i) : ∑ j with p j = i, AutomorphicTensorProduct.rank (f j) = AutomorphicTensorProduct.rank (A i) := by
  rw [h.sum (fun _ => AutomorphicTensorProduct.rank) (fun _ => rfl) fun i => map_add (Transfer.Inf.hom fun π : AutomorphicTensorProduct.CF (E i) => π.rk)]
  exact Finset.sum_congr rfl fun j _ => (rank_twist ..).symm

theorem IsSplitting.le (h : IsSplitting p A f x) (j) : (f j).map (normTwist (x j)) ≤ A (p j) := by
  rw [h.2, Finset.sum_apply]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j))
  rw [Pi.single_eq_same]

theorem splittings (ag : Agreement) : Splittings := fun k _ s E _ _ => by
  refine ⟨fun f x u => ⟨u, (Finset.univ_sum_single _).symm⟩, fun A => ⟨fun n => ⟨fun ⟨S⟩ i => (S.isSplitting.ranks i).symm.trans (S.isBlockEmbedding.ranks i), fun h => ?_⟩,
    fun _ _ _ _ => IsSplitting.ranks⟩⟩
  choose c f x u e using fun i => (ag (E i)).1 (A i)
  let q := (finSigmaFinEquiv (n := c)).symm
  have sp : IsSplitting (fun j => (q j).1) A (fun j => f _ (q j).2) fun j => x _ (q j).2 := ⟨fun j => u _ _, by
    rw [q.sum_comp fun y => (Pi.single y.1 ((f _ y.2).map (normTwist (x _ y.2))) : ∀ i, Isob (E i)), Fintype.sum_sigma, ← Finset.univ_sum_single A]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (e i)).trans (map_sum (AddMonoidHom.single (fun i => Isob (E i)) i) _ _)⟩
  obtain ⟨β, b⟩ := exists_block (k := k) (E := E) fun i => (sp.ranks i).trans (h i)
  exact ⟨⟨_, _, _, _, sp, β, b⟩⟩

end SectionsAndComplements.Close.BlockLifts
