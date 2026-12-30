import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
namespace Law

section
variable {k : Fld} {s m m' : ℕ} {K : Fin s → Fld} {n : Fin s → ℕ} {r : FunctorialOperations.ComplexLGroup k K n →* GL (Fin m) ℂ} {r' : FunctorialOperations.ComplexLGroup k K n →* GL (Fin m') ℂ}

theorem sum_algebraic (a : LGroupGaloisRepresentations.IsAlgebraicLGroupRep r) (a' : LGroupGaloisRepresentations.IsAlgebraicLGroupRep r') {t} (e : Rest.WeilDeligneOperations₂.IsSum r r' t) : LGroupGaloisRepresentations.IsAlgebraicLGroupRep t := by
  refine ⟨(LawsOfLifts.Tr.both a a').imp fun N p => ⟨p.1, fun g q => Units.ext ?_⟩, fun i j => Set.mem_of_eq_of_mem (funext fun g => congrFun₂ (e ⟨g, 1⟩) i j) ?_⟩
  · simp only [e _, p.2 g q, Units.val_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  show (fun g => fromBlocks (r ⟨g, 1⟩).val 0 0 (r' ⟨g, 1⟩).val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) ∈ _
  rcases finSumFinEquiv.symm i with p | p <;> rcases finSumFinEquiv.symm j with q | q
  exacts [a.2 p q, zero_mem _, zero_mem _, a'.2 p q]

theorem lift_sum [NumberField k] [∀ i, NumberField (K i)] (h : ∀ i, k ≤ K i) {A} (rk : ∀ i, AutomorphicTensorProduct.rank (A i) = n i) (alg : LGroupGaloisRepresentations.IsAlgebraicLGroupRep r) {c : ℕ} {p : Fin c → ℕ} {a} {X : Fin c → Isob k}
    (e : LawsOfLifts.IsSumOf r (p := p) a) (b : ∀ j, LGroupGaloisRepresentations.IsAlgebraicLGroupRep (a j) ∧ LawsOfLifts.IsLiftAlongRepresentation (a j) A (X j)) : LawsOfLifts.IsLiftAlongRepresentation r A (∑ j, X j) := by
  obtain ⟨G, g⟩ := LawsOfLifts.Tr.exists_has h LawsOfLifts.result.1.1.1 rk
  refine (g alg _).2 ((eventually_all.2 fun j => (g (b j).1 _).1 (b j).2).mono fun v c => ?_)
  rw [e, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (charpoly_monic _).ne_zero)]
  exact (Multiset.bind_congr fun j _ => c j).trans (LawsOfLifts.PowerSums.satake_isobaric_finset_sum ..).symm
end

variable {F : Type} [Field F]

theorem degrees_iff {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n) (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (d) :
    HasDegrees r d ↔ LawsOfLifts.HasDegrees (r.comp C.Φ.toMonoidHom) d :=
  ⟨fun h z a e => (congrArg (fun b => (r b).val) (C.Φ_inl a)).trans (h z _ fun i _ => e i _), fun h z a e => (congrArg (fun b => (r b).val) (C.Φ_mk_one a)).symm.trans (h z _ fun i _ => e i _)⟩

variable [NumberField F] {x ε rec} {k : Fld} [NumberField k] {σ : k ≃+* F} {η : Fam F 1}

theorem hecke (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) (σ : k ≃+* F) (i : Isobaric rec η .univ) : ∃ ξ, Has σ η (LocalLanglandsTheory.isobaricOfHecke ξ) :=
  let ⟨_, a, _⟩ := has_of L σ i
  let ⟨ξ, e⟩ := FunctorialOperations.exists_hecke (has_rank L a)
  ⟨ξ, e ▸ a⟩

theorem twisted_iff (M : Models rec F) {n} {ψ : Fam F n} {A ξ} (a : Has σ ψ A) (e : Has σ η (LocalLanglandsTheory.isobaricOfHecke ξ)) (χ) : IsTwisted ![η] 1 ψ χ ↔ Has σ χ (AutomorphicTensorProduct.twI ξ A) :=
  (M k σ n ψ A a).1 _ _ _ (fun _ => ξ) ξ χ (Fin.forall_fin_one.2 e) (by rw [Fin.prod_univ_one, Pi.one_apply, zpow_one])

end Law
end SectionsAndComplements.Close.Gq
