import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

namespace Blocks
variable {F : Type} [Field F] {s t : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n) (p : Fin t → Fin s) (d : Fin t → ℕ)

def sub : FunctorialOperations.ComplexLGroup C.k (fun j => C.K (p j)) d ≃* LGroup ℂ F (fun j => E (p j)) d := (chartOf d C.lies fun j => C.comm (p j)).Φ

theorem sub_chart : IsChart C.σ C.J (fun j => C.τ (p j)) (sub C p d) := isChart (chartOf d C.lies fun j => C.comm (p j))

variable {p d}

theorem block_iff {β β₀} (e : ∀ a, β (sub C p d a) = C.Φ (β₀ a)) : IsBlockEmbedding p β ↔ BlockLifts.IsBlockEmbedding p β₀ := by
  refine exists_congr fun c => (sub C p d).surjective.forall.trans (forall_congr' fun a => and_congr ?_ (forall_congr' fun i => ?_))
  · rw [e, C.Φ_right]
    exact C.gal.apply_eq_iff_eq
  · refine (C.emb i).surjective.forall.trans (QuotientGroup.mk_surjective.forall.trans (forall_congr' fun u => ?_))
    rw [e, C.Φ_left]
    refine Eq.congr_right (congrArg (fun Z => reindex (c i) (c i) (blockDiagonal' Z)) (funext fun j => ?_))
    obtain ⟨j, rfl⟩ := j
    exact congrArg Units.val ((sub_chart C p d).left a j u _ (C.emb_apply _ u))

theorem sum_single {M : Fin s → Type} [∀ i, AddCommMonoid (M i)] (A : ∀ j, M (p j)) (i) :
    (∑ j, Pi.single (p j) (A j) : ∀ i, M i) i = ∑ j : {j // p j = i}, cast (congrArg M j.2) (A j) := by
  rw [Finset.sum_apply, ← Finset.sum_filter_of_ne (p := fun j => p j = i) fun j _ h => by_contra fun q => h (Pi.single_eq_of_ne (Ne.symm q) _),
    Finset.sum_subtype (p := fun j => p j = i) _ (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨j, rfl⟩ := j
  exact Pi.single_eq_same ..

variable [∀ i, NumberField (E i)]

theorem sum_iff {φ : ∀ j, Fam (E (p j)) (d j)} {A : ∀ j, Isob (C.K (p j))} (a : ∀ j, Has (C.τ (p j)) (φ j) (A j)) (i) (ψ : Fam (E i) (n i)) :
    IsSum (fun j : {j // p j = i} => cast (congrArg (fun i => Fam (E i) (d j)) j.2) (φ j)) ψ ↔ Has (C.τ i) ψ ((∑ j, Pi.single (p j) (A j) : ∀ i, Isob (C.K i)) i) := by
  rw [sum_single]
  refine LiftsAlongModels.sum_iff (fun j => ?_) ψ
  obtain ⟨j, rfl⟩ := j
  exact a j
end Blocks

open Blocks in
theorem a_examplesB (cr : A_criterion) (ch : A_charts) (_ : A_transfersA) : A_examplesB := fun x ε rec L F _ _ s E _ _ _ n ψ iso => by
  obtain ⟨C⟩ := (st_chart x ε rec L F s E n).1
  have R := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.2
  have ex {t} (p : Fin t → Fin s) (d) (h : ∀ i, ∑ j with p j = i, d j = n i) : ∃ β : LGroup ℂ F _ d →* LGroup ℂ F E n, IsBlockEmbedding p β :=
    (BlockLifts.exists_block (k := C.k) (E := C.K) h).elim fun β₀ b => ⟨C.Φ.toMonoidHom.comp (β₀.comp (sub C p d).symm.toMonoidHom),
      (block_iff C fun a => congrArg (fun y => C.Φ (β₀ y)) ((sub C p d).symm_apply_apply a)).2 b⟩
  have main {t} (p : Fin t → Fin s) (d) (β : LGroup ℂ F _ d →* LGroup ℂ F E n) (b : IsBlockEmbedding p β) : Function.Injective β ∧ IsLHom β ∧ ∀ (φ : ∀ j, Fam (E (p j)) (d j)) (A : ∀ j, Isob (C.K (p j))),
      (∀ j, Has (C.τ (p j)) (φ j) (A j)) → (IsTransfer β φ ψ ↔ ∀ i, Has (C.τ i) (ψ i) ((∑ j, Pi.single (p j) (A j) : ∀ i, Isob (C.K i)) i)) := by
    let β₀ := C.Φ.symm.toMonoidHom.comp (β.comp (sub C p d).toMonoidHom)
    have e (a) : β (sub C p d a) = C.Φ (β₀ a) := (C.Φ.apply_symm_apply _).symm
    have b₀ := (block_iff C e).1 b
    have hom : IsLHom β := ((cr x ε rec L F t _ d s E n β).1 fun a => (b.choose_spec a).1).1.2 fun m r h =>
      ((R t _ d).1.algebraic m _).1.1 (((sub_chart C p d).chart.algebraic_iff _).2 ((congrArg LGroupGaloisRepresentations.IsAlgebraicLGroupRep (MonoidHom.ext fun a => congrArg r (e a))).mpr
        (b₀.algebraic ((C.algebraic_iff r).1 (((R s E n).1.algebraic m r).1.2 h)))))
    refine ⟨.of_comp_right (g := sub C p d) (fun a b q => b₀.injective (C.Φ.injective ((e a).symm.trans (q.trans (e b))))) (sub C p d).surjective, hom, fun φ A a => ?_⟩
    have rk (j) := LiftsAlongModels.has_rank L (a j)
    obtain ⟨h₀, tr, -⟩ := LawsOfLifts.result.1.1.2.2.2.2.2.1.1 C.k s C.K C.le t p d n β₀ A b₀ rk
    refine (((((ch x ε rec L F t _ d C.k C.σ).2 C.J).2 _ _ _ φ A (sub_chart C p d) a).2.2 s E n C.K C.τ C.Φ β β₀ (isChart C) e).2 ψ hom).trans ⟨fun ⟨B, h, q⟩ => ?_, fun h => ⟨_, h, tr⟩⟩
    exact (LawsOfLifts.result.1.1.2.1 C.k t _ (fun j => C.le (p j)) s C.K C.le A d n β₀ rk h₀).1.unique q tr ▸ h
  refine ⟨fun t p d => ⟨⟨fun ⟨β, c, _⟩ i => (BlockLifts.card_blocks i).symm.trans ((Fintype.card_congr (c i)).trans (Fintype.card_fin _)), ex p d⟩, fun β b => ?_⟩, ?_⟩
  · obtain ⟨inj, hom, tr⟩ := main p d β b
    refine ⟨inj, hom, fun φ h => ?_⟩
    choose A a _ using fun j => LiftsAlongModels.has_of L (C.τ (p j)) (h j)
    exact (tr φ A a).trans (forall_congr' fun i => (sum_iff C a i _).symm)
  · choose B h _ using fun i => LiftsAlongModels.has_of L (C.τ i) (iso i)
    let q := (finSigmaFinEquiv (n := fun i => (B i).toList.length)).symm
    let A (j) : Isob (C.K (q j).1) := {(B _).toList.get (q j).2}
    have e : B = ∑ j, Pi.single (q j).1 (A j) := by
      rw [q.sum_comp fun y => (Pi.single y.1 {(B _).toList.get y.2} : ∀ i, Isob (C.K i)), Fintype.sum_sigma]
      refine (Finset.univ_sum_single B).symm.trans (Finset.sum_congr rfl fun i _ => (congrArg _ ?_).trans (map_sum (AddMonoidHom.single (fun i => Isob (C.K i)) i) _ _))
      exact ((Fin.sum_univ_fun_getElem (B i).toList fun π => ({π} : Isob (C.K i))).trans (by rw [Multiset.sum_map_toList, Multiset.sum_map_singleton])).symm
    choose φ a using fun j => LiftsAlongModels.exists_has L (C.τ (q j).1) (Y := A j) rfl
    choose π c using fun j => ((LiftsAlongModels.forms L (C.τ (q j).1)).unique _ _ _ (a j)).2.2.2.1 (Multiset.card_singleton _)
    obtain ⟨β, b⟩ := ex (fun j => (q j).1) (fun j => AutomorphicTensorProduct.rank (A j)) fun i => by
      rw [← LiftsAlongModels.has_rank L (h i), congrFun e i, sum_single, Finset.sum_subtype (p := fun j => (q j).1 = i) _ (by simp)]
      refine ((map_sum (Transfer.Inf.hom fun π : AutomorphicTensorProduct.CF (C.K i) => π.rk) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)).symm
      obtain ⟨j, rfl⟩ := j
      rfl
    exact ⟨_, _, _, β, φ, π, b, ((main _ _ β b).2.2 φ A a).2 fun i => congrFun e i ▸ h i, c⟩

end SectionsAndComplements.Close.Gq
