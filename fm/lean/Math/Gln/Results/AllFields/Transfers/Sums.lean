import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open FunctorialOperations (IsAlgebraic)
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

namespace Named
variable {x : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec) {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {n n' l m : ℕ}
  {ψ : Fam F n} {ψ' : Fam F n'} {S : Fam F l} {A A' Y : Isob k}
include L

theorem has {P : ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop} (alg : ∀ n m r, @P n m r → IsAlgebraic r) (h : Has σ ψ A) (one : ∃! Y, LawsOfLifts.IsLiftAlongRepWith P A Y)
    (y : LawsOfLifts.IsLiftAlongRepWith P A Y) (χ : Fam F m) : IsLiftAlongRepWith P ψ χ ↔ Has σ χ Y := by
  obtain rfl := has_rank L h
  have M := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.1 k σ _ ψ A h
  refine ⟨fun ⟨r, p, q⟩ => ((M.lift m r χ (alg _ _ r p)).1 q).elim fun Z z => one.unique ⟨m, r, p, z.2⟩ y ▸ z.1, fun c => ?_⟩
  obtain ⟨m', r, p, q⟩ := y
  obtain rfl : m' = m := (((Side.lifts k _ m' r A (alg _ _ r p) rfl).2.2.2.2 Y).2 q).1.symm.trans (has_rank L c)
  exact ⟨r, p, (M.lift _ r χ (alg _ _ r p)).2 ⟨Y, c, q⟩⟩

theorem exponential {P : ℕ → ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop} (alg : ∀ d n m r, @P d n m r → IsAlgebraic r) (e : LawsOfLifts.IsExponential P)
    (h : Has σ ψ A) (h' : Has σ ψ' A') (s : Has σ S (A + A')) {d : ℕ} {p q : Fin (d + 1) → ℕ} {X : ∀ j, Fam F (p j)} {X' : ∀ j, Fam F (q j)} {Z : ∀ j, Fam F (p j * q j)}
    (t : ∀ j, (X j).IsTensorFamily (X' j) (Z j)) (u : ∀ j, IsLiftAlongRepWith (P j.val) ψ (X j) ∧ IsLiftAlongRepWith (P (d - j)) ψ' (X' j)) (χ : Fam F m) : IsLiftAlongRepWith (P d) S χ ↔ IsSum Z χ := by
  choose B b using fun j C => (e k j C).1.exists
  choose W w using fun j => ((products k (B j A)).1 (B (d - j) A')).1.exists
  rw [has L (alg d) s (e k d _).1 ((e k d A).2 A' _ _ W fun j => ⟨b j A, b j A', w j⟩), ← Fin.sum_univ_eq_sum_range]
  exact (sum_iff (fun j => (tensor_has L ((has L (alg _) h (e k _ A).1 (b _ A) _).1 (u j).1) ((has L (alg _) h' (e k _ A').1 (b _ A') _).1 (u j).2) (w j) _).1 (t j)) χ).symm
end Named
open Named

theorem a_sums : A_sums := fun x ε rec L F _ _ n n' m ψ ψ' S Y i i' s => by
  obtain ⟨k, _, σ, A, h, -⟩ := model L i
  obtain ⟨A', h', -⟩ := has_of L σ i'
  replace s := (sum₂_iff h h').1 s
  have M := (FunctorialLifts.result x ε rec L F).2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, br, ⟨sy, ex, ad⟩, -⟩ := LawsOfLifts.result.1.1
  refine ⟨fun r c p q a b X X' Z alg B H => ?_, fun d p q X X' Z t => ⟨fun u => exponential L (fun d n m r e => ((FunctorialOperations.examples n d).1.2 m r e).2.1) sy h h' s t u Y,
    fun u => exponential L (fun d n m r e => ((FunctorialOperations.examples n d).2.1.2 m r e).2.1) ex h h' s t u Y⟩, fun p X D Z Z' a b U V pos pos' one x₀ x₁ x₂ d z z' u v => ?_⟩
  · choose C c₁ c₂ using fun j => ((M k σ n ψ A h).lift _ _ _ (B.1 j).1).1 (H j).1
    choose C' c₁' c₂' using fun j => ((M k σ n' ψ' A' h').lift _ _ _ (B.1 j).2).1 (H j).2.1
    choose W w₁ w₂ using fun j => (tensor_iff_exists_isProduct L (c₁ j) (c₁' j) _).1 (H j).2.2
    exact (Lifts.lift_has (forms L σ) M alg s ((br n n' m r alg).2 c p q a b B k A A' C C' W (has_rank L h) (has_rank L h') fun j => ⟨c₂ j, c₂' j, w₂ j⟩) Y).trans (sum_iff w₁ Y).symm
  · have alg (n m r) (e : @FunctorialOperations.IsAdjoint n m r) := ((FunctorialOperations.examples n 0).2.2.2 m r e).2.1
    choose B hB using fun C => (ad k C).1.exists
    obtain ⟨W, w₁, w₂⟩ := (tensor_iff_exists_isProduct L h ((dual_iff L h' D).1 d) Z).1 z
    obtain ⟨C, c₁, c₂⟩ := ((M k σ n ψ A h).lift _ _ _ SquareLifts.algebraic_one).1 x₀
    obtain rfl := SquareLifts.lift_one one (has_rank L h) c₂
    have ne {n} {ψ : Fam F n} {A} (h : Has σ ψ A) (pos : 0 < n) : A ≠ 0 := fun e => pos.ne (by rw [← has_rank L h, e]; rfl)
    replace u := (sum_iff (B := ![{normPower k 0}, B A, B A']) (Fin.forall_fin_succ.2 ⟨c₁, Fin.forall_fin_two.2
      ⟨(has L alg h (ad k A).1 (hB A) _).1 x₁, (has L alg h' (ad k A').1 (hB A') _).1 x₂⟩⟩) U).1 u
    rw [has L alg s (ad k _).1 ((ad k A).2 A' _ _ W (ne h pos) (ne h' pos') (hB A) (hB A') w₂), sum₂_iff u ((sum₂_iff w₁ ((dual_iff L w₁ Z').1 z')).1 v), Fin.sum_univ_three,
      ← Multiset.singleton_add, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
    rfl

end SectionsAndComplements.Close.Gq
