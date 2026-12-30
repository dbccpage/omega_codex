import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.Existence

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open AdmissibleField.In (atEm)
open Transfer (IsBaseChange IsInduction)

theorem atEm_family (e : Transfer.Embeddings) {k : Fld} [NumberField k] (A : Isob k) (τ : k →+* ℂ) : atEm (family A) τ = BaseChangeAndInduction.pE A τ := by
  rw [atEm]
  split_ifs with r c
  · exact ((e k A).1 ⟨_, r⟩).symm.trans (congrArg _ (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 r)))
  · exact ((e k A).2 ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 r⟩).1.symm.trans (congrArg _ c.symm)
  · refine ((e k A).2 ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 r⟩).2.symm.trans (congrArg _ ?_)
    have := (InfinitePlace.embedding_mk_eq τ).resolve_left fun x => c x.symm
    exact (congrArg _ this).trans (star_star τ)

section
variable (H : ReciprocityModelsHypotheses) {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] {h : f ≤ k} {s : f ≃+* F} {σ : k ≃+* K} (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) {A : Isob f} {B : Isob k} {n l : ℕ}

theorem degree (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) : f.relfinrank k = Module.finrank F K := by
  have a := (LinearEquiv.ofBijective s.toRingHom.toRatAlgHom.toLinearMap s.bijective).finrank_eq
  have b := (LinearEquiv.ofBijective σ.toRingHom.toRatAlgHom.toLinearMap σ.bijective).finrank_eq
  refine Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := F)) ?_
  rw [Module.finrank_mul_finrank, ← a, ← b]
  exact IntermediateField.finrank_bot_mul_relfinrank h

def Exponents (A : Isob k) (u : Set ℝ) : Prop := ∀ π ∈ A, ∃ x ∈ u, (π.f.twAbs (-x : ℝ)).Unitary

theorem exponents (R : Isob f → Isob k → Prop) (one : ∀ A, ∃! B, R A B) (z : R 0 0) (add : ∀ A A' B B', R A B → R A' B' → R (A + A') (B + B'))
    (tw : ∀ A B (x : ℝ), R A B → R (A.map (normTwist x)) (B.map (normTwist x))) (un : ∀ A B, R A B → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B) (u : Set ℝ) (A B) :
    R A B → Exponents A u → Exponents B u := by
  induction A using Multiset.induction_on generalizing B with
  | empty => exact fun r _ π m => absurd ((one 0).unique r z ▸ m) (Multiset.notMem_zero π)
  | cons π A ih =>
    intro r e
    obtain ⟨X, x, -⟩ := one {π}
    obtain ⟨Y, y, -⟩ := one A
    obtain rfl := (one _).unique r (add _ _ _ _ x y)
    obtain ⟨t, tu, w⟩ := e π (Multiset.mem_cons_self _ _)
    refine fun a m => (Multiset.mem_add.1 m).elim (fun m => ⟨t, tu, ?_⟩) (ih Y y (fun b j => e b (Multiset.mem_cons_of_mem j)) a)
    refine un _ _ (tw _ _ (-t) x) (fun b j => ?_) _ (Multiset.mem_map_of_mem _ m)
    rw [Multiset.map_singleton, Multiset.mem_singleton] at j
    exact j ▸ w

include H c
theorem res_of {φ : Fam F n} {ψ : Fam K n} (a : Has s φ A) (b : Has σ ψ B) (r : IsBaseChange h A B) : φ.Res ψ :=
  ⟨fun v w e o => H.auxiliaryHypotheses₂.df.res f k F K h s σ c _ _ r.fin v w e n _ _ o (a.1 v) (b.1 w),
    H.auxiliaryHypotheses₂.di.res f k F K h s σ c n φ ψ _ _ a b ⟨r.real, fun w =>
      ((H.transfers.2.1 k B).2 w).1.symm.trans ((r.complex _).trans (atEm_family H.transfers.2.1 A _).symm)⟩⟩

theorem ind_of {φ : Fam F l} {ψ : Fam K n} (a : Has s φ A) (b : Has σ ψ B) (r : IsInduction h B A) : ψ.Ind φ :=
  ⟨fun v _ e o => H.auxiliaryHypotheses₂.df.ind f k F K h s σ c (fun w => finiteParameter (ptV k w) B) v e n l _ _ (fun w => ⟨o w, b.1 w.1⟩) (r.fin _ ▸ a.1 v),
    H.auxiliaryHypotheses₂.di.ind f k F K h s σ c n l ψ φ _ _ b a ⟨r.real, fun v =>
      ((H.transfers.2.1 f A).2 v).1.symm.trans ((r.complex _).trans (Finset.sum_congr rfl fun τ _ => (atEm_family H.transfers.2.1 B τ).symm))⟩⟩

variable {rec : LocalCorrespondence.Rec} (p : Forms rec s) (q : Forms rec σ)
include p q
theorem res_has {φ : Fam F n} (a : Has s φ A) : ∃ B, IsBaseChange h A B ∧ (∀ u, Exponents A u → Exponents B u) ∧ (∃ ψ : Fam K n, φ.Res ψ) ∧ ∀ ψ : Fam K n, φ.Res ψ → Has σ ψ B := by
  obtain ⟨⟨B, r, -⟩, u⟩ := H.transfers.2.2.1 f k h A
  have d := ((u B).2 r).1
  have u u := exponents (IsBaseChange h) (fun A => (H.transfers.2.2.1 f k h A).1) .zero (fun _ _ _ _ => .add) (fun _ _ x a => a.twist x)
    (fun A B r => (((H.transfers.2.2.1 f k h A).2 B).2 r).2) u A B r
  obtain rfl := d.trans (p.unique n φ A a).1
  obtain ⟨ψ, b⟩ := q.exist B
  exact ⟨B, r, u, ⟨ψ, res_of H c a b r⟩, fun χ x => ((q.unique _ ψ B b).2.1 χ).2
    (((H.relations F).2.2 K).1 _ φ φ ψ χ (((p.unique _ φ A a).2.1 φ).1 a) (res_of H c a b r) x)⟩

theorem ind_has {ψ : Fam K n} (b : Has σ ψ B) : ∃ A, IsInduction h B A ∧ (∀ u, Exponents B u → Exponents A u) ∧ (∃ φ : Fam F (n * Module.finrank F K), ψ.Ind φ) ∧
    ∀ φ : Fam F (n * Module.finrank F K), ψ.Ind φ → Has s φ A := by
  obtain ⟨⟨A, r, -⟩, u⟩ := H.transfers.2.2.2.1 f k h B
  have d := ((u A).2 r).1
  have u u := exponents (IsInduction h) (fun B => (H.transfers.2.2.2.1 f k h B).1) .zero (fun _ _ _ _ => .add) (fun _ _ x a => a.twist x)
    (fun B A r => (((H.transfers.2.2.2.1 f k h B).2 A).2 r).2) u B A r
  rw [(q.unique n ψ B b).1, degree h s σ] at d
  rw [← d]
  obtain ⟨φ, a⟩ := p.exist A
  exact ⟨A, r, u, ⟨φ, ind_of H c a b r⟩, fun χ x => ((p.unique _ φ A a).2.1 χ).2
    (((H.relations F).2.2 K).2 _ _ ψ ψ φ χ (((q.unique _ ψ B b).2.1 ψ).1 b) (ind_of H c a b r) x)⟩
end

theorem s_transfer : St_transfer := fun H P => by
  refine ⟨⟨⟨H.models.1, H.models.2.1⟩, fun f k _ _ F K _ _ _ _ _ h s σ c A B n ψ b => ?_⟩, fun x ε rec L F _ _ => ⟨fun K _ _ _ n u => ?_, fun n φ ψ a b e => ?_⟩⟩
  · obtain ⟨x, ε, rec, L⟩ : ∃ x ε rec, LocalCorrespondence.IsLocalLanglandsData x ε rec := H.xt.1.2.2.1
    have p := P x ε rec L f F s
    have q := P x ε rec L k K σ
    refine ⟨fun φ a => ⟨fun r => ?_, res_of H c a b⟩, fun φ a => ⟨fun r => ?_, ind_of H c a b⟩⟩
    · obtain ⟨B', t, -, -, u⟩ := res_has H c p q a
      exact (q.unique n ψ B b).2.2.1 B' (u ψ r) ▸ t
    · obtain ⟨A', t, -, -, u⟩ := ind_has H c p q b
      exact (p.unique _ φ A a).2.2.1 A' (u φ r) ▸ t
  · obtain ⟨f, k, _, _, h, s, σ, c⟩ := H.models.2.1 F K
    have p := P x ε rec L f F s
    have q := P x ε rec L k K σ
    refine ⟨fun φ i => ?_, fun ψ i => ?_⟩
    · obtain ⟨A, a, y⟩ := ((p.isobaric n φ).1 u).2.1 i
      obtain ⟨B, -, z, e, t⟩ := res_has H c p q a
      exact ⟨e, fun ψ r => ((q.isobaric n ψ).1 u).2.2 ⟨B, t ψ r, z u y⟩⟩
    · obtain ⟨B, b, y⟩ := ((q.isobaric n ψ).1 u).2.1 i
      obtain ⟨A, -, z, e, t⟩ := ind_has H c p q b
      exact ⟨e, fun φ r => ((p.isobaric _ φ).1 u).2.2 ⟨A, t φ r, z u y⟩⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := H.models.1 F
    have p := P x ε rec L k F σ
    obtain ⟨A, a⟩ := (p.isobaric n φ).2.1.1 a
    obtain ⟨B, b⟩ := (p.isobaric n ψ).2.1.1 b
    obtain rfl : A = B := by
      refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B ?_
      filter_upwards [Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae B, (plE σ).symm.injective.tendsto_cofinite.eventually e] with v x y i
      obtain ⟨w, rfl⟩ := (plE σ).surjective v
      rw [Equiv.symm_apply_apply] at i
      have := ((H.auxiliaryHypotheses₂.df.ex k F σ w n).2 _).2 _ (((((H.auxiliaryHypotheses₂.df.ex k F σ w n).2 _).2 _ (a.1 w)).2.2 _).2 i)
      exact x.2.symm.trans ((congrArg SymmetricPowerDeduction.Loc.sat (this.2.1 _ (b.1 w))).trans y.2)
    exact ((p.unique n φ A a).2.1 ψ).1 b

end MainClauses.ArithmeticGeometry.Model
