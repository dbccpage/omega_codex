import Gln.Results.Clauses.GaloisRepresentations.LGroup.Representations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Qb Gal)

section
variable {ι : Type} {τ τ' : ι → Type} {n : ι → ℕ} (e : ∀ i, τ' i → τ i) {f : (∀ i, τ' i → GL (Fin (n i)) ℂ) → ℂ}

theorem hol_reindex [Finite ι] [∀ i, Finite (τ i)] [∀ i, Finite (τ' i)]
    (h : ∃ φ : (∀ i, τ' i → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : ∀ i, τ' i → GL (Fin (n i)) ℂ, DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ f a = φ fun i t => (a i t).val) :
    ∃ φ : (∀ i, τ i → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : ∀ i, τ i → GL (Fin (n i)) ℂ,
      DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ (f fun i t => a i (e i t)) = φ fun i t => (a i t).val := by
  let _ := Fintype.ofFinite ι
  let _ := fun i => Fintype.ofFinite (τ i)
  let _ := fun i => Fintype.ofFinite (τ' i)
  obtain ⟨φ, h⟩ := h
  exact ⟨fun M => φ fun i t => M i (e i t), fun a => ⟨DifferentiableAt.comp (g := φ) (f := fun (M : ∀ i, τ i → Fin (n i) → Fin (n i) → ℂ) i t => M i (e i t)) _
    (h fun i t => a i (e i t)).1 (by fun_prop), (h _).2⟩⟩

theorem alg_reindex (h : f ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ∀ i, τ' i → GL (Fin (n i)) ℂ => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}) :
    (fun a : ∀ i, τ i → GL (Fin (n i)) ℂ => f fun i t => a i (e i t)) ∈
      Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ∀ i, τ i → GL (Fin (n i)) ℂ => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c} := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, t, b, c, rfl | rfl⟩ := hx
    exacts [Algebra.subset_adjoin ⟨i, e i t, b, c, .inl rfl⟩, Algebra.subset_adjoin ⟨i, e i t, b, c, .inr rfl⟩]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem continuous_reindex {X : ι → Type} [∀ i, TopologicalSpace (X i)] : Continuous fun (a : ∀ i, τ i → X i) i t => a i (e i t) :=
  continuous_pi fun i => continuous_pi fun t => (continuous_apply (e i t)).comp (continuous_apply i)
end

theorem ite_eq_ite' {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {x x' y : ℂ} (e : x = x') : ite p x y = ite q x' y := if_congr h e rfl

theorem sign_eq {p q : Prop} {_ : Decidable p} {_ : Decidable q} {ε : ℤˣ} (h : ε = 1 ∨ (p ↔ q)) : ite p 1 ((ε : ℤ) : ℂ) = ite q 1 ((ε : ℤ) : ℂ) := by
  rcases h with rfl | h
  · simp
  · exact if_congr h rfl rfl

theorem fix_iff_of_two {k K : Fld} [NumberField k] (h : k ≤ K) (two : k.relfinrank K = 2) (g : Gal k) : (∀ t : LocalLanglandsTheory.Emb k K, g • t = t) ↔ g.1 ∈ Gal K := by
  refine ⟨fun f => (LGroupGaloisRepresentations.LGroupRepresentations.smul_one_iff g).1 (f _), fun m t => ?_⟩
  have x := (LGroupGaloisRepresentations.LGroupRepresentations.smul_one_iff (K := K) g).2 m
  by_cases c : t = (1 : Gal k)
  · exact c ▸ x
  · exact ((Nat.card_eq_two_iff' _).1 ((LGroupGaloisRepresentations.LGroupRepresentations.index_eq h).trans two)).unique (fun e => c (smul_left_cancel g (e.trans x.symm))) c

theorem exists_model {L : Type} [Field L] [NumberField L] (f : L →+* Qb) : ∃ (K : Fld) (_ : NumberField K) (τ : K ≃+* L), ∀ y : K, f (τ y) = y :=
  let e := (f.toRatAlgHom.equivFieldRange).toRingEquiv
  ⟨_, .of_ringEquiv L _ e, e.symm, fun y => congrArg Subtype.val (e.apply_symm_apply y)⟩

theorem nonempty_algHom (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Module.Finite K L] [IsAlgClosed M] : Nonempty (L →ₐ[K] M) := ⟨IsAlgClosed.lift⟩

end SectionsAndComplements.Close.FunctorialLifts
