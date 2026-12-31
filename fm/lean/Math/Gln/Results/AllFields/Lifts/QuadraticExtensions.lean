import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main

set_option autoImplicit false

open scoped Classical

namespace SectionsAndComplements.Close.FunctorialLifts.Quadratic
open MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)

theorem sum_units {M : Type} [AddCommMonoid M] [Fintype ℤˣ] (f : ℤˣ → M) : ∑ e, f e = f 1 + f (-1) :=
  Fintype.sum_eq_add 1 (-1) (by decide) fun c h => absurd (Int.units_eq_one_or c) (not_or.2 h)

theorem mul_eq_one {F K : Type} [Field F] [Field K] [Algebra F K] (d : Module.finrank F K = 2) {a b : K ≃ₐ[F] K} (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
  have := Module.finite_of_finrank_eq_succ d
  by_contra c
  exact (AlgEquiv.card_le.trans_eq d).not_gt (Fintype.two_lt_card_iff.2 ⟨1, a⁻¹, b, (inv_ne_one.2 ha).symm, hb.symm, fun e => c (mul_eq_one_iff_inv_eq.2 e)⟩)

variable {f k : Fld} [NumberField f] [NumberField k] (h : f ≤ k) (d : f.relfinrank k = 2)
include h d

omit [NumberField k] in
theorem exists_generator : ∃ s ∈ Gal f, s ∉ Gal k := by
  by_contra c
  have e : (Gal k).subgroupOf (Gal f) = ⊤ := eq_top_iff.2 fun g _ => by_contra fun j => c ⟨g, g.2, j⟩
  exact absurd ((Subgroup.index_eq_one.2 e).symm.trans ((LGroupGaloisRepresentations.LGroupRepresentations.index_eq h).trans d)) (by decide)

theorem cyclic {s : CharactersWithLocalConditions.G} (m : s ∈ Gal f) (n : s ∉ Gal k) : ∃ θ η, AutomorphicRepresentationsGL.CycExt f k 2 s θ η := by
  have i (a b : Gal f) : (a : CharactersWithLocalConditions.G) * b ∈ Gal k ↔ ((a : CharactersWithLocalConditions.G) ∈ Gal k ↔ (b : CharactersWithLocalConditions.G) ∈ Gal k) :=
    Subgroup.mul_mem_iff_of_index_two ((LGroupGaloisRepresentations.LGroupRepresentations.index_eq h).trans d) (a := a) (b := b)
  let ξ : Gal f →* Multiplicative (ZMod 2) := MonoidHom.mk' (fun g => if (g : CharactersWithLocalConditions.G) ∈ Gal k then 1 else .ofAdd 1) fun a b => by
    by_cases x : (a : CharactersWithLocalConditions.G) ∈ Gal k <;> by_cases y : (b : CharactersWithLocalConditions.G) ∈ Gal k
    · rw [if_pos x, if_pos y, mul_one]
      exact if_pos ((i a b).2 (iff_of_true x y))
    · rw [if_pos x, if_neg y, one_mul]
      exact if_neg fun z => y (((i a b).1 z).1 x)
    · rw [if_neg x, if_pos y, mul_one]
      exact if_neg fun z => x (((i a b).1 z).2 y)
    · rw [if_neg x, if_neg y]
      exact (if_pos ((i a b).2 (iff_of_false x y))).trans (by decide)
  have ker (g : Gal f) : ξ g = 1 ↔ (g : CharactersWithLocalConditions.G) ∈ Gal k :=
    ⟨fun e => by_contra fun j => absurd ((if_neg j).symm.trans e : Multiplicative.ofAdd (1 : ZMod 2) = 1) (by decide), fun j => if_pos j⟩
  have val : ξ ⟨s, m⟩ = .ofAdd 1 := if_neg n
  have onto : Function.Surjective ξ := fun y =>
    ((by decide : ∀ y : Multiplicative (ZMod 2), 1 = y ∨ .ofAdd 1 = y) y).elim (fun e => ⟨1, (map_one ξ).trans e⟩) fun e => ⟨_, val.trans e⟩
  obtain ⟨t, θ, η, C⟩ := (transfers_holds.2.2.2.2.2.2.2.2.2.2.2.1 f k h).2 2 ξ onto ker
  refine ⟨θ, η, h, m, fun a => (C.res a).trans ?_, ⟨ξ, ker, val⟩, C.eta⟩
  have j := (i ⟨t, C.mem⟩⁻¹ ⟨s, m⟩).2 (iff_of_false (fun j => (LGroupGaloisRepresentations.Quadratic.index C).1 (inv_mem_iff.1 j)) n)
  exact (congrArg t ((IntermediateField.mem_fixingSubgroup_iff _ _).1 j a a.2).symm).trans (t.apply_symm_apply _)

omit h d in
theorem inverse {F K : Type} [Field F] [Field K] [Algebra F K] (d : Module.finrank F K = 2) {s t η} (C : AutomorphicRepresentationsGL.CycExt f k 2 s t η) {σ : f ≃+* F} {σ' : k ≃+* K}
    (c : ∀ a, σ' (AutomorphicRepresentationsGL.incl C.le a) = algebraMap F K (σ a)) {θ : K ≃ₐ[F] K} (ne : θ ≠ 1) (y : k) : θ (σ' (t y)) = σ' y := by
  let b : K ≃ₐ[F] K := AlgEquiv.ofRingEquiv (f := σ'.symm.trans (t.trans σ')) fun x => by
    obtain ⟨a, rfl⟩ := σ.surjective x
    rw [← c]
    exact congrArg σ' ((congrArg t (σ'.symm_apply_apply _)).trans (Subtype.ext ((C.res _).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 C.mem a a.2))))
  have e (y : k) : b (σ' y) = σ' (t y) := congrArg (fun z => σ' (t z)) (σ'.symm_apply_apply y)
  have hb : b ≠ 1 := fun z => (LGroupGaloisRepresentations.Quadratic.index C).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x j =>
    (C.res ⟨x, j⟩).symm.trans (congrArg Subtype.val (σ'.injective ((e ⟨x, j⟩).symm.trans (congrArg (fun g : K ≃ₐ[F] K => g (σ' ⟨x, j⟩)) z)))))
  exact (congrArg θ (e y).symm).trans (congrArg (fun g : K ≃ₐ[F] K => g (σ' y)) (mul_eq_one d ne hb))

end SectionsAndComplements.Close.FunctorialLifts.Quadratic
