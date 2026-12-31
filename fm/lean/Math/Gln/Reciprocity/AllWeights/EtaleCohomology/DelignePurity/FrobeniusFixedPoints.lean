import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace FrobeniusFixedPoints₂

open Polynomial in
theorem mem_range {K κ : Type} [Field K] [Finite K] [Field κ] (j : K →+* κ) {a : κ} (h : a ^ Nat.card K = a) : a ∈ j.range := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  have one : 1 < Fintype.card K := Fintype.one_lt_card
  have split : (Polynomial.X ^ Fintype.card K - Polynomial.X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K one]
    rfl
  refine split.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K one) ?_
  simp [h]

theorem exists_frobenius {K κ : Type} [Field K] [Finite K] [Field κ] (j : K →+* κ) :
    ∃ σ : κ →+* κ, (∀ a, σ a = a ^ Nat.card K) ∧ σ.comp j = j := by
  have := Fintype.ofFinite K
  letI := j.toAlgebra
  refine ⟨(FiniteField.frobeniusAlgHom K κ).toRingHom, fun a => ?_, (FiniteField.frobeniusAlgHom K κ).comp_algebraMap⟩
  rw [Nat.card_eq_fintype_card]
  rfl

theorem exists_factor {K κ A : Type} [Field K] [Field κ] [CommRing A] (j : K →+* κ) (α : A →+* κ) (h : ∀ a, α a ∈ j.range) :
    ∃ β : A →+* K, j.comp β = α := by
  choose b hb using h
  refine ⟨⟨⟨⟨b, ?_⟩, fun x y => ?_⟩, ?_, fun x y => ?_⟩, RingHom.ext hb⟩ <;> apply j.injective <;> simp [hb]

end FrobeniusFixedPoints₂

variable {R R' K : Type} [CommRing R] [CommRing R'] [Field K] {X X' : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}

theorem card_points_baseChange {ψ : R →+* R'} {f' : X' ⟶ Spec (.of R')} {p : X' ⟶ X}
    (square : IsPullback p f' f (Spec.map (CommRingCat.ofHom ψ))) (ρ : R' →+* K) :
    Nat.card (Points f' ρ) = Nat.card (Points f (ρ.comp ψ)) := by
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1 ≫ p, ?_⟩) ⟨fun x y h => ?_, fun y => ?_⟩)
  · rw [Category.assoc, square.w, ← Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · exact Subtype.ext (square.hom_ext (congrArg Subtype.val h) (x.2.trans y.2.symm))
  · refine ⟨⟨square.lift y.1 (Spec.map (CommRingCat.ofHom ρ)) ?_, square.lift_snd _ _ _⟩, Subtype.ext (square.lift_fst _ _ _)⟩
    rw [y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem card_fixed [Finite K] {κ : Type} [Field κ] (ρ : R →+* K) (j : K →+* κ) :
    Nat.card {x : Points f (j.comp ρ) // ∃ σ : κ →+* κ, (∀ a, σ a = a ^ Nat.card K) ∧ x.1 = Spec.map (CommRingCat.ofHom σ) ≫ x.1} =
      Nat.card (Points f ρ) := by
  obtain ⟨σ, hσ, fix⟩ := FrobeniusFixedPoints₂.exists_frobenius j
  have epi : Epi (Spec.map (CommRingCat.ofHom j)) := Flat.epi_of_flat_of_surjective _
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun y : Points f ρ => ⟨⟨Spec.map (CommRingCat.ofHom j) ≫ y.1, ?_⟩, σ, hσ, ?_⟩)
    ⟨fun x y h => ?_, fun x => ?_⟩)
  · rw [Category.assoc, y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · change Spec.map _ ≫ y.1 = Spec.map _ ≫ Spec.map _ ≫ y.1
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · exact Subtype.ext ((cancel_epi _).mp (congrArg (fun z => z.1.1) h))
  · obtain ⟨⟨x, base⟩, τ, hτ, hx⟩ := x
    obtain ⟨⟨z, α⟩, rfl⟩ := (Scheme.SpecToEquivOfField κ X).symm.surjective x
    change Spec.map α ≫ X.fromSpecResidueField z = Spec.map _ ≫ Spec.map α ≫ X.fromSpecResidueField z at hx
    change (Spec.map α ≫ X.fromSpecResidueField z) ≫ f = _ at base
    rw [← Category.assoc, cancel_mono, ← Spec.map_comp, Spec.map_inj] at hx
    obtain ⟨β, hβ⟩ := FrobeniusFixedPoints₂.exists_factor j α.hom fun a =>
      FrobeniusFixedPoints₂.mem_range j ((hτ _).symm.trans (congrArg (fun t => t.hom a) hx).symm)
    have e : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom β) ≫ X.fromSpecResidueField z =
        Spec.map α ≫ X.fromSpecResidueField z := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ]
      rfl
    refine ⟨⟨Spec.map (CommRingCat.ofHom β) ≫ X.fromSpecResidueField z, ?_⟩, Subtype.ext (Subtype.ext e)⟩
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom j)), ← Category.assoc, e, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem ZetaRiemann.exists_weilNumbers (zeta : ZetaRiemann) [Finite K] (h : IsVariety d f) (res : R →+* K) :
    ∃ A, AreWeilNumbers d f res A := by
  have square := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom res))
  have h' := h.baseChange square
  have := h'.isProper
  have := h'.1
  obtain ⟨A, hA⟩ := zeta K _ (pullback.snd f (Spec.map (CommRingCat.ofHom res))) d
  refine ⟨A, hA.norm, hA.integral, hA.above, fun n K' _ e card => ?_⟩
  rw [← card_points_baseChange square e]
  exact hA.counts n K' e card

variable (K) in
theorem exists_extension [Finite K] {n : ℕ} (pos : 0 < n) :
    ∃ (K' : Type) (_ : Field K') (_ : K →+* K'), Nat.card K' = Nat.card K ^ n := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero n := ⟨pos.ne'⟩
  exact ⟨FiniteField.Extension K p n, inferInstance, algebraMap _ _, FiniteField.natCard_extension K p n⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
