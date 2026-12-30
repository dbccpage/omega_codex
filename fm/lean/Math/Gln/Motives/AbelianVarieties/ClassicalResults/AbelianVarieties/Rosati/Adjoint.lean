import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.PoincareReducibility
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Retraction

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms

namespace Adjoint
variable {k : Type} [Field k] {ℓ n : ℕ} [Fact ℓ.Prime]

theorem eq_zero (D : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (h : ∀ b, Integral (D *ᵥ b)) : D = 0 := by
  ext i j
  by_contra hD
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] 1
  have := h (Pi.single j (c / D i j)) i
  rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mul_div_cancel₀ _ hD] at this
  exact absurd hc (not_lt.2 this)

theorem integral_zero : Integral (0 : Fin n → ℚ_[ℓ]) := fun _ => by simp

theorem exists_coord {C A : AbelianVariety k} (S : Coord ℓ n A.Pt) (q : C.X ⟶ A.X) [IsMonHom q] {y : C.Pt}
    (hy : ∃ m : ℕ, y ^ ℓ ^ m = 1) : ∃ a, y ≫ q = S.p (.ofAdd a) := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := (S.range (y ≫ q)).2 ⟨m, by rw [← MonObj.pow_comp, hm, MonObj.one_comp]⟩
  exact ⟨a.toAdd, ha.symm⟩

end Adjoint

open Adjoint in
theorem adjoint : StFormSize → StRadical → StTriple → StIsogeny → StAdjoint := by
  intro hs hr ht hi k _ _ _ A x 𝓛 hx h𝓛
  obtain ⟨P, p₁, p₂, p₃, 𝓝, h₁, h₂, h₃, hP, h𝓝, H⟩ := ht k A x 𝓛 hx h𝓛.1
  obtain ⟨C, j, N, hj, cj, hN, hK, hK'⟩ := hr k P 𝓝 h𝓝
  obtain ⟨s, m, hs', hm, hsq⟩ : ∃ (s : A.X ⟶ C.X) (m : ℕ), IsMonHom s ∧ 0 < m ∧ s ≫ j ≫ p₂ = 𝟙 A.X ^ m := by
    obtain ⟨g, hg, -⟩ := dimension k A
    obtain ⟨S⟩ : Nonempty (Coord 2 (2 * g) A.Pt) := coord_exists 2 _ _ (GaloisAveragedRetraction.mul_comm' A _) fun m =>
      count k _ _ A g _ hg (Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero))
    obtain ⟨⟨ζ, hζ⟩, hform⟩ := form k 2 (Nat.cast_ne_zero.2 two_ne_zero)
    obtain ⟨⟨Ψ, hΨ, -⟩, -⟩ := hform A _ S 𝓛 ζ h𝓛.1 hζ
    obtain ⟨F, hF⟩ := TateLatticeCoordinates.exists_induces S S (MonoidHom.mk' (fun y : A.Pt => y ≫ x) fun a b => MonObj.mul_comp a b x)
    have hd : Ψ.det ≠ 0 := (hs k A 2 _ S ζ 𝓛 Ψ hζ h𝓛 hΨ).1
    have H' := H 2 _ S ζ Ψ F hζ hΨ hF
    have h0 : (1 : A.Pt) = S.p (.ofAdd 0) := (map_one S.p).symm
    refine hi k C A (j ≫ p₂) 2 Nat.prime_two inferInstance ?_ ?_
    · have hZ : {y : A.Pt | ∃ a, S.p (.ofAdd a) = y ∧ ∀ i, ‖(Ψ *ᵥ a) i‖ ≤ 1}.Finite :=
        (kernel_size 2 _ _ S Ψ hΨ.1).1.2 hd
      refine Set.Finite.subset (((hZ.prod ((Set.finite_singleton (1 : A.Pt)).prod hZ)).preimage hP.1.injOn).preimage
        (f := fun y : C.Pt => y ≫ j) fun _ _ _ _ h => PoincareReducibility.cancel j cj h) ?_
      rintro y ⟨hy, hq⟩
      obtain ⟨a, ha⟩ := exists_coord S (j ≫ p₁) hy
      obtain ⟨c, hc⟩ := exists_coord S (j ≫ p₃) hy
      rw [← Category.assoc] at ha hc hq
      obtain ⟨i₁, -, i₃⟩ := (H' (y ≫ j) a 0 c ha (hq.trans h0) hc).1 (hK y)
      refine ⟨⟨a, ha.symm, i₁⟩, hq, c, hc.symm, fun i => ?_⟩
      simpa using i₃ i
    · intro z hz
      obtain ⟨w, hw⟩ := (S.range z).2 hz
      have hN' : (N : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      obtain ⟨b, hb⟩ : ∃ b, N • b = w.toAdd :=
        ⟨(N : ℚ_[2])⁻¹ • w.toAdd, by rw [← Nat.cast_smul_eq_nsmul ℚ_[2], smul_inv_smul₀ hN']⟩
      obtain ⟨t, e⟩ := hP.2 (S.p (.ofAdd 0), S.p (.ofAdd b), S.p (.ofAdd (Ψ⁻¹ *ᵥ (Fᵀ * Ψ) *ᵥ b)))
      obtain ⟨e₁, e'⟩ := Prod.mk.inj e
      obtain ⟨e₂, e₃⟩ := Prod.mk.inj e'
      obtain ⟨y, hy⟩ := hK' t ((H' t _ _ _ e₁ e₂ e₃).2 (by
        rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_mulVec _ Ψ, Matrix.mul_nonsing_inv _ hd.isUnit,
          Matrix.one_mulVec, sub_self]
        exact ⟨integral_zero, integral_zero, integral_zero⟩))
      refine ⟨y, ?_⟩
      rw [← Category.assoc, hy, MonObj.pow_comp, e₂, ← map_pow, ← ofAdd_nsmul, hb, ofAdd_toAdd, hw]
  refine ⟨s ≫ j ≫ p₃, m, inferInstance, hm, ?_⟩
  intro ℓ n _ S ζ Ψ F G hζ hΨ hF hG
  refine sub_eq_zero.1 (eq_zero _ fun b => ?_)
  obtain ⟨a, ha⟩ := exists_coord S (s ≫ j ≫ p₁) ((S.range (S.p (.ofAdd b))).1 ⟨_, rfl⟩)
  have h := ((H ℓ n S ζ Ψ F hζ hΨ hF ((S.p (.ofAdd b) ≫ s) ≫ j) a (m • b) (G *ᵥ b)
    (by rw [Category.assoc, Category.assoc, ha])
    (by rw [Category.assoc, Category.assoc, hsq, MonObj.comp_pow, Category.comp_id, ofAdd_nsmul, map_pow])
    (by rw [Category.assoc, Category.assoc]; exact (hG b).symm)).1 (hK _)).2.2
  rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec] at h

end AbelianMotives.ClassicalResults₂.Rosati
