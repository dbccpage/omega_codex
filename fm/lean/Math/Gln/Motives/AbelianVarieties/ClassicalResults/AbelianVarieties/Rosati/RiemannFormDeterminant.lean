import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormDeterminant
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FiniteSubgroups
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.FiniteSubgroupRank
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj Matrix GoodReductionJacobian MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.WeilPairingPoints

theorem schemeRank_eq_card (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (A : AbelianVariety k) (G : Scheme.{0})
    (κ : G ⟶ A.X.left) (hκ : IsSubgroupScheme A κ) (hfin : IsFinite (κ ≫ A.X.hom)) :
    schemeRank A κ = Nat.card {x : A.Pt // ∃ t, t ≫ κ = x.left} := by
  obtain ⟨M, -⟩ := (subgroup_law k A).1 G κ hκ
  have := RelativeGroupLaw.smooth_of_charZero k _ M
  have := isReduced_of_smooth_of_field (κ ≫ A.X.hom)
  obtain ⟨R, _, _, _, _, y, i, -, hi, -, -, h⟩ := rank_local k A G κ hκ hfin
  have : IsReduced (Spec (.of R)) := isReduced_of_isOpenImmersion i
  have : _root_.IsReduced R := (affine_isReduced_iff (.of R)).1 this
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have : IsDomain R := (IsArtinianRing.isField_of_isReduced_of_isLocalRing R).isDomain
  have e := (LinearEquiv.ofBijective (Algebra.linearMap k R)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R))).finrank_eq
  rw [h, ← e, Module.finrank_self, Nat.mul_one]

theorem formSize : StFormSize := by
  intro k _ _ _ A ℓ n _ S ζ 𝓜 Ψ hζ h𝓜 h
  have hℓ : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨hpos, G, κ, hκ, hfin, hrank, hK⟩ := theta_kernel k A 𝓜 h𝓜
  have he := schemeRank_eq_card k A G κ hκ hfin
  have hf : Finite {x : A.Pt // ∃ t, t ≫ κ = x.left} :=
    Nat.finite_of_card_ne_zero (by rw [← he, hrank]; exact (pow_pos hpos 2).ne')
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  have hset : ∀ y : A.Pt, ((∃ t, t ≫ κ = y.left) ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1) ↔
      ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(Ψ *ᵥ x) i‖ ≤ 1 := fun y => by
    constructor
    · rintro ⟨hy, m, hm⟩
      obtain ⟨b, hb, rfl⟩ := exists_of_torsion S hm
      exact ⟨_, rfl, (mem_kernel_iff hℓ hζ h𝓜.1 h m b hb).1 ((hK _).1 hy)⟩
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨m, hm⟩ := (S.range _).1 ⟨.ofAdd x, rfl⟩
      refine ⟨(hK _).2 ?_, m, hm⟩
      have hb := (S.ker _).1 ((p_pow S x m).symm.trans hm)
      have := mem_kernel_iff hℓ hζ h𝓜.1 h m _ hb
      rw [inv_smul_smul₀ (ell_pow_ne m)] at this
      exact this.2 hx
  have E := Equiv.subtypeEquivRight hset
  have hf' : Finite {y : A.Pt // (∃ t, t ≫ κ = y.left) ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1} :=
    Finite.of_injective (fun y => (⟨y.1, y.2.1⟩ : {x : A.Pt // ∃ t, t ≫ κ = x.left})) fun _ _ h =>
      Subtype.ext (congrArg (fun z : {x : A.Pt // ∃ t, t ≫ κ = x.left} => z.1) h)
  obtain ⟨k₁, k₂⟩ := kernel_size ℓ n A.Pt S Ψ h.1
  have hdet := k₁.1 (Finite.of_equiv _ E)
  refine ⟨hdet, ?_⟩
  rw [← k₂ hdet, ← Nat.cast_pow, ← hrank, he,
    card_primary (ℓ := ℓ) (fun a b => mul_comm a b) (fun x : A.Pt => ∃ t, t ≫ κ = x.left) (hκ.2 _).1 (hκ.2 _).2]
  exact congrArg (fun N : ℕ => ‖(N : ℚ_[ℓ])‖) (Nat.card_congr E)

end AbelianMotives.ClassicalResults₂.Rosati
