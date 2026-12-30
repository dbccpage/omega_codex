import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.TensorMotives.ExamplesCohomology
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnion

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (spectrumMap₂ bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W totalPushPull pullTotal integral one

namespace Example

open Category (variety_bar)

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {W X Y : Variety k}

theorem point [IsIso X.f] (hd : X.d = 0) (v : Place E) : X.integral v (X.one v) = 1 ∧ ∀ x, x = X.integral v x • X.one v :=
  form_line (PadicAlgCl v.ℓ) (top_one (Y := X.bar) v.h (variety_bar X) hd) (eq_top (Y := X.bar) v.h (variety_bar X) hd)

theorem scalar [CharZero E] [IsIso X.f] (hd : X.d = 0) (u : Fam E X X) (hu : Alg 0 u) : ∃ a : E, ∀ v, u v = v.j a • .id := by
  obtain ⟨p, hp⟩ := hu
  choose r hr using fun c : Roof X X 0 => exists_totalPushPull_eq_smul_id (Y := X.bar) (variety_bar X) hd (bcMap _ c.a c.ha) (bcMap _ c.b c.hb) (EtaleCohomologyTheory.Van.bcMap_snd _ _ _)
    (((st_sheets k c.e c.Z).2 c.g c.pure).2.2.2 _ _) (Category.degree c)
  exact ⟨p.sum fun c a => a * r c, fun v => (hp v).trans (sum_scalar v.j (u := fun c : Roof X X 0 => c.act v.h) (fun c => hr c v.ℓ v.h) p)⟩

theorem range_bcMap (a : X ⟶ W) : Set.range (bcMap (algebraMap k Qb) a.1 a.2) = pullback.fst W.f (spectrumMap₂ (algebraMap k Qb)) ⁻¹' Set.range a.1 := by
  have s := UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap k Qb) a.1 a.2
  rw [← Scheme.Pullback.range_snd, ← s.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, s.isoPullback.hom.surjective.range_comp]

theorem parts (a : X ⟶ W) (b : Y ⟶ W) (u : Variety.IsUnion a b) (v : Place E) : Function.Bijective ((Variety.pull a v).prod (Variety.pull b v)) ∧
    ∀ x, W.integral v x = X.integral v (Variety.pull a v x) + Y.integral v (Variety.pull b v x) := by
  obtain ⟨ha, hb, c, da, db⟩ := u
  have : IsOpenImmersion (bcMap (algebraMap k Qb) a.1 a.2) := MorphismProperty.of_isPullback (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback a.1 a.2) ha
  have : IsOpenImmersion (bcMap (algebraMap k Qb) b.1 b.2) := MorphismProperty.of_isPullback (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback b.1 b.2) hb
  replace c : IsCompl (Set.range (bcMap (algebraMap k Qb) a.1 a.2)) (Set.range (bcMap (algebraMap k Qb) b.1 b.2)) := by
    rw [range_bcMap, range_bcMap, ← c.compl_eq]
    exact isCompl_compl
  have hw := variety_bar W
  exact form_parts (PadicAlgCl v.ℓ) (total_self (W := W.bar) hw c) (total_ne (W := W.bar) hw c) (total_ne (W := W.bar) hw c.symm) (total_self (W := W.bar) hw c.symm)
    (total_sum (W := W.bar) hw c) (top_tr (W := W.bar) v.h hw c (EtaleCohomologyTheory.Van.bcMap_snd _ _ _) (variety_bar X) da)
    (top_tr (W := W.bar) v.h hw c.symm (EtaleCohomologyTheory.Van.bcMap_snd _ _ _) (variety_bar Y) db)

theorem line (γ : Space Qb 1 ≅ X.bar) (v : Place E) : Module.finrank (PadicAlgCl v.ℓ) (X.Coh v) = 2 :=
  (Module.finrank_baseChange (R := PadicAlgCl v.ℓ) (S := ℚ_[v.ℓ]) (M' := Total v.ℓ X.bar)).trans (finrank_line v.h γ)

end Example

theorem examples (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E] : Examples k E where
  point := by
    obtain ⟨p, hp⟩ := Example.exists_point k 0
    exact ⟨⟨_, 𝟙 _, 0, inferInstance, 0, p, isClosedImmersion_of_comp_eq_id _ _ hp, hp⟩, IsIso.id _, rfl⟩
  scalars _ _ hd := ⟨Example.point hd, Example.scalar hd⟩
  union X Y e := ⟨⟨_, _, Y.d, (Proper.union k Y.d).2 X.f Y.f (e ▸ X.variety) Y.variety⟩, ⟨coprod.inl, coprod.inl_desc _ _⟩, ⟨coprod.inr, coprod.inr_desc _ _⟩,
    inferInstanceAs (IsOpenImmersion coprod.inl), inferInstanceAs (IsOpenImmersion coprod.inr), isCompl_range_inl_inr _ _, e, rfl⟩
  parts := Example.parts
  line := ⟨Push.isVariety_space 1, Example.exists_point k 1, Example.line (Space.exists_isPullback (algebraMap k Qb) 1).choose_spec.1.isoPullback⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
