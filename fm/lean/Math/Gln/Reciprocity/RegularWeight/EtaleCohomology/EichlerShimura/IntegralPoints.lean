import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Unramifiedness
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace EichlerShimuraIwahori.GenericPointsProperModel
open NearbyCycles NearbyCycles.IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

omit [Trait O K] in
theorem gen_comp_genericStructureMap {A : IntegralModel₂ O K} (y : A.Pt) : y.gen ≫ A.fG = 𝟙 _ := A.sq.lift_snd _ _ _

theorem gen_surj [IsDomain O] [ValuationRing O] (A : IntegralModel₂ O K) [UniversallyClosed A.f] (x : UnitarySimilitudeShimura.Sp K ⟶ A.G) (hx : x ≫ A.fG = 𝟙 _) :
    ∃ y : A.Pt, y.gen = x := by
  have := (inferInstance : Trait O K).fr
  have hsq : CommSq (x ≫ A.g) (Spec.map (CommRingCat.ofHom (algebraMap O K))) A.f (𝟙 _) :=
    ⟨by rw [Category.assoc, A.sq.w, ← Category.assoc, hx, Category.id_comp, Category.comp_id]⟩
  let S : ValuativeCommSq A.f := { R := O, K := K, i₁ := x ≫ A.g, i₂ := 𝟙 _, commSq := hsq }
  have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.f := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  obtain ⟨⟨lf⟩⟩ := h.1 S
  refine ⟨⟨lf.l, lf.fac_right⟩, ?_⟩
  apply A.sq.hom_ext
  · change A.sq.lift _ _ _ ≫ A.g = _
    rw [A.sq.lift_fst]; exact lf.fac_left
  · change A.sq.lift _ _ _ ≫ A.fG = _
    rw [A.sq.lift_snd, hx]

theorem legs_comp_genericStructureMap {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) : γ.d₁ ≫ A'.fG = γ.C.fG ∧ γ.d₂ ≫ A.fG = γ.C.fG := by
  have := (inferInstance : Trait O K).op
  constructor
  · rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A'.sq.w, ← Category.assoc, γ.w₁, Category.assoc,
      γ.o₁, ← γ.C.sq.w]
  · rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, ← Category.assoc, γ.w₂, Category.assoc,
      γ.o₂, ← γ.C.sq.w]

theorem gen_map₁ {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (z : γ.C.Pt) : (z.map γ.c₁ γ.o₁).gen = z.gen ≫ γ.d₁ := by
  apply A'.sq.hom_ext
  · rw [Pt.gen, A'.sq.lift_fst, Category.assoc, γ.w₁, ← Category.assoc, Pt.gen, γ.C.sq.lift_fst, Category.assoc]; rfl
  · rw [Pt.gen, A'.sq.lift_snd, Category.assoc, (legs_comp_genericStructureMap γ).1, gen_comp_genericStructureMap]

theorem gen_map₂ {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (z : γ.C.Pt) : (z.map γ.c₂ γ.o₂).gen = z.gen ≫ γ.d₂ := by
  apply A.sq.hom_ext
  · rw [Pt.gen, A.sq.lift_fst, Category.assoc, γ.w₂, ← Category.assoc, Pt.gen, γ.C.sq.lift_fst, Category.assoc]; rfl
  · rw [Pt.gen, A.sq.lift_snd, Category.assoc, (legs_comp_genericStructureMap γ).2, gen_comp_genericStructureMap]
end EichlerShimuraIwahori.GenericPointsProperModel
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori.HeckeFibreCount
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.GenericPointsProperModel
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A)

theorem fib_finite (hC : Function.Injective (Pt.gen : γ.C.Pt → _)) (y : A.Pt) :
    Finite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := by
  have := (inferInstance : Trait O K).cl
  have hf := finite_geometric_fiber_of_isFinite γ.d₂ y.gen
  refine Finite.of_injective (fun z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} =>
    (⟨z.1.gen, by rw [← gen_map₂, z.2]⟩ : {x : UnitarySimilitudeShimura.Sp K ⟶ γ.C.G // x ≫ γ.d₂ = y.gen})) fun a b h => ?_
  exact Subtype.ext (hC (congrArg Subtype.val h))

theorem hecke_single_apply_eq_card (hC : Function.Injective (Pt.gen : γ.C.Pt → _)) (y : A.Pt) (y' : A'.Pt) :
    γ.hk (Finsupp.single y 1) y' = Nat.card {z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} // z.1.map γ.c₁ γ.o₁ = y'} := by
  have := fib_finite γ hC y
  have := Fintype.ofFinite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}
  rw [ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem cnt_eq [IsDomain O] [ValuationRing O] [UniversallyClosed γ.C.f] (hC : Function.Injective (Pt.gen : γ.C.Pt → _))
    (hA : Function.Injective (Pt.gen : A.Pt → _))
    (y : A.Pt) (x' : UnitarySimilitudeShimura.Sp K ⟶ A'.G) :
    Nat.card {c : UnitarySimilitudeShimura.Sp K ⟶ γ.C.G // c ≫ γ.d₁ = x' ∧ c ≫ γ.d₂ = y.gen} =
      Nat.card {z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} // (z.1.map γ.c₁ γ.o₁).gen = x'} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun z => ⟨z.1.1.gen, by rw [← gen_map₁, z.2], by rw [← gen_map₂, z.1.2]⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (hC (congrArg Subtype.val h))), fun c => ?_⟩)
  have hc : c.1 ≫ γ.C.fG = 𝟙 _ := by rw [← (legs_comp_genericStructureMap γ).2, ← Category.assoc, c.2.2, gen_comp_genericStructureMap]
  obtain ⟨z, hz⟩ := gen_surj γ.C c.1 hc
  exact ⟨⟨⟨z, hA (by rw [gen_map₂, hz, c.2.2])⟩, by rw [gen_map₁, hz, c.2.1]⟩, Subtype.ext hz⟩
end EichlerShimuraIwahori.HeckeFibreCount
end
end
