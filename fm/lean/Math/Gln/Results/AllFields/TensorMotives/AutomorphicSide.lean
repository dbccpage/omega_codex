import Gln.Results.AllFields.TensorMotives.AutomorphicWeightPart
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory Filter
open CharactersWithLocalConditions (Qb)
open AutomorphicTensorProduct (Isob satI)
open LocalLanglandsTheory (compatibilityPrerequisites_holds)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E]

namespace Auto

theorem χ_eq (v : Place E) (i : Qb ≃ₐ[k] AlgebraicClosure k) (n : ℤ) (g) : χ v (i.autCongr.symm g) ^ n = tateCharacter k v.ℓ n g := by
  rw [χ, ReciprocityAllWeights.LocalGlobalCompatibility.kappa, tateCharacter, ReciprocityAllWeights.LocalGlobalCompatibility.Twist.cyclotomic_congr v.ℓ i.toRingEquiv.toRingHom (g' := g.toRingEquiv) fun x => i.apply_symm_apply (g (i x)), inv_zpow']

variable [NumberField k]

theorem satI_twist (A : Isob k) (x : ℂ) : ∀ᶠ u in cofinite, satI (A.map (normTwist x)) u = (satI A u).map ((SymplecticTransfer.qv u : ℂ) ^ (-x) * ·) := by
  filter_upwards [BaseChangeAndInduction.ae_sph compatibilityPrerequisites_holds.inn.glob A, BaseChangeAndInduction.ae_sph compatibilityPrerequisites_holds.inn.glob (A.map (normTwist x))] with u s s'
  rw [satI, satI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π mem => AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 _ (s π mem) (s' _ (Multiset.mem_map_of_mem _ mem))

theorem satI_sum (S : Finset ℤ) (Y : ℤ → Isob k) (u) : satI (∑ a ∈ S, Y a) u = ∑ a ∈ S, satI (Y a) u :=
  map_sum (⟨⟨(satI · u), rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : Isob k →+ Multiset ℂ) Y S

end Auto

open Tensor.Auto

attribute [local irreducible] EtaleCohomologyTheory.W Motive.IsPart χ

variable [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [MonoidalCategory (Motive k E)]

theorem reciprocity [NumberField k] [NumberField E] (K : TensorMotiveProperties k E) [HasBinaryBiproducts (Motive k E)] (p : Parts (k := k) (E := E)) (τ : E →+* ℂ) :
    ∃! A, IsReciprocity (k := k) τ A := by
  obtain ⟨v, σ, s, ⟨i⟩⟩ := choices τ K
  obtain ⟨c, has, monic, finite, iso, sum, tensor, dual, twist⟩ := p v
  obtain ⟨Φ, frobenius⟩ := (ReciprocityAllWeights.GaloisAwayFromEll.eventually_exists_frobenius (F := k) (AlgebraicClosure k)).choice
  have satake {M w A} (h : Serves M w τ A) : ∀ᶠ u in cofinite, satI A u = (c M w (i.autCongr.symm (Φ u)⁻¹)).roots.map σ.toRingHom := by
    obtain ⟨n, U, D, t, -, h⟩ := h
    obtain ⟨⟨R, part⟩, side⟩ := h v
    filter_upwards [(side i σ R s part).satake, frobenius] with u ⟨_, e⟩ ⟨𝔓, max, lies, acts⟩
    rw [← e 𝔓 max lies _ acts, ← has M w n R part, (IsAlgClosed.splits _).roots_map]
    rfl
  choose A serves using fun M w => serves M w τ K
  have one {M w B} (h : ∀ᶠ u in cofinite, satI B u = (c M w (i.autCongr.symm (Φ u)⁻¹)).roots.map σ.toRingHom) : A M w = B :=
    AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k _ _ (((satake (serves M w)).and h).mono fun _ e => e.1.trans e.2.symm)
  have zero {M w} (h : w ∉ (finite M).toFinset) : c M w = 1 := not_not.1 (mt (finite M).mem_toFinset.2 h)
  have zero' {M w} (h : c M w = 1) : A M w = 0 := one (.of_forall fun u => by rw [h, Pi.one_apply, Polynomial.roots_one]; rfl)
  refine ⟨A, ⟨fun M => (finite M).subset fun w => mt zero', serves, fun e => funext fun w => one (iso _ _ ⟨e⟩ ▸ satake (serves _ w)), fun M N => funext fun w => one ?_,
    fun M N => ?_, fun M N _ w => one ?_, fun M n w => one ?_⟩, fun B h => funext₂ fun M w => (one (satake (h.part M w))).symm⟩
  · filter_upwards [satake (serves M w), satake (serves N w)] with u a b
    rw [sum, Pi.mul_apply, Pi.mul_apply, Polynomial.roots_mul ((monic ..).mul (monic ..)).ne_zero, Multiset.map_add, ← a, ← b]
    exact Multiset.add_bind ..
  · choose Y product using fun a b => ((exactOperations.2.2.2.1 k (A M a)).1 (A N b)).1.exists
    refine ⟨Y, product, fun w => one ?_⟩
    have vanish (a) (h : a ∉ (finite M).toFinset) : Y a (w - a) = 0 :=
      AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k _ _ ((product a (w - a)).weak.mono fun u e => e.trans (by rw [zero' (zero h)]; rfl))
    filter_upwards [(eventually_all_finset (finite M).toFinset).2 fun a _ =>
      (product a (w - a)).weak.and ((satake (serves M a)).and (satake (serves N (w - a))))] with u e
    rw [tensor, finsum_eq_sum_of_support_subset (s := (finite M).toFinset) _ (Function.support_subset_iff'.2 vanish),
      finsum_eq_sum_of_support_subset (s := (finite M).toFinset) _ (Function.support_subset_iff'.2 fun a h => by rw [zero h, Pi.one_apply, Polynomial.roots_one]; rfl),
      satI_sum, ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun a mem => ?_
    rw [(e a mem).1, (e a mem).2.1, (e a mem).2.2]
    simp only [AutomorphicTensorProduct.tens, Multiset.coe_mapAddMonoidHom, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, map_mul]
  · obtain ⟨n, _, _, _, -, h⟩ := serves M (-w)
    obtain ⟨R, part⟩ := (h v).1
    filter_upwards [satake (serves M (-w)), BaseChangeAndInduction.ae_dual compatibilityPrerequisites_holds.inn.glob (A M (-w))] with u a b
    rw [b, a, dual M N, ← has M _ n R part, ← has M _ n R part, map_inv R, DualFunctionalEquation.roots_inv (R (i.autCongr.symm (Φ u)⁻¹)).inv_mul, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => (map_inv₀ σ.toRingHom x).symm
  · filter_upwards [satake (serves M w), satI_twist (A M w) (-n), LFunctionPoles.tateCharacter_frobenius k v.ℓ n, frobenius] with u a b e ⟨𝔓, max, lies, acts⟩
    rw [b, a, twist, χ_eq, e 𝔓 max lies _ acts, ← LFunctionPoles.map_norm (σ := σ), Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => (map_mul σ.toRingHom _ x).symm

end MainClauses.ArithmeticGeometry.Chow.Tensor
