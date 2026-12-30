import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.Duality.PairingCompatibility
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Pair

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} {X Y : Scheme.{0}} (p : X ⟶ Y) (γ : G → (X ⟶ X)) (hγ : ∀ g, γ g ≫ p = p)

variable (ℓ) in
def act : Act ℓ (Sh ℤ_[ℓ] Y) (Sh ℤ_[ℓ] X) G where
  p := ⟨pb _ p, inferInstance, inferInstance, inferInstance⟩
  σ g := ⟨pb _ (γ g), inferInstance, inferInstance, inferInstance⟩
  lin g := inferInstanceAs ((pb _ (γ g)).Linear _)
  e g := pbComp _ _ _ _ (hγ g)

variable (S : Sh ℤ_[ℓ] Y ⥤ Sh ℤ_[ℓ] Y) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

theorem quo (n : ℕ) : IsQuo (ℓ ^ n) ((pb _ p).map (S.map ((cst _ Y).map (q ℓ n)))) := IsQuo.map (cst _ Y ⋙ S ⋙ pb _ p) q_exact.choose_spec

theorem pairing (ext : St_Ext) {d i j : ℕ} (T : TrFam ℓ d) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} (hf : UnitarySimilitudeShimura.SP d f) (χ : G → ℤ_[ℓ])
    (hχ : ∀ g n x, χ g • T.t f n (ConstantSheafCohomology.pull (γ g) _ _ x) = T.t f n x) (h : j + i = 2 * d) :
    ∃ b, ((act ℓ p γ hγ).ext (S.obj (one _ Y)) (constantZModSheaves ℓ Y) i).IsPairing ((act ℓ p γ hγ).ext (one _ Y) (constantZModSheaves ℓ Y ⋙ S) j) χ b ∧ ∀ n, Bijective (b n) := by
  choose E hE using fun n => exists_lift (quo p S n) (kill' (Rel.cp p (Zn ℓ n))) i
  refine ⟨fun n => pair T f (Rel.cp p _) (Rel.cp p _) h ∘ₗ E n, ⟨(ext _).lawful .., (ext _).lawful .., fun {n m} r x y => ?_, fun g n x y => ?_⟩,
    fun n => pair_bij T _ _ hf (quo p S n) h _ (hE n)⟩
  · refine pair_red T _ _ _ hf (quo p S n) h r ((pb _ p).map (S.map ((cst _ Y).map (Zn.r r)))) ((pb _ p).map ((cst _ Y).map (Zn.r r)))
      (Rel.cp_hom_naturality p _).symm (hE n x).1 (hE m _).1 (hE n x).2 ?_ (hE m _).2 y
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, q_r]
  · refine (congrArg (χ g • ·) (pair_pull T _ _ (quo p S n) h (γ g) (Rel.pullbackCompIsoApp (hγ g) _) (Rel.pullbackCompIsoApp (hγ g) _) (Rel.pullbackCompIsoApp (hγ g) _) (Rel.pullbackCompIsoApp (hγ g) _) ?_
      (Rel.pullbackCompIsoApp_cp (hγ g) _).symm (Rel.pullbackCompIsoApp_cp (hγ g) _).symm (hE n x).1 (hE n _).1 (hE n x).2 (hE n _).2 y)).trans (hχ g n _)
    rw [Iso.comp_inv_eq, Category.assoc, ← Rel.pc_nat, Iso.inv_hom_id_assoc]

end

theorem dual (ext : St_Ext) (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] (Y : Variety k) (S : Sh ℤ_[ℓ] Y.Y ⥤ Sh ℤ_[ℓ] Y.Y) [S.Additive]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S] : IsDual Y.g ℓ Y.d S := by
  obtain ⟨T⟩ := TrFam.nonempty ℓ Y.d
  have hf := sp_pullback_snd_spm Y.variety.sp (algebraMap k CharactersWithLocalConditions.Qb)
  refine ⟨fun i j h => pairing _ (gal Y.g) (gal_fst Y.g) S ext T hf _ (fun g => T.gal _ hf (g.restrictScalars ℚ) _ ?_) ((add_comm j i).trans h),
    fun i n h => ext_zero T (Rel.cp _ _) hf (quo _ S n) h⟩
  have e : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes
  rw [show gal Y.g g = _ from ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along e]
  exact ReciprocityAllWeights.EtaleCohomologyOfVarieties.isPullback_along e

end Pair

theorem pairRes : OpenClosedFunctorLaws → St_Ext → St_PairRes := fun s ext k ℓ _ Y _ c _ =>
  have := ((s ℤ_[ℓ]).push c).1
  Pair.dual ext k ℓ Y _

theorem pairSub : OpenClosedFunctorLaws → St_Ext → St_PairSub := fun _ ext k ℓ _ Y _ => Pair.dual ext k ℓ Y _

end MainClauses.ArithmeticGeometry.Mixed
