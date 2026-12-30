import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PolarizationKernel
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PlacesAndUnits
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InvariantDerivations
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Inv RosatiCompatiblePullback Sp SymmetricPullback ofPolarisedAbelianScheme spm)
open AbS Cl
namespace ObjectDescent
open _root_.UnitaryShimuraModels.Obj
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A} {O : Type} [Ring O] [StarRing O] {ι : O →+* End X} {ι' : O →+* End X'}
end ObjectDescent
variable {k : Type} [Field k] [NumberField k]
theorem ObjectDescent.exists_polarisedObject_baseChange (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (D : Dat k) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (t : ℕ) (u : PObj D t T) : ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedBaseChange φ u' gA := by
  obtain ⟨X', gA, hb⟩ := bc T T' φ D.g u.X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have hr : LocallyIsomorphicOnBase X' (pb gA u.L) (pb gA u.L) := (Polarisation.LocIsoOnBase.equivalence _).refl _
  exact ⟨⟨X', e.comp u.i, pb gA u.L, invertible_pullback gA u.inv, Obj.kEq_of_isBC_of_lIso hb u.inv (invertible_pullback gA u.inv) hr u.ker,
    Obj.normalised_baseChange hS hb (fun b => he (u.i b)) _ u.inv u.nrm, Obj.ros_pb_of_isBC hR hb (fun b => he (u.i b)) u.inv u.ros⟩,
    gA, hb, fun b => he (u.i b), hr⟩
theorem ObjectDescent.exists_naiveModuliObject_baseChange (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bh : HomBaseChange) (D : Dat k) (i : Lev D) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (u : NaiveModuliObject i T) : ∃ (u' : NaiveModuliObject i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange φ u' gA := by
  obtain ⟨v, hv⟩ := PolarisedAbelianScheme.exists_isPullback φ u.u
  obtain ⟨gA, hg, hmul, hP, ⟨epol⟩⟩ := id hv
  have hb : IsBC φ u.X (ofPolarisedAbelianScheme v) gA := ⟨hg, fun t' x y => hmul t' x y⟩
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have h0 : Inv u.u.pol := u.u.pol_isInvertible
  have h1 : Inv v.pol := v.pol_isInvertible
  let eQ := AddEquiv.ofBijective (Obj.pu hb (𝟙 (Sp T')) (spm φ) (Category.id_comp _))
    ⟨Obj.pushforwardPoint_injective hb _ _ _, fun y => Obj.exists_pu_eq hb _ _ _ y⟩
  let Q' : Fin i.r → (ofPolarisedAbelianScheme v).Pt (𝟙 _) := fun s => eQ.symm (Pt.res u.X (spm φ) (Category.comp_id _) (u.Q s))
  have hs : SameCl (ofPolarisedAbelianScheme v) (pb gA u.u.pol) v.pol := Obj.sameCl_of_lIso_of_inv (invertible_pullback _ h0) h1 (locIso_of_iso _ ⟨epol⟩)
  refine ⟨⟨v, PolarisedAbelianScheme.thetaTypeLocally_of_isPullback (fun _ => i.t) φ u.u v hv u.theta,
    e.comp u.ι, Obj.nrm_of_iso _ _ (invertible_pullback _ h0) h1 ⟨epol⟩ (Obj.normalised_baseChange hS hb (fun b => he _) _ h0 u.nrm),
    Obj.ros_of_ros_of_sameCl _ (invertible_pullback _ h0) h1 hs (Obj.ros_pb_of_isBC hR hb (fun b => he _) h0 u.ros), Q', fun s => ?_⟩,
    gA, hb, fun b => he _, ⟨epol⟩, hP, fun s => congrArg Subtype.val (eQ.apply_symm_apply _)⟩
  apply eQ.injective
  rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, ← map_nsmul, u.Q_tors s, map_zero]
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace ObjectDescent
open _root_.UnitaryShimuraModels.Obj
variable {k : Type} [Field k] [NumberField k] {T : Type} [CommRing T] (D : Dat k)
theorem quad {V : Type} [AddCommGroup V] [Module T V] (Dv : D.O →+* Module.End T V)
    (s : NumberField.RingOfIntegers k →+* T) :
    Polynomial.aeval (Dv D.α) (∏ j, (Polynomial.X - Polynomial.C (s (D.τ j D.α)))) = 0 :=
  _root_.IwahoriModel.SG.Adm.quad_rel D s Dv

end ObjectDescent
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieBC_holds lieEx_holds)
open AbS
namespace ObjectDescent
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (eigenspace_vanishing_baseChange isDifferential_baseChange rank_base_change Φ Φ_alg)
variable {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {X : AbS T g} {X' : AbS T' g} {gA : X'.A ⟶ X.A}
variable {k : Type} [Field k] [NumberField k]
namespace EigenspaceRankBaseChange
open Polynomial
variable {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T'] {V : Type} [AddCommGroup V] [Module T V]
  {V' : Type} [AddCommGroup V'] [Module T' V']

theorem conjBC_aeval (e : T' ⊗[T] V ≃ₗ[T'] V') (A : Module.End T V) (q : T[X]) :
    Φ e (aeval A q) = aeval (Φ e A) (q.map (algebraMap T T')) := by
  rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun t => Φ_alg e t

theorem idem_rel {P : Module.End T V} (hP : IsIdempotentElem P) :
    (P - algebraMap T _ 1) * (P - algebraMap T _ 0) = 0 := by
  rw [map_zero, sub_zero, map_one, sub_mul, one_mul, hP.eq, sub_self]

theorem range_idem {P : Module.End T V} (hP : IsIdempotentElem P) :
    LinearMap.ker (P - algebraMap T _ 1) = LinearMap.range P := by
  rw [_root_.UnitaryShimuraModels.Obj.ker_eq_range P 1 0 (by simp) (idem_rel hP), map_zero, sub_zero]

theorem rankAtStalk_eigenspace_baseChange {k : Type} [Field k] [NumberField k] (D : Dat k) [Module.Finite T V] [Module.Projective T V]
    (e : T' ⊗[T] V ≃ₗ[T'] V') (s : NumberField.RingOfIntegers k →+* T) (Dv : D.O →+* Module.End T V)
    (hs : IsUnit (s D.dis)) (j : D.I) (p : PrimeSpectrum T') :
    Module.rankAtStalk (LinearMap.ker (Φ e (Dv D.α) - algebraMap T T' (s (D.τ j D.α)) • (1 : Module.End T' V'))) p =
      Module.rankAtStalk (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T V)))
        (p.comap (algebraMap T T')) := by
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hs j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have hP' := Adm.LagrangeEigenspaceKernel.ker_lagrange (Φ e (Dv D.α)) (algebraMap T T' (s (D.τ j D.α))) (q.map (algebraMap T T'))
    (by rw [← Polynomial.map_X (algebraMap T T'), ← Polynomial.map_C, ← Polynomial.map_sub, ← Polynomial.map_mul, ← conjBC_aeval, hq0,
      map_zero])
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq1, map_one])
  rw [hP'.2, ← conjBC_aeval, ← range_idem (hP.1.map (Φ e)), ← map_one (algebraMap T T'),
    _root_.UnitaryShimuraModels.Obj.rank_base_change e _ 1 0 (by simp) (idem_rel hP.1) p, range_idem hP.1, ← hP.2]

end EigenspaceRankBaseChange
theorem kottwitzCondition_baseChange (D : Dat k) (φ : T →+* T') {X : AbS T D.g} {X' : AbS T' D.g} {gA : X'.A ⟶ X.A}
    {ι : D.O →+* End X} {ι' : D.O →+* End X'} (hb : IsBC φ X X' gA)
    (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (s : NumberField.RingOfIntegers k →+* T) (hs : IsUnit (s D.dis)) (hK : KottwitzCondition D s X ι) :
    KottwitzCondition D (φ.comp s) X' ι' := by
  obtain ⟨d, Dv, hD, hR⟩ := hK
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' D.g X'
  let _ := φ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T T' D.g X X' gA hb d d'
  refine ⟨d', (Φ e).comp Dv, fun b => isDifferential_baseChange hb d d' e he (hι b) _ (hD b), fun j p => ?_⟩
  exact (EigenspaceRankBaseChange.rankAtStalk_eigenspace_baseChange D e s Dv hs j p).trans (hR j _)

end ObjectDescent
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists HomBaseChange RosatiCompatiblePullback SymmetricPullback)
theorem objectBaseChange_of_pullback (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ObjectBaseChange₂ := by
  intro k _ _ D T T' _ _ φ
  exact ⟨fun i u => ObjectDescent.exists_naiveModuliObject_baseChange hS hR bh D i φ u, fun t u => ObjectDescent.exists_polarisedObject_baseChange hS hR bc bh D φ t u,
    fun X X' gA ι ι' hb hι => ⟨fun s hs hK => ObjectDescent.kottwitzCondition_baseChange D φ hb hι s hs hK,
      fun L L' t hL hL' hi hk => Obj.kEq_of_isBC_of_lIso hb hL hL' hi hk⟩⟩
end SG

end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists HomBaseChange RosatiCompatiblePullback SymmetricPullback rosatiCompatiblePullback_holds symmetricPullback_holds)
theorem objectBaseChange_of_hom_baseChange (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ObjectBaseChange₂ := objectBaseChange_of_pullback symmetricPullback_holds rosatiCompatiblePullback_holds bc bh
end SG

end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ExistsUniqueLieDifferential)
open AbS
namespace ObjectDescent
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (isDifferential_comp_end isDifferential_id₃)
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g}
variable {O : Type} [Ring O]

variable {k : Type} [Field k] [NumberField k]
theorem rankAtStalk_eigenspace_of_kottwitz (ld : ExistsUniqueLieDifferential) (D : Dat k) (s : NumberField.RingOfIntegers k →+* R) {X : AbS R D.g}
    {ι : D.O →+* End X} (hK : KottwitzCondition D s X ι) (d : X.Lie) (Dv : D.O →+* Module.End R d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) :
    ∀ (j : D.I) (p : PrimeSpectrum R), Module.rankAtStalk
      (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End R d.V))) p = Rank.r := by
  obtain ⟨d0, Dv0, hD0, hR0⟩ := hK
  obtain ⟨E, hE, -⟩ := ld R D.g D.g X X d0 d (Hom.id X)
  obtain ⟨E', hE', -⟩ := ld R D.g D.g X X d d0 (Hom.id X)
  have hcc : Hom.comp (Hom.id X) (Hom.id X) = Hom.id X := Hom.ext' (Category.comp_id _)
  have ee1 : E' ∘ₗ E = LinearMap.id := (ld R D.g D.g X X d0 d0 (Hom.id X)).unique
    (by have := isDifferential_comp_end hE hE'; rwa [hcc] at this) (isDifferential_id₃ d0)
  have ee2 : E ∘ₗ E' = LinearMap.id := (ld R D.g D.g X X d d (Hom.id X)).unique
    (by have := isDifferential_comp_end hE' hE; rwa [hcc] at this) (isDifferential_id₃ d)
  have e1 : ∀ w, E' (E w) = w := fun w => LinearMap.congr_fun ee1 w
  have e2 : ∀ v, E (E' v) = v := fun v => LinearMap.congr_fun ee2 v
  have hc : ∀ b w, E (Dv0 b w) = Dv b (E w) := fun b w => LinearMap.congr_fun
    ((ld R D.g D.g X X d0 d (End.h (ι b))).unique
      (by have := isDifferential_comp_end (hD0 b) hE; rwa [show Hom.comp (Hom.id X) (End.h (ι b)) = End.h (ι b) from
        Hom.ext' (Category.comp_id _)] at this)
      (by have := isDifferential_comp_end hE (hD b); rwa [show Hom.comp (End.h (ι b)) (Hom.id X) = End.h (ι b) from
        Hom.ext' (Category.id_comp _)] at this)) w
  have hc' : ∀ b v, E' (Dv b v) = Dv0 b (E' v) := fun b v => by rw [← e2 v, ← hc, e1, e1]
  intro j p
  have hker : ∀ v, v ∈ LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End R d.V)) ↔
      E' v ∈ LinearMap.ker (Dv0 D.α - s (D.τ j D.α) • (1 : Module.End R d0.V)) := fun v => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [← hc', ← map_smul]
    exact ⟨fun h => by rw [h], fun h => by rw [← e2 (Dv _ v), h, e2]⟩
  refine Eq.trans ?_ (hR0 j p)
  refine congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofLinear
    (E'.restrict fun v hv => (hker v).1 hv) (E.restrict fun w hw => (hker (E w)).2 (by rwa [e1]))
    ?_ ?_)) p
  · ext w; simp [LinearMap.restrict_apply, e1]
  · ext v; simp [LinearMap.restrict_apply, e2]

end ObjectDescent
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS KEq lieBC_holds lieD_holds lieEx_holds)
open AbS
namespace ObjectDescent
open _root_.UnitaryShimuraModels.Obj
export _root_.UnitaryShimuraModels.Obj (diffHom dual_zero eq_zero_of_family isDifferential_baseChange ker_eq_range rank_base_change rank_const Φ Φ_alg Φ_tmul)
variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_descent (D : Dat k) (i : Lev D) (T : Type) [CommRing T] (s : NumberField.RingOfIntegers k →+* T)
    (u : NaiveModuliObject i T) (hok : i.Ok s)
    (H : ∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject i Ω)
      (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange φ u' gA ∧ KottwitzCondition D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) :
    KottwitzCondition D s u.X u.ι := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T D.g u.X
  obtain ⟨Dv, hD⟩ := diffHom lieD_holds d u.ι
  refine ⟨d, Dv, hD, fun j p => ?_⟩
  obtain ⟨q, hq0, hq1⟩ := Adm.LagrangeEigenspaceKernel.lagrange_poly D s Dv hok.2.2 j
  have hP := Adm.LagrangeEigenspaceKernel.ker_lagrange _ _ _ hq0 hq1
  have : Module.Projective T (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) := by
    rw [hP.2]
    exact Module.Projective.of_split _ _ (_root_.UnitaryShimuraModels.Adm.range_retract _ hP.1)
  have : Module.Finite T (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V))) := by
    rw [hP.2]; exact Module.Finite.range _
  have := Module.finitePresentation_of_projective T
    (LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End T d.V)))
  refine rank_const Rank.r (fun x hx => ?_) p
  obtain ⟨Ω, _, _, φ, u', gA, hφ, hBC, hK', -⟩ := H x hx
  let _ := φ.toAlgebra
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds Ω D.g u'.X
  obtain ⟨e, he⟩ := lieBC_holds T Ω D.g u.X u'.X gA hBC.1 d d'
  have hD' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (u'.ι b)) ((Φ e).comp Dv b) := fun b =>
    isDifferential_baseChange hBC.1 d d' e he (hBC.2.1 b) _ (hD b)
  refine ⟨(⊥ : PrimeSpectrum Ω).comap φ, ?_, ?_⟩
  · rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    exact fun h => hφ (by simpa using h)
  · exact (EigenspaceRankBaseChange.rankAtStalk_eigenspace_baseChange D e s Dv hok.2.2 j ⊥).symm.trans (rankAtStalk_eigenspace_of_kottwitz lieD_holds D (φ.comp s) hK' d' _ hD' j ⊥)
end ObjectDescent
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (KEq)
def DescInjK : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : NumberField.RingOfIntegers k →+* T) (u : NaiveModuliObject i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange φ u' gA ∧ KottwitzCondition D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KEq u.X u.u.pol i.t
theorem injective_descent_of_kernel_descent (hK : DescInjK) : DescInj := fun k _ _ D i T _ _ s u hok H =>
  ⟨ObjectDescent.kottwitz_descent D i T s u hok H, hK k D i T s u hok H⟩
end SG

end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange bcHom_holds Inv rosatiCompatiblePullback_holds symmetricPullback_holds)
open AbS Cl
theorem polarisationKernel_injective_descent (bh : HomBaseChange) : DescInjK := by
  intro k _ _ D i T _ _ s u hok H
  have hM : Inv u.u.pol := u.u.pol_isInvertible
  have ht0 : 0 < i.t := by have := i.ht; omega
  have htu : IsUnit (i.t : T) := hok.2.1
  have Fam : ∀ b : T, b ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ b ≠ 0 ∧ Obj.FibAt u.X u.u.pol i.t φ := by
    intro b hb
    obtain ⟨Ω, _, _, φ, u', gA, h1, h2, -, h4⟩ := H b hb
    exact ⟨Ω, inferInstance, φ, h1, u'.X, gA, u'.u.pol, h2.1, u'.u.pol_isInvertible,
      locIso_of_iso _ h2.2.2.1, h4⟩
  refine Obj.of_fib u.X hM ht0 htu (fun ι _ hK _ _ _ _ j hj ht => Obj.sub_of_fam hM ι hK j hj ht Fam) ?_
  intro Ω _ _ φ
  obtain ⟨u', gA, hb⟩ := ObjectDescent.exists_naiveModuliObject_baseChange symmetricPullback_holds rosatiCompatiblePullback_holds bh D i φ u
  have hM' : Inv u'.u.pol := u'.u.pol_isInvertible
  have hi : LocallyIsomorphicOnBase u'.X (pb gA u.u.pol) u'.u.pol := locIso_of_iso _ hb.2.2.1
  refine ⟨u'.X, gA, u'.u.pol, hb.1, hM', hi, Obj.kernelEq_of_torsion_subset u'.X hM' u'.u.pol_veryAmple i.t ht0
    (by simpa using (htu.map φ).ne_zero) ?_ fun S _ _ x hx => ?_⟩
  · exact (u'.u.pol_finrank Ω (RingHom.id Ω)).trans (Nat.sub_add_cancel (Nat.one_le_pow _ _ ht0))
  · refine (Obj.memKernel_baseChange_iff hb.1 hM hM' hi _ _ rfl x).2 (Obj.sub_pts u.X hM ht0 htu Fam _ _ ?_)
    rw [← map_nsmul, hx, map_zero]
theorem injective_descent_of_hom_baseChange (bh : HomBaseChange) : DescInj := injective_descent_of_kernel_descent (polarisationKernel_injective_descent bh)
theorem injective_descent_holds : DescInj := injective_descent_of_hom_baseChange bcHom_holds
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.OrderActionQuasiInverse
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ}
theorem act_mul {X : AbS R g} (i : O →+* End X) (a b : O) : End.h (i (a * b)) = Hom.comp (End.h (i a)) (End.h (i b)) := by
  rw [map_mul]; rfl
theorem act_comm {X : AbS R g} (i : O →+* End X) (a b : O) :
    Hom.comp (End.h (i a)) (End.h (i b)) = Hom.comp (End.h (i b)) (End.h (i a)) := by
  rw [← act_mul, ← act_mul, mul_comm]
theorem act_one {X : AbS R g} (i : O →+* End X) : End.h (i 1) = Hom.id X := by rw [map_one]; rfl
theorem act_add {X : AbS R g} (i : O →+* End X) (a b : O) : End.h (i (a + b)) = End.h (i a) + End.h (i b) := by
  rw [map_add]; rfl
theorem act_zero {X : AbS R g} (i : O →+* End X) : End.h (i 0) = 0 := by rw [map_zero]; rfl
theorem act_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) : End.h (i (n : O)) = n • Hom.id X := by
  rw [map_natCast, ← nsmul_one]; rfl
theorem pt_mul {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  simp only [orderActionOnPoints]; rw [act_mul, Hom.comp_app]
theorem pt_add {X : AbS R g} (i : O →+* End X) (a b : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  simp only [orderActionOnPoints]; rw [act_add, Hom.add_app]
theorem pt_one {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : orderActionOnPoints i 1 x = x := by
  simp only [orderActionOnPoints]; rw [act_one]; exact Subtype.ext (Category.comp_id _)
theorem pt_nat {X : AbS R g} (i : O →+* End X) (n : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (n : O) x = n • x := by
  induction n with
  | zero => 
    have : (((0 : ℕ) : O)) = 0 := Nat.cast_zero
    rw [this, zero_nsmul]; simp only [orderActionOnPoints]; rw [act_zero]
    exact Hom.app_zero _ _
  | succ n ih => rw [Nat.cast_succ, pt_add, pt_one, ih, succ_nsmul]
theorem pt_kill {X : AbS R g} (i : O →+* End X) (c : O) (N : ℕ) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t)
    (h : N • x = 0) : orderActionOnPoints i (c * N) x = 0 := by
  rw [pt_mul, pt_nat, h]; exact map_zero _
theorem cancel {X Y : AbS R g} {g'' : ℕ} {Z : AbS R g''} [IsNoetherianRing R] {f : Hom X Y} (hf : HasQuasiInverse f) {ρ ρ' : Hom Y Z}
    (h : Hom.comp ρ f = Hom.comp ρ' f) : ρ = ρ' := by
  obtain ⟨ψ, n, hn, hψ⟩ := hf
  have hi := (isogOf_holds R g X Y f ψ n hn hψ).1
  refine (factor_holds R g g g'' X Y Z f (Hom.comp ρ f) hi fun T _ _ x hx => ?_).unique rfl h.symm
  rw [Hom.comp_app, hx, map_zero]
theorem quasiInvertible_nsmul_id {X : AbS R g} {n : ℕ} (hn : 0 < n) : HasQuasiInverse (n • Hom.id X) :=
  ⟨Hom.id X, n, hn, Hom.id_comp _⟩
theorem tors_free {g'' : ℕ} {Y : AbS R g} {Z : AbS R g''} [IsNoetherianRing R] {ρ ρ' : Hom Y Z} {n : ℕ} (hn : 0 < n)
    (h : n • ρ = n • ρ') : ρ = ρ' :=
  cancel (quasiInvertible_nsmul_id hn) (by rw [Hom.comp_nsmul_id, Hom.comp_nsmul_id, h])
section
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents O W) [IsNoetherianRing R]
theorem lin_cancel {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {ρ : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f)
    (h : IsOrderLinearHom X.i Z.i (Hom.comp ρ f)) : IsOrderLinearHom Y.i Z.i ρ := fun b => cancel hf.2 (by
  rw [Hom.comp_assoc, ← hf.1 b, ← Hom.comp_assoc, h b, Hom.comp_assoc])
theorem q_cancel {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {ρ : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f)
    (h : IsLinearQuasiInvertible (Hom.comp ρ f)) : IsLinearQuasiInvertible ρ := by
  refine ⟨lin_cancel hf h.1, ?_⟩
  obtain ⟨ψ, n, hn, hψ⟩ := h.2
  refine ⟨Hom.comp f ψ, n, hn, cancel hf.2 ?_⟩
  rw [Hom.comp_assoc, Hom.comp_assoc, hψ, Hom.comp_nsmul_id, Hom.nsmul_id_comp]
theorem q_comp {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') :
    IsLinearQuasiInvertible (Hom.comp f' f) := by
  obtain ⟨l, ψ, n, hn, hψ⟩ := hf
  obtain ⟨l', ψ', n', hn', hψ'⟩ := hf'
  refine ⟨fun b => ?_, Hom.comp ψ ψ', n * n', Nat.mul_pos hn hn', ?_⟩
  · rw [Hom.comp_assoc, l b, ← Hom.comp_assoc, l' b, Hom.comp_assoc]
  · rw [Hom.comp_assoc, ← Hom.comp_assoc ψ', hψ', Hom.nsmul_id_comp, Hom.comp_nsmul, hψ, smul_smul, mul_comm]
theorem q_flip {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} {n : ℕ} (hn : 0 < n) (hl : IsOrderLinearHom X.i Y.i f)
    (h : Hom.comp f' f = n • Hom.id X.X) : IsLinearQuasiInvertible f' ∧ Hom.comp f f' = n • Hom.id Y.X := by
  have h2 := (isogOf_holds R g X.X Y.X f f' n hn h).2
  refine ⟨⟨fun b => cancel (f := f) ⟨f', n, hn, h⟩ ?_, f, n, hn, h2⟩, h2⟩
  rw [Hom.comp_assoc, ← hl b, ← Hom.comp_assoc, h, Hom.comp_assoc, h, Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem q_act [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (X : AbelianSchemeWithAction O R g) {b : O} (hb : b ≠ 0) :
    IsLinearQuasiInvertible (X := X) (Y := X) (End.h (X.i b)) := by
  obtain ⟨β, N, hN, h⟩ := Md.ex_mul hb
  exact ⟨fun a => act_comm _ _ _, End.h (X.i β), N, hN, by rw [← act_mul, h, act_nat]⟩
theorem kernelAt_le_of_dividesAt {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₂.i f₂)
    (h : L.DividesAtPlace w f₁ f₂) : (L.KernelAtPlace w f₁).le (L.KernelAtPlace w f₂) := by
  rintro T _ _ x ⟨h1, hP⟩
  refine ⟨?_, hP⟩
  obtain ⟨b, ρ, hU, he⟩ := h
  obtain ⟨n, hn, hp⟩ := hP
  obtain ⟨b', a, c, hb⟩ := exists_inverse_mod_pow_of_unitAt L hU n
  have h2 : orderActionOnPoints X.i (b' * b) x = x := by
    rw [mul_comm b' b, hb, pt_add, pt_add, pt_one, mul_comm _ a, ← Nat.cast_pow, pt_kill _ _ _ _ hn, mul_comm _ c,
      pt_mul _ c, hp]
    simp only [add_zero]; exact (add_eq_left).2 (map_zero _)
  have h3 : Hom.app f₂ _ (orderActionOnPoints X.i b x) = 0 := by
    have := congrArg (fun φ => Hom.app φ _ x) he
    simp only [Hom.comp_app] at this
    rw [this, h1]; exact map_zero _
  rw [← h2, pt_mul]
  have := congrArg (fun φ => Hom.app φ _ (orderActionOnPoints X.i b x)) (hl b')
  simp only [Hom.comp_app] at this
  rw [this, h3]; exact map_zero _
theorem dividesAt_of_kernelAt_le {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hq : IsLinearQuasiInvertible f₁)
    (h : (L.KernelAtPlace w f₁).le (L.KernelAtPlace w f₂)) : L.DividesAtPlace w f₁ f₂ := by
  obtain ⟨lin, ψ, N, hN, hψ⟩ := hq
  obtain ⟨n, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' L.l L.prime.ne_one
  obtain ⟨b₀, hU, -, ⟨z, hz⟩, -⟩ := core L w n
  have hi := (isogOf_holds R g X.X Y₁.X f₁ ψ _ hN hψ).1
  obtain ⟨ρ, hρ, -⟩ := factor_holds R g g g X.X Y₁.X Y₂.X f₁ (Hom.comp f₂ (End.h (X.i (b₀ * m)))) hi fun T _ _ x hx => by
    have hk : (L.l ^ n * m) • x = 0 := by
      have := congrArg (fun φ => Hom.app φ _ x) hψ
      simp only [Hom.comp_app] at this
      rw [hx, map_zero] at this
      refine Eq.trans ?_ this.symm
      rw [Hom.app_nsmul]; exact congrArg _ (Subtype.ext (Category.comp_id _)).symm
    rw [Hom.comp_app]
    refine (h T _ ⟨?_, n + 1, ?_, ?_⟩).1
    · have := congrArg (fun φ => Hom.app φ _ x) (lin (b₀ * m))
      simp only [Hom.comp_app] at this
      rw [this, hx]; exact map_zero _
    · rw [← pt_nat X.i, ← pt_mul]
      have : (((L.l ^ (n + 1) : ℕ) : O)) * (b₀ * m) = (L.l * b₀) * ((L.l ^ n * m : ℕ) : O) := by push_cast; ring
      rw [this]; exact pt_kill _ _ _ _ hk
    · rw [← pt_mul]
      have : (1 - L.e w) ^ (n + 1) * (b₀ * m) = (L.l * z) * ((L.l ^ n * m : ℕ) : O) := by
        rw [← mul_assoc, hz]; push_cast; ring
      rw [this]; exact pt_kill _ _ _ _ hk
  exact ⟨b₀ * m, ρ, unitAt_mul₂ L w hU (unitAt_natCast_of_not_dvd L w hm), hρ.symm⟩
theorem dividesAt_comp_right {u : W} {X Y Y₁ Y₂ : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsOrderLinearHom X.i Y.i f)
    (h : L.DividesAtPlace u g₁ g₂) : L.DividesAtPlace u (Hom.comp g₁ f) (Hom.comp g₂ f) := by
  obtain ⟨b, ρ, hU, he⟩ := h
  refine ⟨b, ρ, hU, ?_⟩
  rw [Hom.comp_assoc, hf b, ← Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_comp_right_iff {u : W} {X Y Y₁ Y₂ : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {g₁ : Hom Y.X Y₁.X} {g₂ : Hom Y.X Y₂.X} (hf : IsLinearQuasiInvertible f) :
    L.DividesAtPlace u (Hom.comp g₁ f) (Hom.comp g₂ f) ↔ L.DividesAtPlace u g₁ g₂ := by
  refine ⟨?_, dividesAt_comp_right L hf.1⟩
  rintro ⟨b, ρ, hU, he⟩
  refine ⟨b, ρ, hU, cancel hf.2 ?_⟩
  rw [Hom.comp_assoc, ← hf.1 b, ← Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_nsmul_iff {u : W} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {n : ℕ} (hn : 0 < n) :
    L.DividesAtPlace u (n • f₁) (n • f₂) ↔ L.DividesAtPlace u f₁ f₂ := by
  constructor
  · rintro ⟨b, ρ, hU, he⟩
    refine ⟨b, ρ, hU, tors_free hn ?_⟩
    rw [Hom.comp_nsmul, Hom.nsmul_comp] at he
    exact he
  · rintro ⟨b, ρ, hU, he⟩
    exact ⟨b, ρ, hU, by rw [Hom.comp_nsmul, Hom.nsmul_comp, he]⟩
theorem dividesAt_trans {u : W} {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h : L.DividesAtPlace u f₁ f₂) (h' : L.DividesAtPlace u f₂ f₃) : L.DividesAtPlace u f₁ f₃ := by
  obtain ⟨b, ρ, hU, he⟩ := h
  obtain ⟨b', ρ', hU', he'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, unitAt_mul₂ L u hU' hU, ?_⟩
  rw [act_mul, ← Hom.comp_assoc, he', Hom.comp_assoc, he, Hom.comp_assoc]
theorem dividesAt_refl (u : W) {X Y : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) : L.DividesAtPlace u f f :=
  ⟨1, Hom.id _, unitAt_one₂ L u, by rw [act_one, Hom.comp_id, Hom.id_comp]⟩
theorem factor_all {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (hl : IsOrderLinearHom X.i Y₁.i f₁) {r : ℕ}
    {f' : Hom Y₁.X X.X} (h : Hom.comp f' f₁ = L.mul X r) (hd : ∀ u, L.DividesAtPlace u f₁ f₂) : ∃ ρ, Hom.comp ρ f₁ = f₂ := by
  let I : Ideal O :=
    { carrier := {b | ∃ ρ, Hom.comp f₂ (End.h (X.i b)) = Hom.comp ρ f₁}
      zero_mem' := ⟨0, by rw [act_zero, Hom.comp_zero, Hom.zero_comp]⟩
      add_mem' := by
        rintro a b ⟨ρ, h1⟩ ⟨ρ', h2⟩
        exact ⟨ρ + ρ', by rw [act_add, Hom.comp_add, Hom.add_comp, h1, h2]⟩
      smul_mem' := by
        rintro c b ⟨ρ, h1⟩
        refine ⟨Hom.comp ρ (End.h (Y₁.i c)), ?_⟩
        rw [smul_eq_mul, mul_comm, act_mul, ← Hom.comp_assoc, h1, Hom.comp_assoc, hl c, Hom.comp_assoc] }
  have h1 : (1 : O) ∈ I := top_of L I r ⟨Hom.comp f₂ f', by
      rw [← Nat.cast_pow, act_nat, Hom.comp_assoc, h]⟩ fun u => by
    obtain ⟨b, ρ, hU, he⟩ := hd u
    exact ⟨b, ⟨ρ, he⟩, hU⟩
  obtain ⟨ρ, hρ⟩ := h1
  exact ⟨ρ, by rw [← hρ, act_one, Hom.comp_id]⟩
end
end IwahoriModel.OrderActionQuasiInverse
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse
theorem divisibilityAtPlaceCalculus_holds : DivisibilityAtPlaceCalculus := by
  intro O _ _ _ _ _ W _ L g R _ _
  have hl : 0 < L.l := L.prime.pos
  refine ⟨ring_clause L, fun X b hb => q_act X hb, fun X Y Z f f' => q_comp, fun X Y f f' n hn hf h => q_flip hn hf h,
    fun X Y Z f ρ ρ' hf => ⟨cancel hf.2, lin_cancel hf, q_cancel hf, fun n hn h => tors_free hn h⟩,
    fun w X Y₁ Y₂ f₁ f₂ hq hl₂ => ⟨⟨kernelAt_le_of_dividesAt L hl₂, dividesAt_of_kernelAt_le L hq⟩, fun Z h hh => dividesAt_comp_right_iff L hh,
      fun r => dividesAt_nsmul_iff L (pow_pos hl r), fun r f' he hd => factor_all L hq.1 he hd⟩⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyDegreeFrobenius
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem lin_mul {R : Type} [CommRing R] (X : AbelianSchemeWithAction O R g) (r : ℕ) : IsOrderLinearHom X.i X.i (L.mul X r) := fun b => by
  unfold SplitPlaceIdempotents.mul; rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem q_mul {R : Type} [CommRing R] (X : AbelianSchemeWithAction O R g) (r : ℕ) : IsLinearQuasiInvertible (L.mul X r) :=
  ⟨lin_mul L X r, quasiInvertible_nsmul_id (pow_pos L.prime.pos r)⟩
theorem mul_comp {R : Type} [CommRing R] (X : AbelianSchemeWithAction O R g) (a b : ℕ) :
    Hom.comp (L.mul X a) (L.mul X b) = L.mul X (b + a) := by
  unfold SplitPlaceIdempotents.mul; rw [Hom.comp_nsmul_id, smul_smul, pow_add]
theorem mul_left {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) (r : ℕ) :
    Hom.comp (L.mul Y r) f = Hom.comp f (L.mul X r) := by
  unfold SplitPlaceIdempotents.mul; rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
variable (K : LocalIsogenyCalculus)
include K
theorem exists_degreeAt₂ (w : W) {X Y : AbelianSchemeWithAction O κ g} (f : Hom X.X Y.X) (hf : IsLinearQuasiInvertible f) : ∃ d, L.HasKernelDegreeAtPlace w f d :=
  (K.dg O W L g κ w X Y X f hf).1
theorem degreeAt_unique₂ (w : W) {X Y : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} (hf : IsLinearQuasiInvertible f) {d d' : ℕ} (h : L.HasKernelDegreeAtPlace w f d)
    (h' : L.HasKernelDegreeAtPlace w f d') : d = d' := (K.dg O W L g κ w X Y X f hf).2.1 d d' h h'
theorem degreeAt_comp₂ (w : W) {X Y Z : AbelianSchemeWithAction O κ g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f')
    {d d' : ℕ} (h : L.HasKernelDegreeAtPlace w f d) (h' : L.HasKernelDegreeAtPlace w f' d') : L.HasKernelDegreeAtPlace w (Hom.comp f' f) (d + d') :=
  (K.dg O W L g κ w X Y Z f hf).2.2.1 f' d d' hf' h h'
theorem degreeAt_id (w : W) (X : AbelianSchemeWithAction O κ g) : L.HasKernelDegreeAtPlace w (Hom.id X.X) 0 := by
  have hq : IsLinearQuasiInvertible (Hom.id X.X) := by simpa [SplitPlaceIdempotents.mul] using q_mul L X 0
  exact ((K.dg O W L g κ w X X X _ hq).2.2.2.2.1).2 (dividesAt_refl L w _)
theorem degreeAt_add_eq_of_square (w : W) {X Y Y' Z : AbelianSchemeWithAction O κ g} {p : Hom X.X Y.X} {q : Hom Y.X Z.X} {r : Hom X.X Y'.X}
    {s : Hom Y'.X Z.X} (hp : IsLinearQuasiInvertible p) (hq : IsLinearQuasiInvertible q) (hr : IsLinearQuasiInvertible r) (hs : IsLinearQuasiInvertible s) (he : Hom.comp q p = Hom.comp s r)
    {a b c d : ℕ} (ha : L.HasKernelDegreeAtPlace w p a) (hb : L.HasKernelDegreeAtPlace w q b) (hc : L.HasKernelDegreeAtPlace w r c) (hd : L.HasKernelDegreeAtPlace w s d) : a + b = c + d := by
  have h1 := degreeAt_comp₂ L K w hp hq ha hb
  have h2 := degreeAt_comp₂ L K w hr hs hc hd
  rw [he] at h1
  exact degreeAt_unique₂ L K w (q_comp hr hs) h1 h2
theorem degreeAt_of_mutual_factorisation (w : W) {X Y₁ Y₂ : AbelianSchemeWithAction O κ g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : IsLinearQuasiInvertible f₁) (h₂ : IsLinearQuasiInvertible f₂)
    {θ : Hom Y₁.X Y₂.X} {θ' : Hom Y₂.X Y₁.X} (e : Hom.comp θ f₁ = f₂) (e' : Hom.comp θ' f₂ = f₁) {d : ℕ}
    (hd : L.HasKernelDegreeAtPlace w f₁ d) : L.HasKernelDegreeAtPlace w f₂ d := by
  obtain ⟨d', hd'⟩ := exists_degreeAt₂ L K w f₂ h₂
  have a := ((K.dg O W L g κ w X Y₁ Y₂ f₁ h₁).2.2.2.1 f₂ d d' h₂ hd hd'
    ⟨1, θ, unitAt_one₂ L w, by rw [act_one, Hom.comp_id, e]⟩).1
  have b := ((K.dg O W L g κ w X Y₂ Y₁ f₂ h₂).2.2.2.1 f₁ d' d h₁ hd' hd
    ⟨1, θ', unitAt_one₂ L w, by rw [act_one, Hom.comp_id, e']⟩).1
  rwa [le_antisymm a b]
theorem isActionBaseChange_of_frobeniusTwist {R : Type} [CommRing R] {n : ℕ} {X X' : AbelianSchemeWithAction O R g} (τ : L.FrobeniusTwistData₃ n X X') (σ : R →+* R)
    (hσ : ∀ y, σ y = y ^ L.l ^ n) : IsActionBaseChange σ X X' τ.gA := by
  have : σ = τ.σ := RingHom.ext fun y => by rw [hσ, τ.hσ]
  subst this; exact ⟨τ.bc, τ.lin⟩
theorem degreeAt_twist (w : W) {n : ℕ} {X X' Y Y' : AbelianSchemeWithAction O κ g} (τ : L.FrobeniusTwistData₃ n X X') (τ' : L.FrobeniusTwistData₃ n Y Y') {f : Hom X.X Y.X}
    {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') (hf : IsLinearQuasiInvertible f) {d : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) : IsLinearQuasiInvertible f' ∧ L.HasKernelDegreeAtPlace w f' d := by
  have H := ((K.bc O W L g κ κ τ.σ).2 X Y X X' Y' X' τ.gA τ'.gA τ.gA ⟨τ.bc, τ.lin⟩ (isActionBaseChange_of_frobeniusTwist L K τ' τ.σ τ.hσ)
    ⟨τ.bc, τ.lin⟩).2.2 f f' hm
  exact ⟨H.2.1 hf, H.2.2.2.1 w d inferInstance hd⟩
theorem degreeAt_iff_of_square (w : W) {A B C D : AbelianSchemeWithAction O κ g} {p : Hom A.X B.X} {q : Hom B.X D.X} {r : Hom A.X C.X}
    {s : Hom C.X D.X} (hp : IsLinearQuasiInvertible p) (hq : IsLinearQuasiInvertible q) (hr : IsLinearQuasiInvertible r) (hs : IsLinearQuasiInvertible s) (he : Hom.comp q p = Hom.comp s r)
    {b : ℕ} (hb : L.HasKernelDegreeAtPlace w q b) (hb' : L.HasKernelDegreeAtPlace w r b) (e : ℕ) : L.HasKernelDegreeAtPlace w p e ↔ L.HasKernelDegreeAtPlace w s e := by
  obtain ⟨a, ha⟩ := exists_degreeAt₂ L K w p hp
  obtain ⟨c, hc⟩ := exists_degreeAt₂ L K w s hs
  have := degreeAt_add_eq_of_square L K w hp hq hr hs he ha hb hb' hc
  have hac : a = c := by omega
  subst hac
  exact ⟨fun h => (degreeAt_unique₂ L K w hp ha h) ▸ hc, fun h => (degreeAt_unique₂ L K w hs hc h) ▸ ha⟩
theorem rk_of_q (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O κ g} (f : Hom X.X Y.X) (hf : IsLinearQuasiInvertible f) (w : W) (e : ℕ) :
    (L.HasKernelDegreeAtPlace w (L.mul X 1) e ↔ L.HasKernelDegreeAtPlace w (L.mul Y 1) e) ∧
    ∀ X' Y' (τ : L.FrobeniusTwistData₃ 1 X X') (τ' : L.FrobeniusTwistData₃ 1 Y Y'), (L.HasKernelDegreeAtPlace w τ.F e ↔ L.HasKernelDegreeAtPlace w τ'.F e) := by
  obtain ⟨d, hd⟩ := exists_degreeAt₂ L K w f hf
  refine ⟨degreeAt_iff_of_square L K w (q_mul L X 1) hf hf (q_mul L Y 1) (mul_left L f 1).symm hd hd e, fun X' Y' τ τ' => ?_⟩
  obtain ⟨f', hm⟩ := (((K.tw O W L g κ hl).2.2 1 X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
  have he := ((((K.tw O W L g κ hl).2.2 1 X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm).1
  obtain ⟨hq', hd'⟩ := degreeAt_twist L K w τ τ' hm hf hd
  exact degreeAt_iff_of_square L K w ((K.tw O W L g κ hl).2.2 1 X X' τ).1 hq' hf ((K.tw O W L g κ hl).2.2 1 Y Y' τ').1
    he.symm hd' hd e
theorem rk_iff (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O κ g} (f : Hom X.X Y.X) (hf : IsLinearQuasiInvertible f) : L.HasHeightAndDimension X ↔ L.HasHeightAndDimension Y := by
  constructor
  · intro h w
    refine ⟨(rk_of_q L K hl f hf w (2 * Rank.r)).1.1 (h w).1, fun Y' τ' => ?_⟩
    obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 X
    exact ((rk_of_q L K hl f hf w Rank.r).2 X' Y' τ τ').1 ((h w).2 X' τ)
  · intro h w
    refine ⟨(rk_of_q L K hl f hf w (2 * Rank.r)).1.2 (h w).1, fun X' τ => ?_⟩
    obtain ⟨Y', ⟨τ'⟩⟩ := (K.tw O W L g κ hl).1 1 Y
    exact ((rk_of_q L K hl f hf w Rank.r).2 X' Y' τ τ').2 ((h w).2 Y' τ')
theorem degreeAt_mul_pow (w : W) (X : AbelianSchemeWithAction O κ g) (h : L.HasKernelDegreeAtPlace w (L.mul X 1) (2 * Rank.r)) (n : ℕ) : L.HasKernelDegreeAtPlace w (L.mul X n) (2 * Rank.r * n) := by
  induction n with
  | zero => simpa [SplitPlaceIdempotents.mul] using degreeAt_id L K w X
  | succ n ih =>
    have := degreeAt_comp₂ L K w (q_mul L X n) (q_mul L X 1) ih h
    rw [mul_comp] at this
    rwa [show 2 * Rank.r * (n + 1) = 2 * Rank.r * n + 2 * Rank.r by ring]
theorem degreeAt_frobenius (hl : (L.l : κ) = 0) (w : W) (n : ℕ) : ∀ (X X' : AbelianSchemeWithAction O κ g) (τ : L.FrobeniusTwistData₃ n X X'), L.HasHeightAndDimension X →
    L.HasKernelDegreeAtPlace w τ.F (Rank.r * n) := by
  induction n with
  | zero =>
    intro X X' τ _
    have hF := ((K.tw O W L g κ hl).2.2 0 X X' τ).1
    have hV := ((K.tw O W L g κ hl).2.2 0 X X' τ).2.1
    obtain ⟨a, ha⟩ := exists_degreeAt₂ L K w τ.F hF
    obtain ⟨b, hb⟩ := exists_degreeAt₂ L K w τ.V hV
    have h1 := degreeAt_comp₂ L K w hF hV ha hb
    rw [τ.VF] at h1
    have h0 : L.HasKernelDegreeAtPlace w (L.mul X 0) 0 := by simpa [SplitPlaceIdempotents.mul] using degreeAt_id L K w X
    have := degreeAt_unique₂ L K w (q_mul L X 0) h1 h0
    have ha0 : a = 0 := by omega
    simpa [ha0] using ha
  | succ n ih =>
    intro X X'' τ hR
    obtain ⟨X₁, ⟨τn⟩⟩ := (K.tw O W L g κ hl).1 n X
    have hn := ih X X₁ τn hR
    have hq := ((K.tw O W L g κ hl).2.2 n X X₁ τn).1
    have hR₁ := (rk_iff L K hl τn.F hq).1 hR
    obtain ⟨X₂, ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 1 X₁
    have h₁ := (hR₁ w).2 X₂ τ₁
    have hq₁ := ((K.tw O W L g κ hl).2.2 1 X₁ X₂ τ₁).1
    obtain ⟨τc, -, hF, -⟩ := ((K.tw O W L g κ hl).2.2 n X X₁ τn).2.2.2.2.2.1 1 X₂ τ₁
    have hc : L.HasKernelDegreeAtPlace w τc.F (Rank.r * n + Rank.r) := by rw [hF]; exact degreeAt_comp₂ L K w hq hq₁ hn h₁
    obtain ⟨θ, -, -, -, e, -⟩ := ((K.tw O W L g κ hl).2.2 (n + 1) X X₂ τc).2.2.2.2.1 X'' τ
    obtain ⟨θ', -, -, -, e', -⟩ := ((K.tw O W L g κ hl).2.2 (n + 1) X X'' τ).2.2.2.2.1 X₂ τc
    have := degreeAt_of_mutual_factorisation L K w ((K.tw O W L g κ hl).2.2 (n + 1) X X₂ τc).1 ((K.tw O W L g κ hl).2.2 (n + 1) X X'' τ).1
      e e' hc
    rwa [show Rank.r * (n + 1) = Rank.r * n + Rank.r by ring]
end IwahoriModel.IsogenyDegreeFrobenius
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.IsogenyDegreeFrobenius
theorem rank_calculus_of_localIsogenyCalculus (K : LocalIsogenyCalculus) : RkCalc := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl X
  refine ⟨fun d hm => ⟨fun h w => ⟨hm w, fun X' τ => ?_⟩, fun hR w => ?_⟩, fun hR => ⟨fun Y f hf => ?_, fun Y f hf => ?_,
    fun w n X' τ => ?_⟩⟩
  · have := (K.dz O W L g κ hl w X X' τ d).1; rwa [h w] at this
  · obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 1 X
    exact degreeAt_unique₂ L K w ((K.tw O W L g κ hl).2.2 1 X X' τ).1 (K.dz O W L g κ hl w X X' τ d).1 ((hR w).2 X' τ)
  · exact (rk_iff L K hl f hf).1 hR
  · exact (rk_iff L K hl f hf).2 hR
  · have hF := degreeAt_frobenius L K hl w n X X' τ hR
    have hm := degreeAt_mul_pow L K w X (hR w).1 n
    refine ⟨hF, ?_, hm⟩
    have hV := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
    obtain ⟨b, hb⟩ := exists_degreeAt₂ L K w τ.V hV
    have h1 := degreeAt_comp₂ L K w ((K.tw O W L g κ hl).2.2 n X X' τ).1 hV hF hb
    rw [τ.VF] at h1
    have := degreeAt_unique₂ L K w (q_mul L X n) h1 hm
    have hb' : b = Rank.r * n := by
      have h2 : 2 * Rank.r * n = Rank.r * n + Rank.r * n := by ring
      omega
    rwa [hb'] at hb
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.KernelSplittingProjector
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder _root_.IwahoriModel.OrderActionQuasiInverse

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

structure Proj (w : W) (n : ℕ) (c : O) : Prop where
  sq : ∃ e : O, c * c - c = e * n
  one : ∃ (j : ℕ) (u v : O), 0 < j ∧ 1 - c = u * (1 - L.e w) ^ j + v * (L.l : O) ^ j
  top : ∃ j : ℕ, (∃ u : O, (1 - L.e w) ^ j * c = u * n) ∧ ∃ u : O, (L.l : O) ^ j * c = u * n

theorem exists_proj [Module.Free ℤ O] [Module.Finite ℤ O] (w : W) {n : ℕ} (hn : 0 < n) : ∃ c, Proj L w n c := by
  let x : Subring.center O := ⟨1 - L.e w, Subring.mem_center_iff.2 fun a => mul_comm _ _⟩
  obtain ⟨j₀, h⟩ := idem_gen x L.l L.prime n hn
  obtain ⟨c, h1, ⟨u, v, h2⟩, h3, h4⟩ := h (j₀ + 1) (Nat.le_succ _)
  exact ⟨c, ⟨h1, ⟨j₀ + 1, u, v, Nat.succ_pos _, h2⟩, ⟨j₀ + 1, h3, h4⟩⟩⟩

variable {R : Type} [CommRing R] {g : ℕ}

def pointAnnihilator₂ {X : AbS R g} (i : O →+* End X) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) : Ideal O where
  carrier := {b | orderActionOnPoints i b x = 0}
  add_mem' := fun {a b} ha hb => by
    show orderActionOnPoints i (a + b) x = 0
    rw [pt_add, show orderActionOnPoints i a x = 0 from ha, show orderActionOnPoints i b x = 0 from hb, add_zero]
  zero_mem' := by
    show orderActionOnPoints i 0 x = 0
    simp only [orderActionOnPoints]; rw [act_zero]; exact Hom.app_zero _ _
  smul_mem' := fun a b hb => by
    show orderActionOnPoints i (a * b) x = 0
    rw [pt_mul, show orderActionOnPoints i b x = 0 from hb]; exact map_zero _

theorem pt_add' {X : AbS R g} (i : O →+* End X) (c : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x y : X.Pt t) :
    orderActionOnPoints i c (x + y) = orderActionOnPoints i c x + orderActionOnPoints i c y := by
  simp only [orderActionOnPoints]; exact map_add _ _ _

theorem pt_sub1 {X : AbS R g} (i : O →+* End X) (c : O) {S : SmallScheme₄} {t : S ⟶ Sp R} (x : X.Pt t) :
    orderActionOnPoints i (1 - c) x = x - orderActionOnPoints i c x := by
  have h : orderActionOnPoints i 1 x = orderActionOnPoints i (1 - c) x + orderActionOnPoints i c x := by rw [← pt_add]; congr 1; ring
  rw [pt_one] at h
  rw [eq_sub_iff_add_eq]; exact h.symm

theorem pt_idem {X : AbS R g} (i : O →+* End X) {c e : O} {n : ℕ} (he : c * c - c = e * n) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.Pt t) (hn : n • x = 0) : orderActionOnPoints i c (orderActionOnPoints i c x) = orderActionOnPoints i c x := by
  have h : orderActionOnPoints i (c * c) x = orderActionOnPoints i (c + e * n) x := by congr 1; linear_combination he
  rw [pt_mul, pt_add, pt_kill _ _ _ _ hn, add_zero] at h
  exact h

theorem primary_iff_act_projector_eq {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) (X : AbelianSchemeWithAction O R g) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.X.Pt t) (hn : n • x = 0) : L.IsPrimaryPoint X w x ↔ orderActionOnPoints X.i c x = x := by
  have hnI : (n : O) ∈ pointAnnihilator₂ X.i x := by
    show orderActionOnPoints _ _ _ = 0
    rw [pt_nat, hn]
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨j, u, v, hj, e⟩ := hc.one
    obtain ⟨e', he⟩ := hc.sq
    have hl : (L.l : O) ∈ (pointAnnihilator₂ X.i x).radical := ⟨m, by
      show orderActionOnPoints _ _ _ = 0
      rw [← Nat.cast_pow, pt_nat, h1]⟩
    have hy : 1 - L.e w ∈ (pointAnnihilator₂ X.i x).radical := ⟨m, h2⟩
    have hd : 1 - c ∈ (pointAnnihilator₂ X.i x).radical := by
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hy j hj))
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hl j hj))
    obtain ⟨K, hK⟩ := hd
    have idem : IsIdempotentElem (Ideal.Quotient.mk (pointAnnihilator₂ X.i x) (1 - c)) := by
      show _ * _ = _
      rw [← map_mul, Ideal.Quotient.eq]
      have h3 : (1 - c) * (1 - c) - (1 - c) = e' * n := by linear_combination he
      rw [h3]; exact Ideal.mul_mem_left _ _ hnI
    have h0 : Ideal.Quotient.mk (pointAnnihilator₂ X.i x) (1 - c) = 0 := by
      rw [← idem.pow_succ_eq K, pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hK, zero_mul]
    have h1c : orderActionOnPoints X.i (1 - c) x = 0 := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [pt_sub1, sub_eq_zero] at h1c
    exact h1c.symm
  · intro h
    obtain ⟨j, ⟨u, hu⟩, u', hu'⟩ := hc.top
    refine ⟨j, ?_, ?_⟩
    · have h3 : orderActionOnPoints X.i ((L.l : O) ^ j * c) x = 0 := by rw [hu', pt_kill _ _ _ _ hn]
      rw [pt_mul, h, ← Nat.cast_pow, pt_nat] at h3
      exact h3
    · have h3 : orderActionOnPoints X.i ((1 - L.e w) ^ j * c) x = 0 := by rw [hu, pt_kill _ _ _ _ hn]
      rwa [pt_mul, h] at h3

theorem app_act {X Y : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp R}
    (x : X.X.Pt t) : Hom.app f _ (orderActionOnPoints X.i b x) = orderActionOnPoints Y.i b (Hom.app f _ x) := by
  simp only [orderActionOnPoints]
  rw [← Hom.comp_app, hf b, Hom.comp_app]

def KernelAwayFromPlace (c : O) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} (φ : Hom X.X Y) : PointSubfunctor X.X :=
  fun _ _ _ x => Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i (1 - c) x = x

theorem kernelAt_iff_app_eq_zero_and_act_eq {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X : AbelianSchemeWithAction O R g} {Y : AbS R g} {φ : Hom X.X Y}
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0)
    (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T) :
    L.KernelAtPlace w φ T x ↔ Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i c x = x :=
  and_congr_right fun h => primary_iff_act_projector_eq L hc X x (hk T x h)

theorem ord_dec [Nontrivial R] {X : AbelianSchemeWithAction O R g} {c e : O} {n : ℕ} (he : c * c - c = e * n) {A B C : PointSubfunctor X.X} {d a b : ℕ}
    (hA : Ord X.X A d) (hB : Ord X.X B a) (hC : Ord X.X C b)
    (hn : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → n • x = 0)
    (hAB : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → B T (orderActionOnPoints X.i c x))
    (hAC : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), A T x → C T (orderActionOnPoints X.i (1 - c) x))
    (hBA : ∀ (T : Type) [CommRing T] [Algebra R T] (x y : X.X.P T), B T x → C T y → A T (x + y))
    (hBc : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), B T x → orderActionOnPoints X.i c x = x)
    (hC' : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), C T x → orderActionOnPoints X.i (1 - c) x = x) : d = a * b := by
  refine ord_mul X.X hA hB hC hBA (fun T _ _ x hx => ⟨_, _, hAB T x hx, hAC T x hx, ?_⟩) ?_
  · rw [pt_sub1]; abel
  · intro T _ _ y z y' z' hy hz hy' hz' eq
    have h0 : ∀ u : X.X.P T, C T u → orderActionOnPoints X.i c u = 0 := by
      intro u hu
      have := hC' T u hu
      rw [pt_sub1, sub_eq_self] at this
      exact this
    have h1 := congrArg (orderActionOnPoints X.i c) eq
    simp only [pt_add'] at h1
    rw [hBc T y hy, hBc T y' hy', h0 z hz, h0 z' hz', add_zero, add_zero] at h1
    exact ⟨h1, by rw [h1] at eq; exact add_left_cancel eq⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem ord_fix {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (hφ : IsLinearQuasiInvertible φ) {n : ℕ}
    (hn : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0)
    {c e : O} (he : c * c - c = e * n) : ∃ d, Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0 ∧ orderActionOnPoints X.i c x = x) d := by
  obtain ⟨hl, ψ, m, hm, hψ⟩ := hφ
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hu⟩ := KerRep_of isogOf_holds R g X.X Y.X φ ψ m hm hψ
  haveI := hf
  haveI := hfr
  have hk₀ : Hom.app φ _ k₀ = 0 := (hrep 𝒦 k₀).2 ⟨AlgHom.id R 𝒦, pmap_id X.X k₀⟩
  obtain ⟨ε, hε⟩ := (hrep 𝒦 (orderActionOnPoints X.i c k₀)).1 (by rw [app_act hl, hk₀]; exact map_zero _)
  have hnat : ∀ (T : Type) [CommRing T] [Algebra R T] (h : 𝒦 →ₐ[R] T),
      P.map X.X (h.comp ε) k₀ = orderActionOnPoints X.i c (P.map X.X h k₀) := by
    intro T _ _ h
    rw [← pmap_comp, hε]
    exact (Hom.app_res _ _ _ _).symm
  refine ord_of_idem X.X _ 𝒦 k₀ ε ?_ (fun T _ _ x => ?_) hu
  · apply hu 𝒦
    rw [hnat, hε, pt_idem X.i he k₀ (hn _ _ hk₀)]
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h, rfl⟩ := (hrep T x).1 h1
      exact ⟨h, hu T _ _ (by rw [hnat, h2]), rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(hrep T _).2 ⟨h, rfl⟩, by rw [← hnat, hh]⟩

theorem ord_ker {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (hφ : IsLinearQuasiInvertible φ) : ∃ d, Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0) d := by
  obtain ⟨hl, ψ, m, hm, hψ⟩ := hφ
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hu⟩ := KerRep_of isogOf_holds R g X.X Y.X φ ψ m hm hψ
  exact ⟨_, 𝒦, inferInstance, inferInstance, k₀, hf, hfr, rfl, fun T _ _ x => ⟨hrep T x, hu T⟩⟩

theorem ker_kill {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} {ψ : Hom Y.X X.X} {n : ℕ} (h : Hom.comp ψ φ = n • Hom.id X.X)
    (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T) (hx : Hom.app φ _ x = 0) : n • x = 0 := by
  rw [← Hom.app_nsmul_id, ← h, Hom.comp_app, hx, map_zero]

theorem exists_order_kernelAt [Module.Free ℤ O] [Module.Finite ℤ O] (w : W) {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (hφ : IsLinearQuasiInvertible φ) : ∃ d, Ord X.X (L.KernelAtPlace w φ) d := by
  obtain ⟨ψ, m, hm, hψ⟩ := hφ.2
  obtain ⟨c, hc⟩ := exists_proj L w hm
  obtain ⟨e, he⟩ := hc.sq
  obtain ⟨d, hd⟩ := ord_fix hφ (ker_kill hψ) he
  exact ⟨d, ord_congr X.X (fun T _ _ x => (kernelAt_iff_app_eq_zero_and_act_eq L hc (ker_kill hψ) T x).symm) hd⟩

theorem ker_split {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i φ)
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app φ _ x = 0 → n • x = 0) {D N H : ℕ}
    (hD : Ord X.X (fun _ _ _ x => Hom.app φ _ x = 0) D) (hN : Ord X.X (L.KernelAtPlace w φ) N) (hH : Ord X.X (KernelAwayFromPlace c φ) H) :
    D = N * H := by
  obtain ⟨e, he⟩ := hc.sq
  have e2 : (1 - c) * (1 - c) - (1 - c) = e * n := by linear_combination he
  refine ord_dec he hD hN hH hk (fun T _ _ x hx => ?_) (fun T _ _ x hx => ?_) (fun T _ _ x y hx hy => ?_)
    (fun T _ _ x hx => ((kernelAt_iff_app_eq_zero_and_act_eq L hc hk T x).1 hx).2) (fun T _ _ x hx => hx.2)
  · exact (kernelAt_iff_app_eq_zero_and_act_eq L hc hk T _).2 ⟨by rw [app_act hl, hx]; exact map_zero _, pt_idem X.i he x (hk T x hx)⟩
  · exact ⟨by rw [app_act hl, hx]; exact map_zero _, pt_idem X.i e2 x (hk T x hx)⟩
  · show Hom.app φ _ (x + y) = 0
    rw [map_add, hx.1, hy.1, add_zero]

theorem pre_split {w : W} {n : ℕ} {c : O} (hc : Proj L w n c) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hl : IsOrderLinearHom X.i Y.i f)
    (hk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app (Hom.comp f' f) _ x = 0 → n • x = 0)
    (hk' : ∀ (T : Type) [CommRing T] [Algebra R T] (x : Y.X.P T), Hom.app f' _ x = 0 → n • x = 0) {D N H : ℕ}
    (hD : Ord X.X (fun T _ _ x => L.KernelAtPlace w f' T (Hom.app f _ x)) D) (hN : Ord X.X (L.KernelAtPlace w (Hom.comp f' f)) N)
    (hH : Ord X.X (KernelAwayFromPlace c f) H) : D = N * H := by
  obtain ⟨e, he⟩ := hc.sq
  have e2 : (1 - c) * (1 - c) - (1 - c) = e * n := by linear_combination he
  have hcf : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), Hom.app f _ x = 0 → n • x = 0 :=
    fun T _ _ x hx => hk T x (by rw [Hom.comp_app, hx]; exact map_zero _)
  have hA : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.X.P T), L.KernelAtPlace w f' T (Hom.app f _ x) →
      Hom.app (Hom.comp f' f) _ x = 0 := fun T _ _ x hx => by rw [Hom.comp_app]; exact hx.1
  refine ord_dec he hD hN hH (fun T _ _ x hx => hk T x (hA T x hx)) (fun T _ _ x hx => ?_) (fun T _ _ x hx => ?_)
    (fun T _ _ x y hx hy => ?_) (fun T _ _ x hx => ((kernelAt_iff_app_eq_zero_and_act_eq L hc hk T x).1 hx).2) (fun T _ _ x hx => hx.2)
  · refine (kernelAt_iff_app_eq_zero_and_act_eq L hc hk T _).2 ⟨?_, pt_idem X.i he x (hk T x (hA T x hx))⟩
    rw [Hom.comp_app, app_act hl]
    have h1 := (kernelAt_iff_app_eq_zero_and_act_eq L hc hk' T _).1 hx
    rw [h1.2, h1.1]
  · have h1 := (kernelAt_iff_app_eq_zero_and_act_eq L hc hk' T _).1 hx
    refine ⟨?_, pt_idem X.i e2 x (hk T x (hA T x hx))⟩
    rw [app_act hl, pt_sub1, h1.2, sub_self]
  · have hx' := (kernelAt_iff_app_eq_zero_and_act_eq L hc hk T x).1 hx
    show L.KernelAtPlace w f' T (Hom.app f _ (x + y))
    rw [map_add, hy.1, add_zero]
    refine (kernelAt_iff_app_eq_zero_and_act_eq L hc hk' T _).2 ⟨by rw [← Hom.comp_app]; exact hx'.1, ?_⟩
    rw [← app_act hl, hx'.2]
end IwahoriModel.KernelSplittingProjector
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyAtPlaceCancellation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.PlacesAboveResidueChar _root_.IwahoriModel.OrderActionQuasiInverse
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R]
  [IsNoetherianRing R] {g : ℕ} {w : W} {X Y Z : AbelianSchemeWithAction O R g} {c : Cl.Pic X.X.A} {c' : Cl.Pic Y.X.A} {c'' : Cl.Pic Z.X.A}
theorem l_pos : 0 < L.l := L.prime.pos
theorem mul_lin (X : AbelianSchemeWithAction O R g) (r : ℕ) : IsOrderLinearHom X.i X.i (L.mul X r) := fun b => by
  rw [Hom.nsmul_id_comp, Hom.comp_nsmul_id]
theorem smul_lin {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (n : ℕ) : IsOrderLinearHom X.i Y.i (n • f) := fun b => by
  rw [Hom.nsmul_comp, Hom.comp_nsmul, hf b]
theorem mul_add' (X : AbelianSchemeWithAction O R g) (s r : ℕ) : L.mul X (s + r) = L.l ^ s • L.mul X r := by
  simp only [SplitPlaceIdempotents.mul, pow_add, mul_smul]
theorem mul_eq (X : AbelianSchemeWithAction O R g) {a b d : ℕ} (h : a + b = d) : L.l ^ a • L.mul X b = L.mul X d := by
  rw [← h, mul_add']
theorem mul_mul' (X : AbelianSchemeWithAction O R g) (r s : ℕ) : Hom.comp (L.mul X r) (L.mul X s) = L.mul X (r + s) := by
  rw [Hom.nsmul_id_comp, mul_add']
theorem two_mul' (X : AbelianSchemeWithAction O R g) (r : ℕ) : L.mul X (2 * r) = L.mul X (r + r) := by rw [two_mul]
theorem mult_nsmul {f : Hom X.X Y.X} {m : ℕ} (h : Mult c c' f m) (n : ℕ) : Mult c c' (n • f) (n ^ 2 * m) := by
  intro T s x y
  rw [Hom.app_nsmul, Hom.app_nsmul, Cl.bil_nsmul_left, Cl.bil_nsmul_right, h, smul_smul, smul_smul]
  congr 1; ring
theorem mult_comp {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} {m n : ℕ} (h : Mult c c' f m) (h' : Mult c' c'' f' n) :
    Mult c c'' (Hom.comp f' f) (n * m) := by
  intro T s x y
  rw [Hom.comp_app, Hom.comp_app, h', h, smul_smul]
theorem mult_mul (X : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (r : ℕ) : Mult c c (L.mul X r) (L.l ^ (2 * r)) := by
  intro T s x y
  rw [Hom.app_nsmul_id, Hom.app_nsmul_id, Cl.bil_nsmul_left, Cl.bil_nsmul_right, smul_smul]
  congr 1; ring
theorem isogenyAt_mul (X : AbelianSchemeWithAction O R g) (c : Cl.Pic X.X.A) (r : ℕ) : L.AtW w r c c (L.mul X r) :=
  ⟨mul_lin L X r, ⟨L.mul X r, by rw [mul_mul', two_mul']⟩, mult_mul L X c r,
    fun u _ _ => ⟨dividesAt_refl L u _, dividesAt_refl L u _⟩⟩
variable {L}
theorem isQuasiInvertible_of_isogenyAtPlace {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) : IsLinearQuasiInvertible f := by
  obtain ⟨f', e⟩ := h.qi
  exact ⟨h.lin, f', _, pow_pos (l_pos L) _, e⟩
theorem atPlace_conj {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) : L.AtW (L.c w) r c c' f :=
  ⟨h.lin, h.qi, h.mult, fun u h1 h2 => h.off u (by rwa [L.cc] at h2) h1⟩
theorem isogenyAt_pow_smul {r : ℕ} {f : Hom X.X Y.X} (h : L.AtW w r c c' f) (s : ℕ) : L.AtW w (s + r) c c' (L.l ^ s • f) := by
  obtain ⟨f', e⟩ := h.qi
  refine ⟨smul_lin h.lin _, ⟨L.l ^ s • f', ?_⟩, ?_, fun u h1 h2 => ?_⟩
  · rw [Hom.nsmul_comp, Hom.comp_nsmul, e, smul_smul, ← pow_add]; exact mul_eq L X (by omega)
  · have := mult_nsmul h.mult (L.l ^ s)
    have e2 : L.l ^ (2 * (s + r)) = (L.l ^ s) ^ 2 * L.l ^ (2 * r) := by ring
    rwa [e2]
  · have := h.off u h1 h2
    rw [mul_add']
    exact ⟨(dividesAt_nsmul_iff L (pow_pos (l_pos L) _)).2 this.1, (dividesAt_nsmul_iff L (pow_pos (l_pos L) _)).2 this.2⟩
theorem isogenyAt_comp {r s : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (h : L.AtW w r c c' f) (h' : L.AtW w s c' c'' f') :
    L.AtW w (r + s) c c'' (Hom.comp f' f) := by
  obtain ⟨k, e⟩ := h.qi
  obtain ⟨k', e'⟩ := h'.qi
  have lp := pow_pos (l_pos L) s
  refine ⟨fun b => ?_, ⟨Hom.comp k k', ?_⟩, ?_, fun u h1 h2 => ?_⟩
  · rw [Hom.comp_assoc, h.lin b, ← Hom.comp_assoc, h'.lin b, Hom.comp_assoc]
  · rw [Hom.comp_assoc, ← Hom.comp_assoc k', e', Hom.nsmul_id_comp, Hom.comp_nsmul, e]
    exact mul_eq L X (by omega)
  · have := mult_comp h.mult h'.mult
    have e2 : L.l ^ (2 * (r + s)) = L.l ^ (2 * s) * L.l ^ (2 * r) := by ring
    rwa [e2]
  · have a := h.off u h1 h2
    have b := h'.off u h1 h2
    have t1 := dividesAt_comp_right L h.lin b.1
    have t2 := dividesAt_comp_right L h.lin b.2
    rw [Hom.nsmul_id_comp] at t1 t2
    rw [add_comm r s, mul_add']
    exact ⟨dividesAt_trans L t1 ((dividesAt_nsmul_iff L lp).2 a.1), dividesAt_trans L ((dividesAt_nsmul_iff L lp).2 a.2) t2⟩
theorem isogenyAt_symm_of_comp_eq_mul (hA : AdjCalc) {r : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} (h : L.AtW w r c c' f)
    (e : Hom.comp f' f = L.mul X (2 * r)) : L.AtW w r c' c f' := by
  have lp := pow_pos (l_pos L) (2 * r)
  obtain ⟨hq, e'⟩ := q_flip lp h.lin e
  refine ⟨hq.1, ⟨f, e'⟩, ((hA R g X.X Y.X c c').1 f f' _ lp h.mult e).2, fun u h1 h2 => ?_⟩
  obtain ⟨⟨b, ρ, hU, he⟩, ⟨b', σ, hU', he'⟩⟩ := h.off u h1 h2
  have hr := pow_pos (l_pos L) r
  refine ⟨⟨b', σ, hU', cancel (isQuasiInvertible_of_isogenyAtPlace h).2 ?_⟩, ⟨b, ρ, hU, cancel (isQuasiInvertible_of_isogenyAtPlace h).2 ?_⟩⟩
  · rw [Hom.comp_assoc, Hom.comp_assoc, ← h.lin b', he', e, Hom.comp_nsmul_id, Hom.nsmul_id_comp, Hom.comp_nsmul_id, two_mul, pow_add, mul_smul]
  · rw [Hom.comp_assoc, Hom.comp_assoc, ← h.lin b, ← Hom.comp_assoc, e, Hom.nsmul_id_comp, Hom.nsmul_id_comp,
      Hom.comp_nsmul, ← he, Hom.nsmul_id_comp, two_mul, pow_add, mul_smul]
theorem cop_pow {t : ℕ} (ht : ¬ L.l ∣ t) (n : ℕ) : Nat.Coprime t (L.l ^ n) :=
  Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht).symm
theorem isogenyAt_of_comp (hA : AdjCalc) {r s t : ℕ} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (h : L.AtW w r c c' f) (ht : ¬ L.l ∣ t)
    (hP : IsPol Y c' t) (h2 : L.AtW w (r + s) c c'' (Hom.comp f' f)) : L.AtW w s c' c'' f' := by
  have hq := isQuasiInvertible_of_isogenyAtPlace h
  have hq2 := isQuasiInvertible_of_isogenyAtPlace h2
  have hM := pow_pos (l_pos L) (2 * r)
  have hS := pow_pos (l_pos L) (2 * (r + s))
  have lp := pow_pos (l_pos L) s
  obtain ⟨k₁, e₁⟩ := h.qi
  obtain ⟨k₂, e₂⟩ := h2.qi
  have em : L.l ^ (2 * r) * L.l ^ (2 * s) = L.l ^ (2 * (r + s)) := by ring
  have hmul : Mult c' c'' f' (L.l ^ (2 * s)) := (hA R g X.X Y.X c c').2.2.1 Z.X c'' f k₁ f' _ _ _ hM hM e₁ h.mult (by rw [em]; exact h2.mult)
  have hlin := lin_cancel hq h2.lin
  have a₁ := (hA R g X.X Y.X c c').1 f k₁ _ hM h.mult e₁
  have a₂ := (hA R g X.X Z.X c c'').1 _ k₂ _ hS h2.mult e₂
  have fl₁ := (q_flip hM h.lin e₁).2
  have fl₂ := (q_flip hS h2.lin e₂).2
  have a₃ := (hA R g Z.X X.X c'' c).1 k₂ _ _ hS a₂.2 fl₂
  have hadj : Adj c'' c' (Hom.comp f k₂) (L.l ^ (2 * r) • f') := by
    intro T σ z y
    have e3 : Hom.app f σ (Hom.app k₁ σ y) = L.l ^ (2 * r) • y := by
      rw [← Hom.comp_app, fl₁, Hom.app_nsmul_id]
    rw [Hom.comp_app, a₁.1, a₃.1, Hom.comp_app, e3, map_nsmul, Hom.app_nsmul]
  obtain ⟨k, hk⟩ := (hA R g Z.X Y.X c'' c').2.2.2 O Y.i t _ _ _ f' hP hM (cop_pow ht _) hadj rfl
  have e4 : Hom.comp (Hom.comp f k₂) f' = L.l ^ (2 * (r + s)) • Hom.id Y.X := cancel hq.2 (by
    rw [Hom.comp_assoc, Hom.comp_assoc, e₂, Hom.comp_nsmul_id, Hom.nsmul_id_comp])
  refine ⟨hlin, ⟨k, tors_free hM ?_⟩, hmul, fun u h1 h3 => ?_⟩
  · rw [← Hom.nsmul_comp, ← hk, e4, ← em, mul_smul]
  · have a := h.off u h1 h3
    have b := h2.off u h1 h3
    rw [add_comm r s, mul_add'] at b
    have hp := dividesAt_nsmul_iff L (f₁ := f) (f₂ := L.mul X r) (u := u) lp
    have hp' := dividesAt_nsmul_iff L (f₁ := L.mul X r) (f₂ := f) (u := u) lp
    refine ⟨(dividesAt_comp_right_iff L hq).1 ?_, (dividesAt_comp_right_iff L hq).1 ?_⟩
    · rw [Hom.nsmul_id_comp]; exact dividesAt_trans L b.1 (hp'.2 a.2)
    · rw [Hom.nsmul_id_comp]; exact dividesAt_trans L (hp.2 a.1) b.2
theorem isogenyAt_of_pow_smul (hA : AdjCalc) {s t d : ℕ} {f₀ : Hom X.X Y.X} (ht : ¬ L.l ∣ t) (hP : IsPol X c t)
    (h : L.AtW w (s + d) c c' (L.l ^ s • f₀)) : L.AtW w d c c' f₀ := by
  have lp := pow_pos (l_pos L) s
  have hM := pow_pos (l_pos L) (2 * (s + d))
  obtain ⟨k, e⟩ := h.qi
  have a₁ := (hA R g X.X Y.X c c').1 _ k _ hM h.mult e
  have fl := (q_flip hM h.lin e).2
  have a₂ := (hA R g Y.X X.X c' c).1 k _ _ hM a₁.2 fl
  obtain ⟨k₀, hk⟩ := (hA R g Y.X X.X c' c).2.2.2 O X.i t _ _ _ f₀ hP lp (cop_pow ht _) a₂.1 rfl
  refine ⟨fun b => tors_free lp ?_, ⟨k₀, tors_free lp (tors_free lp ?_)⟩, ?_, fun u h1 h2 => ?_⟩
  · have := h.lin b
    rwa [Hom.nsmul_comp, Hom.comp_nsmul] at this
  · rw [hk, Hom.nsmul_comp, Hom.comp_nsmul] at e
    rw [e]
    simp only [SplitPlaceIdempotents.mul, smul_smul, ← pow_add]
    congr 2; omega
  · refine (hA R g X.X Y.X c c').2.1 f₀ _ _ lp ?_
    have e2 : (L.l ^ s) ^ 2 * L.l ^ (2 * d) = L.l ^ (2 * (s + d)) := by ring
    rw [e2]; exact h.mult
  · have a := h.off u h1 h2
    rw [mul_add'] at a
    exact ⟨(dividesAt_nsmul_iff L lp).1 a.1, (dividesAt_nsmul_iff L lp).1 a.2⟩
end IwahoriModel.IsogenyAtPlaceCancellation
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.IsogenyAtPlaceCancellation
theorem isogenyAt_calculus_of_adjoint (hA : AdjCalc) : AtCalc := by
  intro O _ _ _ _ _ W _ L g R _ _ w X Y Z c c' c''
  refine ⟨isogenyAt_mul L X c, fun r f h => ⟨isQuasiInvertible_of_isogenyAtPlace h, atPlace_conj h, isogenyAt_pow_smul h, fun s f' => isogenyAt_comp h,
    fun s t f' ht hP => isogenyAt_of_comp hA h ht hP, fun f' => isogenyAt_symm_of_comp_eq_mul hA h, fun s t f₀ ht hP he hs => ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  subst he
  exact isogenyAt_of_pow_smul hA ht hP h
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.DifferentialTangentAction
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {κ : Type} [Field κ] {g g' g'' : ℕ}
theorem isDifferential_comp₃ {X : AbS κ g} {Y : AbS κ g'} {Z : AbS κ g''} {d : X.Lie} {d' : Y.Lie} {d'' : Z.Lie}
    {φ : Hom X Y} {ψ : Hom Y Z} {D : d.V →ₗ[κ] d'.V} {E : d'.V →ₗ[κ] d''.V} (h1 : Lie.IsDifferentialOf d d' φ D)
    (h2 : Lie.IsDifferentialOf d' d'' ψ E) : Lie.IsDifferentialOf d d'' (Hom.comp ψ φ) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, h1, h2]; rfl
theorem isDifferential_add {X : AbS κ g} {Y : AbS κ g'} {d : X.Lie} {d' : Y.Lie} {φ ψ : Hom X Y} {D E : d.V →ₗ[κ] d'.V}
    (h1 : Lie.IsDifferentialOf d d' φ D) (h2 : Lie.IsDifferentialOf d d' ψ E) : Lie.IsDifferentialOf d d' (φ + ψ) (D + E) := fun T _ _ I h a v => by
  rw [Hom.add_app, h1, h2, LinearMap.add_apply, TensorProduct.tmul_add, map_add]
theorem isDifferential_id₂ {X : AbS κ g} (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := fun _ _ _ _ _ _ _ =>
  Hom.app_id _ _
theorem isDifferential_zero {X : AbS κ g} {Y : AbS κ g'} (d : X.Lie) (d' : Y.Lie) : Lie.IsDifferentialOf d d' 0 0 := fun T _ _ I h a v => by
  rw [LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero]; exact Hom.app_zero _ _
theorem isDifferential_unique₃ {X : AbS κ g} {Y : AbS κ g'} {d : X.Lie} {d' : Y.Lie} {φ : Hom X Y} {D E : d.V →ₗ[κ] d'.V}
    (h1 : Lie.IsDifferentialOf d d' φ D) (h2 : Lie.IsDifferentialOf d d' φ E) : D = E :=
  (UnitaryShimuraModels.lieD_holds κ g g' X Y d d' φ).unique h1 h2
theorem exists_isDifferential₂ {X : AbS κ g} {Y : AbS κ g'} (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) :
    ∃ D : d.V →ₗ[κ] d'.V, Lie.IsDifferentialOf d d' φ D := (UnitaryShimuraModels.lieD_holds κ g g' X Y d d' φ).exists
variable {O : Type} [CommRing O]
def actionDifferential {X : AbS κ g} (i : O →+* End X) (d : X.Lie) : O →+* Module.End κ d.V where
  toFun b := Classical.choose (exists_isDifferential₂ d d (End.h (i b)))
  map_one' := isDifferential_unique₃ (Classical.choose_spec (exists_isDifferential₂ d d (End.h (i 1))))
    (by rw [OrderActionQuasiInverse.act_one]; exact isDifferential_id₂ d)
  map_mul' a b := by
    have h1 := Classical.choose_spec (exists_isDifferential₂ d d (End.h (i a)))
    have h2 := Classical.choose_spec (exists_isDifferential₂ d d (End.h (i b)))
    refine isDifferential_unique₃ (Classical.choose_spec (exists_isDifferential₂ d d (End.h (i (a * b))))) ?_
    rw [OrderActionQuasiInverse.act_mul]; exact isDifferential_comp₃ h2 h1
  map_zero' := isDifferential_unique₃ (Classical.choose_spec (exists_isDifferential₂ d d (End.h (i 0))))
    (by rw [OrderActionQuasiInverse.act_zero]; exact isDifferential_zero d d)
  map_add' a b := by
    have h1 := Classical.choose_spec (exists_isDifferential₂ d d (End.h (i a)))
    have h2 := Classical.choose_spec (exists_isDifferential₂ d d (End.h (i b)))
    refine isDifferential_unique₃ (Classical.choose_spec (exists_isDifferential₂ d d (End.h (i (a + b))))) ?_
    rw [OrderActionQuasiInverse.act_add]; exact isDifferential_add h1 h2
theorem isDifferential_actionDifferential {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (b : O) : Lie.IsDifferentialOf d d (End.h (i b)) (actionDifferential i d b) :=
  Classical.choose_spec (exists_isDifferential₂ d d (End.h (i b)))
section proj
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents O W) {V : Type} [AddCommGroup V] [Module κ V]
  (hl : (L.l : κ) = 0) (D : O →+* Module.End κ V)
include hl
theorem differential_prime_eq_zero : D (L.l : O) = 0 := by
  rw [map_natCast]; ext v; rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul κ, hl, zero_smul]; rfl
theorem differential_prime_mul_eq_zero (b : O) : D ((L.l : O) * b) = 0 := by rw [map_mul, differential_prime_eq_zero L hl D, zero_mul]
theorem proj_sum : ∑ u, D (L.e u) = 1 := by
  obtain ⟨b, hb⟩ := L.e_sum
  rw [← map_sum, hb, map_add, map_one, differential_prime_mul_eq_zero L hl D, add_zero]
theorem proj_orth {w u : W} (h : w ≠ u) : D (L.e w) * D (L.e u) = 0 := by
  obtain ⟨b, hb⟩ := L.e_orth w u h
  rw [← map_mul, hb, differential_prime_mul_eq_zero L hl D]
theorem proj_idem (w : W) : D (L.e w) * D (L.e w) = D (L.e w) := by
  have h := congrArg (fun E => D (L.e w) * E) (proj_sum L hl D)
  simp only [mul_one, Finset.mul_sum] at h
  exact (Finset.sum_eq_single w (fun u _ hu => proj_orth L hl D (Ne.symm hu)) (by simp)).symm.trans h
theorem proj_unit {w : W} {b : O} (hb : L.IsUnitAtPlace w b) : ∃ c : κ, c ≠ 0 ∧ D b * D (L.e w) = c • D (L.e w) := by
  obtain ⟨n, b', h⟩ := L.split w b
  have : Nontrivial κ := inferInstance
  have hc : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 hl
  refine ⟨(n : κ), fun h0 => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff κ L.l n).1 h0
    exact hb (k * L.e w + b') (by rw [h, hk]; push_cast; ring)
  · rw [← map_mul, h, map_add, differential_prime_mul_eq_zero L hl D, add_zero, map_mul, map_intCast]
    ext v; simp [Module.End.intCast_apply, Int.cast_smul_eq_zsmul]
end proj
section tang
open UnitaryShimuraModels.FiniteAlgebraDimension
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents O W) (hl : (L.l : κ) = 0)
theorem span_sq : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
  rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
theorem tan_eq {X : AbS κ g} (d : X.Lie) (h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥)
    (v : d.V) : d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v) = tv d v := by
  rw [← map_id (d.τ (DualNumber κ) _ h _)]
  exact d.nat _ _ (AlgHom.id κ _) _ _ h dualNumberEpsIdeal_mul_self₂ _ ⟨DualNumber.eps, rfl⟩ v rfl
theorem act_tangentVector₂ {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (b : O) (v : d.V) :
    orderActionOnPoints i b (tv d v) = tv d (actionDifferential i d b v) := app_tv_eq_tv_of_isD (isDifferential_actionDifferential i d b) v
include hl
theorem idem_dif {X : AbS κ g} (i : O →+* End X) (d : X.Lie) (w : W) : IsIdempotentElem (actionDifferential i d (L.e w)) :=
  proj_idem L hl _ w
theorem primary_tangentVector_iff (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) (w : W) (v : d.V) :
    L.IsPrimaryPoint X w (tv d v) ↔ actionDifferential X.i d (L.e w) v = v := by
  have hP := (idem_dif L hl X.i d w).one_sub
  constructor
  · rintro ⟨n, h1, h2⟩
    cases n with
    | zero =>
      rw [pow_zero, one_smul, ← map_zero (tv d)] at h1
      rw [tangentVector_injective d h1, map_zero]
    | succ n =>
      rw [act_tangentVector₂, ← map_zero (tv d)] at h2
      have h3 := tangentVector_injective d h2
      rw [map_pow, map_sub, map_one, hP.pow_succ_eq n, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h3
      exact h3.symm
  · intro h
    refine ⟨1, ?_, ?_⟩
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul κ, pow_one, hl, zero_smul, map_zero]
    · rw [act_tangentVector₂, pow_one, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, h, sub_self, map_zero]
end tang
section lieW
open UnitaryShimuraModels.FiniteAlgebraDimension
variable {W : Type} [Fintype W] [StarRing O] (L : SplitPlaceIdempotents O W)
theorem lieAlgebraPart_eq_range (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) (w : W) (D : O →+* Module.End κ d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) : L.LieAlgebraPart w X d = LinearMap.range (D (L.e w)) :=
  le_antisymm (iSup₂_le fun D' hD' => by rw [isDifferential_unique₃ hD' (hD _)])
    (le_iSup₂_of_le (D (L.e w)) (hD _) le_rfl)
variable (hl : (L.l : κ) = 0)
include hl
theorem mem_lieAlgebraPart_iff (X : AbelianSchemeWithAction O κ g) (d : X.X.Lie) (w : W) (D : O →+* Module.End κ d.V)
    (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (D b)) (v : d.V) : v ∈ L.LieAlgebraPart w X d ↔ D (L.e w) v = v := by
  rw [lieAlgebraPart_eq_range L X d w D hD]
  refine ⟨?_, fun h => ⟨v, h⟩⟩
  rintro ⟨u, rfl⟩
  exact LinearMap.congr_fun (proj_idem L hl D w) u
theorem mem_tangentKernelAt_iff (X : AbelianSchemeWithAction O κ g) {Y : AbS κ g} (d : X.X.Lie) (h : Hom X.X Y) (w : W) (v : d.V) :
    v ∈ L.TangentKernelAt w X d h ↔ TanIn d (L.KernelAtPlace w h) v := by
  have key : TanIn d (L.KernelAtPlace w h) v ↔ Hom.app h _ (tv d v) = 0 ∧ L.IsPrimaryPoint X w (tv d v) := by
    constructor
    · intro H
      have := H span_sq
      simp only [SplitPlaceIdempotents.KernelAtPlace, tan_eq] at this
      exact this
    · intro H hh
      simp only [SplitPlaceIdempotents.KernelAtPlace, tan_eq]
      exact H
  rw [key, primary_tangentVector_iff L hl, ← mem_lieAlgebraPart_iff L hl X d w (actionDifferential X.i d) (isDifferential_actionDifferential X.i d)]
  simp only [SplitPlaceIdempotents.TangentKernelAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y).1
    obtain ⟨D, hD⟩ := exists_isDifferential₂ d d' h
    rw [app_tv_eq_tv_of_isD hD, h2 d' D hD, map_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun d' D hD => tangentVector_injective d' ?_⟩
    rw [← app_tv_eq_tv_of_isD hD, h1, map_zero]
end lieW
end IwahoriModel.DifferentialTangentAction
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.ModuliPoints.DerivationMonomials
open _root_.DerivedPatching.DerivationMonomials (derOf derOf_apply dn tan_lin)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]
theorem sub_of_grp {S : IwahoriModel.PointSubfunctor X} (h : S.IsGrp) : Sub (X := X) S where
  zero T _ _ := (h T).1
  add T _ _ x y hx hy := by
    have := (h T).2 x (-y) hx (by simpa using (h T).2 0 y (h T).1 hy)
    simpa using this
  neg T _ _ x hx := by simpa using (h T).2 0 x (h T).1 hx
theorem der_ex {S : Fn X} {x₀ : X.P A} (r : Rep X S A x₀) (hS : Sub S) (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0)
    (d : X.Lie) (v : d.V) (hv : S _ (tv d v)) : ∃ h : A →ₐ[κ] DualNumber A, (∀ u, (h u).fst = u) ∧
      P.map X ((dn ε).comp h) x₀ = tv d v := by
  let inc : A →ₐ[κ] DualNumber A := TrivSqZeroExt.inlAlgHom κ A A
  let js : DualNumber κ →ₐ[κ] DualNumber A := dn (Algebra.ofId κ A)
  have hz : P.map X (TrivSqZeroExt.fstHom κ κ κ) (tv d v) = 0 := (exists_tv_eq_iff_map_fst_eq_zero d _).1 ⟨v, rfl⟩
  obtain ⟨h, hh⟩ := r.ex (hS.add _ _ _ (r.mem inc) (r.nat hv js))
  have e1 : (TrivSqZeroExt.fstHom κ A A).comp js = (Algebra.ofId κ A).comp (TrivSqZeroExt.fstHom κ κ κ) :=
    AlgHom.ext fun t => by simp [js]
  have e2 : (TrivSqZeroExt.fstHom κ A A).comp inc = AlgHom.id κ A := AlgHom.ext fun t => by simp [inc]
  have e3 : (dn ε).comp js = AlgHom.id κ _ := AlgHom.ext fun t => by
    ext <;> simp [js, Algebra.ofId_apply]
  have e4 : (dn ε).comp inc = (TrivSqZeroExt.inlAlgHom κ κ κ).comp ε := AlgHom.ext fun t => by
    ext <;> simp [inc]
  refine ⟨h, ?_, ?_⟩
  · have : (TrivSqZeroExt.fstHom κ A A).comp h = AlgHom.id κ A := r.inj (by
      rw [← map_map, hh, map_add, map_map, map_map, e1, e2, ← map_map, hz, map_zero, add_zero, map_id])
    exact fun u => DFunLike.congr_fun this u
  · rw [← map_map, hh, map_add, map_map, map_map, e3, e4, ← map_map, hε, map_zero, zero_add, map_id]
def kk {r : ℕ} (ε : A →ₐ[κ] κ) (D : Fin r → Derivation κ A A) : A →ₐ[κ] TrivSqZeroExt κ (Fin r → κ) where
  toFun u := TrivSqZeroExt.inl (ε u) + TrivSqZeroExt.inr (fun i => ε (D i u))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext i
    · simp
    · simp [TrivSqZeroExt.snd_mul, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
section
variable {r : ℕ}
abbrev sI (κ : Type) [Field κ] (r : ℕ) : Ideal (TrivSqZeroExt κ (Fin r → κ)) := RingHom.ker (TrivSqZeroExt.fstHom κ κ (Fin r → κ))
theorem ideal_mul_self_eq_bot : sI κ r * sI κ r = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  have h1 : a.fst = 0 := ha
  have h2 : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext <;> simp [h1, h2]
def sJ : ((Fin r → κ) →ₗ[κ] κ) →ₗ[κ] (sI κ r →ₗ[κ] κ) :=
  LinearMap.lcomp κ κ ((TrivSqZeroExt.sndHom κ (Fin r → κ)) ∘ₗ (sI κ r).subtype.restrictScalars κ) 
theorem indep_fun {x₀ : X.P A} (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0)
    (d : X.Lie) (b : Fin r → d.V) (hb : LinearIndependent κ b) (D : Fin r → Derivation κ A A)
    (hD : ∀ i, P.map X ((TrivSqZeroExt.map (LinearMap.proj i : (Fin r → κ) →ₗ[κ] κ)).comp (kk ε D)) x₀ = tv d (b i)) :
    LinearIndependent κ fun i => ε.toLinearMap ∘ₗ (D i).toLinearMap := by
  have hy : P.map X (T' := TrivSqZeroExt κ (Fin r → κ) ⧸ sI κ r) (Ideal.Quotient.mkₐ κ (sI κ r)) (P.map X (kk ε D) x₀) = 0 := by
    have : (Ideal.Quotient.mkₐ κ (sI κ r)).comp (kk ε D) = (Algebra.ofId κ _).comp ε := by
      refine AlgHom.ext fun t => Ideal.Quotient.eq.2 ?_
      simp [RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl, kk]
    rw [map_map, this, ← map_map, hε, map_zero]
  obtain ⟨L, hL⟩ := tan_lin d (sI κ r) ideal_mul_self_eq_bot _ hy (fun c => TrivSqZeroExt.map c) sJ (fun c a => by
    have : (a : TrivSqZeroExt κ (Fin r → κ)).fst = 0 := a.2
    ext <;> simp [this, sJ])
  have hLi : ∀ i, L (LinearMap.proj i) = b i := fun i => tangentVector_injective d (by rw [← hL, map_map, hD])
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cc : (Fin r → κ) →ₗ[κ] κ := ∑ i, c i • LinearMap.proj i
  have h1 : (TrivSqZeroExt.map cc).comp (kk ε D) = (TrivSqZeroExt.inlAlgHom κ κ κ).comp ε := AlgHom.ext fun u => by
    have := congrArg (fun l => l u) hc
    ext
    · simp [kk]
    · simpa [kk, cc] using this
  have h2 : L cc = 0 := tangentVector_injective d (by rw [← hL, map_map, h1, ← map_map, hε, map_zero, map_zero])
  have h3 : ∑ i, c i • b i = 0 := by
    rw [← h2]; simp [cc, hLi]
  exact Fintype.linearIndependent_iff.1 hb c h3
end
end IwahoriModel.ModuliPoints.DerivationMonomials
namespace IwahoriModel.ModuliPoints
open _root_.DerivedPatching.DerivationMonomials (derOf derOf_apply dn tan_lin)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension DerivationMonomials
theorem tangent_lower_bound_holds : TanLow := by
  intro κ _ p g n r X d S b hp hp0 hS hO hb hT
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  obtain ⟨A, _, _, x₀, _, hn, hr⟩ := ord_rep hO
  have hs : Sub (X := X) S := sub_of_grp hS
  obtain ⟨ε, hε⟩ := hr.ex (hs.zero κ)
  have hv : ∀ i, S _ (tv d (b i)) := fun i => by
    have := hT i IwahoriModel.DifferentialTangentAction.span_sq
    rwa [IwahoriModel.DifferentialTangentAction.tan_eq] at this
  choose h hf hE using fun i => der_ex hr hs ε hε d (b i) (hv i)
  have hi := indep_fun ε hε d b hb (fun i => derOf (h i) (hf i)) (fun i => by
    rw [← hE i]
    congr 2
    refine AlgHom.ext fun u => ?_
    ext
    · simp [kk, hf]
    · simp [kk, derOf_apply])
  have := lower_alg (p := p) ε _ hi
  simpa [hn] using this
end IwahoriModel.ModuliPoints
end
end
