import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianTorsionPointUniqueness

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms TensorProduct

namespace Inject

theorem nonempty_algHom (R S k : Type) [CommRing R] [CommRing S] [Field k] [IsAlgClosed k] [Algebra R S] [Algebra R k]
    [Algebra.FiniteType R S] [Module.FaithfullyFlat R S] : Nonempty (S →ₐ[R] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k ⊗[R] S)
  letI := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k ((k ⊗[R] S) ⧸ m)
  let f : ((k ⊗[R] S) ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨((f.comp (Ideal.Quotient.mkₐ k m)).restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

def generic (T : Over (Spec (.of R))) : Over.mk (pullback.fst T.hom (specGenericFibreInclusion R K) ≫ T.hom) ⟶ T :=
  Over.homMk (pullback.fst T.hom (specGenericFibreInclusion R K)) rfl

theorem restrict_bijective {X : Over (Spec (.of R))} (hN : NeronModelPropertyBundle R K X.hom) (T : Over (Spec (.of R))) [Smooth T.hom] :
    Function.Bijective fun a : T ⟶ X => generic K T ≫ a := by
  have hb := hN.neronMapping _ T.hom inferInstance
  refine ⟨fun a b e => toPt_injective (hb.1 (Subtype.ext (pullback.hom_ext ?_ ?_))), fun y => ?_⟩
  · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst]
    exact congrArg (·.left) e
  · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
  · obtain ⟨x, hx⟩ := hb.2 ⟨pullback.lift y.left (pullback.snd _ _) ((Over.w y).trans pullback.condition), pullback.lift_snd _ _ _⟩
    have e := genericFibreRestrict_coe_comp_fst X.hom T.hom (K := K) x
    rw [hx] at e
    exact ⟨Over.homMk x.1 x.2, Over.OverMorphism.ext (e.symm.trans (pullback.lift_fst _ _ _))⟩

theorem exists_eq_generic {X : Over (Spec (.of R))} [GrpObj X] [IsSeparated X.hom] [LocallyOfFiniteType X.hom] (hc : (law X).IsCommutative)
    {n : ℕ} (hn : IsUnit (n : R)) (T : Over (Spec (.of R))) [Flat T.hom] {k : Type} [Field k] (z : Spec (.of k) ⟶ T.left) (a b : T ⟶ X)
    (ha : a ^ n = 1) (hb : b ^ n = 1) (e : z ≫ a.left = z ≫ b.left) :
    ∃ (W : Scheme.{0}) (_ : Nonempty W) (w : W ⟶ pullback T.hom (specGenericFibreInclusion R K)),
      w ≫ pullback.fst _ _ ≫ a.left = w ≫ pullback.fst _ _ ≫ b.left := by
  let c := T.left.fromSpecStalk (z (IsLocalRing.closedPoint k))
  let c' : Over.mk (c ≫ T.hom) ⟶ T := Over.homMk c rfl
  have tors (x : T ⟶ X) (hx : x ^ n = 1) : (law X).nsmul _ n (homAsPoint (c' ≫ x)) = (law X).one _ := by
    rw [← toPt_pow, ← MonObj.comp_pow, hx, MonObj.comp_one, toPt_one]
  have := FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq.TorsionPointRigidity.preconnectedSpace_spec_of_isLocalRing
    (T.left.presheaf.stalk (z (IsLocalRing.closedPoint k)))
  have hz : Spec.map (Scheme.stalkClosedPointTo z) ≫ c = z := Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  have e1 : c ≫ a.left = c ≫ b.left := congrArg Subtype.val ((law X).eq_of_isTorsionPoint_of_comp_eq hc n hn (c ≫ T.hom) _ _ (tors a ha) (tors b hb)
    (Spec.map (Scheme.stalkClosedPointTo z)) (by
      change _ ≫ c ≫ a.left = _ ≫ c ≫ b.left
      rw [← Category.assoc, ← Category.assoc, hz, e]))
  have hη : specGenericFibreInclusion R K (IsLocalRing.closedPoint K) ⤳ T.hom (z (IsLocalRing.closedPoint k)) := by
    refine (PrimeSpectrum.le_iff_specializes _ _).1 fun r hr => ?_
    have hr' : algebraMap R K r ∈ IsLocalRing.maximalIdeal K := hr
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, FaithfulSMul.algebraMap_eq_zero_iff] at hr'
    rw [hr']
    exact zero_mem _
  obtain ⟨x, hx, hx'⟩ := Flat.generalizingMap T.hom hη
  obtain ⟨y, rfl⟩ : x ∈ Set.range c := by rw [Scheme.range_fromSpecStalk]; exact hx
  obtain ⟨u, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c ≫ T.hom) (g := specGenericFibreInclusion R K) y _ hx'
  refine ⟨_, ⟨u⟩, pullback.lift (pullback.fst _ _ ≫ c) (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition), ?_⟩
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.assoc, Category.assoc, e1]

theorem encard_le {K₀ L k : Type} [Field K₀] [Field L] [Field k] [Algebra K₀ K] [Algebra K₀ L] (ψ : R →+* k) {A : Over (Spec (.of K₀))} [GrpObj A]
    {A' : Over (Spec (.of K))} [GrpObj A'] {X : Over (Spec (.of R))} [GrpObj X] {q : A'.left ⟶ A.left} {p : A'.left ⟶ X.left}
    (hq : IsBaseChange (algebraMap K₀ K) A A' q) (hp : IsBaseChange (algebraMap R K) X A' p) (hN : NeronModelPropertyBundle R K X.hom)
    (hc : (law X).IsCommutative) {n : ℕ} (hn : IsUnit (n : R)) (T : Over (Spec (.of R))) [Smooth T.hom] (z : specAlongRingHom ψ ⟶ T)
    (m : pullback T.hom (specGenericFibreInclusion R K) ⟶ Spec (.of L)) (hm : m ≫ spA K₀ L = pullback.snd _ _ ≫ spA K₀ K) :
    {y : specOver K₀ L ⟶ A | y ^ n = 1}.encard ≤ {x : specAlongRingHom ψ ⟶ X | x ^ n = 1}.encard := by
  have := hN.separated
  have := hN.locallyOfFiniteType
  obtain ⟨e₁, h₁⟩ := hq.points (Over.mk (pullback.snd T.hom (specGenericFibreInclusion R K))) (m ≫ spA K₀ L) hm
  obtain ⟨e₂, h₂⟩ := hp.points (Over.mk (pullback.snd T.hom (specGenericFibreInclusion R K))) (pullback.fst _ _ ≫ T.hom) pullback.condition
  let m' : Over.mk (m ≫ spA K₀ L) ⟶ specOver K₀ L := Over.homMk m rfl
  obtain ⟨hi, hs⟩ := restrict_bijective K hN T
  choose ext hext using hs
  have hext' (y) : generic K T ≫ ext y = y := hext y
  have tors (y : specOver K₀ L ⟶ A) (hy : y ^ n = 1) : ext (e₂ (e₁.symm (m' ≫ y))) ^ n = 1 := by
    refine hi ?_
    have e : (m' ≫ y) ^ n = 1 := by rw [← MonObj.comp_pow, hy, MonObj.comp_one]
    have e' : e₂ (e₁.symm (m' ≫ y)) ^ n = 1 :=
      (map_pow (e₁.symm.trans e₂) _ n).symm.trans ((congrArg _ e).trans (map_one (e₁.symm.trans e₂)))
    change generic K T ≫ _ = generic K T ≫ _
    rw [MonObj.comp_pow, hext', MonObj.comp_one]
    exact e'
  refine Set.encard_le_encard_of_injOn (f := fun y => z ≫ ext (e₂ (e₁.symm (m' ≫ y)))) (fun y hy => ?_) fun y hy y' hy' E => ?_
  · change (z ≫ _) ^ n = 1
    rw [← MonObj.comp_pow, tors y hy, MonObj.comp_one]
  · obtain ⟨W, _, w, hw⟩ := exists_eq_generic K hc hn T z.left _ _ (tors y hy) (tors y' hy') (congrArg (·.left) E)
    have a₁ (u) : pullback.fst _ _ ≫ (ext (e₂ u)).left = u.left ≫ p := (congrArg (·.left) (hext' (e₂ u))).trans (h₂ u)
    have a₂ (v : specOver K₀ L ⟶ A) : (e₁.symm (m' ≫ v)).left ≫ q = m ≫ v.left :=
      (h₁ _).symm.trans (congrArg (·.left) (e₁.apply_symm_apply (m' ≫ v)))
    have a₃ : w ≫ (e₁.symm (m' ≫ y)).left = w ≫ (e₁.symm (m' ≫ y')).left := by
      refine hp.isPullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans (((congrArg (w ≫ ·) (a₁ _)).symm.trans (hw.trans (congrArg (w ≫ ·) (a₁ _)))).trans (Category.assoc _ _ _).symm)
      · exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ((Over.w _).trans (Over.w _).symm)).trans (Category.assoc _ _ _).symm)
    have : Epi (w ≫ m) := Flat.epi_of_flat_of_surjective _
    refine Over.OverMorphism.ext ((cancel_epi (w ≫ m)).1 ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (a₂ y)).symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) a₃).trans
      ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (a₂ y')).trans (Category.assoc _ _ _).symm)))))

end Inject

theorem inject : LInject := by
  intro R K _ _ _ _ _ _ D A A' q X _ p n N hq hp hN hc hn ⟨S, L, _, _, _, _, _, _, _, _, _, _, _, hle⟩
  refine hle.trans ?_
  generalize (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField D.R'))).comp (IsLocalRing.residue D.R') = ψ
  letI := (ψ.comp (algebraMap R D.R')).toAlgebra
  obtain ⟨s⟩ := Inject.nonempty_algHom R S (AlgebraicClosure (IsLocalRing.ResidueField D.R'))
  have : Smooth (spA R S) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 inferInstance
  have : Smooth (Over.mk (pullback.snd (spA R S) (spA R D.R'))).hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have sq : IsPullback (spA S L) (spA K L) (spA R S) (spA R K) := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R S K L)
  have h₁ : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ spA R S = Spec.map (CommRingCat.ofHom ψ) ≫ spA R D.R' := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact s.commutes r
  have h₂ : specGenericFibreInclusion D.R' D.K' ≫ spA R D.R' = spA K D.K' ≫ spA R K := by
    rw [specGenericFibreInclusion_eq, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (IsScalarTower.algebraMap_apply R D.R' D.K' r).symm.trans (IsScalarTower.algebraMap_apply R K D.K' r)
  have h₃ : (pullback.fst (pullback.snd (spA R S) (spA R D.R')) (specGenericFibreInclusion D.R' D.K') ≫ pullback.fst _ _) ≫ spA R S =
      (pullback.snd _ _ ≫ spA K D.K') ≫ spA R K := by
    rw [Category.assoc, pullback.condition, pullback.condition_assoc, h₂, Category.assoc]
  exact Inject.encard_le D.K' ψ hq hp hN hc (by simpa using hn.map (algebraMap R D.R')) (Over.mk (pullback.snd (spA R S) (spA R D.R')))
    (Over.homMk (pullback.lift _ _ h₁) (pullback.lift_snd _ _ _)) (sq.lift _ _ h₃) (sq.lift_snd _ _ _)

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
