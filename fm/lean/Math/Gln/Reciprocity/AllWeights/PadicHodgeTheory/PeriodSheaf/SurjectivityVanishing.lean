import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.IdempotentSplitting
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DisjointUnions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteColimits
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteColimits

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω}
  (J : EtaleSheafToFunctor.Emb ι φ₀) (Λ : Type) [CommRing Λ] (F : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀))

theorem OntoA.extend {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (F : EtaleCohomologyTheory.Sh Λ Y) (U : Y.Etale) (z : F.obj.obj (Opposite.op U)) :
    ∃ (W : Y.Etale) (i : U ⟶ W) (_ : EtaleCohomologyTheory.top Y ⟶ W) (x : F.obj.obj (Opposite.op W)), F.obj.map i.op x = z := by
  let V : Bool → Y.Etale := fun b => Bool.rec (EtaleCohomologyTheory.top Y) U b
  obtain ⟨W, i, h₁, h₂, h₃⟩ := OntoB.exists_sum V
  obtain ⟨x, hx⟩ := EtaleSheafToFunctor.exists_section_glue_of_disjoint_cover F i h₁ h₂ h₃
    (fun b => Bool.rec (motive := fun b => F.obj.obj (Opposite.op (V b))) 0 z b)
  exact ⟨W, i true, i false, x, hx true⟩

theorem phi_surjective {c c' : TestObjectOverScheme ι f} (u : c ⟶ c') {ε : c.1.A} (hε : IsIdempotentElem ε) (surj : Function.Surjective u.1.g)
    (ker : RingHom.ker u.1.g = Ideal.span {1 - ε}) : Function.Surjective (((EtaleSheafToFunctor.Phi f J Λ).obj F).map u).hom := by
  intro q
  obtain ⟨U, s, z, rfl⟩ := EtaleSheafToFunctor.EtalePullbackFunctoriality.cls_surj Λ F q
  obtain ⟨W, i, j, x, rfl⟩ := OntoA.extend F U z
  have hj : j.left ≫ EtaleCohomologyTheory.eh W = 𝟙 _ := EtaleCohomologyTheory.e_w j
  obtain ⟨t, ht, ht'⟩ := OntoA.glue (EtaleSheafToFunctor.gP u.1) _
    (OntoA.bijective_away (p : c.1.A) (p : c'.1.A) u.1.g (map_natCast _ _) (EtaleSheafToFunctor.gP u.1) (EtaleSheafToFunctor.awayTransitionMap_algebraMap u.1) hε surj ker)
    (EtaleCohomologyTheory.eh W) (EtaleSheafToFunctor.y J c) (s.down.left ≫ i.left) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ EtaleSheafToFunctor.y J c ≫ j.left)
    ((Category.assoc _ _ _).trans ((congrArg (s.down.left ≫ ·) (EtaleCohomologyTheory.e_w i)).trans ((EtaleSheafToFunctor.EtalePullbackFunctoriality.s_w s).trans (EtaleSheafToFunctor.y_map J u).symm)))
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (EtaleSheafToFunctor.y J c ≫ ·) hj).trans (Category.comp_id _)))))
  let t' : (EtaleSheafToFunctor.fb J c).obj W := ULift.up (Over.homMk t ht')
  have e : (EtaleSheafToFunctor.pHom J u).hom.app W t' = (EtaleSheafToFunctor.fb J c').map i s := EtaleSheafToFunctor.EtalePullbackFunctoriality.fibreFunctor_ext ht
  refine ⟨EtaleSheafToFunctor.cls J Λ F W t' (ULift.up x), (EtaleSheafToFunctor.cls_map J Λ F u W t' (ULift.up x)).trans ?_⟩
  rw [e]
  exact (EtaleSheafToFunctor.cls_res J Λ F i s x).symm

theorem phi_eq_zero (Z : Set X) (hZ : IsClosed Z)
    (van : ∀ U : (EtaleSheafToFunctor.GeometricFibre₂ f φ₀).Etale, (∀ x : U.left, (EtaleCohomologyTheory.eh U ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ₀)) x ∉ Z) →
      Subsingleton (F.obj.obj (Opposite.op U)))
    (c : TestObjectOverScheme ι f) (off : ∀ q : PrimeSpectrum c.1.A, (p : c.1.A) ∉ q.asIdeal → c.2.1 q ∉ Z) (m : ((EtaleSheafToFunctor.Phi f J Λ).obj F).obj c) :
    m = 0 := by
  obtain ⟨U, s, z, rfl⟩ := EtaleSheafToFunctor.EtalePullbackFunctoriality.cls_surj Λ F m
  have hs : s.down.left ≫ EtaleCohomologyTheory.eh U ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ₀) = UnitarySimilitudeShimura.spectrumMap₂ (algebraMap c.1.A (EtaleSheafToFunctor.TestRingInvertP c.1)) ≫ c.2.1 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ₀)) (EtaleSheafToFunctor.EtalePullbackFunctoriality.s_w s)).trans (pullback.lift_fst _ _ _))
  obtain ⟨W, i, t₀, ht, hW⟩ := OntoB.exists_open (pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ φ₀)) Z hZ U (EtaleCohomologyTheory.eh U) rfl s.down.left
    ((congrArg (fun g : UnitarySimilitudeShimura.Sp (EtaleSheafToFunctor.TestRingInvertP c.1) ⟶ X => ∀ q, g q ∉ Z) hs).mpr (OntoB.away_notMem (P := EtaleSheafToFunctor.TestRingInvertP c.1) (p : c.1.A) c.2.1 Z off))
  have ht' : t₀ ≫ EtaleCohomologyTheory.eh W = EtaleSheafToFunctor.y J c :=
    (congrArg (t₀ ≫ ·) (EtaleCohomologyTheory.e_w i)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ EtaleCohomologyTheory.eh U) ht).trans (EtaleSheafToFunctor.EtalePullbackFunctoriality.s_w s)))
  let t : (EtaleSheafToFunctor.fb J c).obj W := ULift.up (Over.homMk t₀ ht')
  have e : (EtaleSheafToFunctor.fb J c).map i t = s := EtaleSheafToFunctor.EtalePullbackFunctoriality.fibreFunctor_ext ht
  have := van W (by rw [← EtaleCohomologyTheory.e_w i]; exact hW)
  rw [← e]
  refine (EtaleSheafToFunctor.cls_res J Λ F i t z).symm.trans ?_
  rw [Subsingleton.elim (F.obj.map i.op z) 0]
  exact map_zero (EtaleSheafToFunctor.cls J Λ F W t).hom

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
