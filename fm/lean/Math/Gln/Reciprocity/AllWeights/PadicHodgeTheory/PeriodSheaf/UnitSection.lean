import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.LocallyConstantFunctions
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.ChangeOfCoefficients
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DirectImage
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor

theorem pull_injective {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {L : C ⥤ C'} {G : C' ⥤ C} (η : 𝟭 C ⟶ L ⋙ G)
    {E : Fab C} {E' : Fab C'} (u : G ⋙ E ⟶ E') (bij : ∀ c, Function.Bijective (E.map (η.app c) ≫ u.app (L.obj c))) (q : ℕ) :
    Function.Injective (pull G u q) := by
  let v : E ⟶ L ⋙ G ⋙ E := Functor.whiskerRight η E
  have e := funext (CoefA.extRestrict_extPostcomp_of_unit (q := q) η u (v ≫ Functor.whiskerLeft L u) fun _ => rfl)
  have h := (CoefA.extPostcomp_bijective (q := q) (P := ZZ C) (v ≫ Functor.whiskerLeft L u) bij).1
  rw [← e] at h
  exact fun x y hxy => h (congrArg (CoefA.rz L) hxy)

variable {p : ℕ} [Fact p.Prime]

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p} {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀}
  {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type} [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}

def one (J : EtaleSheafToFunctor.Emb ι φ₀) (n : ℕ) (c : TestObjectOverScheme ι f) : ((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (cZ p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) n)).obj c :=
  EtaleSheafToFunctor.cls J ℤ_[p] (cZ p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) n) (EtaleCohomologyTheory.top _) (EtaleSheafToFunctor.sTop J c) (ULift.up (EtaleSheafToFunctor.cs (EtaleSheafToFunctor.ZModPowModule p n) (EtaleCohomologyTheory.top _) (1 : ZMod (p ^ n))))

theorem w_one (J : EtaleSheafToFunctor.Emb ι φ₀) (n : ℕ) (c : TestObjectOverScheme ι f) :
    ((EtaleSheafToFunctor.w J n).app c).hom (one J n c) = ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (1 : ZMod (p ^ n))) :=
  EtaleSheafToFunctor.w_cs J n c _ _ 1

theorem map_one' (J : EtaleSheafToFunctor.Emb ι φ₀) (n : ℕ) {c c' : TestObjectOverScheme ι f} (u : c ⟶ c') :
    (((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (cZ p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) n)).map u).hom (one J n c) = one J n c' :=
  (EtaleSheafToFunctor.cls_map J ℤ_[p] _ u _ _ _).trans (congrArg (fun s => EtaleSheafToFunctor.cls J ℤ_[p] (cZ p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) n) (EtaleCohomologyTheory.top _) s
    (ULift.up (EtaleSheafToFunctor.cs (EtaleSheafToFunctor.ZModPowModule p n) (EtaleCohomologyTheory.top _) (1 : ZMod (p ^ n))))) (EtaleSheafToFunctor.sTop_uniq J c' _))

variable {J : EtaleSheafToFunctor.Emb ι φ₀} {J₁ : EtaleSheafToFunctor.Emb ι₁ φ₁} {G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f} {a' : EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀}

variable (J a') in
def directImageUnitSection (n : ℕ) (c : TestObjectOverScheme ι f) : ((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (DirectImageZModPow p a' n)).obj c :=
  (((EtaleSheafToFunctor.Phi f J ℤ_[p]).map (βz p a' n)).app c).hom (one J n c)

theorem map_directImageUnitSection (n : ℕ) {c c' : TestObjectOverScheme ι f} (u : c ⟶ c') :
    (((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (DirectImageZModPow p a' n)).map u).hom (directImageUnitSection J a' n c) = directImageUnitSection J a' n c' :=
  (nat_apply _ u _).symm.trans (congrArg _ (map_one' J n u))

theorem pow_smul_directImageUnitSection (n : ℕ) (c : TestObjectOverScheme ι f) : p ^ n • directImageUnitSection J a' n c = 0 := by
  unfold directImageUnitSection
  rw [← map_nsmul, pow_smul_eq_zero (EtaleSheafToFunctor.w J n) (w_one J n c), map_zero]

theorem locally_eq_nsmul_directImageUnitSection [IsClosedImmersion a'] (n : ℕ) (c : TestObjectOverScheme ι f) (m : ((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (DirectImageZModPow p a' n)).obj c)
    (q : PrimeSpectrum c.1.A) : ∃ ε ∈ (c.1.ult q).U, IsIdempotentElem ε ∧ ∃ j : ℕ, ∀ (c' : TestObjectOverScheme ι f) (u : c ⟶ c'),
      u.1.g (c.1.sh ε) = 1 → (((EtaleSheafToFunctor.Phi f J ℤ_[p]).obj (DirectImageZModPow p a' n)).map u).hom (m - j • directImageUnitSection J a' n c) = 0 :=
  haveI := epi_βz (p := p) a' n
  exists_local' (EtaleSheafToFunctor.w J n) (w_one J n c) _ (EtaleSheafToFunctor.Phi_surj J ℤ_[p] (βz p a' n) c) m q

theorem tau_directImageUnitSection (D : EtaleSheafToFunctor.EtalePullbackFunctoriality.EtalePullbackDatum J J₁ G a') (n : ℕ) {E : Fab (TestObjectOverScheme ι₁ f₁)}
    (v : (ab ℤ_[p]).obj (CategoryOfElements.π (pt ι₁ f₁) ⋙ Lam p n) ⟶ E) (c : TestObjectOverScheme ι₁ f₁) :
    (((EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D ℤ_[p]).app (DirectImageZModPow p a' n) ≫ (EtaleSheafToFunctor.Phi f₁ J₁ ℤ_[p]).map (κz p a' n) ≫ EtaleSheafToFunctor.w J₁ n ≫ v).app c).hom
      (directImageUnitSection J a' n (G.obj c)) = (v.app c).hom (ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (1 : ZMod (p ^ n)))) := by
  have s := congrArg (fun t => (t.app c).hom (one J n (G.obj c))) (square (EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D ℤ_[p]) (βz p a' n) (κz p a' n) (βz_κz a' n))
  have t := EtaleSheafToFunctor.EtalePullbackFunctoriality.tau_cst D ℤ_[p] (EtaleSheafToFunctor.ZModPowModule p n) c (EtaleCohomologyTheory.top _) (EtaleSheafToFunctor.sTop J (G.obj c)) (1 : ZMod (p ^ n))
  exact congrArg (v.app c).hom ((congrArg ((EtaleSheafToFunctor.w J₁ n).app c).hom (s.trans t)).trans (EtaleSheafToFunctor.w_cs J₁ n c _ _ 1))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.ClosedImmersionTensor
