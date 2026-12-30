import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients

set_option maxHeartbeats 100000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

def TestRingModPrimePow (c : PerfectTestObject p) (n : ℕ) : Type := c.A ⧸ Ideal.span {(p : c.A) ^ n}

instance (c : PerfectTestObject p) (n : ℕ) : CommRing (TestRingModPrimePow c n) := inferInstanceAs (CommRing (_ ⧸ _))

def TestRingModPrimePow.mk (c : PerfectTestObject p) (n : ℕ) : c.A →+* TestRingModPrimePow c n := Ideal.Quotient.mk _

instance (c : PerfectTestObject p) (n : ℕ) : Algebra (Ainf p) (TestRingModPrimePow c n) := ((TestRingModPrimePow.mk c n).comp (c.o.comp (θ p))).toAlgebra

def TestRingModPrimePow.map {c c' : PerfectTestObject p} (a : c ⟶ c') (n : ℕ) : TestRingModPrimePow c n →ₐ[Ainf p] TestRingModPrimePow c' n :=
  ⟨Ideal.quotientMap _ a.g (by simp [Ideal.span_le]), fun x => congrArg (TestRingModPrimePow.mk c' n) (RingHom.congr_fun (PerfectTestObject.Hom.ho a) (θ p x))⟩

def TestRingModPrimePow.tw (g : Γ p) (c : PerfectTestObject p) (n : ℕ) : TestRingModPrimePow (c.tw g) n →ₛₗ[(AinfSetting p).σ g] TestRingModPrimePow c n where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    have e : c.o (opaqueCopy (σO g) (θ p r)) = c.o (θ p (σA g r)) := by rw [opaqueCopy_eq, θ_σA]
    exact congrArg (fun y => TestRingModPrimePow.mk c n y * (show TestRingModPrimePow c n from x)) e

theorem TestRingModPrimePow.tw_nat (g : Γ p) {c c' : PerfectTestObject p} (u : c ⟶ c') (n : ℕ) (x : TestRingModPrimePow (c.tw g) n) :
    TestRingModPrimePow.tw g c' n (TestRingModPrimePow.map ((twF g).map u) n x) = TestRingModPrimePow.map u n (TestRingModPrimePow.tw g c n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (rfl : TestRingModPrimePow.mk c' n (u.g y) = TestRingModPrimePow.mk c' n (u.g y))

variable (p) in
def cO (n : ℕ) : Coef (testObjectSite p) where
  F :=
    { obj c := ModuleCat.of _ (TestRingModPrimePow c n)
      map a := ModuleCat.ofHom (TestRingModPrimePow.map a n).toLinearMap
      map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
      map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl) }
  a g c := TestRingModPrimePow.tw g c n
  nat g := fun u x => TestRingModPrimePow.tw_nat g u n x

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
