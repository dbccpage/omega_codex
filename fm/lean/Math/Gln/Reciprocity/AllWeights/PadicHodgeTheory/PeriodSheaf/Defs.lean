import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients

set_option maxHeartbeats 100000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

def WittIdealKerThetaPowSupPPow (c : PerfectTestObject p) (k n : ℕ) : Ideal (WittVector p c.T) := RingHom.ker c.θ ^ k ⊔ Ideal.span {(p : WittVector p c.T) ^ n}

theorem ker_pow_le {c c' : PerfectTestObject p} (a : c ⟶ c') (k : ℕ) : RingHom.ker c.θ ^ k ≤ (RingHom.ker c'.θ ^ k).comap (WittVector.map a.f.f) :=
  (Ideal.pow_right_mono (J := (RingHom.ker c'.θ).comap (WittVector.map a.f.f))
    (fun x h => (RingHom.congr_fun a.hθ x).symm.trans (by rw [RingHom.comp_apply, show c.θ x = 0 from h, map_zero])) k).trans
    (Ideal.le_comap_pow _ k)

theorem JW_le_comap_wittVector_map {c c' : PerfectTestObject p} (a : c ⟶ c') (k n : ℕ) : WittIdealKerThetaPowSupPPow c k n ≤ (WittIdealKerThetaPowSupPPow c' k n).comap (WittVector.map a.f.f) := by
  refine sup_le ((ker_pow_le a k).trans (Ideal.comap_mono le_sup_left)) ?_
  rw [Ideal.span_le]
  rintro _ rfl
  change WittVector.map a.f.f _ ∈ WittIdealKerThetaPowSupPPow c' k n
  rw [map_pow, map_natCast]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

def AA (c : PerfectTestObject p) (k n : ℕ) : Type := WittVector p c.T ⧸ WittIdealKerThetaPowSupPPow c k n

instance (c : PerfectTestObject p) (k n : ℕ) : CommRing (AA c k n) := inferInstanceAs (CommRing (_ ⧸ _))

def AA.mk (c : PerfectTestObject p) (k n : ℕ) : WittVector p c.T →+* AA c k n := Ideal.Quotient.mk _

instance (c : PerfectTestObject p) (k n : ℕ) : Algebra (Ainf p) (AA c k n) := ((AA.mk c k n).comp (WittVector.map c.s)).toAlgebra

def AA.map {c c' : PerfectTestObject p} (a : c ⟶ c') (k n : ℕ) : AA c k n →ₐ[Ainf p] AA c' k n :=
  ⟨Ideal.quotientMap _ (WittVector.map a.f.f) (JW_le_comap_wittVector_map a k n), fun _ =>
    congrArg (AA.mk c' k n) (WittVector.ext fun _ => RingHom.congr_fun a.f.hs _)⟩

def AA.tw (g : Γ p) (c : PerfectTestObject p) (k n : ℕ) : AA (c.tw g) k n →ₛₗ[(AinfSetting p).σ g] AA c k n where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    have e : WittVector.map (c.s.comp (opaqueCopy (σF g))) r = WittVector.map c.s (σA g r) := by
      rw [opaqueCopy_eq]
      exact WittVector.ext fun _ => rfl
    exact congrArg (fun y => AA.mk c k n y * (show AA c k n from x)) e

theorem AA.tw_nat (g : Γ p) {c c' : PerfectTestObject p} (u : c ⟶ c') (k n : ℕ) (x : AA (c.tw g) k n) :
    AA.tw g c' k n (AA.map ((twF g).map u) k n x) = AA.map u k n (AA.tw g c k n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (rfl : AA.mk c' k n (WittVector.map u.f.f y) = AA.mk c' k n (WittVector.map u.f.f y))

variable (p) in
def cA (k n : ℕ) : Coef (testObjectSite p) where
  F :=
    { obj c := ModuleCat.of _ (AA c k n)
      map a := ModuleCat.ofHom (AA.map a k n).toLinearMap
      map_id c := ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (AA.mk c k n) (WittVector.ext fun _ => rfl))
      map_comp {_ _ c} _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (AA.mk c k n) (WittVector.ext fun _ => rfl)) }
  a g c := AA.tw g c k n
  nat g := fun u x => AA.tw_nat g u k n x

theorem AA.map_mk {c c' : PerfectTestObject p} (u : c ⟶ c') (k n : ℕ) (y : WittVector p c.T) :
    AA.map u k n (AA.mk c k n y) = AA.mk c' k n (WittVector.map u.f.f y) := rfl

theorem AA.tw_mk (g : Γ p) (c : PerfectTestObject p) (k n : ℕ) (y : WittVector p c.T) : AA.tw g c k n (AA.mk (c.tw g) k n y) = AA.mk c k n y := rfl

def kerThetaPowFiltration (c : PerfectTestObject p) (k n j : ℕ) : Submodule (Ainf p) (AA c k n) := ((RingHom.ker c.θ ^ j).map (AA.mk c k n)).restrictScalars (Ainf p)

theorem mem_kerThetaPowFiltration {c : PerfectTestObject p} {k n j : ℕ} {x : AA c k n} : x ∈ kerThetaPowFiltration c k n j ↔ ∃ y ∈ RingHom.ker c.θ ^ j, AA.mk c k n y = x :=
  Ideal.mem_map_iff_of_surjective (AA.mk c k n) Ideal.Quotient.mk_surjective

theorem map_mem_kerThetaPowFiltration {c c' : PerfectTestObject p} (u : c ⟶ c') (k n j : ℕ) (x : AA c k n) (hx : x ∈ kerThetaPowFiltration c k n j) : AA.map u k n x ∈ kerThetaPowFiltration c' k n j := by
  obtain ⟨y, hy, rfl⟩ := mem_kerThetaPowFiltration.1 hx
  exact mem_kerThetaPowFiltration.2 ⟨_, ker_pow_le u j hy, (AA.map_mk u k n y).symm⟩

theorem twist_mem_kerThetaPowFiltration (g : Γ p) (c : PerfectTestObject p) (k n j : ℕ) (x : AA (c.tw g) k n) (hx : x ∈ kerThetaPowFiltration (c.tw g) k n j) :
    AA.tw g c k n x ∈ kerThetaPowFiltration c k n j := by
  obtain ⟨y, hy, rfl⟩ := mem_kerThetaPowFiltration.1 hx
  exact mem_kerThetaPowFiltration.2 ⟨y, hy, (AA.tw_mk g c k n y).symm⟩

variable (p) in
def fil (k n j : ℕ) : (cA p k n).Sub where
  W c := kerThetaPowFiltration c k n j
  map u := map_mem_kerThetaPowFiltration u k n j
  act g c := twist_mem_kerThetaPowFiltration g c k n j

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
