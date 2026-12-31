import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CompletedStructureSheaf
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Reduction

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Red

variable {p : ℕ} [Fact p.Prime]

variable {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ_[p] R₀] [Algebra ℤ_[p] R] [Algebra R₀ R]

def ainfToTestRing (c : PerfectTestObject p) : Ainf p →+* c.A := c.o.comp (θ p)

theorem oA_map_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') (r : Ainf p) : a.g (ainfToTestRing c r) = ainfToTestRing c' (RingHom.id _ r) :=
  RingHom.congr_fun (PerfectTestObject.Hom.ho a) (θ p r)

def idTw (g : Γ p) (c : PerfectTestObject p) : (c.tw g).A →+* c.A := RingHom.id c.A

theorem idTw_oA_eq_oA_galois (g : Γ p) (c : PerfectTestObject p) (r : Ainf p) : idTw g c (ainfToTestRing (c.tw g) r) = ainfToTestRing c ((AinfSetting p).σ g r) := by
  have e : c.o (opaqueCopy (σO g) (θ p r)) = c.o (θ p (σA g r)) := by rw [opaqueCopy_eq, θ_σA]
  exact e

def quotientModPowPresentation (c : PerfectTestObject p) (n : ℕ) : Pres p n (ainfToTestRing c) (TestRingModPrimePow c n) where
  pr := (TestRingModPrimePow.mk c n).toAddMonoidHom
  surj := Ideal.Quotient.mk_surjective
  ker _ := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  smul _ _ := (map_mul (TestRingModPrimePow.mk c n) _ _).symm

theorem map_pr {c c' : PerfectTestObject p} (a : c ⟶ c') (n : ℕ) (x : c.A) : TestRingModPrimePow.map a n ((quotientModPowPresentation c n).pr x) = (quotientModPowPresentation c' n).pr (a.g x) := rfl

theorem twist_quotientModPowPresentation_proj (g : Γ p) (c : PerfectTestObject p) (n : ℕ) (x : (c.tw g).A) : TestRingModPrimePow.tw g c n ((quotientModPowPresentation (c.tw g) n).pr x) = (quotientModPowPresentation c n).pr (idTw g c x) := rfl

def yA (c : (padicAlgebraPoints p R).site.C) : R →+* c.1.A := c.2.1

theorem comp_yA_naturality {c c' : (padicAlgebraPoints p R).site.C} (a : c ⟶ c') : a.1.g.comp (yA c) = yA c' := congrArg Subtype.val a.2

theorem idTw_comp_yA (g : Γ p) (c : (padicAlgebraPoints p R).site.C) : (idTw g c.1).comp (yA (((padicAlgebraPoints p R).tw g).obj c)) = yA c := RingHom.id_comp _

variable [Module.Finite R₀ R]

variable (p R₀ R) in
def normalisationModPowFunctor (n : ℕ) : (padicAlgebraPoints p R₀).site.C ⥤ ModuleCat.{0} (Ainf p) where
  obj c := ModuleCat.of _ (NormalisationModPow p n R (ainfToTestRing c.1) (yA c))
  map a := ModuleCat.ofHom (NormalisationModPow.map p n R (RingHom.id _) a.1.g (comp_yA_naturality a) (oA_map_naturality a.1))
  map_id c := ModuleCat.hom_ext (LinearMap.ext fun x => NormalisationModPow.map_id _ (fun _ => rfl) (comp_yA_naturality (𝟙 c)) (oA_map_naturality (𝟙 c.1)) x)
  map_comp a b := ModuleCat.hom_ext (LinearMap.ext fun x =>
    NormalisationModPow.map_comp a.1.g b.1.g (a ≫ b).1.g (fun _ => rfl) (comp_yA_naturality a) (comp_yA_naturality b) (comp_yA_naturality (a ≫ b)) (oA_map_naturality a.1) (oA_map_naturality b.1) (oA_map_naturality (a ≫ b).1) x)

variable (p R₀ R) in
def normalisationModPowCoefficient (n : ℕ) : Coef (padicAlgebraPoints p R₀).site where
  F := normalisationModPowFunctor p R₀ R n
  a g c := NormalisationModPow.map p n R ((AinfSetting p).σ g) (idTw g c.1) (idTw_comp_yA g c) (idTw_oA_eq_oA_galois g c.1)
  nat g := fun {c c'} u x =>
    NormalisationModPow.map_square (((padicAlgebraPoints p R₀).tw g).map u).1.g (idTw g c'.1) (idTw g c.1) u.1.g (fun _ => rfl) (comp_yA_naturality (((padicAlgebraPoints p R₀).tw g).map u))
      (idTw_comp_yA g c') (idTw_comp_yA g c) (comp_yA_naturality u) (oA_map_naturality (((padicAlgebraPoints p R₀).tw g).map u).1) (idTw_oA_eq_oA_galois g c'.1) (idTw_oA_eq_oA_galois g c.1) (oA_map_naturality u.1) x

variable (cl : ∀ c : PerfectTestObject p, Closed p c.A)

def trH (t : Trace p R₀ R) (n : ℕ) : (normalisationModPowCoefficient p R₀ R n).Hom ((cO p n).on (padicAlgebraPoints p R₀)) where
  u :=
    { app c := ModuleCat.ofHom (tr t (cl c.1) (quotientModPowPresentation c.1 n) (yA c))
      naturality c c' a := ModuleCat.hom_ext (LinearMap.ext fun x =>
        tr_nat t (cl c.1) (cl c'.1) (quotientModPowPresentation c.1 n) (quotientModPowPresentation c'.1 n) a.1.g (comp_yA_naturality a) (oA_map_naturality a.1) (TestRingModPrimePow.map a.1 n) (map_pr a.1 n) x) }
  comm g c x := tr_nat t (cl (c.1.tw g)) (cl c.1) (quotientModPowPresentation (c.1.tw g) n) (quotientModPowPresentation c.1 n) (idTw g c.1) (idTw_comp_yA g c) (idTw_oA_eq_oA_galois g c.1)
    (TestRingModPrimePow.tw g c.1 n) (twist_quotientModPowPresentation_proj g c.1 n) x

variable (R₀) in
def mulH (ρ : R) (n : ℕ) : ((cO p n).on (padicAlgebraPoints p R₀)).Hom (normalisationModPowCoefficient p R₀ R n) where
  u :=
    { app c := ModuleCat.ofHom (mul ρ (quotientModPowPresentation c.1 n) (yA c))
      naturality c c' a := ModuleCat.hom_ext (LinearMap.ext fun x =>
        mul_nat ρ (quotientModPowPresentation c.1 n) (quotientModPowPresentation c'.1 n) a.1.g (comp_yA_naturality a) (oA_map_naturality a.1) (TestRingModPrimePow.map a.1 n) (map_pr a.1 n) x) }
  comm g c x := mul_nat ρ (quotientModPowPresentation (c.1.tw g) n) (quotientModPowPresentation c.1 n) (idTw g c.1) (idTw_comp_yA g c) (idTw_oA_eq_oA_galois g c.1) (TestRingModPrimePow.tw g c.1 n) (twist_quotientModPowPresentation_proj g c.1 n) x

variable (v : (padicAlgebraPoints p R).Hom (padicAlgebraPoints p R₀))

def fg : (padicAlgebraPoints p R).site.C ⥤ (padicAlgebraPoints p R₀).site.C := NatTrans.mapElements v.f

def fgTw (g : Γ p) : fg v ⋙ (padicAlgebraPoints p R₀).tw g ⟶ (padicAlgebraPoints p R).tw g ⋙ fg v where
  app c := ⟨𝟙 (c.1.tw g), ((padicAlgebraPoints p R₀).h.map_id_apply _ _).trans (v.t g c.1 c.2).symm⟩
  naturality _ _ _ := CategoryTheory.Functor.Elements.hom_ext rfl

variable (hv : ∀ c : (padicAlgebraPoints p R).site.C, (yA c).comp (algebraMap R₀ R) = yA ((fg v).obj c))

def counitU (n : ℕ) : fg v ⋙ normalisationModPowFunctor p R₀ R n ⟶ ((cO p n).on (padicAlgebraPoints p R)).F where
  app c := ModuleCat.ofHom (counit (cl c.1) (quotientModPowPresentation c.1 n) (yA c) (hv c))
  naturality c c' a := ModuleCat.hom_ext (LinearMap.ext fun x =>
    counit_nat (cl c.1) (cl c'.1) (quotientModPowPresentation c.1 n) (quotientModPowPresentation c'.1 n) (yA c) (hv c) (yA c') (hv c') a.1.g
      (comp_yA_naturality ((fg v).map a)) (oA_map_naturality a.1) (comp_yA_naturality a) (TestRingModPrimePow.map a.1 n) (map_pr a.1 n) x)

def counitM (n : ℕ) : (normalisationModPowCoefficient p R₀ R n).Map ((cO p n).on (padicAlgebraPoints p R)) where
  G := fg v
  u := counitU cl v hv n
  κ := fgTw v
  comm g c x := counit_nat₂ (cl (c.1.tw g)) (cl c.1) (quotientModPowPresentation (c.1.tw g) n) (quotientModPowPresentation c.1 n) (yA (((padicAlgebraPoints p R).tw g).obj c))
    (hv (((padicAlgebraPoints p R).tw g).obj c)) (yA c) (hv c) (idTw g c.1) (idTw_comp_yA g ((fg v).obj c)) (idTw_oA_eq_oA_galois g c.1) (idTw_comp_yA g c)
    ((fgTw v g).app c).1.g (fun _ => rfl) (comp_yA_naturality ((fgTw v g).app c)) (oA_map_naturality ((fgTw v g).app c).1) (TestRingModPrimePow.tw g c.1 n) (twist_quotientModPowPresentation_proj g c.1 n) x

theorem counitM_bijective (n : ℕ) {c : (padicAlgebraPoints p R₀).site.C} {d : (padicAlgebraPoints p R).site.C} (a : c ⟶ (counitM cl v hv n).G.obj d)
    (h : ∃ e : Hull p R (yA c) ≃+* d.1.A, (∀ x, e (algebraMap c.1.A _ x) = a.1.g x) ∧ ∀ x, e (Hull.r p R (yA c) x) = yA d x) :
    Function.Bijective fun x : (normalisationModPowCoefficient p R₀ R n).F.obj c => (counitM cl v hv n).u.app d ((normalisationModPowCoefficient p R₀ R n).F.map a x) := by
  obtain ⟨e, l, r⟩ := h
  exact counit_bijective (cl d.1) (quotientModPowPresentation d.1 n) (yA d) (hv d) a.1.g (comp_yA_naturality a) (oA_map_naturality a.1) e l r

theorem sum_mul_trace_eq_pow_smul {ι : Type} [Fintype ι] (ρ : ι → R) (t : ι → Trace p R₀ R) {e : ℕ}
    (h : ∀ (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A) (x : Hull p R y),
      ∑ j, (t j).t c y x • Hull.r p R y (ρ j) = (p : A) ^ e • x) (n : ℕ) (c) (x : (normalisationModPowCoefficient p R₀ R n).F.obj c) :
    ∑ j, (mulH R₀ (ρ j) n).u.app c ((trH cl (t j) n).u.app c x) = (p : Ainf p) ^ e • x :=
  sum_mul_tr ρ t (cl c.1) (quotientModPowPresentation c.1 n) (h _ _ (yA c)) x

theorem trace_mul_one_eq_pow_smul (t : Trace p R₀ R) {e : ℕ} (h : ∀ (A : Type) [CommRing A] (c : Closed p A) (y : R₀ →+* A), t.t c y 1 = (p : A) ^ e)
    (n : ℕ) (c) (x : ((cO p n).on (padicAlgebraPoints p R₀)).F.obj c) :
    ∑ _j : Unit, (trH cl t n).u.app c ((mulH R₀ (1 : R) n).u.app c x) = (p : Ainf p) ^ e • x :=
  (Fintype.sum_unique _).trans (tr_mul_one t (cl c.1) (quotientModPowPresentation c.1 n) (h _ _ (yA c)) x)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Red
