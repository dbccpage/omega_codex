import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace SemilinearComplexMap
section
variable {S S' : Type} [CommRing S] [CommRing S'] {ψ : S →+* S'}

structure SMap (ψ : S →+* S') (C : NonnegCochainComplex S) (C' : NonnegCochainComplex S') : Type where
  f : ∀ j, C.X j →ₛₗ[ψ] C'.X j
  comm : ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)

variable {C : NonnegCochainComplex S} {C' : NonnegCochainComplex S'}

def SMap.cocyclesMap₂ (g : SMap ψ C C') (j : ℕ) : LinearMap.ker (C.d j) →ₛₗ[ψ] LinearMap.ker (C'.d j) :=
  LinearMap.codRestrict _ ((g.f j).comp (LinearMap.ker (C.d j)).subtype) (fun v => by
    show C'.d j (g.f j v.1) = 0
    rw [← g.comm, LinearMap.mem_ker.mp v.2, map_zero])

def SMap.hmap (g : SMap ψ C C') (j : ℕ) : C.H j →ₛₗ[ψ] C'.H j :=
  Submodule.mapQ _ _ (g.cocyclesMap₂ j) (by
    intro x hx
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    cases j with
    | zero =>
      simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
      simp [SMap.cocyclesMap₂, hx]
    | succ j =>
      simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      exact ⟨g.f j y, by simp [SMap.cocyclesMap₂, ← hy, g.comm]⟩)

theorem SMap.semilinear_cohomologyMap_mk (g : SMap ψ C C') (j : ℕ) (v : LinearMap.ker (C.d j)) :
    g.hmap j (Submodule.Quotient.mk v) = Submodule.Quotient.mk (g.cocyclesMap₂ j v) := rfl

theorem SMap.semilinear_cohomologyMap_bijective (g : SMap ψ C C') (hg : ∀ j, Function.Bijective (g.f j)) (j : ℕ) :
    Function.Bijective (g.hmap j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [SMap.semilinear_cohomologyMap_mk, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
      cases j with
      | zero =>
        simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
        exact (hg 0).1 (by rw [map_zero]; exact hx)
      | succ k =>
        simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
        obtain ⟨y, hy⟩ := hx
        obtain ⟨y0, rfl⟩ := (hg k).2 y
        exact ⟨y0, (hg (k + 1)).1 (by rw [g.comm, hy]; rfl)⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨w, hw⟩ := (hg j).2 z.1
      have hw0 : w ∈ LinearMap.ker (C.d j) := by
        rw [LinearMap.mem_ker]
        apply (hg (j + 1)).1
        rw [g.comm, hw, map_zero]
        exact LinearMap.mem_ker.mp z.2
      exact ⟨Submodule.Quotient.mk ⟨w, hw0⟩, by rw [SMap.semilinear_cohomologyMap_mk]; congr 1; exact Subtype.ext hw⟩

theorem SMap.semilinear_cohomologyMap_naturality {D : NonnegCochainComplex S} {D' : NonnegCochainComplex S'} (g : SMap ψ C C') (g' : SMap ψ D D') (f : NonnegCochainMap C D) (f' : NonnegCochainMap C' D')
    (h : ∀ j v, g'.f j (f.f j v) = f'.f j (g.f j v)) (j : ℕ) (x : C.H j) :
    g'.hmap j (f.hmap j x) = f'.hmap j (g.hmap j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (h j w.1))

def SMap.shF (g : SMap ψ C C') : ∀ j, C.shX j →ₛₗ[ψ] C'.shX j
  | 0 => 0
  | j + 1 => g.f j

theorem SMap.semilinear_shift_bijective (g : SMap ψ C C') (hg : ∀ j, Function.Bijective (g.f j)) : ∀ j, Function.Bijective (g.shF j)
  | 0 => ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun _ => ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩⟩
  | j + 1 => hg j

def SMap.cone (g : SMap ψ C C') {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (h : ∀ j v, g.f j (φ.f j v) = φ'.f j (g.f j v)) :
    SMap ψ (C.cone φ) (C'.cone φ') where
  f j := { toFun := fun v => (g.f j v.1, g.shF j v.2)
           map_add' := fun v w => Prod.ext (map_add _ _ _) (map_add _ _ _)
           map_smul' := fun c v => Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _) }
  comm := by
    intro j v
    obtain ⟨a, b⟩ := v
    refine Prod.ext ?_ ?_
    · exact g.comm j a
    · cases j with
      | zero =>
        have h0 : C.shD 0 b = 0 := rfl
        have h1 : C'.shD 0 (g.shF 0 b) = 0 := rfl
        show g.shF 1 (C.shPhi φ 0 a + C.shD 0 b) = C'.shPhi φ' 0 (g.f 0 a) + C'.shD 0 (g.shF 0 b)
        rw [h0, h1, add_zero, add_zero]
        exact h 0 a
      | succ k =>
        show g.f (k + 1) (φ.f (k + 1) a + -(C.d k) b) = φ'.f (k + 1) (g.f (k + 1) a) + -(C'.d k) (g.f k b)
        simp only [map_add, map_neg, h]
        rw [g.comm k b]

theorem SMap.cone_bij (g : SMap ψ C C') {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} (h : ∀ j v, g.f j (φ.f j v) = φ'.f j (g.f j v))
    (hg : ∀ j, Function.Bijective (g.f j)) (j : ℕ) : Function.Bijective ((g.cone h).f j) := by
  have h2 := g.semilinear_shift_bijective hg j
  exact ⟨fun v w hvw => Prod.ext ((hg j).1 (congrArg Prod.fst hvw)) (h2.1 (congrArg Prod.snd hvw)),
    fun y => let ⟨a, ha⟩ := (hg j).2 y.1; let ⟨b, hb⟩ := h2.2 y.2; ⟨(a, b), Prod.ext ha hb⟩⟩

theorem SMap.cone_nat {D : NonnegCochainComplex S} {D' : NonnegCochainComplex S'} (g : SMap ψ C C') (g' : SMap ψ D D') (f : NonnegCochainMap C D) (f' : NonnegCochainMap C' D')
    {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} {χ : NonnegCochainMap D D} {χ' : NonnegCochainMap D' D'}
    (hg : ∀ j v, g.f j (φ.f j v) = φ'.f j (g.f j v)) (hg' : ∀ j v, g'.f j (χ.f j v) = χ'.f j (g'.f j v))
    (hf : ∀ j v, f.f j (φ.f j v) = χ.f j (f.f j v)) (hf' : ∀ j v, f'.f j (φ'.f j v) = χ'.f j (f'.f j v))
    (h : ∀ j v, g'.f j (f.f j v) = f'.f j (g.f j v)) (j : ℕ) (v : (C.cone φ).X j) :
    (g'.cone hg').f j ((NonnegCochainMap.coneMap f hf).f j v) = (NonnegCochainMap.coneMap f' hf').f j ((g.cone hg).f j v) := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact h k b

end
end SemilinearComplexMap
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SemilinearUltraproductMap
section
variable {H H' : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (H' n)] (U : Ultrafilter ℕ) (ψ : ∀ n, H n ≃+* H' n)
  {X X' : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (X' n)] [∀ n, Module (H' n) (X' n)]

def piS (g : ∀ n, X n →ₛₗ[(ψ n).toRingHom] X' n) : (∀ n, X n) →ₛₗ[(RingEquiv.piCongrRight ψ).toRingHom] (∀ n, X' n) where
  toFun x n := g n (x n)
  map_add' x y := funext fun n => (g n).map_add (x n) (y n)
  map_smul' c x := funext fun n => (g n).map_smulₛₗ (c n) (x n)

def upS (g : ∀ n, X n →ₛₗ[(ψ n).toRingHom] X' n) :
    UPr U H X →ₛₗ[(RingEquiv.piCongrRight ψ).toRingHom] UPr U H' X' :=
  Submodule.mapQ _ _ (piS ψ g) fun x hx => by
    show ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    filter_upwards [hx] with n h
    rw [h]; exact map_zero _

theorem semilinearUltraproductMap_mk (g : ∀ n, X n →ₛₗ[(ψ n).toRingHom] X' n) (x : ∀ n, X n) :
    upS U ψ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (fun n => g n (x n)) := rfl

theorem semilinearUltraproductMap_bijective (g : ∀ n, X n →ₛₗ[(ψ n).toRingHom] X' n) (hg : ∀ n, Function.Bijective (g n)) :
    Function.Bijective (upS U ψ g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [semilinearUltraproductMap_mk, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero]
      show ∀ᶠ n in (U : Filter ℕ), x n = 0
      filter_upwards [show ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0 from hx] with n h
      exact (hg n).1 (by rw [h, map_zero])
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk fun n => ((hg n).2 (y n)).choose,
        by rw [semilinearUltraproductMap_mk]; exact congrArg _ (funext fun n => ((hg n).2 (y n)).choose_spec)⟩

theorem semilinearUltraproductMap_naturality {Y Y' : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)] [∀ n, AddCommGroup (Y' n)]
    [∀ n, Module (H' n) (Y' n)] (g : ∀ n, X n →ₛₗ[(ψ n).toRingHom] X' n) (g' : ∀ n, Y n →ₛₗ[(ψ n).toRingHom] Y' n)
    (f : ∀ n, X n →ₗ[H n] Y n) (f' : ∀ n, X' n →ₗ[H' n] Y' n) (h : ∀ n v, g' n (f n v) = f' n (g n v)) (x : UPr U H X) :
    upS U ψ g' (Pk.upMap U f x) = Pk.upMap U f' (upS U ψ g x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact congrArg Submodule.Quotient.mk (funext fun n => h n (x n))

end
end SemilinearUltraproductMap
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeCohomologyFunctoriality
section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem killEv (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) :
    ∀ᶠ n in (U : Filter ℕ), (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ := by
  obtain ⟨k, hk⟩ := 𝔇.nil a
  filter_upwards [𝔇.lim.eventually (Filter.eventually_ge_atTop k)] with n hn
  exact le_bot_iff.mp (hk ▸ Submodule.smul_mono_left (Ideal.pow_le_pow_right hn))

theorem knMap_comp₂ (𝔇 : PatchedFunctor A Δ Tp U) (n : ℕ) (t : Tp) (u : A) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (j : ℕ) (ha : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥) (hb : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥)
    (hc : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A c.X) = ⊥) (v : 𝔇.FiniteSlopeCohomology n t u a j) :
    Pk.finiteSlopeLevelMap 𝔇 n t u g j (Pk.finiteSlopeLevelMap 𝔇 n t u f j v) = Pk.finiteSlopeLevelMap 𝔇 n t u (g.comp f) j v := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    obtain ⟨⟨x, y⟩, hw⟩ := w
    refine Prod.ext (𝔇.map_comp n f g j x ha hb hc).symm ?_
    cases j with
    | zero => exact Subsingleton.elim (α := PUnit) _ _
    | succ k => exact (𝔇.map_comp n f g k y ha hb hc).symm

theorem kuMap_comp₂ (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) {a b c : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c)
    (j : ℕ) (v : 𝔇.FiniteSlopeUltraproduct t u a j) :
    Pk.finiteSlopeUltraproductMap 𝔇 t u g j (Pk.finiteSlopeUltraproductMap 𝔇 t u f j v) = Pk.finiteSlopeUltraproductMap 𝔇 t u (g.comp f) j v := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    refine (Submodule.Quotient.eq _).2 ?_
    show ∀ᶠ n in (U : Filter ℕ), _
    filter_upwards [killEv 𝔇 a, killEv 𝔇 b, killEv 𝔇 c] with n ha hb hc
    exact sub_eq_zero.2 (knMap_comp₂ 𝔇 n t u f g j ha hb hc (x n))

end
end ConeCohomologyFunctoriality
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LevelNaturality
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}

def patchedSemilinearComparison (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (n : ℕ) (a : FiniteCoefficientModule A Δ) :
    SemilinearComplexMap.SMap (φ n).toRingHom (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))) (𝔇.D n a) where
  f j := { toFun := ε n a j, map_add' := (ε n a j).map_add, map_smul' := hP.lin n a j }
  comm := hP.dif n a

theorem thS (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (n : ℕ) : φ n (𝒳.th t u n) = 𝔇.ut n t - 𝔇.s n u := by
  rw [hP.ut n t, hP.s n u]
  show φ n (MvPolynomial.X t - MvPolynomial.C (𝒳.s n u)) = _
  rw [map_sub]

def patchedConeComparison (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (n : ℕ) (a : FiniteCoefficientModule A Δ) :
    SemilinearComplexMap.SMap (φ n).toRingHom ((cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).cone (mulC _ (𝒳.th t u n)))
      ((𝔇.D n a).cone (𝔇.phi n t u a)) :=
  (patchedSemilinearComparison hP n a).cone (fun j v => by
    show ε n a j (𝒳.th t u n • v) = (𝔇.ut n t - 𝔇.s n u) • ε n a j v
    rw [hP.lin, thS hP t u n])

theorem patchedConeComparison_cohomology_bijective (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (n : ℕ) (a : FiniteCoefficientModule A Δ) (j : ℕ) :
    Function.Bijective ((patchedConeComparison hP t u n a).hmap j) :=
  SemilinearComplexMap.SMap.semilinear_cohomologyMap_bijective _ (SemilinearComplexMap.SMap.cone_bij _ _ fun j => (ε n a j).bijective) j

def depthComparisonMap (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j i : ℕ) :
    ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).UltraproductCohomology₂ U j i →ₛₗ[(RingEquiv.piCongrRight φ).toRingHom]
      𝔇.FiniteSlopeUltraproduct t u (M.q i) j :=
  SemilinearUltraproductMap.upS (X := fun n => ComplexCohomology (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i) j) U φ
    (fun n => (patchedConeComparison hP t u n (M.q i)).hmap j)

theorem depthComparisonMap_bijective (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j i : ℕ) :
    Function.Bijective (depthComparisonMap hP t u M j i) :=
  SemilinearUltraproductMap.semilinearUltraproductMap_bijective (X := fun n => ComplexCohomology (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i) j) U φ
    (fun n => (patchedConeComparison hP t u n (M.q i)).hmap j) fun n => patchedConeComparison_cohomology_bijective hP t u n (M.q i) j

theorem baseNat (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (M : ProfiniteCoefficientModule A Δ) (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ)
    (v : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).X n i').X j) :
    (patchedSemilinearComparison hP n (M.q i)).f j (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).tr n h).f j v) =
      (𝔇.map n (quotientTransition M h)).f j ((patchedSemilinearComparison hP n (M.q i')).f j v) :=
  hP.nat n (M.q i') (M.q i) (quotientTransition M h) j v

theorem coneNat (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ)
    (v : (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i').X j) :
    (patchedConeComparison hP t u n (M.q i)).f j ((((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).tr n h).f j v) =
      (NonnegCochainMap.coneMap (φ := 𝔇.phi n t u (M.q i')) (φ' := 𝔇.phi n t u (M.q i)) (𝔇.map n (quotientTransition M h)) (fun j v => by
        simp only [PatchedFunctor.phi, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul])).f j
        ((patchedConeComparison hP t u n (M.q i')).f j v) :=
  SemilinearComplexMap.SMap.cone_nat (patchedSemilinearComparison hP n (M.q i')) (patchedSemilinearComparison hP n (M.q i)) _ (𝔇.map n (quotientTransition M h)) _ _ (fun _ _ => LinearMap.map_smul _ _ _) _
    (baseNat hP M n h) j v

theorem levelNat (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (n : ℕ) {i i' : ℕ} (h : i ≤ i') (j : ℕ)
    (v : ComplexCohomology (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i') j) :
    (patchedConeComparison hP t u n (M.q i)).hmap j (hm ((((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).tr n h)) j v) =
      Pk.finiteSlopeLevelMap 𝔇 n t u (quotientTransition M h) j ((patchedConeComparison hP t u n (M.q i')).hmap j v) :=
  SemilinearComplexMap.SMap.semilinear_cohomologyMap_naturality _ _ _ _ (coneNat hP t u M n h) j v

theorem depthComparisonMap_naturality (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) {i i' : ℕ} (h : i ≤ i')
    (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).UltraproductCohomology₂ U j i') :
    depthComparisonMap hP t u M j i (upH U (fun n => ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).tr n h) j x) =
      Pk.finiteSlopeUltraproductMap 𝔇 t u (quotientTransition M h) j (depthComparisonMap hP t u M j i' x) :=
  SemilinearUltraproductMap.semilinearUltraproductMap_naturality (X := fun n => ComplexCohomology (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i') j)
    (Y := fun n => ComplexCohomology (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).X n i) j) U φ
    (fun n => (patchedConeComparison hP t u n (M.q i')).hmap j) (fun n => (patchedConeComparison hP t u n (M.q i)).hmap j)
    (fun n => hm ((((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).tr n h)) j)
    (fun n => Pk.finiteSlopeLevelMap 𝔇 n t u (quotientTransition M h) j) (fun n v => levelNat hP t u M n h j v) x

end
end LevelNaturality
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeLimitIsoStatement
def ConeLimitCohomologyIso : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
  (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε →
  ∃ E : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j ≃+ Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j,
    ∀ (c : ∀ n, MvPolynomial Tp (R n)) x, E (c • x) = RingEquiv.piCongrRight φ c • E x
end ConeLimitIsoStatement
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeLimitIsoProof
section
variable {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 Tp} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y}
  {e : P.Δ ≃* Δ} {𝔇 : PatchedFunctor A Δ Tp U} {φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n}
  {ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j}
  (hP : IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε) (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ) (j : ℕ)

def Fo (M : ProfiniteCoefficientModule A Δ) (i : ℕ) : Pk.OpenStableSubmodule M := ⟨M.F i, ⟨i, le_rfl⟩, M.stab i⟩

theorem Fo_antitone {M : ProfiniteCoefficientModule A Δ} {i k : ℕ} (h : i ≤ k) : Fo M k ≤ Fo M i := by exact M.anti h

def filtrationIndex {M : ProfiniteCoefficientModule A Δ} (W : Pk.OpenStableSubmodule M) : ℕ := W.2.1.choose
theorem hW {M : ProfiniteCoefficientModule A Δ} (W : Pk.OpenStableSubmodule M) : Fo M (filtrationIndex W) ≤ W := W.2.1.choose_spec

theorem qHom_comp {M : ProfiniteCoefficientModule A Δ} {W₁ W₂ W₃ : Pk.OpenStableSubmodule M} (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) :
    (Pk.qHom M h₂).comp (Pk.qHom M h₁) = Pk.qHom M (h₁.trans h₂) :=
  Subtype.ext (Submodule.linearMap_qext _ rfl)

def depthComparisonEquiv (i : ℕ) : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).UltraproductCohomology₂ U j i ≃+ 𝔇.FiniteSlopeUltraproduct t u (M.q i) j :=
  AddEquiv.ofBijective (LevelNaturality.depthComparisonMap hP t u M j i).toAddMonoidHom (LevelNaturality.depthComparisonMap_bijective hP t u M j i)

theorem depthComparisonEquiv_apply (i : ℕ) (x) : depthComparisonEquiv hP t u M j i x = LevelNaturality.depthComparisonMap hP t u M j i x := rfl

def yAt (y : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) (i : ℕ) : 𝔇.FiniteSlopeUltraproduct t u (M.q i) j := y.1 (Fo M i)

theorem gMem (y : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) (i i' : ℕ) (h : i ≤ i') :
    upH U (fun n => ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).tr n h) j
      ((depthComparisonEquiv hP t u M j i').symm (yAt t u M j y i')) = (depthComparisonEquiv hP t u M j i).symm (yAt t u M j y i) := by
  apply (depthComparisonEquiv hP t u M j i).injective
  rw [AddEquiv.apply_symm_apply, depthComparisonEquiv_apply, LevelNaturality.depthComparisonMap_naturality, ← depthComparisonEquiv_apply, AddEquiv.apply_symm_apply]
  exact y.2 (Fo M i') (Fo M i) (M.anti h)

def gMap : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j →+ ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j where
  toFun y := (⟨fun i => (depthComparisonEquiv hP t u M j i).symm (yAt t u M j y i), fun i i' h => gMem hP t u M j y i i' h⟩ :
    ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).LimitCohomologySubmodule U j)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem gMap_inj : Function.Injective (gMap hP t u M j) := by
  intro y y' hy
  have h0 : ∀ i, yAt t u M j y i = yAt t u M j y' i := fun i => by
    have : (depthComparisonEquiv hP t u M j i).symm (yAt t u M j y i) = (depthComparisonEquiv hP t u M j i).symm (yAt t u M j y' i) :=
      congrArg (fun x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j => x.1 i) hy
    exact (depthComparisonEquiv hP t u M j i).symm.injective this
  apply Subtype.ext
  funext W
  obtain ⟨i, hi⟩ := W.2.1
  exact (y.2 (Fo M i) W hi).symm.trans ((congrArg (Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M (by exact hi : Fo M i ≤ W)) j) (h0 i)).trans
    (y'.2 (Fo M i) W hi))

def xAt (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) (i : ℕ) :
    ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).UltraproductCohomology₂ U j i := x.1 i

def phW (k : ℕ) (v : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).UltraproductCohomology₂ U j k) : 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule M (Fo M k)) j :=
  LevelNaturality.depthComparisonMap hP t u M j k v

theorem finiteSlopeUltraproductMap_at_level (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) {i k : ℕ} (h : i ≤ k) :
    Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M (Fo_antitone h)) j (phW hP t u M j k (xAt t u M j x k)) =
      phW hP t u M j i (xAt t u M j x i) :=
  (LevelNaturality.depthComparisonMap_naturality hP t u M j h (xAt t u M j x k)).symm.trans (congrArg _ (x.2 i k h))

theorem down (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) {k k' : ℕ} (h : k ≤ k')
    {W : Pk.OpenStableSubmodule M} (hk : Fo M k ≤ W) (hk' : Fo M k' ≤ W) :
    Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M hk) j (phW hP t u M j k (xAt t u M j x k)) =
      Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M hk') j (phW hP t u M j k' (xAt t u M j x k')) := by
  rw [← finiteSlopeUltraproductMap_at_level hP t u M j x h, ConeCohomologyFunctoriality.kuMap_comp₂, qHom_comp]

theorem indep (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) {k k' : ℕ}
    {W : Pk.OpenStableSubmodule M} (hk : Fo M k ≤ W) (hk' : Fo M k' ≤ W) :
    Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M hk) j (phW hP t u M j k (xAt t u M j x k)) =
      Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M hk') j (phW hP t u M j k' (xAt t u M j x k')) :=
  have hm : Fo M (max k k') ≤ W := le_trans (Fo_antitone (le_max_left k k')) hk
  (down hP t u M j x (le_max_left k k') hk hm).trans (down hP t u M j x (le_max_right k k') hk' hm).symm

def zAt (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) (W : Pk.OpenStableSubmodule M) : 𝔇.FiniteSlopeUltraproduct t u (Pk.finiteQuotientModule M W) j :=
  Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M (hW W)) j (phW hP t u M j (filtrationIndex W) (xAt t u M j x (filtrationIndex W)))

theorem zMem (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) (W W' : Pk.OpenStableSubmodule M) (h : W ≤ W') :
    Pk.finiteSlopeUltraproductMap 𝔇 t u (Pk.qHom M h) j (zAt hP t u M j x W) = zAt hP t u M j x W' := by
  unfold zAt
  rw [ConeCohomologyFunctoriality.kuMap_comp₂, qHom_comp]
  exact indep hP t u M j x _ _

def yOf (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j :=
  ⟨zAt hP t u M j x, zMem hP t u M j x⟩

theorem gMap_yOf (x : ((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j) :
    gMap hP t u M j (yOf hP t u M j x) = x := by
  apply Subtype.ext
  funext i
  show (depthComparisonEquiv hP t u M j i).symm (yAt t u M j (yOf hP t u M j x) i) = xAt t u M j x i
  rw [AddEquiv.symm_apply_eq, depthComparisonEquiv_apply]
  exact (indep hP t u M j x (hW (Fo M i)) (Fo_antitone (le_refl i))).trans (finiteSlopeUltraproductMap_at_level hP t u M j x (le_refl i))

theorem gMap_semi (c : ∀ n, MvPolynomial Tp (R n)) (y : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) :
    gMap hP t u M j (RingEquiv.piCongrRight φ c • y) = c • gMap hP t u M j y := by
  apply Subtype.ext
  funext i
  show (depthComparisonEquiv hP t u M j i).symm (RingEquiv.piCongrRight φ c • yAt t u M j y i) = c • (depthComparisonEquiv hP t u M j i).symm (yAt t u M j y i)
  rw [AddEquiv.symm_apply_eq, depthComparisonEquiv_apply, map_smulₛₗ, ← depthComparisonEquiv_apply, AddEquiv.apply_symm_apply]
  rfl

end
end ConeLimitIsoProof

theorem ConeLimitIsoProof.klIso : ConeLimitIsoStatement.ConeLimitCohomologyIso := by
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε t u M j hP
  let G := AddEquiv.ofBijective (ConeLimitIsoProof.gMap hP t u M j)
    ⟨ConeLimitIsoProof.gMap_inj hP t u M j, fun x => ⟨ConeLimitIsoProof.yOf hP t u M j x, ConeLimitIsoProof.gMap_yOf hP t u M j x⟩⟩
  refine ⟨G.symm, fun c x => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  show c • x = ConeLimitIsoProof.gMap hP t u M j (RingEquiv.piCongrRight φ c • G.symm x)
  rw [ConeLimitIsoProof.gMap_semi]
  exact congrArg (c • ·) (G.apply_symm_apply x).symm
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace UniformizerPowerSeriesLemmas
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem maximalIdeal_integers_isPrincipal (fd : FiniteDimensional ℚ_[l] E) : (maximalIdeal (OE E)).IsPrincipal := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  exact ⟨⟨ϖ, le_antisymm (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))⟩⟩

theorem lne : (l : OE E) ≠ 0 := fun h => l_ne (by
  have := congrArg (fun x : OE E => (x : Ql l)) h
  simpa using this)

theorem lmax : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one

theorem integers_isDiscreteValuationRing₃ (fd : FiniteDimensional ℚ_[l] E) : IsDiscreteValuationRing (OE E) :=
  have := noethO fd
  have : IsPrincipalIdealRing (OE E) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := OE E)).out 5 1).1 (maximalIdeal_integers_isPrincipal fd)
  { not_a_field' := fun h => lne ((Submodule.mem_bot _).1 (h ▸ lmax)) }

theorem irreducible_mem_maximalIdeal {ϖ : OE E} (hϖ : Irreducible ϖ) : ϖ ∈ maximalIdeal (OE E) :=
  (mem_maximalIdeal _).2 hϖ.not_isUnit

theorem exists_natCast_eq_irreducible_pow_mul_unit (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (w : (OE E)ˣ), (l : OE E) = ϖ ^ e * w ∧ 0 < e := by
  haveI := integers_isDiscreteValuationRing₃ fd
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible lne hϖ
  refine ⟨n, u, by rw [h, mul_comm], Nat.pos_of_ne_zero fun hn => ?_⟩
  have h1 := lmax (E := E)
  rw [h, hn, pow_zero, mul_one] at h1
  exact (mem_maximalIdeal _).1 h1 u.isUnit

theorem dvd_of_max (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) {o : OE E}
    (ho : o ∈ maximalIdeal (OE E)) : ϖ ∣ o := by
  haveI := integers_isDiscreteValuationRing₃ fd
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ] at ho
  exact Ideal.mem_span_singleton.1 ho

theorem irreducible_dvd_prime (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) : ϖ ∣ (l : OE E) :=
  dvd_of_max fd hϖ lmax

theorem finRes (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) [IsLocalRing (PS E h)] : Finite (ResidueField (PS E h)) := by
  have := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)) 1
  rw [pow_one] at this
  exact this

theorem powerSeries_isAdicComplete (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) [IsLocalRing (PS E h)] :
    IsAdicComplete (maximalIdeal (PS E h)) (PS E h) :=
  (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
end

section
variable {σ O : Type} [CommRing O]

theorem coeffX (i : σ) (m : σ →₀ ℕ) (y : MvPowerSeries σ O) :
    coeff (m + Finsupp.single i 1) (X i * y) = coeff m y := by
  rw [X, add_comm, coeff_add_monomial_mul, one_mul]

theorem divC {a : O} {z : MvPowerSeries σ O} (h : ∀ m, a ∣ coeff m z) : z ∈ Ideal.span {C a} := by
  choose w hw using h
  let W : MvPowerSeries σ O := fun m => w m
  refine Ideal.mem_span_singleton'.2 ⟨W, ?_⟩
  ext m
  rw [coeff_mul_C, hw m, mul_comm]
  rfl

theorem dvd_coeff_of_mem_span_singleton_C {a : O} {z : MvPowerSeries σ O} (h : z ∈ Ideal.span {C a}) (m : σ →₀ ℕ) : a ∣ coeff m z := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [coeff_mul_C]
  exact dvd_mul_left _ _

theorem C_mem_maximalIdeal_mvPowerSeries_iff [IsLocalRing O] {a : O} : (C a : MvPowerSeries σ O) ∈ maximalIdeal _ ↔ a ∈ maximalIdeal O := by
  rw [LocalLiftingRing.A.mem_max, constantCoeff_C]
end
end UniformizerPowerSeriesLemmas
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace GoodPowerSeriesBase
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem C_mem_nonZeroDivisors₂ {σ O : Type} [CommRing O] [IsDomain O] {a : O} (ha : a ≠ 0) :
    (C a : MvPowerSeries σ O) ∈ nonZeroDivisors (MvPowerSeries σ O) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · ext m
    have := congrArg (coeff m) hf
    rw [coeff_C_mul, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_left ha
  · ext m
    have := congrArg (coeff m) hf
    rw [coeff_mul_C, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right ha

theorem goodB_powerSeries (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) (h : ℕ) [IsLocalRing (PS E h)] :
    CompleteLocalCoefficient (PS E h) (C ϖ) := by
  have := noethO fd
  exact ⟨inferInstance, UniformizerPowerSeriesLemmas.powerSeries_isAdicComplete fd h, UniformizerPowerSeriesLemmas.finRes fd h, UniformizerPowerSeriesLemmas.C_mem_maximalIdeal_mvPowerSeries_iff.2 (UniformizerPowerSeriesLemmas.irreducible_mem_maximalIdeal hϖ), C_mem_nonZeroDivisors₂ hϖ.ne_zero⟩

theorem goodBase_integers_of_irreducible (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] :
    CompleteLocalCoefficient (OE E) ϖ := by
  obtain ⟨-, -, hn, -, il, hc, -⟩ := LocalLiftingRing.oEx l E fd
  have hf : Finite (ResidueField (PS E 0)) := UniformizerPowerSeriesLemmas.finRes fd 0
  have e : ResidueField (PS E 0) ≃+* ResidueField (OE E) :=
    ResidueField.mapEquiv (isEmptyEquiv (Fin 0) (OE E)).toRingEquiv
  exact ⟨hn, hc, Finite.of_equiv _ e.toEquiv, UniformizerPowerSeriesLemmas.irreducible_mem_maximalIdeal hϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩

theorem unif (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) (u : OE E) (hu : u ≠ 0) :
    ∃ (h : ℕ) (v : (OE E)ˣ), u = ϖ ^ h * v := by
  have := UniformizerPowerSeriesLemmas.integers_isDiscreteValuationRing₃ fd
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu hϖ
  exact ⟨n, v, by rw [hv, mul_comm]⟩
end
end GoodPowerSeriesBase
end Classicality
end
end
