import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Support
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedRetract
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
section

open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization
open TensorProduct

def RestrictedScalarsCarrier {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) (V : ProfiniteCoefficientModule A Δ) : Type := V.X

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A]
instance (V : ProfiniteCoefficientModule A Δ) : AddCommGroup (RestrictedScalarsCarrier S V) := V.ag
instance (V : ProfiniteCoefficientModule A Δ) : Module A (RestrictedScalarsCarrier S V) := V.md
instance (V : ProfiniteCoefficientModule A Δ) : Module S (RestrictedScalarsCarrier S V) := Module.compHom (RestrictedScalarsCarrier S V) (algebraMap S A)
instance (V : ProfiniteCoefficientModule A Δ) : IsScalarTower S A (RestrictedScalarsCarrier S V) :=
  ⟨fun s a v => by
    show (s • a) • v = (algebraMap S A s) • (a • v)
    rw [Algebra.smul_def, mul_smul]⟩

abbrev CoefficientTensorProduct (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) : Type := RestrictedScalarsCarrier S V ⊗[S] N

def tAct (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) : Δ →* Module.End A (CoefficientTensorProduct S V N) where
  toFun δ := AlgebraTensorModule.rTensor S N (V.act δ : RestrictedScalarsCarrier S V →ₗ[A] RestrictedScalarsCarrier S V)
  map_one' := by
    rw [map_one]
    exact AlgebraTensorModule.rTensor_one
  map_mul' δ δ' := by
    rw [map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact AlgebraTensorModule.rTensor_comp (R := S) (N := N) (M := RestrictedScalarsCarrier S V) (P := RestrictedScalarsCarrier S V) (P' := RestrictedScalarsCarrier S V) _ _

def tF (𝔪 : Ideal A) (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) (i : ℕ) : Submodule A (CoefficientTensorProduct S V N) :=
  if ∀ i, Finite (CoefficientTensorProduct S V N ⧸ (𝔪 ^ i • ⊤ : Submodule A (CoefficientTensorProduct S V N))) then 𝔪 ^ i • ⊤ else ⊤

def tens (𝔪 : Ideal A) (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) : ProfiniteCoefficientModule A Δ where
  X := CoefficientTensorProduct S V N
  act := tAct S V N
  F := tF S 𝔪 V N
  anti := by
    intro i j hij
    unfold tF
    split_ifs
    · exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hij)
    · exact le_rfl
  stab := by
    intro i δ v hv
    unfold tF at hv ⊢
    split_ifs at hv ⊢
    · exact Submodule.smul_induction_on hv (fun a ha w _ => by rw [LinearMap.map_smul]; exact Submodule.smul_mem_smul ha trivial)
        (fun x y hx hy => by rw [LinearMap.map_add]; exact Submodule.add_mem _ hx hy)
    · exact trivial
  fin := by
    intro i
    unfold tF
    split_ifs with h
    · exact h i
    · exact Finite.of_subsingleton
end
end KillingAfterLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace SnakeConnectingMap

section
variable {R : Type} [CommRing R] {C₁ C₂ C₃ : NonnegCochainComplex R}

def IsDegreewiseShortExact (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) : Prop :=
  ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧
    LinearMap.range (f.f j) = LinearMap.ker (g.f j)

def IsConnectingElement (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) (j : ℕ) (z : C₃.X j) (x : C₁.X (j + 1)) : Prop :=
  ∃ y, g.f j y = z ∧ f.f (j + 1) x = C₂.d j y

theorem hcls_add_hcls (C : NonnegCochainComplex R) (j : ℕ) (v w : C.X j) (hv : C.d j v = 0) (hw : C.d j w = 0) :
    CochainCone.cocycleClass C j v hv + CochainCone.cocycleClass C j w hw = CochainCone.cocycleClass C j (v + w) (by rw [map_add, hv, hw, add_zero]) := by
  unfold CochainCone.cocycleClass
  rw [← Submodule.Quotient.mk_add]
  rfl

theorem smul_hcls (C : NonnegCochainComplex R) (j : ℕ) (c : R) (v : C.X j) (hv : C.d j v = 0) :
    c • CochainCone.cocycleClass C j v hv = CochainCone.cocycleClass C j (c • v) (by rw [map_smul, hv, smul_zero]) := by
  unfold CochainCone.cocycleClass
  rw [← Submodule.Quotient.mk_smul]
  rfl

theorem hcls_zero_eq_zero (C : NonnegCochainComplex R) (j : ℕ) (h : C.d j 0 = 0) : CochainCone.cocycleClass C j 0 h = 0 := rfl

variable {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : IsDegreewiseShortExact f g)
include hs

theorem comp_apply_eq_zero_of_shortExact (j : ℕ) (v : C₁.X j) : g.f j (f.f j v) = 0 := by
  have h : f.f j v ∈ LinearMap.ker (g.f j) := by
    rw [← (hs j).2.2]
    exact LinearMap.mem_range_self _ v
  exact h

theorem inKer (j : ℕ) (y : C₂.X j) (hy : g.f j y = 0) : ∃ x, f.f j x = y := by
  have h : y ∈ LinearMap.range (f.f j) := by
    rw [(hs j).2.2]
    exact hy
  exact h

theorem pre_cyc {j : ℕ} {z : C₃.X j} {x : C₁.X (j + 1)} (h : IsConnectingElement f g j z x) : C₁.d (j + 1) x = 0 := by
  obtain ⟨y, _, hx⟩ := h
  apply (hs (j + 2)).1
  rw [f.comm, hx, C₂.dd, map_zero]

theorem pre_ex (j : ℕ) (z : C₃.X j) (hz : C₃.d j z = 0) : ∃ x, IsConnectingElement f g j z x := by
  obtain ⟨y, hy⟩ := (hs j).2.1 z
  obtain ⟨x, hx⟩ := inKer hs (j + 1) (C₂.d j y) (by rw [g.comm, hy, hz])
  exact ⟨x, y, hy, hx⟩

theorem pre_uniq {j : ℕ} {z : C₃.X j} {x x' : C₁.X (j + 1)} (h : IsConnectingElement f g j z x) (h' : IsConnectingElement f g j z x') :
    x - x' ∈ C₁.B (j + 1) := by
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨y', hy', hx'⟩ := h'
  obtain ⟨w, hw⟩ := inKer hs j (y - y') (by rw [map_sub, hy, hy', sub_self])
  refine ⟨w, ?_⟩
  apply (hs (j + 1)).1
  rw [f.comm, hw, map_sub, map_sub, hx, hx']

omit hs in
theorem pre_add {j : ℕ} {z z' : C₃.X j} {x x' : C₁.X (j + 1)} (h : IsConnectingElement f g j z x) (h' : IsConnectingElement f g j z' x') :
    IsConnectingElement f g j (z + z') (x + x') := by
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨y', hy', hx'⟩ := h'
  exact ⟨y + y', by rw [map_add, hy, hy'], by rw [map_add, map_add, hx, hx']⟩

omit hs in
theorem pre_smul {j : ℕ} (c : R) {z : C₃.X j} {x : C₁.X (j + 1)} (h : IsConnectingElement f g j z x) :
    IsConnectingElement f g j (c • z) (c • x) := by
  obtain ⟨y, hy, hx⟩ := h
  exact ⟨c • y, by rw [map_smul, hy], by rw [map_smul, map_smul, hx]⟩

theorem exists_coboundary_lift (j : ℕ) (v : C₃.X j) (hv : v ∈ C₃.B j) : ∃ u, u ∈ C₂.B j ∧ g.f j u = v := by
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hv
    exact ⟨0, Submodule.zero_mem _, by rw [hv, map_zero]⟩
  | succ k =>
    obtain ⟨w, rfl⟩ := hv
    obtain ⟨y, rfl⟩ := (hs k).2.1 w
    exact ⟨C₂.d k y, ⟨y, rfl⟩, g.comm k y⟩

theorem pre_B (j : ℕ) (z : C₃.X j) (hz : z ∈ C₃.B j) : IsConnectingElement f g j z 0 := by
  obtain ⟨u, hu, hgu⟩ := exists_coboundary_lift hs j z hz
  refine ⟨u, hgu, ?_⟩
  rw [map_zero]
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hu
    rw [hu, map_zero]
  | succ k =>
    obtain ⟨w, rfl⟩ := hu
    rw [C₂.dd]

end
end SnakeConnectingMap
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace SnakeConnectingMap

section
variable {R : Type} [CommRing R] {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃}
  (hs : IsDegreewiseShortExact f g)
include hs

def connectingElement (j : ℕ) (z : LinearMap.ker (C₃.d j)) : C₁.X (j + 1) := (pre_ex hs j z.1 z.2).choose

theorem xz_pre (j : ℕ) (z : LinearMap.ker (C₃.d j)) : IsConnectingElement f g j z.1 (connectingElement hs j z) :=
  (pre_ex hs j z.1 z.2).choose_spec

def connectingMapCocycles (j : ℕ) : LinearMap.ker (C₃.d j) →ₗ[R] C₁.H (j + 1) where
  toFun z := CochainCone.cocycleClass C₁ (j + 1) (connectingElement hs j z) (pre_cyc hs (xz_pre hs j z))
  map_add' z z' := by
    rw [hcls_add_hcls, CochainCone.hcls_eq_hcls_iff]
    exact pre_uniq hs (xz_pre hs j (z + z')) (pre_add (xz_pre hs j z) (xz_pre hs j z'))
  map_smul' c z := by
    rw [RingHom.id_apply, smul_hcls, CochainCone.hcls_eq_hcls_iff]
    exact pre_uniq hs (xz_pre hs j (c • z)) (pre_smul c (xz_pre hs j z))

def connectingMapCohomology (j : ℕ) : C₃.H j →ₗ[R] C₁.H (j + 1) :=
  Submodule.liftQ _ (connectingMapCocycles hs j) (by
    intro z hz
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hz
    rw [LinearMap.mem_ker]
    show CochainCone.cocycleClass C₁ (j + 1) (connectingElement hs j z) (pre_cyc hs (xz_pre hs j z)) = 0
    rw [CochainCone.hcls_eq_zero_iff]
    have h := pre_uniq hs (xz_pre hs j z) (pre_B hs j z.1 hz)
    rwa [sub_zero] at h)

theorem connectingMapCohomology_class {j : ℕ} {z : C₃.X j} (hz : C₃.d j z = 0) {x : C₁.X (j + 1)} (h : IsConnectingElement f g j z x) :
    connectingMapCohomology hs j (CochainCone.cocycleClass C₃ j z hz) = CochainCone.cocycleClass C₁ (j + 1) x (pre_cyc hs h) := by
  show CochainCone.cocycleClass C₁ (j + 1) (connectingElement hs j ⟨z, hz⟩) (pre_cyc hs (xz_pre hs j ⟨z, hz⟩)) = _
  rw [CochainCone.hcls_eq_hcls_iff]
  exact pre_uniq hs (xz_pre hs j ⟨z, hz⟩) h

theorem inj0 : Function.Injective (f.hmap 0) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls C₁ 0 c
  rw [CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_zero_iff] at hc
  simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hc
  have h0 : v = 0 := (hs 0).1 (by rw [hc, map_zero])
  subst h0
  rfl

theorem exMid (j : ℕ) : LinearMap.range (f.hmap j) = LinearMap.ker (g.hmap j) := by
  ext c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨v, hv, rfl⟩ := CochainCone.exists_eq_hcls C₁ j c'
    rw [CochainCone.hmap_cocycleClass, CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_zero_iff, comp_apply_eq_zero_of_shortExact hs]
    exact Submodule.zero_mem _
  · intro hc
    obtain ⟨y, hy, rfl⟩ := CochainCone.exists_eq_hcls C₂ j c
    rw [CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_zero_iff] at hc
    obtain ⟨u, hu, hgu⟩ := exists_coboundary_lift hs j _ hc
    obtain ⟨x, hx⟩ := inKer hs j (y - u) (by rw [map_sub, hgu, sub_self])
    have hdu : C₂.d j u = 0 := by
      cases j with
      | zero =>
        simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hu
        rw [hu, map_zero]
      | succ k =>
        obtain ⟨w, rfl⟩ := hu
        exact C₂.dd k w
    have hxc : C₁.d j x = 0 := (hs (j + 1)).1 (by rw [f.comm, hx, map_sub, hy, hdu, sub_zero, map_zero])
    refine ⟨CochainCone.cocycleClass C₁ j x hxc, ?_⟩
    rw [CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_hcls_iff, hx, sub_sub_cancel_left]
    exact Submodule.neg_mem _ hu

end
end SnakeConnectingMap
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace SnakeConnectingMap

section
variable {R : Type} [CommRing R] {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃}
  (hs : IsDegreewiseShortExact f g)
include hs

theorem exRight (j : ℕ) : LinearMap.range (g.hmap j) = LinearMap.ker (connectingMapCohomology hs j) := by
  ext c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨y, hy, rfl⟩ := CochainCone.exists_eq_hcls C₂ j c'
    rw [CochainCone.hmap_cocycleClass, connectingMapCohomology_class hs _ (x := 0) ⟨y, rfl, by rw [map_zero, hy]⟩]
    rfl
  · intro hc
    obtain ⟨z, hz, rfl⟩ := CochainCone.exists_eq_hcls C₃ j c
    obtain ⟨x, y, hyz, hx⟩ := pre_ex hs j z hz
    rw [connectingMapCohomology_class hs hz ⟨y, hyz, hx⟩, CochainCone.hcls_eq_zero_iff] at hc
    obtain ⟨w, hw⟩ := hc
    have hy' : C₂.d j (y - f.f j w) = 0 := by
      rw [map_sub, ← f.comm, hw, hx, sub_self]
    refine ⟨CochainCone.cocycleClass C₂ j (y - f.f j w) hy', ?_⟩
    rw [CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_hcls_iff, map_sub, comp_apply_eq_zero_of_shortExact hs, sub_zero, hyz, sub_self]
    exact Submodule.zero_mem _

theorem exLeft (j : ℕ) : LinearMap.range (connectingMapCohomology hs j) = LinearMap.ker (f.hmap (j + 1)) := by
  ext c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨z, hz, rfl⟩ := CochainCone.exists_eq_hcls C₃ j c'
    obtain ⟨x, y, hyz, hx⟩ := pre_ex hs j z hz
    rw [connectingMapCohomology_class hs hz ⟨y, hyz, hx⟩, CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_zero_iff, hx]
    exact ⟨y, rfl⟩
  · intro hc
    obtain ⟨x, hxc, rfl⟩ := CochainCone.exists_eq_hcls C₁ (j + 1) c
    rw [CochainCone.hmap_cocycleClass, CochainCone.hcls_eq_zero_iff] at hc
    obtain ⟨y, hy⟩ := hc
    have hz : C₃.d j (g.f j y) = 0 := by
      rw [← g.comm, hy, comp_apply_eq_zero_of_shortExact hs]
    refine ⟨CochainCone.cocycleClass C₃ j (g.f j y) hz, ?_⟩
    rw [connectingMapCohomology_class hs hz ⟨y, rfl, hy.symm⟩]

end

section
variable {R : Type} [CommRing R] {C₁ C₂ C₃ C₁' C₂' C₃' : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃}
  {f' : NonnegCochainMap C₁' C₂'} {g' : NonnegCochainMap C₂' C₃'}

theorem connectingMap_naturality (hs : IsDegreewiseShortExact f g) (hs' : IsDegreewiseShortExact f' g') (h₁ : NonnegCochainMap C₁ C₁') (h₂ : NonnegCochainMap C₂ C₂') (h₃ : NonnegCochainMap C₃ C₃')
    (c₁ : ∀ j v, h₂.f j (f.f j v) = f'.f j (h₁.f j v)) (c₂ : ∀ j v, h₃.f j (g.f j v) = g'.f j (h₂.f j v))
    (j : ℕ) (v : C₃.H j) : connectingMapCohomology hs' j (h₃.hmap j v) = h₁.hmap (j + 1) (connectingMapCohomology hs j v) := by
  obtain ⟨z, hz, rfl⟩ := CochainCone.exists_eq_hcls C₃ j v
  obtain ⟨x, y, hyz, hx⟩ := pre_ex hs j z hz
  rw [connectingMapCohomology_class hs hz ⟨y, hyz, hx⟩, CochainCone.hmap_cocycleClass, CochainCone.hmap_cocycleClass]
  exact connectingMapCohomology_class hs' _ ⟨h₂.f j y, by rw [← c₂, hyz], by rw [← c₁, hx, h₂.comm]⟩

end
end SnakeConnectingMap
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace SnakeConnectingMap

open Classical in
def connectingMapOrZero {R : Type} [CommRing R] {C₁ C₂ C₃ : NonnegCochainComplex R} (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) (j : ℕ) :
    C₃.H j →ₗ[R] C₁.H (j + 1) :=
  if hs : IsDegreewiseShortExact f g then connectingMapCohomology hs j else 0

theorem connectingMapOrZero_eq {R : Type} [CommRing R] {C₁ C₂ C₃ : NonnegCochainComplex R} {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃}
    (hs : IsDegreewiseShortExact f g) (j : ℕ) : connectingMapOrZero f g j = connectingMapCohomology hs j := dif_pos hs

end SnakeConnectingMap

theorem snake_lemma_holds : ChangeOfWeight.Pk.T.Snake := by
  intro R _
  refine ⟨fun {C₁ C₂ C₃} f g j => SnakeConnectingMap.connectingMapOrZero f g j, ?_, ?_⟩
  · intro C₁ C₂ C₃ f g hs
    refine ⟨SnakeConnectingMap.inj0 hs, fun j => ⟨SnakeConnectingMap.exMid hs j, ?_, ?_⟩⟩
    · dsimp only
      rw [SnakeConnectingMap.connectingMapOrZero_eq hs]
      exact SnakeConnectingMap.exRight hs j
    · dsimp only
      rw [SnakeConnectingMap.connectingMapOrZero_eq hs]
      exact SnakeConnectingMap.exLeft hs j
  · intro C₁ C₂ C₃ C₁' C₂' C₃' f g f' g' h₁ h₂ h₃ hs hs' c₁ c₂ j v
    dsimp only
    rw [SnakeConnectingMap.connectingMapOrZero_eq hs, SnakeConnectingMap.connectingMapOrZero_eq hs']
    exact SnakeConnectingMap.connectingMap_naturality hs hs' h₁ h₂ h₃ c₁ c₂ j v

end ChangeOfWeight

end
end
section

open CategoryTheory

namespace ChangeOfWeight

theorem limit_exact_holds : ChangeOfWeight.Pk.T.LimEx := by
  intro R _ J _ hne hd X Y Z α β hfin hex
  have hcd : IsCodirectedOrder J := ⟨fun a b => by
    obtain ⟨c, h1, h2⟩ := hd a b
    exact ⟨c, h1, h2⟩⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext i
    have h : α.f i (x.1 i) ∈ LinearMap.ker (β.f i) := by
      rw [← hex i]
      exact ⟨x.1 i, rfl⟩
    exact h
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    have hyi : ∀ i, y.1 i ∈ LinearMap.range (α.f i) := fun i => by
      rw [hex i, LinearMap.mem_ker]
      exact congrArg (fun z : Z.lim => z.1 i) hy
    let F : J ⥤ Type :=
      { obj := fun i => {v : X.X i // α.f i v = y.1 i}
        map := fun {i j} f => TypeCat.ofHom fun v => ⟨X.m i j (leOfHom f) v.1, by
          rw [α.comm, v.2]
          exact y.2 i j _⟩
        map_id := fun i => by
          ext v
          exact X.m_id i v.1
        map_comp := fun {i j k} f g => by
          ext v
          exact (X.m_comp i j k (leOfHom f) (leOfHom g) v.1).symm }
    have : ∀ i, Finite (F.obj i) := fun i => by
      have := hfin i
      exact Subtype.finite
    have : ∀ i, Nonempty (F.obj i) := fun i => by
      obtain ⟨v, hv⟩ := hyi i
      exact ⟨⟨v, hv⟩⟩
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system F
    refine ⟨⟨fun i => (s i).1, fun i j h => by
      have e := congrArg Subtype.val (hs (homOfLE h))
      exact e⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact (s i).2

end ChangeOfWeight
end
section

noncomputable section
namespace ChangeOfWeight.LocalizedPlainLimit

section
variable {R : Type} [CommRing R] (π : R) {L : Type} [AddCommMonoid L] [Module R L]

theorem locSmul (r : R) (x : L) :
    algebraMap R (Localization (Submonoid.powers π)) r • (LocalizedModule.mk x 1 : LocalizedModule (Submonoid.powers π) L)
      = LocalizedModule.mk (r • x) 1 := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem locPow (w : LocalizedModule (Submonoid.powers π) L) : ∃ (k : ℕ) (x : L),
    (algebraMap R (Localization (Submonoid.powers π)) π) ^ k • w = LocalizedModule.mk x 1 := by
  induction w using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨k, hk⟩ := s.2
    refine ⟨k, x, ?_⟩
    rw [← map_pow, algebraMap_smul, LocalizedModule.smul'_mk]
    have hk' : π ^ k = (s : R) := hk
    have : (π ^ k) • x = (s : R) • x := by rw [hk']
    rw [this]
    exact LocalizedModule.mk_cancel s x
end

section
theorem exFin {A P X : Type} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup X] [Module A X]
    [IsNoetherian A X] (Ψ : P →ₗ[A] X) :
    ∃ s : Finset P, ∀ g, ∃ q ∈ Submodule.span A (s : Set P), Ψ g = Ψ q := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.range Ψ)
  have hpre : ∀ z ∈ S, ∃ q, Ψ q = z := fun z hz =>
    LinearMap.mem_range.1 (hS ▸ Submodule.subset_span hz)
  choose! pre hpre using hpre
  refine ⟨S.image pre, fun g => ?_⟩
  have hg : Ψ g ∈ Submodule.span A (S : Set X) := hS.symm ▸ LinearMap.mem_range_self Ψ g
  have hle : Submodule.span A (S : Set X) ≤ (Submodule.span A ((S.image pre : Finset P) : Set P)).map Ψ :=
    Submodule.span_le.2 fun z hz => ⟨pre z, Submodule.subset_span (by
      simpa using Finset.mem_image_of_mem pre hz), hpre z hz⟩
  obtain ⟨q, hq, hqg⟩ := hle hg
  exact ⟨q, hq, hqg.symm⟩

theorem finSum {A T K ι : Type} [CommRing A] [CommRing T] [AddCommGroup K] [Module T K] (α : A →+* T)
    (p : ℕ) (s : Finset ι) (g : ι → K)
    (h : ∀ x : K, ∃ (N : ℕ) (c : ι → A), ((p : T) ^ N) • x = ∑ y ∈ s, α (c y) • g y) : IsFiniteAfterInvertingP α p K := by
  classical
  refine ⟨s.image g, fun x => ?_⟩
  obtain ⟨N, c, hc⟩ := h x
  refine ⟨N, fun z => ∑ y ∈ s with g y = z, c y, ?_⟩
  rw [hc]
  simp_rw [map_sum, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun y hy => Finset.mem_image_of_mem g hy)
    (fun y => α (c y) • g y)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]
end

theorem killSpan {A T V : Type} [CommRing A] [CommRing T] [AddCommGroup V] [Module T V] [Module A V]
    (α : A →+* T) (hc : ∀ (a : A) (v : V), a • v = α a • v) (θ : T) (S : Set V) (h0 : ∀ y ∈ S, θ • y = 0)
    (w : V) (hw : w ∈ Submodule.span A S) : θ • w = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h0 y hy
  | zero => exact smul_zero θ
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [hc, smul_comm, hx, smul_zero]

theorem ringFin {A T I ι : Type} {L : ι → Type} [CommRing A] [CommRing T] [IsNoetherianRing A] (α : A →+* T) (e : I → T)
    (π : T) (hπ : IsUnit π) [Fintype ι] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module T (V i)]
    [∀ i, Module A (V i)] (hc : ∀ i (a : A) (v : V i), a • v = α a • v) (S : ∀ i, Finset (L i)) (gen : ∀ i, L i → V i) (c : ι → ℕ)
    (hθ : ∀ (g : MvPolynomial I A) i, ∀ y ∈ S i,
      π ^ c i • (MvPolynomial.eval₂Hom α e g) • gen i y ∈ Submodule.span A (gen i '' (S i : Set (L i))))
    (hv : ∀ i (v : V i), ∃ N : ℕ, π ^ N • v ∈ Submodule.span A (gen i '' (S i : Set (L i)))) :
    ∃ s : Finset (MvPolynomial I A), ∀ g, ∃ cf : MvPolynomial I A → A, ∀ i (v : V i),
      MvPolynomial.eval₂Hom α e (g - ∑ x ∈ s, MvPolynomial.C (cf x) * x) • v = 0 := by
  classical
  have : ∀ i, IsNoetherian A (Submodule.span A (gen i '' (S i : Set (L i)))) := fun i =>
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span ((Finset.finite_toSet _).image _))
  let Ψ : MvPolynomial I A →ₗ[A] (∀ i, ∀ _ : S i, Submodule.span A (gen i '' (S i : Set (L i)))) :=
    { toFun := fun g i y => ⟨π ^ c i • (MvPolynomial.eval₂Hom α e g) • gen i y, hθ g i y y.2⟩
      map_add' := fun g g' => by
        funext i y
        apply Subtype.ext
        simp only [map_add, add_smul, smul_add, Pi.add_apply, Submodule.coe_add]
      map_smul' := fun a g => by
        funext i y
        apply Subtype.ext
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C, RingHom.id_apply,
          Pi.smul_apply, Submodule.coe_smul, hc, mul_smul]
        rw [smul_comm (π ^ c i) (α a)] }
  obtain ⟨s, hs⟩ := exFin Ψ
  refine ⟨s, fun g => ?_⟩
  obtain ⟨q, hq, hqg⟩ := hs g
  obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hq
  refine ⟨cf, fun i v => ?_⟩
  have hq' : ∑ x ∈ s, MvPolynomial.C (cf x) * x = q := by
    rw [← hcf]
    simp only [MvPolynomial.smul_eq_C_mul]
  rw [hq']
  have h0 : ∀ y ∈ gen i '' (S i : Set (L i)), MvPolynomial.eval₂Hom α e (g - q) • y = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := congrArg (fun F => ((F i ⟨y, hy⟩ : Submodule.span A (gen i '' (S i : Set (L i)))) : V i)) hqg
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have h2 : π ^ c i • (MvPolynomial.eval₂Hom α e (g - q) • gen i y) = π ^ c i • (0 : V i) := by
      rw [map_sub, sub_smul, smul_sub, h1, sub_self, smul_zero]
    exact (hπ.pow (c i)).smul_left_cancel.1 h2
  obtain ⟨N, hN⟩ := hv i v
  have h3 := killSpan α (hc i) _ _ h0 _ hN
  rw [smul_comm] at h3
  exact (hπ.pow N).smul_left_cancel.1 (by rw [h3, smul_zero])

end ChangeOfWeight.LocalizedPlainLimit
end
end
section

noncomputable section
namespace ChangeOfWeight.LocalizedPlainLimit

section
variable {A R L V : Type} [CommRing A] [CommRing R] (π : R) [AddCommMonoid L] [Module R L] [AddCommGroup V]
  [Module (Localization (Submonoid.powers π)) V]
  (ε : V ≃ₗ[Localization (Submonoid.powers π)] LocalizedModule (Submonoid.powers π) L) (σ : A →+* R)

theorem mkSum (s : Finset L) (coef : L → A) :
    ε.symm (LocalizedModule.mk (∑ y ∈ s, σ (coef y) • y) 1) = ∑ y ∈ s,
      ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) • ε.symm (LocalizedModule.mk y 1) := by
  have h : (LocalizedModule.mk (∑ y ∈ s, σ (coef y) • y) 1 : LocalizedModule (Submonoid.powers π) L) =
      ∑ y ∈ s, algebraMap R (Localization (Submonoid.powers π)) (σ (coef y)) • LocalizedModule.mk y 1 := by
    simp_rw [locSmul, ← LocalizedModule.mkLinearMap_apply]
    rw [map_sum]
  rw [h, map_sum]
  simp only [map_smul, RingHom.comp_apply]

theorem keyV (s : Finset L) (c : ℕ) (hyp : ∀ x : L, ∃ coef : L → A, π ^ c • x = ∑ y ∈ s, σ (coef y) • y)
    (v : V) : ∃ (N : ℕ) (coef : L → A), (algebraMap R (Localization (Submonoid.powers π)) π) ^ N • v =
      ∑ y ∈ s, ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) •
        ε.symm (LocalizedModule.mk y 1) := by
  obtain ⟨k, x, hx⟩ := locPow π (ε v)
  obtain ⟨coef, hc⟩ := hyp x
  refine ⟨c + k, coef, ?_⟩
  rw [← mkSum, ← hc, ← locSmul, ← hx, pow_add, mul_smul, map_pow, ← map_smul, ← map_smul,
    LinearEquiv.symm_apply_apply]

theorem keyOp (s : Finset L) (c : ℕ) (hyp : ∀ x : L, ∃ coef : L → A, π ^ c • x = ∑ y ∈ s, σ (coef y) • y)
    (r : R) (y : L) : ∃ coef : L → A, (algebraMap R (Localization (Submonoid.powers π)) π) ^ c •
      algebraMap R (Localization (Submonoid.powers π)) r • ε.symm (LocalizedModule.mk y 1) =
      ∑ y ∈ s, ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) •
        ε.symm (LocalizedModule.mk y 1) := by
  obtain ⟨coef, hc⟩ := hyp (r • y)
  refine ⟨coef, ?_⟩
  rw [← mkSum, ← hc, ← locSmul, ← locSmul, ← map_smul, ← map_smul, map_pow]
end

end ChangeOfWeight.LocalizedPlainLimit
end
end
section

noncomputable section
namespace ChangeOfWeight

set_option maxHeartbeats 4000000 in
open ChangeOfWeight.LocalizedPlainLimit in
theorem fin0Holds : ChangeOfWeight.T.Fin0 := by
  intro hFc hKill A _ _ _ Δ _ Tp _ U 𝔇 p hp hk hcomp S _ _ sA 𝒦 V hAnch hfin hS
  classical
  have ε : ∀ j, 𝒦.K j V ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j) := fun j => (hAnch V j).some
  have hL : ∀ j, ∃ s : Finset (Pk.PlainCohomologyLimit 𝔇 V j), ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A,
      (((p : ℕ) : ∀ n, 𝔇.H n) ^ 0) • x = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y := by
    intro j
    obtain ⟨s, hs⟩ := hFc A Δ Tp U 𝔇 hk hcomp V hfin j
    refine ⟨s, fun x => ?_⟩
    obtain ⟨coef, h⟩ := hs x
    exact ⟨coef, by rw [pow_zero, one_smul]; exact h⟩
  choose s hsc using hL
  have kill := (hKill A Δ Tp U 𝔇 p hp (1 : Tp) (0 : A) 𝒦 (Or.inr hAnch)).2.1
  choose σ hσ using hS
  have hσK : ∀ j (a : A) (w : 𝒦.K j V), 𝔇.alg p a • w = ((𝔇.alg p).comp sA) (σ a) • w := by
    intro j a w
    have h := kill (a - sA (σ a)) V (hσ a) j w
    rw [map_sub, sub_smul, sub_eq_zero] at h
    exact h
  have hσK' : ∀ j (a : A) (w : 𝒦.K j V), ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (Pi.ringHom fun n => 𝔇.s n)) a • w
      = ((𝔇.alg p).comp sA) (σ a) • w := hσK
  have hpT : ((p : ℕ) : 𝔇.Tr p) = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n) :=
    (map_natCast _ p).symm
  have hV : ∀ j (v : 𝒦.K j V), ∃ (N : ℕ) (coef : Pk.PlainCohomologyLimit 𝔇 V j → S), ((p : ℕ) : 𝔇.Tr p) ^ N • v =
      ∑ y ∈ s j, (((𝔇.alg p).comp sA) (coef y) : 𝔇.Tr p) • (ε j).symm
        (LocalizedModule.mk y (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))) := fun j v => by
    obtain ⟨N, coef, hN⟩ := keyV ((p : ℕ) : ∀ n, 𝔇.H n) (ε j) (Pi.ringHom fun n => 𝔇.s n) (s j) 0 (hsc j) v
    refine ⟨N, fun y => σ (coef y), ?_⟩
    rw [hpT, hN]
    exact Finset.sum_congr rfl fun y _ => hσK j (coef y) _
  have hOp : ∀ j (r : ∀ n, 𝔇.H n) (y0 : Pk.PlainCohomologyLimit 𝔇 V j), ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A,
      algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) r • (ε j).symm
        (LocalizedModule.mk y0 (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))) =
      ∑ y ∈ s j, (((𝔇.alg p).comp sA) (σ (coef y)) : 𝔇.Tr p) • (ε j).symm
        (LocalizedModule.mk y (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))) := by
    intro j r y0
    obtain ⟨coef, hco⟩ := keyOp ((p : ℕ) : ∀ n, 𝔇.H n) (ε j) (Pi.ringHom fun n => 𝔇.s n) (s j) 0 (hsc j) r y0
    rw [pow_zero, one_smul] at hco
    refine ⟨coef, ?_⟩
    rw [hco]
    exact Finset.sum_congr rfl fun y _ => hσK j (coef y) _
  refine ⟨fun j => finSum _ p (s j) _ (hV j), ?_⟩
  intro I e he
  choose f hf using he
  letI : ∀ i : Fin (𝒦.D + 1), Module S (𝒦.K i V) := fun i => Module.compHom _ ((𝔇.alg p).comp sA)
  have hu : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
    rw [hpT]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hG : ∀ g : MvPolynomial I S, MvPolynomial.eval₂Hom ((𝔇.alg p).comp sA) e g =
      algebraMap _ (𝔇.Tr p) (MvPolynomial.eval₂Hom ((Pi.ringHom fun n => 𝔇.s n).comp sA) f g) := by
    intro g
    have he' : e = (algebraMap _ (𝔇.Tr p)) ∘ f := funext hf
    rw [he', MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    rfl
  have hθ : ∀ (g : MvPolynomial I S) (i : Fin (𝒦.D + 1)), ∀ y0 ∈ s i,
      ((p : ℕ) : 𝔇.Tr p) ^ 0 • (MvPolynomial.eval₂Hom ((𝔇.alg p).comp sA) e g) •
        (ε i).symm (LocalizedModule.mk y0 (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))) ∈ Submodule.span S
        ((fun y => (ε i).symm (LocalizedModule.mk y (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)))) '' (s i : Set (Pk.PlainCohomologyLimit 𝔇 V i))) := by
    intro g i y0 hy
    have hco0 := hOp (i : ℕ) (MvPolynomial.eval₂Hom ((Pi.ringHom fun n => 𝔇.s n).comp sA) f g) y0
    obtain ⟨coef, hco⟩ := hco0
    rw [hG, pow_zero, one_smul, hco]
    refine Submodule.sum_mem _ fun y hy' => ?_
    exact Submodule.smul_mem _ (σ (coef y)) (Submodule.subset_span ⟨y, hy', rfl⟩)
  obtain ⟨s', hs'⟩ := ringFin (L := fun i : Fin (𝒦.D + 1) => Pk.PlainCohomologyLimit 𝔇 V i) ((𝔇.alg p).comp sA) e _ hu
    (fun i : Fin (𝒦.D + 1) => 𝒦.K i V) (fun i a v => rfl) (fun i => s i)
    (fun i y => (ε i).symm (LocalizedModule.mk y (1 : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)))) (fun _ => 0) hθ (by
      intro i v
      obtain ⟨N, coef, h⟩ := hV i v
      refine ⟨N, ?_⟩
      rw [h]
      exact Submodule.sum_mem _ fun y hy' => Submodule.smul_mem _ (coef y)
        (Submodule.subset_span ⟨y, hy', rfl⟩))
  refine ⟨s', fun g => ?_⟩
  obtain ⟨cf, hcf⟩ := hs' g
  refine ⟨cf, fun j v => ?_⟩
  by_cases hj : j ≤ 𝒦.D
  · exact hcf ⟨j, Nat.lt_succ_of_le hj⟩ v
  · haveI := 𝒦.top j V (by omega)
    exact Subsingleton.elim _ _

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CoefficientFunctorFiniteness

open IsLocalRing
open AdicFiniteQuotient

section
variable {A : Type} [CommRing A] [IsLocalRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)

theorem exists_maximalIdeal_pow_smul_eq_zero (a : FiniteCoefficientModule A Δ) (j : ℕ) : ∃ N, ∀ b ∈ maximalIdeal A ^ N, ∀ v : Pk.PlainCohomologyUltraproduct 𝔇 a j,
    (Pi.ringHom fun n => 𝔇.s n) b • v = 0 := by
  letI : Module A (Pk.PlainCohomologyUltraproduct 𝔇 a j) := Module.compHom _ (Pi.ringHom fun n => 𝔇.s n)
  haveI := Pk.finite_plainCohomologyUltraproduct 𝔇 a j
  exact kill_pow

theorem exists_eq_sum_smul_nakayama [IsAdicComplete (maximalIdeal A) A] (N : ProfiniteCoefficientModule A Δ) (j : ℕ) (x : A) (hx : x ∈ maximalIdeal A)
    (S : Finset (Pk.plainCohomologySystem 𝔇 N j).lim)
    (h : ∀ y : (Pk.plainCohomologySystem 𝔇 N j).lim, ∃ c : (Pk.plainCohomologySystem 𝔇 N j).lim → A, ∃ y' : (Pk.plainCohomologySystem 𝔇 N j).lim,
      y = ∑ z ∈ S, (Pi.ringHom fun n => 𝔇.s n) (c z) • z + (Pi.ringHom fun n => 𝔇.s n) x • y') :
    ∀ y, ∃ c : (Pk.plainCohomologySystem 𝔇 N j).lim → A, y = ∑ z ∈ S, (Pi.ringHom fun n => 𝔇.s n) (c z) • z :=
  nakayama_exists_eq_sum_smul (Pi.ringHom fun n => 𝔇.s n) (fun W => (Pk.plainCohomologySystem 𝔇 N j).X W) (fun W => (Pk.plainCohomologySystem 𝔇 N j).ev W)
    (fun y hy => Subtype.ext (funext hy)) (fun W => exists_maximalIdeal_pow_smul_eq_zero 𝔇 (Pk.finiteQuotientModule N W) j) x hx S h

theorem finGen_lim_of_filtration_eq_bot (N : ProfiniteCoefficientModule A Δ) (hN : N.F 1 = ⊥) (j : ℕ) :
    FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.plainCohomologySystem 𝔇 N j).lim := by
  haveI : Finite ((Pk.plainCohomologySystem 𝔇 N j).X (Pk.filtrationOpen N 1)) := Pk.finite_plainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule N (Pk.filtrationOpen N 1)) j
  have hinj : Function.Injective (fun y : (Pk.plainCohomologySystem 𝔇 N j).lim => y.1 (Pk.filtrationOpen N 1)) := by
    intro y y' hyy
    refine Subtype.ext (funext fun W => ?_)
    have hle : Pk.filtrationOpen N 1 ≤ W := by
      show N.F 1 ≤ W.1
      rw [hN]; exact bot_le
    rw [← y.2 _ _ hle, ← y'.2 _ _ hle]
    exact congrArg _ hyy
  haveI : Finite (Pk.plainCohomologySystem 𝔇 N j).lim := Finite.of_injective _ hinj
  exact fg_finite _

end

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  {Δ : Type} [Monoid Δ] {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
  (act : Δ →* Module.End A M) (x : A)

theorem connecting_comp_eq_smul {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)
    (hC : Pk.T.LimCof) (j : ℕ) (k : (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim) :
    Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j (Pk.b10 𝔇 hC _ _ (shortExact_ker_phi act x) j k) = (fun n => 𝔇.s n x) • k := by
  have hzW : ∀ W, (Pk.b10 𝔇 hC _ _ (shortExact_ker_phi act x) j k).1 (Pk.push _ (shortExact_ker_phi act x).2.2.2.2 W) =
      Pk.plainUltraproductMap 𝔇 (Pk.gW _ (shortExact_ker_phi act x).2.2.2.2 W) j (k.1 W) := by
    intro W
    have e := LinearEquiv.apply_symm_apply (Pk.eP0 𝔇 hC _ _ (shortExact_ker_phi act x) j)
      ((Pk.plainPushforwardHom 𝔇 _ (shortExact_ker_phi act x).2.2.2.2 j).lmap k)
    exact congrArg (fun y => y.1 W) e
  refine Subtype.ext (funext fun W => ?_)
  have hle : Pk.push _ (shortExact_ker_phi act x).2.2.2.2 W ≤ Pk.pull (kernelInclusionHom act (qAct act x) (xRng x).mkQ (smulRange_mkQ_equivariant act x)) W := by
    rintro _ ⟨v, hv, rfl⟩
    exact W.1.smul_mem x hv
  show Pk.plainUltraproductMap 𝔇 (Pk.fW _ W) j ((Pk.b10 𝔇 hC _ _ (shortExact_ker_phi act x) j k).1 (Pk.pull _ W)) =
    (fun n => 𝔇.s n x) • k.1 W
  have e1 := (Pk.b10 𝔇 hC _ _ (shortExact_ker_phi act x) j k).2 _ _ hle
  refine (congrArg (Pk.plainUltraproductMap 𝔇 (Pk.fW _ W) j) e1.symm).trans ?_
  refine (congrArg (fun y => Pk.plainUltraproductMap 𝔇 (Pk.fW _ W) j (Pk.plainUltraproductMap 𝔇 (Pk.qHom _ hle) j y)) (hzW W)).trans ?_
  refine (congrArg (Pk.plainUltraproductMap 𝔇 (Pk.fW _ W) j) (Pk.plainUltraproductMap_comp 𝔇 _ _ j (k.1 W)).symm).trans ?_
  refine (Pk.plainUltraproductMap_comp 𝔇 _ _ j (k.1 W)).symm.trans ?_
  have hc : ((Pk.fW _ W).comp ((Pk.qHom _ hle).comp (Pk.gW _ (shortExact_ker_phi act x).2.2.2.2 W))) =
      FiniteCoefficientModule.smulHom₂ (Pk.finiteQuotientModule (adicProfiniteModule₂ M act) W) x :=
    Subtype.ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)
  refine (congrArg (fun e => Pk.plainUltraproductMap 𝔇 e j (k.1 W)) hc).trans ?_
  exact Pk.plainUltraproductMap_smul 𝔇 _ x j (k.1 W)

end
end CoefficientFunctorFiniteness
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CoefficientFunctorFiniteness

open IsLocalRing
open AdicFiniteQuotient

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  [IsAdicComplete (maximalIdeal A) A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)

set_option maxHeartbeats 1000000 in
theorem finGen_lim_madic_step (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) {M : Type} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (act : Δ →* Module.End A M) (x : A) (hx : x ∈ maximalIdeal A) (j : ℕ)
    (hQ : FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ (M ⧸ xRng x) (qAct act x)) j).lim)
    (hZ : FinGenA (Pi.ringHom fun n => 𝔇.s n)
      (Pk.plainCohomologySystem 𝔇 (kernelProfiniteModule act (kAct act x) (smulOntoRange x) (hPhi1 act x)) (j + 1)).lim) :
    FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim := by
  haveI : DecidableEq (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim := Classical.decEq _
  have L1 := Pk.plain_limit_exact 𝔇 hS hE hC _ _ (shortExact_ker_phi act x)
  have L2 := Pk.plain_limit_exact 𝔇 hS hE hC _ _ (shortExact_ker_mkQ act x)
  obtain ⟨T, hT⟩ := fg_range (Pi.ringHom fun n => 𝔇.s n) (Pk.b10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j) hQ
  obtain ⟨T', hT'⟩ := fg_range (Pi.ringHom fun n => 𝔇.s n) (Pk.c10 𝔇 hS hC _ _ (shortExact_ker_phi act x) j) hZ
  refine ⟨T ∪ T'.image (fun z => Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j z),
    exists_eq_sum_smul_nakayama 𝔇 (adicProfiniteModule₂ M act) j x hx _ fun y => ?_⟩
  have key : ∃ (α : (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim → A)
      (β : (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ (LinearMap.ker (xRng (M := M) x).mkQ) (kAct act x)) j).lim → A)
      (v : (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim),
      y - (Pi.ringHom fun n => 𝔇.s n) x • v = ∑ z ∈ T, (Pi.ringHom fun n => 𝔇.s n) (α z) • z +
        ∑ z ∈ T', (Pi.ringHom fun n => 𝔇.s n) (β z) • Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j z := by
    obtain ⟨α, hα⟩ := hT y
    have h0 := sum_map (Pk.b10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j) T (fun z => (Pi.ringHom fun n => 𝔇.s n) (α z))
      (fun z => z) (fun z => Pk.b10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j z) (fun _ _ => rfl)
    have h1 := h0.trans hα.symm
    obtain ⟨w, hw⟩ := ex_lift (Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j) (Pk.b10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j)
      (L2.2 j).1 y (∑ z ∈ T, (Pi.ringHom fun n => 𝔇.s n) (α z) • z) h1
    obtain ⟨β, hβ⟩ := hT' w
    have h2 := sum_map (Pk.c10 𝔇 hS hC _ _ (shortExact_ker_phi act x) j) T' (fun z => (Pi.ringHom fun n => 𝔇.s n) (β z))
      (fun z => z) (fun z => Pk.c10 𝔇 hS hC _ _ (shortExact_ker_phi act x) j z) (fun _ _ => rfl)
    have h3 := h2.trans hβ.symm
    obtain ⟨v, hv⟩ := ex_lift (Pk.b10 𝔇 hC _ _ (shortExact_ker_phi act x) j) (Pk.c10 𝔇 hS hC _ _ (shortExact_ker_phi act x) j)
      (L1.2 j).2.1 w (∑ z ∈ T', (Pi.ringHom fun n => 𝔇.s n) (β z) • z) h3
    have h4 := connecting_comp_eq_smul act x 𝔇 hC j v
    have h5 := combine (Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j) y _ v w _ T' (fun z => (Pi.ringHom fun n => 𝔇.s n) (β z))
      (fun z => z) ((Pi.ringHom fun n => 𝔇.s n) x) hw hv h4
    exact ⟨α, β, v, h5⟩
  obtain ⟨α, β, v, e⟩ := key
  obtain ⟨f, hf⟩ := span_repr (Pi.ringHom fun n => 𝔇.s n) (T ∪ T'.image (fun z => Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j z))
    T T' (fun z => Pk.a10 𝔇 hC _ _ (shortExact_ker_mkQ act x) j z) α β (fun z hz => Finset.mem_union_left _ hz)
    (fun z hz => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  exact ⟨f, v, (sub_eq_iff_eq_add.mp e).trans (congrArg (· + _) hf.symm)⟩

end
end CoefficientFunctorFiniteness
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CoefficientFunctorFiniteness

open IsLocalRing
open AdicFiniteQuotient

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem subsingleton_ultraproduct_cohomology (𝔇 : PatchedFunctor A Δ Tp U) (a : FiniteCoefficientModule A Δ) [Subsingleton a.X] (j : ℕ) :
    Subsingleton (Pk.PlainCohomologyUltraproduct 𝔇 a j) := by
  refine ⟨fun z z' => ?_⟩
  have h0 : ∀ z : Pk.PlainCohomologyUltraproduct 𝔇 a j, z = 0 := by
    intro z
    have e1 := Pk.plainUltraproductMap_id 𝔇 (FiniteCoefficientModule.smulHom₂ a 0) (fun v => Subsingleton.elim _ _) j z
    rw [Pk.plainUltraproductMap_smul] at e1
    rw [← e1]
    have : (fun n => 𝔇.s n 0) = (0 : ∀ n, 𝔇.H n) := funext fun n => map_zero _
    rw [this, zero_smul]
  rw [h0 z, h0 z']

theorem subsingleton_lim_of_filtration_eq_top (𝔇 : PatchedFunctor A Δ Tp U) (N : ProfiniteCoefficientModule A Δ) (hN : ∀ i, N.F i = ⊤) (j : ℕ) :
    Subsingleton (Pk.plainCohomologySystem 𝔇 N j).lim := by
  refine ⟨fun x y => Subtype.ext (funext fun W => ?_)⟩
  obtain ⟨i, hi⟩ := W.2.1
  have hW : W.1 = ⊤ := eq_top_iff.mpr (by rw [← hN i]; exact hi)
  haveI : Subsingleton (Pk.finiteQuotientModule N W).X := by
    show Subsingleton (N.X ⧸ W.1)
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    exact (Submodule.Quotient.eq _).mpr (by rw [hW]; exact Submodule.mem_top)
  haveI : Subsingleton ((Pk.plainCohomologySystem 𝔇 N j).X W) := subsingleton_ultraproduct_cohomology 𝔇 (Pk.finiteQuotientModule N W) j
  exact Subsingleton.elim _ _

variable [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)] [IsAdicComplete (maximalIdeal A) A]

theorem limit_comparison_bijective (𝔇 : PatchedFunctor A Δ Tp U) (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof)
    (Q : ProfiniteCoefficientModule A Δ) [Module.Finite A Q.X] (j : ℕ) :
    Function.Bijective (Pk.b10 𝔇 hC (gIncl Q) (gProj Q) (shortExact_filtrationInf Q) j) := by
  have L := Pk.plain_limit_exact 𝔇 hS hE hC (gIncl Q) (gProj Q) (shortExact_filtrationInf Q)
  have hsub : ∀ j, Subsingleton (Pk.plainCohomologySystem 𝔇 (filtrationInfModule Q) j).lim := subsingleton_lim_of_filtration_eq_top 𝔇 (filtrationInfModule Q) (fun i => rfl)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← (L.2 j).1, eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact Submodule.zero_mem _
  · haveI := hsub (j + 1)
    refine LinearMap.range_eq_top.mp ((L.2 j).2.1.trans ?_)
    exact eq_top_iff.mpr fun y _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)

end
end CoefficientFunctorFiniteness
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CofinalLimitLift

open ChangeOfWeight.Pk

section
variable {R : Type} [CommRing R] {I J : Type} [Preorder I] [Preorder J]

theorem memLim {S : ModuleInverseSystem R J} (x : S.lim) : ∀ i j (h : i ≤ j), S.m i j h (x.1 i) = x.1 j := x.2

theorem mkLim (S : ModuleInverseSystem R J) (x : ∀ i, S.X i) (hx : ∀ i j (h : i ≤ j), S.m i j h (x i) = x j) :
    x ∈ S.lim := hx

theorem viaLower (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) (y : (X.comp σ hσ).lim) (j : J)
    (i c : I) (h : σ i ≤ j) (hc : c ≤ i) :
    X.m (σ i) j h (y.1 i) = X.m (σ c) j ((hσ hc).trans h) (y.1 c) :=
  (congrArg (X.m (σ i) j h) (memLim y c i hc)).symm.trans (X.m_comp (σ c) (σ i) j (hσ hc) h (y.1 c))

theorem wellDef (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ)
    (hcd : ∀ a b : I, ∃ c, c ≤ a ∧ c ≤ b) (y : (X.comp σ hσ).lim) (j : J)
    (i i' : I) (h : σ i ≤ j) (h' : σ i' ≤ j) :
    X.m (σ i) j h (y.1 i) = X.m (σ i') j h' (y.1 i') := by
  obtain ⟨c, hc, hc'⟩ := hcd i i'
  exact (viaLower X σ hσ y j i c h hc).trans (viaLower X σ hσ y j i' c h' hc').symm

def cofinalLift (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) (hcf : ∀ j, ∃ i, σ i ≤ j)
    (y : (X.comp σ hσ).lim) : ∀ j, X.X j :=
  fun j => X.m (σ (hcf j).choose) j (hcf j).choose_spec (y.1 (hcf j).choose)

theorem cofinalLift_eq (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) (hcf : ∀ j, ∃ i, σ i ≤ j)
    (hcd : ∀ a b : I, ∃ c, c ≤ a ∧ c ≤ b) (y : (X.comp σ hσ).lim) (j : J) (i : I) (h : σ i ≤ j) :
    cofinalLift X σ hσ hcf y j = X.m (σ i) j h (y.1 i) :=
  wellDef X σ hσ hcd y j _ _ _ h

theorem cofinalLift_mem_lim (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) (hcf : ∀ j, ∃ i, σ i ≤ j)
    (hcd : ∀ a b : I, ∃ c, c ≤ a ∧ c ≤ b) (y : (X.comp σ hσ).lim) :
    cofinalLift X σ hσ hcf y ∈ X.lim :=
  mkLim X _ fun j k hjk => by
    obtain ⟨i, hi⟩ := hcf j
    exact (congrArg (X.m j k hjk) (cofinalLift_eq X σ hσ hcf hcd y j i hi)).trans
      ((X.m_comp (σ i) j k hi hjk (y.1 i)).trans (cofinalLift_eq X σ hσ hcf hcd y k i (hi.trans hjk)).symm)

theorem cofinalLift_apply_map (X : ModuleInverseSystem R J) (σ : I → J) (hσ : Monotone σ) (hcf : ∀ j, ∃ i, σ i ≤ j)
    (hcd : ∀ a b : I, ∃ c, c ≤ a ∧ c ≤ b) (y : (X.comp σ hσ).lim) (i : I) :
    cofinalLift X σ hσ hcf y (σ i) = y.1 i :=
  (cofinalLift_eq X σ hσ hcf hcd y (σ i) i le_rfl).trans (X.m_id (σ i) (y.1 i))

end
end CofinalLimitLift

theorem limit_cofinal_holds : ChangeOfWeight.Pk.T.LimCof := by
  intro R _ I J _ _ X σ hσ hcd hcf
  constructor
  · intro x x' hxx
    apply Subtype.ext
    funext j
    obtain ⟨i, hi⟩ := hcf j
    have e : x.1 (σ i) = x'.1 (σ i) := congrArg (fun z => z.1 i) hxx
    exact (CofinalLimitLift.memLim x (σ i) j hi).symm.trans
      ((congrArg (X.m (σ i) j hi) e).trans (CofinalLimitLift.memLim x' (σ i) j hi))
  · intro y
    refine ⟨⟨CofinalLimitLift.cofinalLift X σ hσ hcf y, CofinalLimitLift.cofinalLift_mem_lim X σ hσ hcf hcd y⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact CofinalLimitLift.cofinalLift_apply_map X σ hσ hcf hcd y i

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CoefficientFunctorFiniteness

open IsLocalRing
open AdicFiniteQuotient

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Finite (A ⧸ maximalIdeal A)]
  [IsAdicComplete (maximalIdeal A) A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp]
  {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U)

def FiniteCohomologyOfKilledModules (g : ℕ → A) (r k : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (act : Δ →* Module.End A M),
    (∀ i, k ≤ i → i < r → ∀ v : M, g i • v = 0) → ∀ j, FinGenA (Pi.ringHom fun n => 𝔇.s n) (Pk.plainCohomologySystem 𝔇 (adicProfiniteModule₂ M act) j).lim

theorem kCls_zero_of_maximalIdeal_le_span (g : ℕ → A) (r : ℕ) (hgen : maximalIdeal A ≤ Ideal.span (g '' {i | i < r})) :
    FiniteCohomologyOfKilledModules 𝔇 g r 0 := by
  intro M _ _ _ act hM j
  have hann : Ideal.span (g '' {i | i < r}) ≤ Module.annihilator A M := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Module.mem_annihilator.mpr (hM i (Nat.zero_le i) hi)
  refine finGen_lim_of_filtration_eq_bot 𝔇 (adicProfiniteModule₂ M act) ?_ j
  show (maximalIdeal A ^ 1 • ⊤ : Submodule A M) = ⊥
  rw [pow_one, eq_bot_iff]
  refine Submodule.smul_le.mpr fun a ha v _ => ?_
  rw [Submodule.mem_bot]
  exact Module.mem_annihilator.mp (hann (hgen ha)) v

theorem kCls_succ_of_kCls (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) (g : ℕ → A)
    (hg : ∀ i, g i ∈ maximalIdeal A) (r k : ℕ) (ih : FiniteCohomologyOfKilledModules 𝔇 g r k) : FiniteCohomologyOfKilledModules 𝔇 g r (k + 1) := by
  intro M _ _ _ act hM j
  refine finGen_lim_madic_step 𝔇 hS hE hC act (g k) (hg k) j ?_ ?_
  · refine ih (M ⧸ xRng (M := M) (g k)) (qAct act (g k)) (fun i hki hir v => ?_) j
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      rcases Nat.eq_or_lt_of_le hki with h | h
      · subst h
        exact ⟨w, rfl⟩
      · rw [hM i h hir w]
        exact Submodule.zero_mem _
  · refine ih (LinearMap.ker (smulOntoRange (M := M) (g k))) _ (fun i hki hir v => ?_) (j + 1)
    apply Subtype.ext
    show g i • v.1 = 0
    rcases Nat.eq_or_lt_of_le hki with h | h
    · subst h
      have hv := v.2
      rw [LinearMap.mem_ker] at hv
      exact congrArg Subtype.val hv
    · exact hM i h hir v.1

theorem finiteCohomologyOfKilledModules_all (hS : Pk.T.Snake) (hE : Pk.T.LimEx) (hC : Pk.T.LimCof) (g : ℕ → A)
    (hg : ∀ i, g i ∈ maximalIdeal A) (r : ℕ) (hgen : maximalIdeal A ≤ Ideal.span (g '' {i | i < r})) :
    ∀ k, FiniteCohomologyOfKilledModules 𝔇 g r k := by
  intro k
  induction k with
  | zero => exact kCls_zero_of_maximalIdeal_le_span 𝔇 g r hgen
  | succ k ih => exact kCls_succ_of_kCls 𝔇 hS hE hC g hg r k ih

end
end CoefficientFunctorFiniteness

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem plainLimit_finite_holds : T.PlainLimitFinite := by
  intro A _ _ _ Δ _ Tp _ U 𝔇 hfin hcomp Q hQ j
  haveI := hfin
  haveI := hcomp
  haveI := hQ
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A) : (IsLocalRing.maximalIdeal A).FG)
  classical
  let g : ℕ → A := fun i => s.toList.getD i 0
  have hg : ∀ i, g i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    show s.toList.getD i 0 ∈ _
    rw [List.getD_eq_getElem?_getD]
    rcases h : s.toList[i]? with _ | a
    · exact Submodule.zero_mem _
    · have ha : a ∈ s := Finset.mem_toList.mp (List.mem_of_getElem? h)
      rw [← hs]
      exact Submodule.subset_span ha
  have hgen : IsLocalRing.maximalIdeal A ≤ Ideal.span (g '' {i | i < s.toList.length}) := by
    rw [← hs]
    refine Ideal.span_mono fun a ha => ?_
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.mpr ha)
    refine ⟨i, hi, ?_⟩
    show s.toList.getD i 0 = a
    rw [List.getD_eq_getElem _ _ hi, e]
  have e := LinearEquiv.ofBijective _ (CoefficientFunctorFiniteness.limit_comparison_bijective 𝔇 snake_lemma_holds limit_exact_holds limit_cofinal_holds Q j)
  exact AdicFiniteQuotient.fg_equiv _ e.symm (CoefficientFunctorFiniteness.finiteCohomologyOfKilledModules_all 𝔇 snake_lemma_holds limit_exact_holds limit_cofinal_holds g hg s.toList.length hgen
    s.toList.length _ _ (fun i h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) j)

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AnchoredKilling

section
variable {R : Type} [CommRing R]

theorem smul_cohomology_eq_zero_of_smul_cochain_eq_zero (C : NonnegCochainComplex R) (r : R) (h : ∀ j (v : C.X j), r • v = 0) (j : ℕ) (y : C.H j) : r • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul]
    have : r • z = 0 := Subtype.ext (h j z.1)
    rw [this, Submodule.Quotient.mk_zero]

theorem killSh (C : NonnegCochainComplex R) (r : R) (h : ∀ j (v : C.X j), r • v = 0) : ∀ j (b : C.shX j), r • b = 0
  | 0, _ => Subsingleton.elim (α := PUnit) _ _
  | j + 1, b => h j b

theorem killCone (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (r : R) (h : ∀ j (v : C.X j), r • v = 0) (j : ℕ)
    (v : (C.cone φ).X j) : r • v = 0 :=
  Prod.ext (h j v.1) (killSh C r h j v.2)

theorem coneSelf (C : NonnegCochainComplex R) (φ : NonnegCochainMap C C) (r : R) (hφ : ∀ j v, φ.f j v = r • v) :
    ∀ j (y : (C.cone φ).H j), r • y = 0
  | 0, y => by
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      rw [← Submodule.Quotient.mk_smul]
      have hz' := LinearMap.mem_ker.mp z.2
      have e : (C.shPhi φ 0 z.1.1 + C.shD 0 z.1.2 : C.shX 1) = 0 := by
        have := congrArg Prod.snd hz'
        exact this
      have h0 : C.shD 0 z.1.2 = 0 := rfl
      rw [h0, add_zero] at e
      have e' : φ.f 0 z.1.1 = 0 := e
      have : r • z = 0 := by
        apply Subtype.ext
        refine Prod.ext ?_ (Subsingleton.elim (α := PUnit) _ _)
        show r • z.1.1 = 0
        rw [← hφ]; exact e'
      rw [this, Submodule.Quotient.mk_zero]
  | j + 1, y => by
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have hz' := LinearMap.mem_ker.mp z.2
      have e : (C.shPhi φ (j + 1) z.1.1 + C.shD (j + 1) z.1.2 : C.shX (j + 2)) = 0 := by
        have := congrArg Prod.snd hz'
        exact this
      have e' : φ.f (j + 1) z.1.1 + -(C.d j (show C.X j from z.1.2)) = 0 := e
      rw [hφ, add_neg_eq_zero] at e'
      show r • z.1 ∈ LinearMap.range ((C.cone φ).d j)
      refine ⟨((show C.X j from z.1.2), (0 : C.shX j)), ?_⟩
      refine Prod.ext ?_ ?_
      · show C.d j (show C.X j from z.1.2) = r • z.1.1
        exact e'.symm
      · show (C.shPhi φ j (show C.X j from z.1.2) + C.shD j 0 : C.shX (j + 1)) = r • z.1.2
        rw [map_zero, add_zero]
        exact hφ j _
end
end AnchoredKilling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace CoefficientFunctorAuxiliary

variable {T : Type} [CommRing T]

theorem localLength_eq_zero_iff_exists_smul_eq_zero (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    lgP 𝔭 M = 0 ↔ ∀ x : M, ∃ u, u ∉ 𝔭 ∧ u • x = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  constructor
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩

theorem localLength_eq_zero_of_subsingleton₂ (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] [Subsingleton M] :
    lgP 𝔭 M = 0 :=
  (localLength_eq_zero_iff_exists_smul_eq_zero 𝔭 M).2 fun _ => ⟨1, 𝔭.primeCompl.one_mem, Subsingleton.elim _ _⟩

theorem localLength_eq_zero_of_le {𝔭 𝔮 : Ideal T} [𝔭.IsPrime] [𝔮.IsPrime] (h : 𝔭 ≤ 𝔮) (M : Type) [AddCommGroup M]
    [Module T M] (hM : lgP 𝔮 M = 0) : lgP 𝔭 M = 0 := by
  rw [localLength_eq_zero_iff_exists_smul_eq_zero] at hM ⊢
  intro x
  obtain ⟨u, hu, hx⟩ := hM x
  exact ⟨u, fun hu' => hu (h hu'), hx⟩

theorem localLength_eq_of_locally_bijective (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N]
    [Module T N] (f : M →ₗ[T] N) (hi : ∀ x, f x = 0 → ∃ u, u ∉ 𝔭 ∧ u • x = 0)
    (hs : ∀ z, ∃ u, u ∉ 𝔭 ∧ ∃ x, f x = u • z) : lgP 𝔭 M = lgP 𝔭 N := by
  unfold lgP
  have hb : Function.Bijective (LocalizedModule.map 𝔭.primeCompl f) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      induction y using LocalizedModule.induction_on with
      | h x s =>
        rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hy
        obtain ⟨w, hw⟩ := hy
        simp only [one_smul, smul_zero, Submonoid.smul_def] at hw
        obtain ⟨v, hv, hvx⟩ := hi ((w : T) • x) (by rw [map_smul]; exact hw)
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        refine ⟨⟨v * w, 𝔭.primeCompl.mul_mem hv w.2⟩, ?_⟩
        simp only [one_smul, smul_zero, Submonoid.mk_smul, mul_smul]
        exact hvx
    · intro y
      induction y using LocalizedModule.induction_on with
      | h z s =>
        obtain ⟨u, hu, x, hx⟩ := hs z
        refine ⟨LocalizedModule.mk x (⟨u, hu⟩ * s), ?_⟩
        rw [LocalizedModule.map_mk, hx]
        exact LocalizedModule.mk_cancel_common_left ⟨u, hu⟩ s z
  exact (LinearEquiv.ofBijective _ hb).length_eq

theorem localLength_eq_of_linearEquiv₂ (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N]
    [Module T N] (e : M ≃ₗ[T] N) : lgP 𝔭 M = lgP 𝔭 N := by
  refine localLength_eq_of_locally_bijective 𝔭 e.toLinearMap (fun x hx => ⟨1, 𝔭.primeCompl.one_mem, ?_⟩)
    (fun z => ⟨1, 𝔭.primeCompl.one_mem, e.symm z, by simp⟩)
  rw [one_smul]
  exact e.injective (by simpa using hx)

theorem length_eq_of_long_exact_vanishing (𝔭 : Ideal T) [𝔭.IsPrime] (L : LongExactSequence₂ T) (k : ℕ) (h0 : lgP 𝔭 (L.X k) = 0)
    (h3 : lgP 𝔭 (L.X (k + 1 + 1 + 1)) = 0) : lgP 𝔭 (L.X (k + 1)) = lgP 𝔭 (L.X (k + 1 + 1)) := by
  rw [localLength_eq_zero_iff_exists_smul_eq_zero] at h0 h3
  refine localLength_eq_of_locally_bijective 𝔭 (L.f (k + 1)) ?_ ?_
  · intro x hx
    have hm : x ∈ LinearMap.range (L.f k) := by rw [L.ex k]; exact LinearMap.mem_ker.2 hx
    obtain ⟨y, rfl⟩ := hm
    obtain ⟨u, hu, hy⟩ := h0 y
    exact ⟨u, hu, by rw [← map_smul, hy, map_zero]⟩
  · intro z
    obtain ⟨u, hu, hz⟩ := h3 (L.f (k + 1 + 1) z)
    have hm : u • z ∈ LinearMap.range (L.f (k + 1)) := by
      rw [L.ex (k + 1), LinearMap.mem_ker, map_smul, hz]
    obtain ⟨x, hx⟩ := hm
    exact ⟨u, hu, x, hx⟩

end CoefficientFunctorAuxiliary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem genVanHolds (h : T.DeltaFunctorVanishing) : T.GenVan := by
  intro A _ Δ _ T _ 𝒦 m _ S hS hb M hM
  induction hM with
  | base hs => exact hb _ hs
  | mid hs _ _ ih1 ih2 => exact ((h _ _ 𝒦 m _ _ _).2 ((hS _ _ _).2 hs)).1 ih1 ih2
  | left hs _ _ ih1 ih2 => exact ((h _ _ 𝒦 m _ _ _).2 ((hS _ _ _).2 hs)).2.2 ih1 ih2
  | right hs _ _ ih1 ih2 => exact ((h _ _ 𝒦 m _ _ _).2 ((hS _ _ _).2 hs)).2.1 ih1 ih2

namespace CoefficientFunctorAuxiliary

theorem clAt_of {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (K Di V : Ob) (n : Ideal T)
    (hses : 𝒦.Ses K Di V)
    (hv : ∀ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ n → ∀ j, lgP ξ (𝒦.K j K) = 0) : ClAt 𝒦 Di V n := by
  intro ξ _ hξ j
  obtain ⟨Ls, hL⟩ := 𝒦.existsLongExactSequence K Di V hses
  obtain ⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩⟩ := hL j
  obtain ⟨⟨e3⟩, -, -⟩ := hL (j + 1)
  have h0 : lgP ξ (Ls.X (3 * j)) = 0 := (localLength_eq_of_linearEquiv₂ ξ e0).trans (hv ξ ‹_› hξ j)
  have h3 : lgP ξ (Ls.X (3 * (j + 1))) = 0 := (localLength_eq_of_linearEquiv₂ ξ e3).trans (hv ξ ‹_› hξ (j + 1))
  have e33 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by ring
  rw [e33] at h3
  have hm := length_eq_of_long_exact_vanishing ξ Ls (3 * j) h0 h3
  rw [← localLength_eq_of_linearEquiv₂ ξ e1, ← localLength_eq_of_linearEquiv₂ ξ e2]
  exact hm

end CoefficientFunctorAuxiliary

theorem clLocHolds (h : T.DeltaFunctorVanishing) (h' : T.LongExactEulerVanishing) (h'' : T.LongExactTwoOutOfThree) : T.ClLoc := by
  intro A _ Δ _ Tp _ U 𝔇 t₀ u p L 𝒦 m _ hS hsm
  have vsm : ∀ (N : ProfiniteCoefficientModule A Δ) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), SmallSl 𝔇 t₀ u p N →
      ∀ j, lgP ξ (𝒦.K j N) = 0 := by
    intro N ξ _ hN j
    have := hsm N hN j
    exact CoefficientFunctorAuxiliary.localLength_eq_zero_of_subsingleton₂ ξ _
  refine ⟨fun hb => ?_, fun hb => ?_, fun k => ?_⟩
  · obtain ⟨K, hses, hgen⟩ := L.cl₀
    have hvan : 𝒦.Van m K := by
      refine genVanHolds h A Δ _ 𝒦 m _ hS ?_ K hgen
      intro M hM
      rcases hM with hM | ⟨i, hi, rfl⟩
      · exact vsm M m ‹_› hM
      · exact hb i hi
    exact CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ m ((hS _ _ _).2 hses) fun ξ _ hξ j => CoefficientFunctorAuxiliary.localLength_eq_zero_of_le hξ _ (hvan j)
  · obtain ⟨K, hses, hgen⟩ := L.cl₁
    have hvan : 𝒦.Van m K := by
      refine genVanHolds h A Δ _ 𝒦 m _ hS ?_ K hgen
      intro M hM
      rcases hM with hM | ⟨i, hi, rfl⟩
      · exact vsm M m ‹_› hM
      · exact hb i hi
    exact CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ m ((hS _ _ _).2 hses) fun ξ _ hξ j => CoefficientFunctorAuxiliary.localLength_eq_zero_of_le hξ _ (hvan j)
  · obtain ⟨K, hses, hK⟩ := L.classicality₃ k
    refine CoefficientFunctorAuxiliary.clAt_of 𝒦 K _ _ ⊤ ((hS _ _ _).2 hses) fun ξ hξ _ j => ?_
    have := hξ
    exact genVanHolds h A Δ _ 𝒦 ξ _ hS (fun M hM => vsm M ξ hξ hM) K hK j

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

def VanishesElementwiseAt {T : Type} [CommRing T] (𝔭 : Ideal T) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  ∀ v : M, ∃ s : T, s ∉ 𝔭 ∧ s • v = 0

section
variable {T : Type} [CommRing T]

theorem localLength_eq_zero_iff_vanishesElementwiseAt (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    lgP 𝔭 M = 0 ↔ VanishesElementwiseAt 𝔭 M := by
  unfold lgP
  rw [Module.length_eq_zero_iff]
  constructor
  · intro h v
    have h0 : LocalizedModule.mk v (1 : 𝔭.primeCompl) = LocalizedModule.mk 0 1 := Subsingleton.elim _ _
    rw [LocalizedModule.mk_eq] at h0
    obtain ⟨u, hu⟩ := h0
    refine ⟨u, u.2, ?_⟩
    simpa [Submonoid.smul_def] using hu
  · intro h
    refine ⟨fun x y => ?_⟩
    suffices H : ∀ z : LocalizedModule 𝔭.primeCompl M, z = 0 by rw [H x, H y]
    intro z
    induction z using LocalizedModule.induction_on with
    | h v t =>
      obtain ⟨s, hs, hsv⟩ := h v
      rw [← LocalizedModule.zero_mk (1 : 𝔭.primeCompl), LocalizedModule.mk_eq]
      exact ⟨⟨s, hs⟩, by simp [Submonoid.smul_def, hsv]⟩

theorem localLength_ne_zero_iff_not_vanishesElementwiseAt (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    lgP 𝔭 M ≠ 0 ↔ ¬ VanishesElementwiseAt 𝔭 M := by
  rw [Ne, localLength_eq_zero_iff_vanishesElementwiseAt]

variable {𝔭 : Ideal T} {M N P : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
  [AddCommGroup P] [Module T P]

theorem VanishesElementwiseAt.of_injective [𝔭.IsPrime] (f : M →ₗ[T] N) (hf : Function.Injective f) (h : VanishesElementwiseAt 𝔭 N) :
    VanishesElementwiseAt 𝔭 M := by
  intro v
  obtain ⟨s, hs, hv⟩ := h (f v)
  exact ⟨s, hs, hf (by rw [map_smul, hv, map_zero])⟩

theorem VanishesElementwiseAt.of_surjective (f : M →ₗ[T] N) (hf : Function.Surjective f) (h : VanishesElementwiseAt 𝔭 M) :
    VanishesElementwiseAt 𝔭 N := by
  intro v
  obtain ⟨w, rfl⟩ := hf v
  obtain ⟨s, hs, hw⟩ := h w
  exact ⟨s, hs, by rw [← map_smul, hw, map_zero]⟩

theorem VanishesElementwiseAt.of_equiv (e : M ≃ₗ[T] N) (h : VanishesElementwiseAt 𝔭 M) : VanishesElementwiseAt 𝔭 N :=
  h.of_surjective e.toLinearMap e.surjective

theorem VanishesElementwiseAt.mid [𝔭.IsPrime] (f : M →ₗ[T] N) (g : N →ₗ[T] P) (hfg : LinearMap.range f = LinearMap.ker g)
    (hM : VanishesElementwiseAt 𝔭 M) (hP : VanishesElementwiseAt 𝔭 P) : VanishesElementwiseAt 𝔭 N := by
  intro v
  obtain ⟨s, hs, hv⟩ := hP (g v)
  have h1 : s • v ∈ LinearMap.ker g := by rw [LinearMap.mem_ker, map_smul, hv]
  rw [← hfg] at h1
  obtain ⟨w, hw⟩ := h1
  obtain ⟨t, ht, htw⟩ := hM w
  refine ⟨t * s, fun h => ?_, ?_⟩
  · rcases (inferInstance : 𝔭.IsPrime).mem_or_mem h with h | h
    · exact ht h
    · exact hs h
  · rw [mul_smul, ← hw, ← map_smul, htw, map_zero]

theorem VanishesElementwiseAt.mono {ξ : Ideal T} (hle : ξ ≤ 𝔭) (h : VanishesElementwiseAt 𝔭 M) : VanishesElementwiseAt ξ M := by
  intro v
  obtain ⟨s, hs, hv⟩ := h v
  exact ⟨s, fun h' => hs (hle h'), hv⟩

theorem VanishesElementwiseAt.of_subsingleton [𝔭.IsPrime] [Subsingleton M] : VanishesElementwiseAt 𝔭 M :=
  fun _ => ⟨1, fun h => (inferInstance : 𝔭.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
    Subsingleton.elim _ _⟩

theorem VanishesElementwiseAt.of_kill (x : T) (hx : x ∉ 𝔭) (h : ∀ v : M, x • v = 0) : VanishesElementwiseAt 𝔭 M :=
  fun v => ⟨x, hx, h v⟩

theorem VanishesElementwiseAt.of_div [𝔭.IsPrime] [Module.Finite T M] (x : T) (hx : x ∈ 𝔭)
    (h : ∀ v : M, ∃ s : T, s ∉ 𝔭 ∧ ∃ w : M, s • v = x • w) : VanishesElementwiseAt 𝔭 M := by
  rw [← localLength_eq_zero_iff_vanishesElementwiseAt, lgP, Module.length_eq_zero_iff]
  let A := Localization.AtPrime 𝔭
  let L := LocalizedModule 𝔭.primeCompl M
  have hmax : algebraMap T A x ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 x).mpr hx
  have htop : (⊤ : Submodule A L) ≤ IsLocalRing.maximalIdeal A • ⊤ := by
    intro z _
    induction z using LocalizedModule.induction_on with
    | h v t =>
      obtain ⟨s, hs, w, hw⟩ := h v
      have e1 : LocalizedModule.mk v t = LocalizedModule.mk (s • v) (⟨s, hs⟩ * t) :=
        (LocalizedModule.mk_cancel_common_left ⟨s, hs⟩ t v).symm
      have e2 : LocalizedModule.mk (x • w) (⟨s, hs⟩ * t) =
          algebraMap T A x • (LocalizedModule.mk w (⟨s, hs⟩ * t) : L) := by
        rw [algebraMap_smul, LocalizedModule.smul'_mk]
      rw [e1, hw, e2]
      exact Submodule.smul_mem_smul hmax Submodule.mem_top
  have hfg : (⊤ : Submodule A L).FG := Module.Finite.fg_top
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg htop
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact subsingleton_of_forall_eq 0 fun z => by
    have : z ∈ (⊤ : Submodule A L) := Submodule.mem_top
    rw [hbot] at this
    exact (Submodule.mem_bot A).mp this
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {𝔭 : Ideal T} {M : Type} [AddCommGroup M] [Module T M]

theorem exists_ker_of_nil [𝔭.IsPrime] (x : T) (hnil : ∀ v : M, ∃ n : ℕ, ∃ s : T, s ∉ 𝔭 ∧ s • x ^ n • v = 0)
    (hM : ¬ VanishesElementwiseAt 𝔭 M) : ∃ w : M, x • w = 0 ∧ ∀ s : T, s ∉ 𝔭 → s • w ≠ 0 := by
  classical
  simp only [VanishesElementwiseAt, not_forall, not_exists, not_and] at hM
  obtain ⟨v, hv⟩ := hM
  have hex : ∃ n : ℕ, ∃ s : T, s ∉ 𝔭 ∧ s • x ^ n • v = 0 := hnil v
  let k := Nat.find hex
  have hk : ∃ s : T, s ∉ 𝔭 ∧ s • x ^ k • v = 0 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    obtain ⟨s, hs, hsv⟩ := hk
    rw [h0, pow_zero, one_smul] at hsv
    exact hv s hs hsv
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨s0, hs0, hsv0⟩ := hk
  refine ⟨s0 • x ^ k' • v, ?_, ?_⟩
  · have e : x • s0 • x ^ k' • v = s0 • x ^ (k' + 1) • v := by rw [smul_comm x s0, pow_succ', mul_smul]
    rw [e]
    rw [hk'] at hsv0
    exact hsv0
  · intro t ht htw
    have hlt : k' < k := by omega
    apply Nat.find_min hex hlt
    refine ⟨t * s0, fun h => ?_, by rw [mul_smul, htw]⟩
    rcases (inferInstance : 𝔭.IsPrime).mem_or_mem h with h | h
    · exact ht h
    · exact hs0 h
end

section
variable {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (𝔭 : Ideal T) [𝔭.IsPrime]

theorem van_of_kills {x : T} {a : Ob} (hk : Kills 𝒦 x a) (hx : x ∉ 𝔭) (j : ℕ) : VanishesElementwiseAt 𝔭 (𝒦.K j a) :=
  VanishesElementwiseAt.of_kill x hx (hk j)

theorem van_top {a : Ob} (j : ℕ) (hj : 𝒦.D < j) : VanishesElementwiseAt 𝔭 (𝒦.K j a) :=
  haveI := 𝒦.top j a hj
  VanishesElementwiseAt.of_subsingleton

theorem vanishesElementwiseAt_middle_of_shortExact {a b c : Ob} (h : 𝒦.Ses a b c) (j : ℕ) (ha : VanishesElementwiseAt 𝔭 (𝒦.K j a))
    (hc : VanishesElementwiseAt 𝔭 (𝒦.K j c)) : VanishesElementwiseAt 𝔭 (𝒦.K j b) := by
  obtain ⟨L, hL⟩ := 𝒦.existsLongExactSequence a b c h
  obtain ⟨⟨ua⟩, ⟨ub⟩, ⟨uc⟩⟩ := hL j
  exact (VanishesElementwiseAt.mid (L.f (3 * j)) (L.f (3 * j + 1)) (L.ex (3 * j)) (ha.of_equiv ua.symm)
    (hc.of_equiv uc.symm)).of_equiv ub

theorem vanE_of_sesX_of_vanE_succ {x : T} {a c : Ob} (h : 𝒦.SesX x a c) (j : ℕ) (h0 : VanishesElementwiseAt 𝔭 (𝒦.K j a))
    (h1 : VanishesElementwiseAt 𝔭 (𝒦.K (j + 1) a)) : VanishesElementwiseAt 𝔭 (𝒦.K j c) := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x a c h
  obtain ⟨_, u', u'', -⟩ := hL j
  obtain ⟨w, -, -, -⟩ := hL (j + 1)
  exact (VanishesElementwiseAt.mid (L.f (3 * j + 1)) (L.f (3 * j + 2)) (L.ex (3 * j + 1)) (h0.of_equiv u'.symm)
    (h1.of_equiv w.symm)).of_equiv u''

theorem exists_smul_eq_smul_of_sesX_vanishing {x : T} {a c : Ob} (h : 𝒦.SesX x a c) (j : ℕ) (hc : VanishesElementwiseAt 𝔭 (𝒦.K j c)) :
    ∀ v : 𝒦.K j a, ∃ s : T, s ∉ 𝔭 ∧ ∃ w : 𝒦.K j a, s • v = x • w := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x a c h
  obtain ⟨u, u', u'', hu⟩ := hL j
  intro v
  obtain ⟨s, hs, hsv⟩ := hc (u'' (L.f (3 * j + 1) (u'.symm v)))
  have h1 : s • u'.symm v ∈ LinearMap.ker (L.f (3 * j + 1)) := by
    rw [LinearMap.mem_ker, map_smul]
    apply u''.injective
    rw [map_smul, hsv, map_zero]
  rw [← L.ex (3 * j)] at h1
  obtain ⟨y, hy⟩ := h1
  refine ⟨s, hs, u y, ?_⟩
  rw [← hu y, hy, map_smul, LinearEquiv.apply_symm_apply]

theorem not_vanE_of_sesX_torsion {x : T} {a c : Ob} (h : 𝒦.SesX x a c) (j : ℕ) (w : 𝒦.K (j + 1) a) (hw : x • w = 0)
    (hnv : ∀ s : T, s ∉ 𝔭 → s • w ≠ 0) : ¬ VanishesElementwiseAt 𝔭 (𝒦.K j c) := by
  intro hc
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x a c h
  obtain ⟨_, _, u'', -⟩ := hL j
  obtain ⟨v, v', -, hv⟩ := hL (j + 1)
  have h1 : v.symm w ∈ LinearMap.ker (L.f (3 * (j + 1))) := by
    rw [LinearMap.mem_ker]
    apply v'.injective
    rw [hv, LinearEquiv.apply_symm_apply, hw, map_zero]
  change v.symm w ∈ LinearMap.ker (L.f (3 * j + 2 + 1)) at h1
  rw [← L.ex (3 * j + 2)] at h1
  obtain ⟨z, hz⟩ := h1
  obtain ⟨s, hs, hsz⟩ := hc (u'' z)
  apply hnv s hs
  have hz0 : s • z = 0 := u''.injective (by rw [map_smul, hsz, map_zero])
  have : s • v.symm w = 0 := by
    change s • v.symm w = (0 : L.X (3 * j + 2 + 1))
    rw [← hz, ← map_smul, hz0, map_zero]
  rw [← v.apply_symm_apply w, ← map_smul, this, map_zero]

theorem eq_zero_of_sesX_smul_eq_zero {x : T} {a c : Ob} (h : 𝒦.SesX x a c) (v : 𝒦.K 0 a) (hv : x • v = 0) : v = 0 := by
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x a c h
  obtain ⟨u, u', -, hu⟩ := hL 0
  have hi : Function.Injective (L.f (3 * 0)) := L.inj
  have : L.f (3 * 0) (u.symm v) = 0 := by
    apply u'.injective
    rw [hu, LinearEquiv.apply_symm_apply, hv, map_zero]
  have h2 : u.symm v = 0 := hi (by rw [this, map_zero])
  rw [← u.apply_symm_apply v, h2, map_zero]
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) {S : Type} [CommRing S] (ι : S →+* T)
  (Φ : ModuleCat.{0} S → Ob)

def FunctorExact : Prop := ∀ (N' N N'' : ModuleCat.{0} S) (f : N' ⟶ N) (g : N ⟶ N''), Function.Injective f →
    Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom → 𝒦.Ses (Φ N') (Φ N) (Φ N'')
def AnnihilatorsActByZero : Prop := ∀ (N : ModuleCat.{0} S) (s : S), (∀ n : N, s • n = 0) → Kills 𝒦 (ι s) (Φ N)
def FunctorNonZeroDivisor : Prop := ∀ (N : ModuleCat.{0} S) (s : S), (∀ n : N, s • n = 0 → n = 0) →
    𝒦.SesX (ι s) (Φ N) (Φ (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))))

variable {𝒦 Φ}

theorem shortExact_map_of_range_eq_ker (h : FunctorExact 𝒦 Φ) {A B C : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup C] [Module S C] (f : A →ₗ[S] B) (g : B →ₗ[S] C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) :
    𝒦.Ses (Φ (ModuleCat.of S A)) (Φ (ModuleCat.of S B)) (Φ (ModuleCat.of S C)) :=
  h _ _ _ (ModuleCat.ofHom f) (ModuleCat.ofHom g) hf hg hfg

theorem van_zero (hk : AnnihilatorsActByZero 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime] {A : Type} [AddCommGroup A] [Module S A]
    [Subsingleton A] (j : ℕ) : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S A))) := by
  have h1 := hk (ModuleCat.of S A) 1 (fun n => Subsingleton.elim _ _)
  rw [map_one] at h1
  exact van_of_kills 𝒦 𝔭 h1 (fun h => (inferInstance : 𝔭.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)) j

theorem van_equiv (hs : FunctorExact 𝒦 Φ) (hk : AnnihilatorsActByZero 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime] {A B : Type}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] (e : A ≃ₗ[S] B) (j : ℕ)
    (hB : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S B)))) : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S A))) := by
  have hses := shortExact_map_of_range_eq_ker hs (0 : PUnit →ₗ[S] A) e.toLinearMap (fun x y _ => Subsingleton.elim x y)
    e.surjective (by
      ext x
      simp only [LinearMap.mem_range, LinearMap.zero_apply, LinearMap.mem_ker, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, rfl⟩
        simp
      · intro h
        exact ⟨PUnit.unit, by rw [(e.map_eq_zero_iff).mp h]⟩)
  exact vanishesElementwiseAt_middle_of_shortExact 𝒦 𝔭 hses j (van_zero ι hk 𝔭 j) hB
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {S : Type} [CommRing S]
theorem kill_quot (𝔮 : Ideal S) (s : S) (hs : s ∈ 𝔮) : ∀ n : S ⧸ 𝔮, s • n = 0 := by
  intro n
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact 𝔮.mul_mem_right y hs
theorem quotient_eq_zero_of_smul_eq_zero_of_not_mem (𝔮 : Ideal S) [h𝔮 : 𝔮.IsPrime] (s : S) (hs : s ∉ 𝔮) : ∀ n : S ⧸ 𝔮, s • n = 0 → n = 0 := by
  intro n hn
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hn
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (h𝔮.mem_or_mem hn).resolve_left hs
theorem smul_quotient_quotient_eq_zero_of_mem_sup (𝔮 : Ideal S) (s : S) : ∀ r ∈ 𝔮 ⊔ Ideal.span {s},
    ∀ n : (S ⧸ 𝔮) ⧸ (Ideal.span {s} • ⊤ : Submodule S (S ⧸ 𝔮)), r • n = 0 := by
  intro r hr n
  have hle : 𝔮 ⊔ Ideal.span {s} ≤ Module.annihilator S ((S ⧸ 𝔮) ⧸ (Ideal.span {s} • ⊤ : Submodule S (S ⧸ 𝔮))) := by
    refine sup_le (fun r hr => ?_) ((Ideal.span_le).mpr ?_)
    · rw [Module.mem_annihilator]
      intro n
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ n
      rw [← LinearMap.map_smul, kill_quot 𝔮 r hr y, map_zero]
    · intro t ht
      rw [Set.mem_singleton_iff] at ht
      rw [SetLike.mem_coe, ht, Module.mem_annihilator]
      intro n
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ n
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) Submodule.mem_top
  exact Module.mem_annihilator.mp (hle hr) n
end

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

def BdOut (𝒦 : DeltaFunctor T Ob) (Φ : ModuleCat.{0} S → Ob) (m : Ideal T) (a l₀ : ℕ) (N : Type) [AddCommGroup N]
    [Module S N] : Prop :=
  ∀ j, (j < a ∨ a + l₀ < j) → VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S N)))

theorem bd_prime (hk : AnnihilatorsActByZero 𝒦 ι Φ) (hx : FunctorNonZeroDivisor 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {𝔫 : Ideal S} {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (h𝔫 : m.comap ι = 𝔫)
    (exists_place_above₆ : ∀ j, (j < a ∨ a + l₀ < j) → VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))))
    (J : Ideal S)
    (IH : ∀ J', J < J' → ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N],
      (∀ r ∈ J', ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N)
    (𝔮 : Ideal S) [h𝔮 : 𝔮.IsPrime] (hJ : J ≤ 𝔮) : BdOut 𝒦 Φ m a l₀ (S ⧸ 𝔮) := by
  have hmem : ∀ s : S, ι s ∈ m ↔ s ∈ 𝔫 := fun s => by rw [← h𝔫, Ideal.mem_comap]
  rcases lt_or_eq_of_le hJ with hlt | heq
  · exact IH 𝔮 hlt (S ⧸ 𝔮) (fun r hr => kill_quot 𝔮 r hr)
  by_cases hq𝔫 : 𝔮 ≤ 𝔫
  · rcases lt_or_eq_of_le hq𝔫 with hlt𝔫 | heq𝔫
    · obtain ⟨s, hs𝔫, hs𝔮⟩ := SetLike.exists_of_lt hlt𝔫
      have hX := hx (ModuleCat.of S (S ⧸ 𝔮)) s (quotient_eq_zero_of_smul_eq_zero_of_not_mem 𝔮 s hs𝔮)
      have hQ : BdOut 𝒦 Φ m a l₀ ((S ⧸ 𝔮) ⧸ (Ideal.span {s} • ⊤ : Submodule S (S ⧸ 𝔮))) := by
        refine IH (𝔮 ⊔ Ideal.span {s}) ?_ _ (smul_quotient_quotient_eq_zero_of_mem_sup 𝔮 s)
        rw [heq]
        refine lt_of_le_of_ne le_sup_left (fun h => hs𝔮 ?_)
        rw [h]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)
      intro j hj
      have := hF (ModuleCat.of S (S ⧸ 𝔮)) (inferInstanceAs (Module.Finite S (S ⧸ 𝔮))) j
      exact VanishesElementwiseAt.of_div (ι s) ((hmem s).mpr hs𝔫) (exists_smul_eq_smul_of_sesX_vanishing 𝒦 m hX j (hQ j hj))
    · subst heq𝔫
      exact exists_place_above₆
  · obtain ⟨s, hs𝔮, hs𝔫⟩ := Set.not_subset.mp hq𝔫
    have hkill := hk (ModuleCat.of S (S ⧸ 𝔮)) s (kill_quot 𝔮 s hs𝔮)
    exact fun j _ => van_of_kills 𝒦 m hkill (fun h => hs𝔫 ((hmem s).mp h)) j
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem bd_all [IsNoetherianRing S] (hs : FunctorExact 𝒦 Φ) (hk : AnnihilatorsActByZero 𝒦 ι Φ) (hx : FunctorNonZeroDivisor 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {𝔫 : Ideal S} {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (h𝔫 : m.comap ι = 𝔫)
    (exists_place_above₆ : ∀ j, (j < a ∨ a + l₀ < j) → VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))))
    (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] : BdOut 𝒦 Φ m a l₀ N := by
  have key : ∀ J : Ideal S, ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N],
      (∀ r ∈ J, ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N := by
    intro J
    induction J using WellFoundedGT.induction with
    | _ J IH =>
      intro N _ _ hfin hJ
      refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S hfin
        (motive := fun (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] =>
          (∀ r ∈ J, ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N) ?_ ?_ ?_ hJ
      · intro N _ _ _ _ _ j _
        exact van_zero ι hk m j
      · intro N _ _ _ p e hN
        have hJp : J ≤ p.1 := fun r hr => by
          have h1 := hN r hr (e.symm 1)
          rw [← map_smul, LinearEquiv.map_eq_zero_iff, Algebra.smul_def, mul_one,
            Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h1
          exact h1
        have := p.2
        intro j hj
        exact van_equiv ι hs hk m e j (bd_prime hk hx hF h𝔫 exists_place_above₆ J IH p.1 hJp j hj)
      · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h1 h3 hN j hj
        have hses := shortExact_map_of_range_eq_ker hs f g hf hg (LinearMap.exact_iff.mp hfg).symm
        refine vanishesElementwiseAt_middle_of_shortExact 𝒦 m hses j (h1 (fun r hr n => hf ?_) j hj) (h3 (fun r hr n => ?_) j hj)
        · rw [map_smul, hN r hr, map_zero]
        · obtain ⟨n', rfl⟩ := hg n
          rw [← map_smul, hN r hr, map_zero]
  exact key ⊥ N (fun r hr n => by rw [Ideal.mem_bot.mp hr, zero_smul])
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

def quotEqv (N : Type) [AddCommGroup N] [Module S N] (r : S) :
    QuotSMulTop r N ≃ₗ[S] N ⧸ (Ideal.span {r} • ⊤ : Submodule S N) :=
  Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤).symm

theorem eq_zero_of_smul_eq_zero_of_isSMulRegular {N : Type} [AddCommGroup N] [Module S N] {r : S} (h : IsSMulRegular N r) :
    ∀ n : N, r • n = 0 → n = 0 := fun n hn => h (show r • n = r • (0 : N) by rw [hn, smul_zero])

theorem van_regular (hs : FunctorExact 𝒦 Φ) (hk : AnnihilatorsActByZero 𝒦 ι Φ) (hx : FunctorNonZeroDivisor 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime]
    (l : List S) : ∀ (N : Type) [AddCommGroup N] [Module S N], RingTheory.Sequence.IsWeaklyRegular N l →
      (∀ j, VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S N)))) →
      ∀ j, VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S (N ⧸ (Ideal.ofList l • ⊤ : Submodule S N))))) := by
  induction l with
  | nil =>
    intro N _ _ _ hN j
    have e : (N ⧸ (Ideal.ofList ([] : List S) • ⊤ : Submodule S N)) ≃ₗ[S] N :=
      Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    exact van_equiv ι hs hk 𝔭 e j (hN j)
  | cons r rs ih =>
    intro N _ _ hreg hN j
    obtain ⟨h1, h2⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N r rs).mp hreg
    have hX := hx (ModuleCat.of S N) r (eq_zero_of_smul_eq_zero_of_isSMulRegular h1)
    have hq : ∀ i, VanishesElementwiseAt 𝔭 (𝒦.K i (Φ (ModuleCat.of S (QuotSMulTop r N)))) := fun i =>
      van_equiv ι hs hk 𝔭 (quotEqv N r) i (vanE_of_sesX_of_vanE_succ 𝒦 𝔭 hX i (hN i) (hN (i + 1)))
    exact van_equiv ι hs hk 𝔭 (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N r rs) j
      (ih (QuotSMulTop r N) h2 hq j)
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T]

theorem not_van_iff {Q : Ideal T} [hQ : Q.IsPrime] {M : Type} [AddCommGroup M] [Module T M]
    [Module.Finite T M] : ¬ VanishesElementwiseAt Q M ↔ Module.annihilator T M ≤ Q := by
  rw [← localLength_ne_zero_iff_not_vanishesElementwiseAt, lgP, Ne, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial]
  exact (Module.mem_support_iff (p := ⟨Q, hQ⟩)).symm.trans (Module.mem_support_iff_of_finite (p := ⟨Q, hQ⟩))

theorem nil_of_min {ξ : Ideal T} [ξ.IsPrime] {M : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    (hmin : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → VanishesElementwiseAt Q M) (y : T) (hy : y ∈ ξ) :
    ∃ s : T, s ∉ ξ ∧ ∃ n : ℕ, s * y ^ n ∈ Module.annihilator T M := by
  by_contra hne
  push Not at hne
  let U : Submonoid T := ξ.primeCompl ⊔ Submonoid.powers y
  have hdis : Disjoint (Module.annihilator T M : Set T) (U : Set T) := by
    rw [Set.disjoint_left]
    intro z hz hzU
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.mp hzU
    obtain ⟨n, rfl⟩ := hb
    exact hne a ha n hz
  obtain ⟨Q, hQ, hle, hQU⟩ := Ideal.exists_le_prime_disjoint _ U hdis
  have hQξ : Q ≤ ξ := fun q hq => by
    by_contra hqξ
    exact Set.disjoint_left.mp hQU hq (Submonoid.mem_sup_left (show q ∈ ξ.primeCompl from hqξ))
  have hyQ : y ∉ Q := fun h =>
    Set.disjoint_left.mp hQU h (Submonoid.mem_sup_right (Submonoid.mem_powers y))
  have hlt : Q < ξ := lt_of_le_of_ne hQξ (fun h => hyQ (h ▸ hy))
  exact (not_van_iff.mpr hle) (hmin Q hQ hlt)

theorem nil_of_min' {ξ : Ideal T} [ξ.IsPrime] {M : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    (hmin : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → VanishesElementwiseAt Q M) (y : T) (hy : y ∈ ξ) :
    ∀ v : M, ∃ n : ℕ, ∃ s : T, s ∉ ξ ∧ s • y ^ n • v = 0 := by
  obtain ⟨s, hs, n, hsn⟩ := nil_of_min hmin y hy
  intro v
  exact ⟨n, s, hs, by rw [← mul_smul]; exact Module.mem_annihilator.mp hsn v⟩

theorem exists_min (D : ℕ) (K : ℕ → Type) [∀ j, AddCommGroup (K j)] [∀ j, Module T (K j)]
    [∀ j, Module.Finite T (K j)] (htop : ∀ j, D < j → ∀ Q : Ideal T, Q.IsPrime → VanishesElementwiseAt Q (K j))
    (m : Ideal T) [m.IsPrime] (hm : ∃ j, ¬ VanishesElementwiseAt m (K j)) :
    ∃ ξ : Ideal T, ξ.IsPrime ∧ ξ ≤ m ∧ (∃ j, ¬ VanishesElementwiseAt ξ (K j)) ∧
      ∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ j, VanishesElementwiseAt Q (K j) := by
  let Jd : Ideal T := (Finset.range (D + 1)).inf (fun j => Module.annihilator T (K j))
  have key : ∀ Q : Ideal T, Q.IsPrime → ((∃ j, ¬ VanishesElementwiseAt Q (K j)) ↔ Jd ≤ Q) := by
    intro Q hQ
    constructor
    · rintro ⟨j, hj⟩
      have hjD : j ∈ Finset.range (D + 1) := by
        rw [Finset.mem_range]
        by_contra h
        exact hj (htop j (by omega) Q hQ)
      exact le_trans (Finset.inf_le hjD) (not_van_iff.mp hj)
    · intro h
      obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.inf_le' hQ).mp h
      exact ⟨j, not_van_iff.mpr hj⟩
  obtain ⟨ξ, hξ, hξm⟩ := Ideal.exists_minimalPrimes_le ((key m inferInstance).mp hm)
  have hξp : ξ.IsPrime := hξ.1.1
  refine ⟨ξ, hξp, hξm, (key ξ hξp).mpr hξ.1.2, ?_⟩
  intro Q hQ hlt j
  by_contra hj
  have hJQ := (key Q hQ).mp ⟨j, hj⟩
  exact absurd (hξ.2 ⟨hQ, hJQ⟩ hlt.le) (not_le_of_gt hlt)
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem step_regular (hx : FunctorNonZeroDivisor 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    (ξ : Ideal T) [hξ : ξ.IsPrime] (l : List S) (hl : ∀ x ∈ l, ι x ∈ ξ) :
    ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] (j : ℕ),
      RingTheory.Sequence.IsWeaklyRegular N l →
      (∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i, VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S N)))) →
      ¬ VanishesElementwiseAt ξ (𝒦.K j (Φ (ModuleCat.of S N))) →
      l.length ≤ j ∧ ∃ N' : ModuleCat.{0} S, Module.Finite S N' ∧
        ¬ VanishesElementwiseAt ξ (𝒦.K (j - l.length) (Φ N')) := by
  induction l with
  | nil =>
    intro N _ _ _ j _ _ hnv
    exact ⟨Nat.zero_le _, ModuleCat.of S N, inferInstanceAs (Module.Finite S N), by simpa using hnv⟩
  | cons x rs ih =>
    intro N _ _ _ j hreg hmin hnv
    obtain ⟨h1, h2⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N x rs).mp hreg
    have hX := hx (ModuleCat.of S N) x (eq_zero_of_smul_eq_zero_of_isSMulRegular h1)
    have h2' : RingTheory.Sequence.IsWeaklyRegular (N ⧸ (Ideal.span {x} • ⊤ : Submodule S N)) rs :=
      (LinearEquiv.isWeaklyRegular_congr (quotEqv N x) rs).mp h2
    have hxξ : ι x ∈ ξ := hl x List.mem_cons_self
    have hmin1 : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i,
        VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S (N ⧸ (Ideal.span {x} • ⊤ : Submodule S N))))) :=
      fun Q hQ hlt i => vanE_of_sesX_of_vanE_succ 𝒦 Q hX i (hmin Q hQ hlt i) (hmin Q hQ hlt (i + 1))
    have hFj := hF (ModuleCat.of S N) (inferInstanceAs (Module.Finite S N)) j
    obtain ⟨w, hw0, hwnv⟩ := exists_ker_of_nil (ι x)
      (nil_of_min' (fun Q hQ hlt => hmin Q hQ hlt j) (ι x) hxξ) hnv
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h0 := eq_zero_of_sesX_smul_eq_zero 𝒦 hX w hw0
      exact hwnv 1 (fun h => hξ.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)) (by rw [h0, smul_zero])
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hnv1 := not_vanE_of_sesX_torsion 𝒦 ξ hX j' w hw0 hwnv
    obtain ⟨hlen, N', hN'f, hN'⟩ :=
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ j' h2' hmin1 hnv1
    refine ⟨by simp only [List.length_cons]; omega, N', hN'f, ?_⟩
    have e : j'.succ - (x :: rs).length = j' - rs.length := by simp
    rw [e]
    exact hN'
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T]

theorem exists_fg_gen (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (ξ : Ideal T) :
    ∃ 𝔞 : Ideal T, 𝔞.FG ∧ 𝔞 ≤ ξ ∧ ξ ≤ 𝔞 ⊔ I := by
  classical
  have hfg : (ξ.map (Ideal.Quotient.mk I)).FG := IsNoetherian.noetherian _
  obtain ⟨G, hG⟩ := hfg
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  let lift : T ⧸ I → T := fun g => if h : ∃ x ∈ ξ, Ideal.Quotient.mk I x = g then h.choose else 0
  have hlift : ∀ g ∈ G, lift g ∈ ξ ∧ Ideal.Quotient.mk I (lift g) = g := by
    intro g hg
    have hmem : g ∈ ξ.map (Ideal.Quotient.mk I) := hG ▸ Ideal.subset_span hg
    have h : ∃ x ∈ ξ, Ideal.Quotient.mk I x = g := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hmem
    simp only [lift, dif_pos h]
    exact h.choose_spec
  refine ⟨Ideal.span ↑(G.image lift), ⟨_, rfl⟩, ?_, ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact (hlift g hg).1
  · intro x hx
    have hmap : Ideal.map (Ideal.Quotient.mk I) (Ideal.span ↑(G.image lift)) =
        ξ.map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_span, ← hG, Finset.coe_image, ← Set.image_comp]
      congr 1
      ext g
      simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe]
      constructor
      · rintro ⟨g', hg', rfl⟩
        rw [(hlift g' hg').2]
        exact hg'
      · intro hg
        exact ⟨g, hg, (hlift g hg).2⟩
    have h1 : Ideal.Quotient.mk I x ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span ↑(G.image lift)) :=
      hmap ▸ Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    rw [Ideal.Quotient.eq] at hxy
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by ring⟩
    have : x - y = -(y - x) := by ring
    rw [this]
    exact I.neg_mem hxy

theorem ann_of_kill (ξ : Ideal T) [ξ.IsPrime] {M : Type} [AddCommGroup M] [Module T M] (x : T)
    (hx : ∃ s : T, s ∉ ξ ∧ ∀ w : M, s • x • w = 0) :
    algebraMap T (Localization.AtPrime ξ) x ∈
      Module.annihilator (Localization.AtPrime ξ) (LocalizedModule ξ.primeCompl M) := by
  obtain ⟨s, hs, hsx⟩ := hx
  rw [Module.mem_annihilator]
  intro v
  induction v using LocalizedModule.induction_on with
  | h w t =>
    rw [algebraMap_smul, LocalizedModule.smul'_mk,
      ← LocalizedModule.mk_cancel_common_left (⟨s, hs⟩ : ξ.primeCompl) t (x • w)]
    change LocalizedModule.mk (s • x • w) _ = 0
    rw [hsx w, LocalizedModule.zero_mk]

theorem localLength_lt_top_of_vanishes_below (I : Ideal T) (hI : IsNoetherianRing (T ⧸ I)) (ξ : Ideal T) [hξ : ξ.IsPrime]
    (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M] (hkill : ∀ r ∈ I, ∀ v : M, r • v = 0)
    (hmin : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → VanishesElementwiseAt Q M) : lgP ξ M < ⊤ := by
  obtain ⟨𝔞, h𝔞fg, h𝔞ξ, hξ𝔞⟩ := exists_fg_gen I hI ξ
  let A := Localization.AtPrime ξ
  let L := LocalizedModule ξ.primeCompl M
  let 𝔟 : Ideal A := 𝔞.map (algebraMap T A)
  let 𝔠 : Ideal A := I.map (algebraMap T A)
  have h𝔪 : IsLocalRing.maximalIdeal A ≤ 𝔟 ⊔ 𝔠 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_sup]
    exact Ideal.map_mono hξ𝔞
  have hc : ∀ r ∈ 𝔠, ∀ v : L, r • v = 0 := by
    have hle : 𝔠 ≤ Module.annihilator A L := by
      refine Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_)
      rw [Ideal.mem_comap]
      exact ann_of_kill ξ x ⟨1, fun h => hξ.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one),
        fun w => by rw [one_smul, hkill x hx w]⟩
    exact fun r hr v => Module.mem_annihilator.mp (hle hr) v
  have hrad : 𝔞 ≤ (Ideal.comap (algebraMap T A) (Module.annihilator A L)).radical := by
    intro y hy
    obtain ⟨s, hs, n, hsn⟩ := nil_of_min hmin y (h𝔞ξ hy)
    refine ⟨n, ?_⟩
    rw [Ideal.mem_comap]
    exact ann_of_kill ξ (y ^ n) ⟨s, hs, fun w => by
      rw [← mul_smul]
      exact Module.mem_annihilator.mp hsn w⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad h𝔞fg
  have hb : ∀ r ∈ 𝔟 ^ N, ∀ v : L, r • v = 0 := by
    have hle : 𝔟 ^ N ≤ Module.annihilator A L := by
      rw [← Ideal.map_pow]
      exact Ideal.map_le_iff_le_comap.mpr hN
    exact fun r hr v => Module.mem_annihilator.mp (hle hr) v
  exact length_lt_top_of_pow (IsLocalRing.maximalIdeal A) 𝔟 𝔠 (h𝔞fg.map _) h𝔪 N L hc hb
end

end ChangeOfWeight.FiniteLengthDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem sup_m (hs : FunctorExact 𝒦 Φ) (hk : AnnihilatorsActByZero 𝒦 ι Φ) (hx : FunctorNonZeroDivisor 𝒦 ι Φ) {𝔫 : Ideal S} {m : Ideal T} [m.IsPrime]
    (hreg : ∃ l : List S, Ideal.ofList l = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular S l)
    (hsup : 𝒦.Sup m (Φ (ModuleCat.of S (S ⧸ 𝔫)))) :
    ∃ j, ¬ VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S S))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl, hr⟩ := hreg
  have hv := van_regular hs hk hx m l S hr hcon
  obtain ⟨j, hj⟩ := hsup
  apply (localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj
  have e : (S ⧸ 𝔫) ≃ₗ[S] (S ⧸ (Ideal.ofList l • ⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top, hl])
  exact van_equiv ι hs hk m e j (hv j)

theorem deg_bounds [IsNoetherianRing S] (hx : FunctorNonZeroDivisor 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (hBd : ∀ (N : Type) [AddCommGroup N] [Module S N]
      [Module.Finite S N], BdOut 𝒦 Φ m a l₀ N)
    (ξ : Ideal T) [ξ.IsPrime] (hξm : ξ ≤ m)
    (hmin : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i, VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S S))))
    (l : List S) (hl : ∀ x ∈ l, x ∈ ξ.comap ι) (hreg : RingTheory.Sequence.IsWeaklyRegular S l)
    (j : ℕ) (hnv : ¬ VanishesElementwiseAt ξ (𝒦.K j (Φ (ModuleCat.of S S)))) : a + l.length ≤ j ∧ j ≤ a + l₀ := by
  constructor
  · obtain ⟨hlen, N', hN'f, hN'⟩ := step_regular hx hF ξ l (fun x hx => Ideal.mem_comap.mp (hl x hx))
      S j hreg hmin hnv
    by_contra hlt
    exact hN' ((hBd N' (j - l.length) (Or.inl (by omega))).mono hξm)
  · by_contra hlt
    exact hnv ((hBd S j (Or.inr (by omega))).mono hξm)
end

end ChangeOfWeight.FiniteLengthDegreeBounds

namespace ChangeOfWeight

theorem oneDegHolds : ChangeOfWeight.T.OneDeg := by
  intro T _ Ob 𝒦 I S _ _ ι Φ 𝔫 m _ a l₀ hS hK hX hF hCM h𝔫 hcomap exists_place_above₆ hsup
  have hF' : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)) :=
    fun N hN j => ((hF N hN).2 j).1
  have hfibV : ∀ j, (j < a ∨ a + l₀ < j) → FiniteLengthDegreeBounds.VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))) :=
    fun j hj => (FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt _ _).mp (exists_place_above₆ j hj)
  have hBd := fun (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] =>
    FiniteLengthDegreeBounds.bd_all hS hK hX hF' hcomap hfibV N
  have hm := FiniteLengthDegreeBounds.sup_m hS hK hX h𝔫 hsup
  have hfinS : Module.Finite S (ModuleCat.of S S) := inferInstanceAs (Module.Finite S S)
  have hfin : ∀ j, Module.Finite T (𝒦.K j (Φ (ModuleCat.of S S))) := hF' _ hfinS
  obtain ⟨ξ, hξ, hξm, hsupξ, hmin⟩ := FiniteLengthDegreeBounds.exists_min 𝒦.D (fun j => 𝒦.K j (Φ (ModuleCat.of S S)))
    (fun j hj Q hQ => FiniteLengthDegreeBounds.van_top 𝒦 Q j hj) m hm
  obtain ⟨l, hl𝔭, hlen, hreg⟩ := hCM (ξ.comap ι) (Ideal.comap_isPrime ι ξ)
  have key := fun j hj => FiniteLengthDegreeBounds.deg_bounds hX hF' hBd ξ hξm hmin l hl𝔭 hreg j hj
  obtain ⟨j₁, hj₁⟩ := hsupξ
  have hle : l.length ≤ l₀ := by
    have := key j₁ hj₁
    omega
  refine ⟨ξ, hξ, hξm, fun j => ?_, ⟨j₁, (FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mpr hj₁⟩, ?_, ?_, ?_⟩
  · exact FiniteLengthDegreeBounds.localLength_lt_top_of_vanishes_below I (hF _ hfinS).1 ξ _ ((hF _ hfinS).2 j).2
      (fun Q hQ hlt => hmin Q hQ hlt j)
  · intro ξ' hξ' hlt ⟨j, hj⟩
    exact (FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj (hmin ξ' hξ' hlt j)
  · rw [← hlen]
    exact_mod_cast hle
  · intro j hj
    have h := key j ((FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj)
    rw [← hlen]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {R : Type} [CommRing R]

def AdditiveChainMap₂ (C C' : NonnegCochainComplex R) : Type := {f : ∀ j, C.X j →+ C'.X j // ∀ j v, f (j + 1) (C.d j v) = C'.d j (f j v)}

def AdditiveChainMap₂.ofHom {C C' : NonnegCochainComplex R} (g : NonnegCochainMap C C') : AdditiveChainMap₂ C C' :=
  ⟨fun j => (g.f j).toAddMonoidHom, fun j v => g.comm j v⟩

def AdditiveChainMap₂.zm {C C' : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C') (j : ℕ) : LinearMap.ker (C.d j) →+ LinearMap.ker (C'.d j) where
  toFun x := ⟨f.1 j x.1, by
    have hx : C.d j x.1 = 0 := x.2
    show C'.d j (f.1 j x.1) = 0
    rw [← f.2, hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem AdditiveChainMap₂.zm_mem_B_of_mem_B {C C' : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C') (j : ℕ) (x : LinearMap.ker (C.d j))
    (hx : x ∈ (C.B j).submoduleOf (LinearMap.ker (C.d j))) :
    f.zm j x ∈ (C'.B j).submoduleOf (LinearMap.ker (C'.d j)) := by
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
  cases j with
  | zero =>
    simp only [NonnegCochainComplex.B, Submodule.mem_bot] at hx ⊢
    show f.1 0 x.1 = 0
    rw [hx, map_zero]
  | succ j =>
    simp only [NonnegCochainComplex.B, LinearMap.mem_range] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    exact ⟨f.1 j y, by rw [← f.2, hy]; rfl⟩

def AdditiveChainMap₂.hm {C C' : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C') (j : ℕ) : C.H j →+ C'.H j :=
  QuotientAddGroup.map _ _ (f.zm j) fun x hx => f.zm_mem_B_of_mem_B j x hx

theorem AdditiveChainMap₂.cohomologyMap_mk₃ {C C' : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C') (j : ℕ) (x : LinearMap.ker (C.d j)) :
    f.hm j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.zm j x) := rfl

def AdditiveChainMap₂.comp {C C' C'' : NonnegCochainComplex R} (g : AdditiveChainMap₂ C' C'') (f : AdditiveChainMap₂ C C') : AdditiveChainMap₂ C C'' :=
  ⟨fun j => (g.1 j).comp (f.1 j), fun j v => by simp only [AddMonoidHom.comp_apply]; rw [f.2, g.2]⟩

theorem AdditiveChainMap₂.cohomologyMap_comp₄ {C C' C'' : NonnegCochainComplex R} (g : AdditiveChainMap₂ C' C'') (f : AdditiveChainMap₂ C C') (j : ℕ) (h : C.H j) :
    (g.comp f).hm j h = g.hm j (f.hm j h) := by
  induction h using Submodule.Quotient.induction_on with
  | H x => rfl

theorem AdditiveChainMap₂.hm_ofHom_eq_hmap {C C' : NonnegCochainComplex R} (g : NonnegCochainMap C C') (j : ℕ) (h : C.H j) :
    (AdditiveChainMap₂.ofHom g).hm j h = g.hmap j h := by
  induction h using Submodule.Quotient.induction_on with
  | H x => rfl

theorem AdditiveChainMap₂.cohomologyMap_ext {C C' : NonnegCochainComplex R} (f g : AdditiveChainMap₂ C C') (j : ℕ) (e : ∀ v, f.1 j v = g.1 j v) (h : C.H j) :
    f.hm j h = g.hm j h := by
  induction h using Submodule.Quotient.induction_on with
  | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (e x.1))

theorem AdditiveChainMap₂.cohomologyMap_add {C C' : NonnegCochainComplex R} (f g k : AdditiveChainMap₂ C C') (j : ℕ) (e : ∀ v, k.1 j v = f.1 j v + g.1 j v) (h : C.H j) :
    k.hm j h = f.hm j h + g.hm j h := by
  induction h using Submodule.Quotient.induction_on with
  | H x =>
    rw [AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (e x.1))

theorem AdditiveChainMap₂.cohomologyMap_smul₂ {C C' : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C') (j : ℕ) (r : R) (e : ∀ v, f.1 j (r • v) = r • f.1 j v)
    (h : C.H j) : f.hm j (r • h) = r • f.hm j h := by
  induction h using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (e x.1))

theorem AdditiveChainMap₂.cohomologyMap_id₂ {C : NonnegCochainComplex R} (f : AdditiveChainMap₂ C C) (j : ℕ) (e : ∀ v, f.1 j v = v) (h : C.H j) : f.hm j h = h := by
  induction h using Submodule.Quotient.induction_on with
  | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (e x.1))

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable (U : Ultrafilter ℕ) {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y Z : ℕ → Type} [∀ n, AddCommGroup (X n)]
  [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)] [∀ n, AddCommGroup (Z n)]
  [∀ n, Module (H n) (Z n)]

def piA (g : ∀ n, X n →+ Y n) : (∀ n, X n) →+ (∀ n, Y n) where
  toFun x n := g n (x n)
  map_zero' := funext fun n => map_zero _
  map_add' x y := funext fun n => map_add _ _ _

def upA (g : ∀ n, X n →+ Y n) : UPr U H X →+ UPr U H Y :=
  QuotientAddGroup.map _ _ (piA g) fun x hx => by
    change ∀ᶠ n in (U : Filter ℕ), g n (x n) = 0
    have hx' : ∀ᶠ n in (U : Filter ℕ), x n = 0 := hx
    filter_upwards [hx'] with n h
    simp [h]

theorem ultraproductAddHom_mk (g : ∀ n, X n →+ Y n) (x : ∀ n, X n) :
    upA U g (Submodule.Quotient.mk (p := UPz U H X) x) =
      Submodule.Quotient.mk (p := UPz U H Y) (fun n => g n (x n)) := rfl

theorem ultraproductAddHom_comp (g : ∀ n, Y n →+ Z n) (f : ∀ n, X n →+ Y n) (x : UPr U H X) :
    upA U (fun n => (g n).comp (f n)) x = upA U g (upA U f x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

theorem ultraproductAddHom_ext (f g : ∀ n, X n →+ Y n) (e : ∀ n v, f n v = g n v) (x : UPr U H X) : upA U f x = upA U g x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact congrArg Submodule.Quotient.mk (funext fun n => e n (x n))

theorem ultraproductAddHom_add (f g k : ∀ n, X n →+ Y n) (e : ∀ n v, k n v = f n v + g n v) (x : UPr U H X) :
    upA U k x = upA U f x + upA U g x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [ultraproductAddHom_mk, ultraproductAddHom_mk, ultraproductAddHom_mk, ← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (funext fun n => e n (x n))

theorem ultraproductAddHom_smul (f : ∀ n, X n →+ Y n) (c : ∀ n, H n) (e : ∀ n v, f n (c n • v) = c n • f n v) (x : UPr U H X) :
    upA U f (c • x) = c • upA U f x := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, ultraproductAddHom_mk, ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (funext fun n => e n (x n))

theorem ultraproductAddHom_toAddMonoidHom (f : ∀ n, X n →ₗ[H n] Y n) (x : UPr U H X) :
    upA U (fun n => (f n).toAddMonoidHom) x = upMap U f x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

theorem ultraproductAddHom_id (f : ∀ n, X n →+ X n) (e : ∀ n v, f n v = v) (x : UPr U H X) : upA U f x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact congrArg Submodule.Quotient.mk (funext fun n => e n (x n))

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

def IsStableOpenSubmodule (W : Pk.OpenStableSubmodule V) : Prop := ∀ (g : Mi), ∀ x ∈ W.1, ac g x ∈ W.1

def quotientActionEnd {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g : Mi) : Module.End A (Pk.finiteQuotientModule V W).X :=
  Submodule.mapQ W.1 W.1 (ac g) fun x hx => hW g x hx

open Classical in
def quotientHeckeKernel {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (y : 𝔇.Gp) :
    (Pk.finiteQuotientModule V W).X →ₗ[A] (Pk.finiteQuotientModule V W).X :=
  if h : zk * gI.symm y ∈ Mi then κ (gI.symm y) • quotientActionEnd V Mi ac hW ⟨_, h⟩ else 0

def OkK {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) : Prop :=
  (∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk (𝔇.emb k * g * 𝔇.emb k') =
    ((Pk.finiteQuotientModule V W).act k).comp ((quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk g).comp ((Pk.finiteQuotientModule V W).act k'))) ∧
  {x : 𝔇.Gp ⧸ 𝔇.IwG | quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk x.out ≠ 0}.Finite

open Classical in
def hkF {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (n j : ℕ) :
    (𝔇.D n (Pk.finiteQuotientModule V W)).X j →+ (𝔇.D n (Pk.finiteQuotientModule V W)).X j :=
  if h : OkK 𝔇 gI V Mi ac hW κ zk then 𝔇.hk n _ _ _ h.1 h.2 j else 0

def hkC {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (n : ℕ) :
    AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V W)) (𝔇.D n (Pk.finiteQuotientModule V W)) :=
  ⟨fun j => hkF 𝔇 gI V Mi ac hW κ zk n j, fun j v => by
    unfold hkF
    split_ifs with h
    · exact 𝔇.hecke_comm_differential n _ _ _ h.1 h.2 j v
    · simp⟩

def hkU {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ) :
    UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V W)).H j) →+ UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V W)).H j) :=
  upA U fun n => (hkC 𝔇 gI V Mi ac hW κ zk n).hm j

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

theorem heckeOperator_congr (n : ℕ) (a b : FiniteCoefficientModule A Δ) (ψ₁ ψ₂ : 𝔇.Gp → (a.X →ₗ[A] b.X)) h₁ f₁ h₂ f₂ (e : ψ₁ = ψ₂) (j : ℕ) v :
    𝔇.hk n a b ψ₁ h₁ f₁ j v = 𝔇.hk n a b ψ₂ h₂ f₂ j v := by
  subst e; rfl

theorem quotientHeckeKernel_naturality {W W' : Pk.OpenStableSubmodule V} (h : W ≤ W') (hW : IsStableOpenSubmodule V Mi ac W) (hW' : IsStableOpenSubmodule V Mi ac W') (κ : 𝒢 → A) (zk : 𝒢)
    (y : 𝔇.Gp) : (Pk.qHom V h).1.comp (quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk y) =
      (quotientHeckeKernel 𝔇 gI V Mi ac hW' κ zk y).comp (Pk.qHom V h).1 := by
  unfold quotientHeckeKernel
  split_ifs with hy
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    rfl
  · simp

theorem levelHecke_naturality {W W' : Pk.OpenStableSubmodule V} (h : W ≤ W') (hW : IsStableOpenSubmodule V Mi ac W) (hW' : IsStableOpenSubmodule V Mi ac W') (κ : 𝒢 → A) (zk : 𝒢)
    (hok : OkK 𝔇 gI V Mi ac hW κ zk) (hok' : OkK 𝔇 gI V Mi ac hW' κ zk) (n j : ℕ) (v) :
    (𝔇.map n (Pk.qHom V h)).f j (hkF 𝔇 gI V Mi ac hW κ zk n j v) =
      hkF 𝔇 gI V Mi ac hW' κ zk n j ((𝔇.map n (Pk.qHom V h)).f j v) := by
  unfold hkF
  rw [dif_pos hok, dif_pos hok']
  have e := quotientHeckeKernel_naturality 𝔇 gI V Mi ac h hW hW' κ zk
  have h1 : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      (fun g => (Pk.qHom V h).1.comp (quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk g)) (𝔇.emb k * g * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W').act k).comp (((fun g => (Pk.qHom V h).1.comp (quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk g)) g).comp
        ((Pk.finiteQuotientModule V W).act k')) := by
    intro k k' g hk hk'
    simp only
    rw [hok.1 k k' g hk hk']
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply]
    exact (Pk.qHom V h).2 k _
  have h2 : {x : 𝔇.Gp ⧸ 𝔇.IwG | (fun g => (Pk.qHom V h).1.comp (quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk g)) x.out ≠ 0}.Finite :=
    hok.2.subset fun x hx h0 => hx (by simp only; rw [h0, LinearMap.comp_zero])
  have h3 : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      (fun g => (quotientHeckeKernel 𝔇 gI V Mi ac hW' κ zk g).comp (Pk.qHom V h).1) (𝔇.emb k * g * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W').act k).comp (((fun g => (quotientHeckeKernel 𝔇 gI V Mi ac hW' κ zk g).comp (Pk.qHom V h).1) g).comp
        ((Pk.finiteQuotientModule V W).act k')) := by
    intro k k' g hk hk'
    simp only [← e]
    exact h1 k k' g hk hk'
  have h4 : {x : 𝔇.Gp ⧸ 𝔇.IwG | (fun g => (quotientHeckeKernel 𝔇 gI V Mi ac hW' κ zk g).comp (Pk.qHom V h).1) x.out ≠ 0}.Finite := by
    simp only [← e]; exact h2
  rw [← 𝔇.hecke_natural n _ _ _ (Pk.qHom V h) _ hok.1 hok.2 h1 h2, ← 𝔇.hecke_naturality_source n _ _ _ (Pk.qHom V h) _ hok'.1 hok'.2 h3 h4]
  exact heckeOperator_congr 𝔇 n _ _ _ _ _ _ _ _ (funext e) j v

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

theorem hkU_nat {W W' : Pk.OpenStableSubmodule V} (h : W ≤ W') (hW : IsStableOpenSubmodule V Mi ac W) (hW' : IsStableOpenSubmodule V Mi ac W') (κ : 𝒢 → A) (zk : 𝒢)
    (hok : OkK 𝔇 gI V Mi ac hW κ zk) (hok' : OkK 𝔇 gI V Mi ac hW' κ zk) (j : ℕ) (x : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    Pk.plainUltraproductMap 𝔇 (Pk.qHom V h) j (hkU 𝔇 gI V Mi ac hW κ zk j x) =
      hkU 𝔇 gI V Mi ac hW' κ zk j (Pk.plainUltraproductMap 𝔇 (Pk.qHom V h) j x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    unfold hkU Pk.plainUltraproductMap
    rw [ultraproductAddHom_mk, Pk.upMap_mk, Pk.upMap_mk, ultraproductAddHom_mk]
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    rw [← AdditiveChainMap₂.hm_ofHom_eq_hmap, ← AdditiveChainMap₂.hm_ofHom_eq_hmap, ← AdditiveChainMap₂.cohomologyMap_comp₄, ← AdditiveChainMap₂.cohomologyMap_comp₄]
    exact AdditiveChainMap₂.cohomologyMap_ext _ _ j (fun v => levelHecke_naturality 𝔇 gI V Mi ac h hW hW' κ zk hok hok' n j v) _

def FiltrationOpenSubmodule (i : ℕ) : Pk.OpenStableSubmodule V := ⟨V.F i, ⟨i, le_rfl⟩, fun δ v hv => V.stab i δ v hv⟩

theorem stable_filtration_step (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (i : ℕ) : IsStableOpenSubmodule V Mi ac (FiltrationOpenSubmodule V i) := fun g x hx =>
  hac g i x hx

open Classical in
def idx (W : Pk.OpenStableSubmodule V) : ℕ := Nat.find W.2.1

theorem le_idx (W : Pk.OpenStableSubmodule V) : FiltrationOpenSubmodule V (idx V W) ≤ W := by
  classical
  exact Nat.find_spec W.2.1

theorem qHom_comp {W₁ W₂ W₃ : Pk.OpenStableSubmodule V} (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) :
    (Pk.qHom V h₂).comp (Pk.qHom V h₁) = Pk.qHom V (h₁.trans h₂) :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

def heckeOpenFamily (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    ∀ W : Pk.OpenStableSubmodule V, UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V W)).H j) := fun W =>
  Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V W)) j (hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac (idx V W)) κ zk j (x.1 (FiltrationOpenSubmodule V (idx V W))))

theorem heckeOpenFamily_mem (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (κ : 𝒢 → A) (zk : 𝒢)
    (hok : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ zk) (j : ℕ) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    heckeOpenFamily 𝔇 gI V Mi ac hac κ zk j x ∈ Pk.klSub0 𝔇 V j := by
  classical
  intro W W' h
  have hii : idx V W' ≤ idx V W := Nat.find_min' _ ((le_idx V W).trans h)
  have hF : FiltrationOpenSubmodule V (idx V W) ≤ FiltrationOpenSubmodule V (idx V W') := V.anti hii
  have hx := x.2 (FiltrationOpenSubmodule V (idx V W)) (FiltrationOpenSubmodule V (idx V W')) hF
  unfold heckeOpenFamily
  rw [← Pk.plainUltraproductMap_comp, qHom_comp, ← hx, ← hkU_nat 𝔇 gI V Mi ac hF _ _ κ zk (hok _) (hok _), ← Pk.plainUltraproductMap_comp,
    qHom_comp]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

open Classical in
def hkL (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ) :
    Pk.PlainCohomologyLimit 𝔇 V j →+ Pk.PlainCohomologyLimit 𝔇 V j :=
  if h : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ zk then
    { toFun := fun x => ⟨heckeOpenFamily 𝔇 gI V Mi ac hac κ zk j x, heckeOpenFamily_mem 𝔇 gI V Mi ac hac κ zk h j x⟩
      map_zero' := Subtype.ext (funext fun W => by
        show Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun x y => Subtype.ext (funext fun W => by
        show Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j (x.1 _ + y.1 _)) =
          Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j (x.1 _)) + Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j (y.1 _))
        rw [map_add, map_add]) }
  else 0

theorem levelHecke_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (n j : ℕ) (c : 𝔇.H n) (hc : c ∈ 𝔇.H0 n)
    (v : (𝔇.D n (Pk.finiteQuotientModule V W)).X j) : hkF 𝔇 gI V Mi ac hW κ zk n j (c • v) = c • hkF 𝔇 gI V Mi ac hW κ zk n j v := by
  unfold hkF
  split_ifs with h
  · exact 𝔇.hk_lin n _ _ _ h.1 h.2 j ⟨c, hc⟩ v
  · simp

theorem hkU_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ) (c : ∀ n, 𝔇.H n)
    (hc : ∀ n, c n ∈ 𝔇.H0 n) (x : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ zk j (c • x) = c • hkU 𝔇 gI V Mi ac hW κ zk j x :=
  ultraproductAddHom_smul U _ c (fun n y => AdditiveChainMap₂.cohomologyMap_smul₂ _ j (c n) (fun v => levelHecke_smul 𝔇 gI V Mi ac hW κ zk n j (c n) (hc n) v) y) x

theorem limitHecke_smul (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (κ : 𝒢 → A) (zk : 𝒢) (j : ℕ) (c : ∀ n, 𝔇.H n)
    (hc : ∀ n, c n ∈ 𝔇.H0 n) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ zk j (c • x) = c • hkL 𝔇 gI V Mi ac hac κ zk j x := by
  unfold hkL
  split_ifs with h
  · refine Subtype.ext (funext fun W => ?_)
    show Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j (c • x.1 _)) = c • Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ zk j (x.1 _))
    rw [hkU_smul 𝔇 gI V Mi ac _ κ zk j c hc, map_smul]
  · simp

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)

theorem hkU_T {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₁ κ₂ : 𝒢 → A) (z z₁ z₂ : 𝒢) (c : ∀ n, 𝔇.H n) (j : ℕ)
    (h : ∀ n v, hkF 𝔇 gI V Mi ac hW κ z n j v = hkF 𝔇 gI V Mi ac hW κ₁ z₁ n j v + c n • hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j v)
    (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j y = hkU 𝔇 gI V Mi ac hW κ₁ z₁ j y + c • hkU 𝔇 gI V Mi ac hW κ₂ z₂ j y := by
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    unfold hkU
    rw [ultraproductAddHom_mk, ultraproductAddHom_mk, ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show (hkC 𝔇 gI V Mi ac hW κ z n).hm j (y n) =
      (hkC 𝔇 gI V Mi ac hW κ₁ z₁ n).hm j (y n) + c n • (hkC 𝔇 gI V Mi ac hW κ₂ z₂ n).hm j (y n)
    induction y n using Submodule.Quotient.induction_on with
    | H w =>
      rw [AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (h n w.1))

theorem limitHecke_eq_add_smul (κ κ₁ κ₂ : 𝒢 → A) (z z₁ z₂ : 𝒢) (c : ∀ n, 𝔇.H n) (j : ℕ)
    (o : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z) (o₁ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (o₂ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂)
    (h : ∀ i n v, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z n j v =
      hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁ n j v + c n • hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂ n j v)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ z j x = hkL 𝔇 gI V Mi ac hac κ₁ z₁ j x + c • hkL 𝔇 gI V Mi ac hac κ₂ z₂ j x := by
  unfold hkL
  rw [dif_pos o, dif_pos o₁, dif_pos o₂]
  refine Subtype.ext (funext fun W => ?_)
  show Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ z j (x.1 _)) =
    Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ₁ z₁ j (x.1 _)) + c • Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ₂ z₂ j (x.1 _))
  rw [hkU_T 𝔇 gI V Mi ac _ κ κ₁ κ₂ z z₁ z₂ c j (h _), map_add, map_smul]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)

theorem quotientHeckeKernel_eq_add_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₁ κ₂ : 𝒢 → A) (a : A) (z : 𝒢)
    (h : ∀ g, κ g = κ₁ g + a * κ₂ g) (y : 𝔇.Gp) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW κ z y = quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z y + a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z y := by
  unfold quotientHeckeKernel
  split_ifs
  · rw [h, add_smul, mul_smul]
  · simp

theorem quotientHeckeKernel_mul_eq_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (z0 z : 𝒢) (h0 : z0 ∈ Mi) (c : A)
    (hc : ∀ x, ac ⟨z0, h0⟩ x = c • x) (hs : ∀ g, κ g ≠ 0 → z * g ∈ Mi) (y : 𝔇.Gp) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW κ (z0 * z) y = c • quotientHeckeKernel 𝔇 gI V Mi ac hW κ z y := by
  unfold quotientHeckeKernel
  by_cases hk : κ (gI.symm y) = 0
  · split_ifs <;> simp [hk]
  have hm := hs _ hk
  have hm' : z0 * z * gI.symm y ∈ Mi := by rw [mul_assoc]; exact Mi.mul_mem h0 hm
  rw [dif_pos hm', dif_pos hm]
  have e : (⟨_, hm'⟩ : Mi) = ⟨z0, h0⟩ * ⟨_, hm⟩ := Subtype.ext (mul_assoc _ _ _)
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  show (Submodule.Quotient.mk (κ (gI.symm y) • ac ⟨_, hm'⟩ x) : V.X ⧸ W.1) =
    c • (Submodule.Quotient.mk (κ (gI.symm y) • ac ⟨_, hm⟩ x) : V.X ⧸ W.1)
  rw [e, map_mul, Module.End.mul_apply, hc, ← Submodule.Quotient.mk_smul, smul_comm]

theorem levelHecke_eq_add_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₁ κ₂ : 𝒢 → A) (z z₁ z₂ : 𝒢) (a : A)
    (o : OkK 𝔇 gI V Mi ac hW κ z) (o₁ : OkK 𝔇 gI V Mi ac hW κ₁ z₁) (o₂ : OkK 𝔇 gI V Mi ac hW κ₂ z₂)
    (h : ∀ y, quotientHeckeKernel 𝔇 gI V Mi ac hW κ z y = quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z₁ y + a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ y)
    (n j : ℕ) (v) : hkF 𝔇 gI V Mi ac hW κ z n j v =
      hkF 𝔇 gI V Mi ac hW κ₁ z₁ n j v + 𝔇.s n a • hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j v := by
  unfold hkF
  rw [dif_pos o, dif_pos o₁, dif_pos o₂]
  have hsum : quotientHeckeKernel 𝔇 gI V Mi ac hW κ z = quotientHeckeKernel 𝔇 gI V Mi ac hW κ₁ z₁ + a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ := funext h
  have q1 : ∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → (a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂) (𝔇.emb k * g * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W).act k).comp (((a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂) g).comp ((Pk.finiteQuotientModule V W).act k')) := by
    intro k k' g hk hk'
    rw [Pi.smul_apply, Pi.smul_apply, o₂.1 k k' g hk hk']
    refine LinearMap.ext fun w => ?_
    simp
  have q2 : {x : 𝔇.Gp ⧸ 𝔇.IwG | (a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂) x.out ≠ 0}.Finite :=
    o₂.2.subset fun x hx h0 => hx (by rw [Pi.smul_apply, h0, smul_zero])
  rw [heckeOperator_congr 𝔇 n _ _ _ _ o.1 o.2 (hsum ▸ o.1) (hsum ▸ o.2) hsum j v]
  rw [𝔇.hk_add n _ _ _ _ o₁.1 o₁.2 q1 q2 _ _ j v, 𝔇.hk_smul n _ _ _ o₂.1 o₂.2 a q1 q2 j v]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriDoubleCosetFiniteness

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K)

theorem coe_uniformizer_inv : ((L.ϖ⁻¹ : Kˣ) : K) = (L.ϖ : K)⁻¹ := by simp

def truncatedResidueSums : ℕ → Set K
  | 0 => {0}
  | N + 1 => Set.image2 (fun r d => r + (L.ϖ : K) * d) (L.rep : Set K) (truncatedResidueSums N)

theorem truncatedResidueSums_finite : ∀ N, (truncatedResidueSums L N).Finite
  | 0 => Set.finite_singleton 0
  | N + 1 => Set.Finite.image2 _ L.rep.finite_toSet (truncatedResidueSums_finite N)

theorem exists_mem_truncatedResidueSums_sub_eq : ∀ (N : ℕ) (x : K), x ∈ L.O → ∃ d ∈ truncatedResidueSums L N, ∃ y ∈ L.O, x - d = (L.ϖ : K) ^ N * y
  | 0, x, hx => ⟨0, rfl, x, hx, by simp⟩
  | N + 1, x, hx => by
    obtain ⟨r, ⟨hr, hxr⟩, -⟩ := L.rep_uniq x hx
    obtain ⟨d, hd, y, hy, hxy⟩ := exists_mem_truncatedResidueSums_sub_eq N _ hxr
    refine ⟨r + (L.ϖ : K) * d, Set.mem_image2_of_mem hr hd, y, hy, ?_⟩
    rw [coe_uniformizer_inv] at hxy
    have h0 : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
    have e1 : x - (r + (L.ϖ : K) * d) = (L.ϖ : K) * ((x - r) * (L.ϖ : K)⁻¹ - d) := by
      field_simp; ring
    rw [e1, hxy, pow_succ]; ring

open Classical in
def residueDigitChoice (N : ℕ) (x : K) : K := if hx : x ∈ L.O then Classical.choose (exists_mem_truncatedResidueSums_sub_eq L N x hx) else 0

theorem residueDigitChoice_mem {N : ℕ} {x : K} (hx : x ∈ L.O) : residueDigitChoice L N x ∈ truncatedResidueSums L N := by
  unfold residueDigitChoice; rw [dif_pos hx]; exact (Classical.choose_spec (exists_mem_truncatedResidueSums_sub_eq L N x hx)).1

theorem residueDigitChoice_eq {N : ℕ} {x : K} (hx : x ∈ L.O) : ∃ y ∈ L.O, x - residueDigitChoice L N x = (L.ϖ : K) ^ N * y := by
  unfold residueDigitChoice; rw [dif_pos hx]; exact (Classical.choose_spec (exists_mem_truncatedResidueSums_sub_eq L N x hx)).2

theorem exists_uniformizer_pow_mul_mem (x : K) : ∃ a : ℕ, ∀ b, a ≤ b → (L.ϖ : K) ^ b * x ∈ L.O := by
  by_cases hx : x = 0
  · exact ⟨0, fun b _ => by rw [hx, mul_zero]; exact L.O.zero_mem⟩
  obtain ⟨n, u, hu, -, rfl⟩ := L.val x hx
  refine ⟨(-n).toNat, fun b hb => ?_⟩
  have h0 : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  have hnn : (0 : ℤ) ≤ (b : ℤ) + n := by omega
  have e : (L.ϖ : K) ^ b * ((L.ϖ ^ n : Kˣ) : K) = (L.ϖ : K) ^ ((b : ℤ) + n).toNat := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_add₀ h0, ← zpow_natCast,
      Int.toNat_of_nonneg hnn]
  rw [← mul_assoc, e]
  exact L.O.mul_mem (L.O.pow_mem L.ϖ_mem _) hu

end IwahoriDoubleCosetFiniteness
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriDoubleCosetFiniteness

variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ}

theorem exists_pow_smul_matrix_integral (g : Matrix (Fin m) (Fin m) K) :
    ∃ a : ℕ, ∀ b, a ≤ b → hasIntegralEntries₂ L m ((L.ϖ : K) ^ b • g) := by
  choose f hf using fun p : Fin m × Fin m => exists_uniformizer_pow_mul_mem L (g p.1 p.2)
  refine ⟨Finset.univ.sup f, fun b hb i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hf (i, j) b (le_trans (Finset.le_sup (Finset.mem_univ _)) hb)

theorem exists_pow_smul_integral_and_inv_integral (h : GL (Fin m) K) : ∃ a : ℕ, hasIntegralEntries₂ L m ((L.ϖ : K) ^ a • (h : Matrix (Fin m) (Fin m) K)) ∧
    hasIntegralEntries₂ L m ((L.ϖ : K) ^ a • ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) := by
  obtain ⟨a1, h1⟩ := exists_pow_smul_matrix_integral L (h : Matrix (Fin m) (Fin m) K)
  obtain ⟨a2, h2⟩ := exists_pow_smul_matrix_integral L ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
  exact ⟨max a1 a2, h1 _ (le_max_left _ _), h2 _ (le_max_right _ _)⟩

theorem one_ent (a b : Fin m) : (1 : Matrix (Fin m) (Fin m) K) a b ∈ L.O := by
  rw [Matrix.one_apply]; split_ifs
  · exact L.O.one_mem
  · exact L.O.zero_mem

theorem one_add_int {Y : Matrix (Fin m) (Fin m) K} (hY : hasIntegralEntries₂ L m Y) :
    hasIntegralEntries₂ L m (1 + (L.ϖ : K) • Y) := fun a b => by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact L.O.add_mem (one_ent L a b) (L.O.mul_mem L.ϖ_mem (hY a b))

theorem one_add_low {Y : Matrix (Fin m) (Fin m) K} (hY : hasIntegralEntries₂ L m Y) :
    hasLowerEntriesInMaximalIdeal L m (1 + (L.ϖ : K) • Y) := fun a b hab => by
  have h0 : (L.ϖ : K) ≠ 0 := L.ϖ.ne_zero
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hab.ne', coe_uniformizer_inv, zero_add,
    mul_comm, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  exact hY a b

theorem mem_iwahoriSubgroup_of_eq_one_add_smul {v : GL (Fin m) K} {Y Z : Matrix (Fin m) (Fin m) K} (hY : hasIntegralEntries₂ L m Y) (hZ : hasIntegralEntries₂ L m Z)
    (hv : (v : Matrix (Fin m) (Fin m) K) = 1 + (L.ϖ : K) • Y)
    (hv' : ((v⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 + (L.ϖ : K) • Z) : v ∈ iwahoriSubgroup L m := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hv]; exact one_add_int L hY
  · rw [hv']; exact one_add_int L hZ
  · rw [hv]; exact one_add_low L hY
  · rw [hv']; exact one_add_low L hZ

theorem diff_unit {k k' : GL (Fin m) K} {N : ℕ} {X : Matrix (Fin m) (Fin m) K}
    (hd : (k' : Matrix (Fin m) (Fin m) K) - k = (L.ϖ : K) ^ N • X) :
    ((k⁻¹ * k' : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + (L.ϖ : K) ^ N • (((k⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * X) := by
  rw [sub_eq_iff_eq_add'] at hd
  rw [Units.val_mul, hd, Matrix.mul_add, Units.inv_mul, Matrix.mul_smul]

theorem conj_unit (h u : GL (Fin m) K) (a : ℕ) {X : Matrix (Fin m) (Fin m) K}
    (hu : (u : Matrix (Fin m) (Fin m) K) = 1 + (L.ϖ : K) ^ (2 * a + 1) • X) :
    ((h⁻¹ * u * h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 + (L.ϖ : K) • (((L.ϖ : K) ^ a • ((h⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) * X *
        ((L.ϖ : K) ^ a • (h : Matrix (Fin m) (Fin m) K))) := by
  rw [Units.val_mul, Units.val_mul, hu, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.inv_mul]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

end IwahoriDoubleCosetFiniteness
end ChangeOfWeight
end
end
section

open ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)

theorem hkU_comp {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ₁ κ₂ κ : 𝒢 → A) (z₁ z₂ z : 𝒢)
    (hc : ∀ n j v, hkF 𝔇 gI V Mi ac hW κ z n j v = hkF 𝔇 gI V Mi ac hW κ₁ z₁ n j (hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j v))
    (j : ℕ) (x : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j x = hkU 𝔇 gI V Mi ac hW κ₁ z₁ j (hkU 𝔇 gI V Mi ac hW κ₂ z₂ j x) := by
  unfold hkU
  rw [← ultraproductAddHom_comp]
  refine ultraproductAddHom_ext U _ _ (fun n v => ?_) x
  simp only [AddMonoidHom.comp_apply]
  rw [← AdditiveChainMap₂.cohomologyMap_comp₄]
  exact AdditiveChainMap₂.cohomologyMap_ext _ _ j (fun w => hc n j w) v

theorem limitHecke_comp (κ₁ κ₂ κ : 𝒢 → A) (z₁ z₂ z : 𝒢) (h₁ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (h₂ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂) (h : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z)
    (hc : ∀ i n j v, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z n j v =
      hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₁ z₁ n j (hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂ n j v))
    (j : ℕ) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ₁ z₁ j (hkL 𝔇 gI V Mi ac hac κ₂ z₂ j x) = hkL 𝔇 gI V Mi ac hac κ z j x := by
  unfold hkL
  rw [dif_pos h₁, dif_pos h₂, dif_pos h]
  refine Subtype.ext (funext fun W => ?_)
  show Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V W)) j (hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac (idx V W)) κ₁ z₁ j
      (Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V (FiltrationOpenSubmodule V (idx V W)))) j (hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac _) κ₂ z₂ j
        (x.1 (FiltrationOpenSubmodule V (idx V (FiltrationOpenSubmodule V (idx V W)))))))) =
    Pk.plainUltraproductMap 𝔇 (Pk.qHom V (le_idx V W)) j (hkU 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac (idx V W)) κ z j (x.1 (FiltrationOpenSubmodule V (idx V W))))
  have hx := x.2 _ _ (le_idx V (FiltrationOpenSubmodule V (idx V W)))
  rw [← hx, ← hkU_nat 𝔇 gI V Mi ac (le_idx V (FiltrationOpenSubmodule V (idx V W))) (stable_filtration_step V Mi ac hac _) (stable_filtration_step V Mi ac hac _) κ₁ z₁
    (h₁ _) (h₁ _), ← hkU_nat 𝔇 gI V Mi ac (le_idx V (FiltrationOpenSubmodule V (idx V W))) (stable_filtration_step V Mi ac hac _) (stable_filtration_step V Mi ac hac _) κ z
    (h _) (h _), ← hkU_comp 𝔇 gI V Mi ac _ κ₁ κ₂ κ z₁ z₂ z (hc _)]

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.AnchoredIntegrality

section
variable {R : Type} [CommRing R] (π : R) {L : Type} [AddCommMonoid L] [Module R L]

theorem locSmul (r : R) (x : L) :
    algebraMap R (Localization (Submonoid.powers π)) r • (LocalizedModule.mk x 1 : LocalizedModule (Submonoid.powers π) L)
      = LocalizedModule.mk (r • x) 1 := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk]

theorem locPow (w : LocalizedModule (Submonoid.powers π) L) : ∃ (k : ℕ) (x : L),
    (algebraMap R (Localization (Submonoid.powers π)) π) ^ k • w = LocalizedModule.mk x 1 := by
  induction w using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨k, hk⟩ := s.2
    refine ⟨k, x, ?_⟩
    rw [← map_pow, algebraMap_smul, LocalizedModule.smul'_mk]
    have hk' : π ^ k = (s : R) := hk
    have : (π ^ k) • x = (s : R) • x := by rw [hk']
    rw [this]
    exact LocalizedModule.mk_cancel s x
end

section
theorem exFin {A P X : Type} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup X] [Module A X]
    [IsNoetherian A X] (Ψ : P →ₗ[A] X) :
    ∃ s : Finset P, ∀ g, ∃ q ∈ Submodule.span A (s : Set P), Ψ g = Ψ q := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.range Ψ)
  have hpre : ∀ z ∈ S, ∃ q, Ψ q = z := fun z hz =>
    LinearMap.mem_range.1 (hS ▸ Submodule.subset_span hz)
  choose! pre hpre using hpre
  refine ⟨S.image pre, fun g => ?_⟩
  have hg : Ψ g ∈ Submodule.span A (S : Set X) := hS.symm ▸ LinearMap.mem_range_self Ψ g
  have hle : Submodule.span A (S : Set X) ≤ (Submodule.span A ((S.image pre : Finset P) : Set P)).map Ψ :=
    Submodule.span_le.2 fun z hz => ⟨pre z, Submodule.subset_span (by
      simpa using Finset.mem_image_of_mem pre hz), hpre z hz⟩
  obtain ⟨q, hq, hqg⟩ := hle hg
  exact ⟨q, hq, hqg.symm⟩

theorem finSum {A T K ι : Type} [CommRing A] [CommRing T] [AddCommGroup K] [Module T K] (α : A →+* T)
    (p : ℕ) (s : Finset ι) (g : ι → K)
    (h : ∀ x : K, ∃ (N : ℕ) (c : ι → A), ((p : T) ^ N) • x = ∑ y ∈ s, α (c y) • g y) : IsFiniteAfterInvertingP α p K := by
  classical
  refine ⟨s.image g, fun x => ?_⟩
  obtain ⟨N, c, hc⟩ := h x
  refine ⟨N, fun z => ∑ y ∈ s with g y = z, c y, ?_⟩
  rw [hc]
  simp_rw [map_sum, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun y hy => Finset.mem_image_of_mem g hy)
    (fun y => α (c y) • g y)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]
end
end ChangeOfWeight.AnchoredIntegrality
end
end
section

noncomputable section
namespace ChangeOfWeight.AnchoredIntegrality

theorem killSpan {A T V : Type} [CommRing A] [CommRing T] [AddCommGroup V] [Module T V] [Module A V]
    (α : A →+* T) (hc : ∀ (a : A) (v : V), a • v = α a • v) (θ : T) (S : Set V) (h0 : ∀ y ∈ S, θ • y = 0)
    (w : V) (hw : w ∈ Submodule.span A S) : θ • w = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h0 y hy
  | zero => exact smul_zero θ
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [hc, smul_comm, hx, smul_zero]

theorem ringFin {A T I ι : Type} {L : ι → Type} [CommRing A] [CommRing T] [IsNoetherianRing A] (α : A →+* T) (e : I → T)
    (π : T) (hπ : IsUnit π) [Fintype ι] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module T (V i)]
    [∀ i, Module A (V i)] (hc : ∀ i (a : A) (v : V i), a • v = α a • v) (S : ∀ i, Finset (L i)) (gen : ∀ i, L i → V i) (c : ι → ℕ)
    (hθ : ∀ (g : MvPolynomial I A) i, ∀ y ∈ S i,
      π ^ c i • (MvPolynomial.eval₂Hom α e g) • gen i y ∈ Submodule.span A (gen i '' (S i : Set (L i))))
    (hv : ∀ i (v : V i), ∃ N : ℕ, π ^ N • v ∈ Submodule.span A (gen i '' (S i : Set (L i)))) :
    ∃ s : Finset (MvPolynomial I A), ∀ g, ∃ cf : MvPolynomial I A → A, ∀ i (v : V i),
      MvPolynomial.eval₂Hom α e (g - ∑ x ∈ s, MvPolynomial.C (cf x) * x) • v = 0 := by
  classical
  have : ∀ i, IsNoetherian A (Submodule.span A (gen i '' (S i : Set (L i)))) := fun i =>
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span ((Finset.finite_toSet _).image _))
  let Ψ : MvPolynomial I A →ₗ[A] (∀ i, ∀ _ : S i, Submodule.span A (gen i '' (S i : Set (L i)))) :=
    { toFun := fun g i y => ⟨π ^ c i • (MvPolynomial.eval₂Hom α e g) • gen i y, hθ g i y y.2⟩
      map_add' := fun g g' => by
        funext i y
        apply Subtype.ext
        simp only [map_add, add_smul, smul_add, Pi.add_apply, Submodule.coe_add]
      map_smul' := fun a g => by
        funext i y
        apply Subtype.ext
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C, RingHom.id_apply,
          Pi.smul_apply, Submodule.coe_smul, hc, mul_smul]
        rw [smul_comm (π ^ c i) (α a)] }
  obtain ⟨s, hs⟩ := exFin Ψ
  refine ⟨s, fun g => ?_⟩
  obtain ⟨q, hq, hqg⟩ := hs g
  obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hq
  refine ⟨cf, fun i v => ?_⟩
  have hq' : ∑ x ∈ s, MvPolynomial.C (cf x) * x = q := by
    rw [← hcf]
    simp only [MvPolynomial.smul_eq_C_mul]
  rw [hq']
  have h0 : ∀ y ∈ gen i '' (S i : Set (L i)), MvPolynomial.eval₂Hom α e (g - q) • y = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := congrArg (fun F => ((F i ⟨y, hy⟩ : Submodule.span A (gen i '' (S i : Set (L i)))) : V i)) hqg
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have h2 : π ^ c i • (MvPolynomial.eval₂Hom α e (g - q) • gen i y) = π ^ c i • (0 : V i) := by
      rw [map_sub, sub_smul, smul_sub, h1, sub_self, smul_zero]
    exact (hπ.pow (c i)).smul_left_cancel.1 h2
  obtain ⟨N, hN⟩ := hv i v
  have h3 := killSpan α (hc i) _ _ h0 _ hN
  rw [smul_comm] at h3
  exact (hπ.pow N).smul_left_cancel.1 (by rw [h3, smul_zero])

theorem ringFin2 {A T I ι : Type} {L : ι → Type} [CommRing A] [CommRing T] [IsNoetherianRing A] (α : A →+* T)
    (e : I → T) (π : T) (hπ : IsUnit π) [Fintype ι] (V : ι → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module T (V i)] (S : ∀ i, Finset (L i)) (gen : ∀ i, L i → V i) (c : ι → ℕ)
    (hθ : ∀ (g : MvPolynomial I A) i, ∀ y ∈ S i, ∃ coef : L i → A,
      π ^ c i • (MvPolynomial.eval₂Hom α e g) • gen i y = ∑ z ∈ S i, α (coef z) • gen i z)
    (hv : ∀ i (v : V i), ∃ (N : ℕ) (coef : L i → A), π ^ N • v = ∑ z ∈ S i, α (coef z) • gen i z) :
    ∃ s : Finset (MvPolynomial I A), ∀ g, ∃ cf : MvPolynomial I A → A, ∀ i (v : V i),
      MvPolynomial.eval₂Hom α e (g - ∑ x ∈ s, MvPolynomial.C (cf x) * x) • v = 0 := by
  let _ : ∀ i, Module A (V i) := fun i => Module.compHom (V i) α
  have hmem : ∀ i (coef : L i → A), ∑ z ∈ S i, α (coef z) • gen i z ∈ Submodule.span A (gen i '' (S i : Set (L i))) :=
    fun i coef => Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ (coef z) (Submodule.subset_span ⟨z, hz, rfl⟩)
  refine ringFin α e π hπ V (fun i a v => rfl) S gen c (fun g i y hy => ?_) (fun i v => ?_)
  · obtain ⟨coef, h⟩ := hθ g i y hy
    rw [h]
    exact hmem i coef
  · obtain ⟨N, coef, h⟩ := hv i v
    exact ⟨N, h ▸ hmem i coef⟩

end ChangeOfWeight.AnchoredIntegrality
end
end
section

noncomputable section
namespace ChangeOfWeight.AnchoredIntegrality

section
variable {A R L V : Type} [CommRing A] [CommRing R] (π : R) [AddCommMonoid L] [Module R L] [AddCommGroup V]
  [Module (Localization (Submonoid.powers π)) V]
  (ε : V ≃ₗ[Localization (Submonoid.powers π)] LocalizedModule (Submonoid.powers π) L) (σ : A →+* R)

theorem mkSum (s : Finset L) (coef : L → A) :
    ε.symm (LocalizedModule.mk (∑ y ∈ s, σ (coef y) • y) 1) = ∑ y ∈ s,
      ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) • ε.symm (LocalizedModule.mk y 1) := by
  have h : (LocalizedModule.mk (∑ y ∈ s, σ (coef y) • y) 1 : LocalizedModule (Submonoid.powers π) L) =
      ∑ y ∈ s, algebraMap R (Localization (Submonoid.powers π)) (σ (coef y)) • LocalizedModule.mk y 1 := by
    simp_rw [locSmul, ← LocalizedModule.mkLinearMap_apply]
    rw [map_sum]
  rw [h, map_sum]
  simp only [map_smul, RingHom.comp_apply]

theorem keyV (s : Finset L) (c : ℕ) (hyp : ∀ x : L, ∃ coef : L → A, π ^ c • x = ∑ y ∈ s, σ (coef y) • y)
    (v : V) : ∃ (N : ℕ) (coef : L → A), (algebraMap R (Localization (Submonoid.powers π)) π) ^ N • v =
      ∑ y ∈ s, ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) •
        ε.symm (LocalizedModule.mk y 1) := by
  obtain ⟨k, x, hx⟩ := locPow π (ε v)
  obtain ⟨coef, hc⟩ := hyp x
  refine ⟨c + k, coef, ?_⟩
  rw [← mkSum, ← hc, ← locSmul, ← hx, pow_add, mul_smul, map_pow, ← map_smul, ← map_smul,
    LinearEquiv.symm_apply_apply]

theorem keyOp (s : Finset L) (c : ℕ) (hyp : ∀ x : L, ∃ coef : L → A, π ^ c • x = ∑ y ∈ s, σ (coef y) • y)
    (r : R) (y : L) : ∃ coef : L → A, (algebraMap R (Localization (Submonoid.powers π)) π) ^ c •
      algebraMap R (Localization (Submonoid.powers π)) r • ε.symm (LocalizedModule.mk y 1) =
      ∑ y ∈ s, ((algebraMap R (Localization (Submonoid.powers π))).comp σ) (coef y) •
        ε.symm (LocalizedModule.mk y 1) := by
  obtain ⟨coef, hc⟩ := hyp (r • y)
  refine ⟨coef, ?_⟩
  rw [← mkSum, ← hc, ← locSmul, ← locSmul, ← map_smul, ← map_smul, map_pow]
end

end ChangeOfWeight.AnchoredIntegrality
end
end
section

noncomputable section
namespace ChangeOfWeight

open ChangeOfWeight.AnchoredIntegrality in
theorem anchored_integral_holds : ChangeOfWeight.T.AnchoredIntegralFiniteness := by
  intro A _ Δ _ Tp _ U 𝔇 p hp hA t u 𝒦 M hAnch hL
  classical
  have ε : ∀ j, 𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j) := fun j => (hAnch M j).some
  choose s c hsc using hL
  have hpT : ((p : ℕ) : 𝔇.Tr p) = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n) :=
    (map_natCast _ p).symm
  have hV : ∀ j (v : 𝒦.K j M), ∃ (N : ℕ) (coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j → A), ((p : ℕ) : 𝔇.Tr p) ^ N • v =
      ∑ y ∈ s j, 𝔇.alg p (coef y) • (ε j).symm (LocalizedModule.mk y 1) := fun j v => by
    have k := keyV ((p : ℕ) : ∀ n, 𝔇.H n) (ε j) (Pi.ringHom fun n => 𝔇.s n) (s j) (c j) (hsc j) v
    obtain ⟨N, coef, hN⟩ := k
    refine ⟨N, coef, ?_⟩
    rw [hpT]
    exact hN
  have hO : ∀ j (r : ∀ n, 𝔇.H n) (y : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j), ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j → A,
      ((p : ℕ) : 𝔇.Tr p) ^ c j • algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) r • (ε j).symm (LocalizedModule.mk y 1) =
      ∑ y ∈ s j, 𝔇.alg p (coef y) • (ε j).symm (LocalizedModule.mk y 1) := fun j r y => by
    have k := keyOp ((p : ℕ) : ∀ n, 𝔇.H n) (ε j) (Pi.ringHom fun n => 𝔇.s n) (s j) (c j) (hsc j) r y
    obtain ⟨coef, hco⟩ := k
    refine ⟨coef, ?_⟩
    rw [hpT]
    exact hco
  refine ⟨fun j => finSum _ p (s j) _ (hV j), ?_⟩
  intro I e he
  choose f hf using he
  have hu : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
    rw [hpT]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hG : ∀ g : MvPolynomial I A, MvPolynomial.eval₂Hom (𝔇.alg p) e g =
      algebraMap _ (𝔇.Tr p) (MvPolynomial.eval₂Hom (Pi.ringHom fun n => 𝔇.s n) f g) := by
    intro g
    have he' : e = (algebraMap _ (𝔇.Tr p)) ∘ f := funext hf
    rw [he', MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    rfl
  have hθ' : ∀ (g : MvPolynomial I A) (j : ℕ) (y0 : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j), ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j → A,
      ((p : ℕ) : 𝔇.Tr p) ^ c j • (MvPolynomial.eval₂Hom (𝔇.alg p) e g) • (ε j).symm (LocalizedModule.mk y0 1) =
      ∑ y ∈ s j, 𝔇.alg p (coef y) • (ε j).symm (LocalizedModule.mk y 1) := fun g j y0 => by
    rw [hG]
    exact hO j _ y0
  obtain ⟨s', hs'⟩ := ringFin2 (𝔇.alg p) e _ hu (fun i : Fin (𝒦.D + 1) => 𝒦.K i M)
    (L := fun i : Fin (𝒦.D + 1) => Pk.FiniteSlopeCohomologyLimit 𝔇 t u M i) (fun i => s i)
    (fun i y => (ε i).symm (LocalizedModule.mk y 1)) (fun i => c i) (fun g i y _ => hθ' g i y) (fun i v => hV i v)
  refine ⟨s', fun g => ?_⟩
  obtain ⟨cf, hcf⟩ := hs' g
  refine ⟨cf, fun j v => ?_⟩
  by_cases hj : j ≤ 𝒦.D
  · exact hcf ⟨j, Nat.lt_succ_of_le hj⟩ v
  · have := 𝒦.top j M (by omega)
    exact Subsingleton.elim _ _

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteExactDegreeBounds
open ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) {S : Type} [CommRing S] (ι : S →+* T)
  (Φ : ModuleCat.{0} S → Ob)

def FunctorExactFinite : Prop := ∀ (N' N N'' : ModuleCat.{0} S) (f : N' ⟶ N) (g : N ⟶ N''), Module.Finite S N →
    Function.Injective f → Function.Surjective g → LinearMap.range f.hom = LinearMap.ker g.hom →
    𝒦.Ses (Φ N') (Φ N) (Φ N'')
def HKillF : Prop := ∀ (N : ModuleCat.{0} S) (s : S), Module.Finite S N → (∀ n : N, s • n = 0) →
    Kills 𝒦 (ι s) (Φ N)
def FunctorNonZeroDivisorFinite : Prop := ∀ (N : ModuleCat.{0} S) (s : S), Module.Finite S N → (∀ n : N, s • n = 0 → n = 0) →
    𝒦.SesX (ι s) (Φ N) (Φ (ModuleCat.of S (N ⧸ (Ideal.span {s} • ⊤ : Submodule S N))))

variable {𝒦 Φ}

theorem shortExact_map_of_range_eq_ker_finite (h : FunctorExactFinite 𝒦 Φ) {A B C : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [Module.Finite S B] [AddCommGroup C] [Module S C] (f : A →ₗ[S] B) (g : B →ₗ[S] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) :
    𝒦.Ses (Φ (ModuleCat.of S A)) (Φ (ModuleCat.of S B)) (Φ (ModuleCat.of S C)) :=
  h _ _ _ (ModuleCat.ofHom f) (ModuleCat.ofHom g) (inferInstanceAs (Module.Finite S B)) hf hg hfg

theorem vanishesElementwiseAt_of_subsingleton (hk : HKillF 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime] {A : Type} [AddCommGroup A] [Module S A]
    [Subsingleton A] (j : ℕ) : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S A))) := by
  have hfin : Module.Finite S A := ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  have h1 := hk (ModuleCat.of S A) 1 hfin (fun n => Subsingleton.elim _ _)
  rw [map_one] at h1
  exact van_of_kills 𝒦 𝔭 h1 (fun h => (inferInstance : 𝔭.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)) j

theorem van_equivF (hs : FunctorExactFinite 𝒦 Φ) (hk : HKillF 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime] {A B : Type}
    [AddCommGroup A] [Module S A] [Module.Finite S A] [AddCommGroup B] [Module S B] (e : A ≃ₗ[S] B) (j : ℕ)
    (hB : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S B)))) : VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S A))) := by
  have hses := shortExact_map_of_range_eq_ker_finite hs (0 : PUnit →ₗ[S] A) e.toLinearMap (fun x y _ => Subsingleton.elim x y)
    e.surjective (by
      ext x
      simp only [LinearMap.mem_range, LinearMap.zero_apply, LinearMap.mem_ker, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, rfl⟩
        simp
      · intro h
        exact ⟨PUnit.unit, by rw [(e.map_eq_zero_iff).mp h]⟩)
  exact vanishesElementwiseAt_middle_of_shortExact 𝒦 𝔭 hses j (vanishesElementwiseAt_of_subsingleton ι hk 𝔭 j) hB
end

end ChangeOfWeight.FiniteExactDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteExactDegreeBounds
open ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem bd_primeF (hk : HKillF 𝒦 ι Φ) (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {𝔫 : Ideal S} {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (h𝔫 : m.comap ι = 𝔫)
    (exists_place_above₆ : ∀ j, (j < a ∨ a + l₀ < j) → VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))))
    (J : Ideal S)
    (IH : ∀ J', J < J' → ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N],
      (∀ r ∈ J', ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N)
    (𝔮 : Ideal S) [h𝔮 : 𝔮.IsPrime] (hJ : J ≤ 𝔮) : BdOut 𝒦 Φ m a l₀ (S ⧸ 𝔮) := by
  have hmem : ∀ s : S, ι s ∈ m ↔ s ∈ 𝔫 := fun s => by rw [← h𝔫, Ideal.mem_comap]
  have hfq : Module.Finite S (ModuleCat.of S (S ⧸ 𝔮)) := inferInstanceAs (Module.Finite S (S ⧸ 𝔮))
  rcases lt_or_eq_of_le hJ with hlt | heq
  · exact IH 𝔮 hlt (S ⧸ 𝔮) (fun r hr => kill_quot 𝔮 r hr)
  by_cases hq𝔫 : 𝔮 ≤ 𝔫
  · rcases lt_or_eq_of_le hq𝔫 with hlt𝔫 | heq𝔫
    · obtain ⟨s, hs𝔫, hs𝔮⟩ := SetLike.exists_of_lt hlt𝔫
      have hX := hx (ModuleCat.of S (S ⧸ 𝔮)) s hfq (quotient_eq_zero_of_smul_eq_zero_of_not_mem 𝔮 s hs𝔮)
      have hQ : BdOut 𝒦 Φ m a l₀ ((S ⧸ 𝔮) ⧸ (Ideal.span {s} • ⊤ : Submodule S (S ⧸ 𝔮))) := by
        refine IH (𝔮 ⊔ Ideal.span {s}) ?_ _ (smul_quotient_quotient_eq_zero_of_mem_sup 𝔮 s)
        rw [heq]
        refine lt_of_le_of_ne le_sup_left (fun h => hs𝔮 ?_)
        rw [h]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)
      intro j hj
      have := hF (ModuleCat.of S (S ⧸ 𝔮)) hfq j
      exact VanishesElementwiseAt.of_div (ι s) ((hmem s).mpr hs𝔫) (exists_smul_eq_smul_of_sesX_vanishing 𝒦 m hX j (hQ j hj))
    · subst heq𝔫
      exact exists_place_above₆
  · obtain ⟨s, hs𝔮, hs𝔫⟩ := Set.not_subset.mp hq𝔫
    have hkill := hk (ModuleCat.of S (S ⧸ 𝔮)) s hfq (kill_quot 𝔮 s hs𝔮)
    exact fun j _ => van_of_kills 𝒦 m hkill (fun h => hs𝔫 ((hmem s).mp h)) j

theorem vanishes_outside_range_of_finite [IsNoetherianRing S] (hs : FunctorExactFinite 𝒦 Φ) (hk : HKillF 𝒦 ι Φ) (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {𝔫 : Ideal S} {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (h𝔫 : m.comap ι = 𝔫)
    (exists_place_above₆ : ∀ j, (j < a ∨ a + l₀ < j) → VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))))
    (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] : BdOut 𝒦 Φ m a l₀ N := by
  have key : ∀ J : Ideal S, ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N],
      (∀ r ∈ J, ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N := by
    intro J
    induction J using WellFoundedGT.induction with
    | _ J IH =>
      intro N _ _ hfin hJ
      refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime S hfin
        (motive := fun (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] =>
          (∀ r ∈ J, ∀ n : N, r • n = 0) → BdOut 𝒦 Φ m a l₀ N) ?_ ?_ ?_ hJ
      · intro N _ _ _ _ _ j _
        exact vanishesElementwiseAt_of_subsingleton ι hk m j
      · intro N _ _ _ p e hN
        have hJp : J ≤ p.1 := fun r hr => by
          have h1 := hN r hr (e.symm 1)
          rw [← map_smul, LinearEquiv.map_eq_zero_iff, Algebra.smul_def, mul_one,
            Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h1
          exact h1
        have := p.2
        intro j hj
        exact van_equivF ι hs hk m e j (bd_primeF hk hx hF h𝔫 exists_place_above₆ J IH p.1 hJp j hj)
      · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h1 h3 hN j hj
        have hses := shortExact_map_of_range_eq_ker_finite hs f g hf hg (LinearMap.exact_iff.mp hfg).symm
        refine vanishesElementwiseAt_middle_of_shortExact 𝒦 m hses j (h1 (fun r hr n => hf ?_) j hj) (h3 (fun r hr n => ?_) j hj)
        · rw [map_smul, hN r hr, map_zero]
        · obtain ⟨n', rfl⟩ := hg n
          rw [← map_smul, hN r hr, map_zero]
  exact key ⊥ N (fun r hr n => by rw [Ideal.mem_bot.mp hr, zero_smul])
end

end ChangeOfWeight.FiniteExactDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteExactDegreeBounds
open ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem van_regularF (hs : FunctorExactFinite 𝒦 Φ) (hk : HKillF 𝒦 ι Φ) (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ) (𝔭 : Ideal T) [𝔭.IsPrime]
    (l : List S) : ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N],
      RingTheory.Sequence.IsWeaklyRegular N l →
      (∀ j, VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S N)))) →
      ∀ j, VanishesElementwiseAt 𝔭 (𝒦.K j (Φ (ModuleCat.of S (N ⧸ (Ideal.ofList l • ⊤ : Submodule S N))))) := by
  induction l with
  | nil =>
    intro N _ _ _ _ hN j
    have e : (N ⧸ (Ideal.ofList ([] : List S) • ⊤ : Submodule S N)) ≃ₗ[S] N :=
      Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    exact van_equivF ι hs hk 𝔭 e j (hN j)
  | cons r rs ih =>
    intro N _ _ _ hreg hN j
    obtain ⟨h1, h2⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N r rs).mp hreg
    have hX := hx (ModuleCat.of S N) r (inferInstanceAs (Module.Finite S N)) (eq_zero_of_smul_eq_zero_of_isSMulRegular h1)
    have : Module.Finite S (QuotSMulTop r N) := by
      delta QuotSMulTop
      infer_instance
    have hq : ∀ i, VanishesElementwiseAt 𝔭 (𝒦.K i (Φ (ModuleCat.of S (QuotSMulTop r N)))) := fun i =>
      van_equivF ι hs hk 𝔭 (quotEqv N r) i (vanE_of_sesX_of_vanE_succ 𝒦 𝔭 hX i (hN i) (hN (i + 1)))
    exact van_equivF ι hs hk 𝔭 (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N r rs) j
      (ih (QuotSMulTop r N) h2 hq j)

theorem step_regularF (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    (ξ : Ideal T) [hξ : ξ.IsPrime] (l : List S) (hl : ∀ x ∈ l, ι x ∈ ξ) :
    ∀ (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] (j : ℕ),
      RingTheory.Sequence.IsWeaklyRegular N l →
      (∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i, VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S N)))) →
      ¬ VanishesElementwiseAt ξ (𝒦.K j (Φ (ModuleCat.of S N))) →
      l.length ≤ j ∧ ∃ N' : ModuleCat.{0} S, Module.Finite S N' ∧
        ¬ VanishesElementwiseAt ξ (𝒦.K (j - l.length) (Φ N')) := by
  induction l with
  | nil =>
    intro N _ _ _ j _ _ hnv
    exact ⟨Nat.zero_le _, ModuleCat.of S N, inferInstanceAs (Module.Finite S N), by simpa using hnv⟩
  | cons x rs ih =>
    intro N _ _ _ j hreg hmin hnv
    obtain ⟨h1, h2⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N x rs).mp hreg
    have hX := hx (ModuleCat.of S N) x (inferInstanceAs (Module.Finite S N)) (eq_zero_of_smul_eq_zero_of_isSMulRegular h1)
    have h2' : RingTheory.Sequence.IsWeaklyRegular (N ⧸ (Ideal.span {x} • ⊤ : Submodule S N)) rs :=
      (LinearEquiv.isWeaklyRegular_congr (quotEqv N x) rs).mp h2
    have hxξ : ι x ∈ ξ := hl x List.mem_cons_self
    have hmin1 : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i,
        VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S (N ⧸ (Ideal.span {x} • ⊤ : Submodule S N))))) :=
      fun Q hQ hlt i => vanE_of_sesX_of_vanE_succ 𝒦 Q hX i (hmin Q hQ hlt i) (hmin Q hQ hlt (i + 1))
    have hFj := hF (ModuleCat.of S N) (inferInstanceAs (Module.Finite S N)) j
    obtain ⟨w, hw0, hwnv⟩ := exists_ker_of_nil (ι x)
      (nil_of_min' (fun Q hQ hlt => hmin Q hQ hlt j) (ι x) hxξ) hnv
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h0 := eq_zero_of_sesX_smul_eq_zero 𝒦 hX w hw0
      exact hwnv 1 (fun h => hξ.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)) (by rw [h0, smul_zero])
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hnv1 := not_vanE_of_sesX_torsion 𝒦 ξ hX j' w hw0 hwnv
    obtain ⟨hlen, N', hN'f, hN'⟩ :=
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ j' h2' hmin1 hnv1
    refine ⟨by simp only [List.length_cons]; omega, N', hN'f, ?_⟩
    have e : j'.succ - (x :: rs).length = j' - rs.length := by simp
    rw [e]
    exact hN'
end

end ChangeOfWeight.FiniteExactDegreeBounds
end
end
section

noncomputable section
namespace ChangeOfWeight.FiniteExactDegreeBounds
open ChangeOfWeight.FiniteLengthDegreeBounds

section
variable {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {S : Type} [CommRing S] {ι : S →+* T}
  {Φ : ModuleCat.{0} S → Ob}

theorem exists_not_vanishesElementwiseAt_of_weaklyRegular (hs : FunctorExactFinite 𝒦 Φ) (hk : HKillF 𝒦 ι Φ) (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ) {𝔫 : Ideal S} {m : Ideal T}
    [m.IsPrime] [IsNoetherianRing S]
    (hreg : ∃ l : List S, Ideal.ofList l = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular S l)
    (hsup : 𝒦.Sup m (Φ (ModuleCat.of S (S ⧸ 𝔫)))) :
    ∃ j, ¬ VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S S))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl, hr⟩ := hreg
  have hv := van_regularF hs hk hx m l S hr hcon
  obtain ⟨j, hj⟩ := hsup
  apply (localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj
  have e : (S ⧸ 𝔫) ≃ₗ[S] (S ⧸ (Ideal.ofList l • ⊤ : Submodule S S)) :=
    Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top, hl])
  exact van_equivF ι hs hk m e j (hv j)

theorem deg_boundsF [IsNoetherianRing S] (hx : FunctorNonZeroDivisorFinite 𝒦 ι Φ)
    (hF : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)))
    {m : Ideal T} [m.IsPrime] {a l₀ : ℕ} (hBd : ∀ (N : Type) [AddCommGroup N] [Module S N]
      [Module.Finite S N], BdOut 𝒦 Φ m a l₀ N)
    (ξ : Ideal T) [ξ.IsPrime] (hξm : ξ ≤ m)
    (hmin : ∀ Q : Ideal T, Q.IsPrime → Q < ξ → ∀ i, VanishesElementwiseAt Q (𝒦.K i (Φ (ModuleCat.of S S))))
    (l : List S) (hl : ∀ x ∈ l, x ∈ ξ.comap ι) (hreg : RingTheory.Sequence.IsWeaklyRegular S l)
    (j : ℕ) (hnv : ¬ VanishesElementwiseAt ξ (𝒦.K j (Φ (ModuleCat.of S S)))) : a + l.length ≤ j ∧ j ≤ a + l₀ := by
  constructor
  · obtain ⟨hlen, N', hN'f, hN'⟩ := step_regularF hx hF ξ l (fun x hx => Ideal.mem_comap.mp (hl x hx))
      S j hreg hmin hnv
    by_contra hlt
    exact hN' ((hBd N' (j - l.length) (Or.inl (by omega))).mono hξm)
  · by_contra hlt
    exact hnv ((hBd S j (Or.inr (by omega))).mono hξm)
end

end ChangeOfWeight.FiniteExactDegreeBounds

namespace ChangeOfWeight

theorem oneDegFHolds : ChangeOfWeight.T.OneDegF := by
  intro T _ Ob 𝒦 S _ _ ι Φ 𝔫 m _ a l₀ hS hK hX hF hCM h𝔫 hcomap exists_place_above₆ hsup
  have hF' : ∀ N : ModuleCat.{0} S, Module.Finite S N → ∀ j, Module.Finite T (𝒦.K j (Φ N)) :=
    fun N hN j => (((hF N hN).choose_spec).2 j).1
  have hfibV : ∀ j, (j < a ∨ a + l₀ < j) → FiniteLengthDegreeBounds.VanishesElementwiseAt m (𝒦.K j (Φ (ModuleCat.of S (S ⧸ 𝔫)))) :=
    fun j hj => (FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt _ _).mp (exists_place_above₆ j hj)
  have hBd := fun (N : Type) [AddCommGroup N] [Module S N] [Module.Finite S N] =>
    FiniteExactDegreeBounds.vanishes_outside_range_of_finite hS hK hX hF' hcomap hfibV N
  have hm := FiniteExactDegreeBounds.exists_not_vanishesElementwiseAt_of_weaklyRegular hS hK hX h𝔫 hsup
  have hfinS : Module.Finite S (ModuleCat.of S S) := inferInstanceAs (Module.Finite S S)
  obtain ⟨I, hI⟩ := hF _ hfinS
  have hfin : ∀ j, Module.Finite T (𝒦.K j (Φ (ModuleCat.of S S))) := hF' _ hfinS
  obtain ⟨ξ, hξ, hξm, hsupξ, hmin⟩ := FiniteLengthDegreeBounds.exists_min 𝒦.D (fun j => 𝒦.K j (Φ (ModuleCat.of S S)))
    (fun j hj Q hQ => FiniteLengthDegreeBounds.van_top 𝒦 Q j hj) m hm
  obtain ⟨l, hl𝔭, hlen, hreg⟩ := hCM (ξ.comap ι) (Ideal.comap_isPrime ι ξ)
  have key := fun j hj => FiniteExactDegreeBounds.deg_boundsF hX hF' hBd ξ hξm hmin l hl𝔭 hreg j hj
  obtain ⟨j₁, hj₁⟩ := hsupξ
  have hle : l.length ≤ l₀ := by
    have := key j₁ hj₁
    omega
  refine ⟨ξ, hξ, hξm, fun j => ?_, ⟨j₁, (FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mpr hj₁⟩, ?_, ?_, ?_⟩
  · exact FiniteLengthDegreeBounds.localLength_lt_top_of_vanishes_below I hI.1 ξ _ (hI.2 j).2
      (fun Q hQ hlt => hmin Q hQ hlt j)
  · intro ξ' hξ' hlt ⟨j, hj⟩
    exact (FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj (hmin ξ' hξ' hlt j)
  · rw [← hlen]
    exact_mod_cast hle
  · intro j hj
    have h := key j ((FiniteLengthDegreeBounds.localLength_ne_zero_iff_not_vanishesElementwiseAt _ _).mp hj)
    rw [← hlen]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace FinitelySupportedKernelOperator

theorem hm_eq_smul_of_eq_smul {R : Type} [CommRing R] {C : NonnegCochainComplex R} (f : IwahoriHeckeAction.AdditiveChainMap₂ C C) (j : ℕ) (r : R) (e : ∀ v, f.1 j v = r • v)
    (h : C.H j) : f.hm j h = r • h := by
  induction h using Submodule.Quotient.induction_on with
  | H x =>
    rw [IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (e x.1))

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)

theorem limitHecke_apply_filtration (κ : 𝒢 → A) (zk : 𝒢) (hok : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ zk)
    (x : Pk.PlainCohomologyLimit 𝔇 V j) (i : ℕ) :
    (IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ zk j x).1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i) =
      IwahoriHeckeAction.hkU 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ zk j (x.1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i)) := by
  unfold IwahoriHeckeAction.hkL
  rw [dif_pos hok]
  show Pk.plainUltraproductMap 𝔇 (Pk.qHom V (IwahoriHeckeAction.le_idx V (IwahoriHeckeAction.FiltrationOpenSubmodule V i))) j (IwahoriHeckeAction.hkU 𝔇 gI V Mi ac _ κ zk j (x.1 _)) = _
  rw [IwahoriHeckeAction.hkU_nat 𝔇 gI V Mi ac (IwahoriHeckeAction.le_idx V (IwahoriHeckeAction.FiltrationOpenSubmodule V i)) _ _ κ zk (hok _) (hok _), x.2 _ _ (IwahoriHeckeAction.le_idx V _)]

theorem kl_ext (x y : Pk.PlainCohomologyLimit 𝔇 V j) (h : ∀ i, x.1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i) = y.1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i)) : x = y :=
  Subtype.ext (funext fun W => by rw [← x.2 _ _ (IwahoriHeckeAction.le_idx V W), ← y.2 _ _ (IwahoriHeckeAction.le_idx V W), h])

theorem limitHecke_eq_comp (κ₁ κ₂ κ₃ : 𝒢 → A) (z₁ z₂ z₃ : 𝒢)
    (o₁ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (o₂ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₂ z₂)
    (o₃ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (e : ∀ i n v, IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v =
      IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁ n j
        (IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₂ z₂ n j v)) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x = IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₁ z₁ j (IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₂ z₂ j x) := by
  refine kl_ext 𝔇 V j _ _ fun i => ?_
  rw [limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₃, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₁,
    limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₂]
  unfold IwahoriHeckeAction.hkU
  rw [← IwahoriHeckeAction.ultraproductAddHom_comp]
  refine IwahoriHeckeAction.ultraproductAddHom_ext U _ _ (fun n h => ?_) _
  rw [AddMonoidHom.comp_apply, ← IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_comp₄]
  exact IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_ext _ _ j (fun v => e i n v) h

theorem limitHecke_eq_add (κ₁ κ₂ κ₃ : 𝒢 → A) (z₁ z₂ z₃ : 𝒢)
    (o₁ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (o₂ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₂ z₂)
    (o₃ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (e : ∀ i n v, IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v =
      IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁ n j v +
        IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₂ z₂ n j v) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x = IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₁ z₁ j x + IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₂ z₂ j x := by
  refine kl_ext 𝔇 V j _ _ fun i => ?_
  rw [Submodule.coe_add, Pi.add_apply, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₃, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₁,
    limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₂]
  exact IwahoriHeckeAction.ultraproductAddHom_add U _ _ _ (fun n h => IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_add _ _ _ j (fun v => e i n v) h) _

theorem limitHecke_eq_smul_limitHecke (κ₁ κ₃ : 𝒢 → A) (z₁ z₃ : 𝒢) (c : ∀ n, 𝔇.H n)
    (o₁ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁)
    (o₃ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (e : ∀ i n v, IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v =
      c n • IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₁ z₁ n j v) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x = c • IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₁ z₁ j x := by
  refine kl_ext 𝔇 V j _ _ fun i => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₃, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₁]
  unfold IwahoriHeckeAction.hkU
  induction x.1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i) using Submodule.Quotient.induction_on with
  | H y =>
    rw [IwahoriHeckeAction.ultraproductAddHom_mk, IwahoriHeckeAction.ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show (IwahoriHeckeAction.hkC 𝔇 gI V Mi ac _ κ₃ z₃ n).hm j (y n) = c n • (IwahoriHeckeAction.hkC 𝔇 gI V Mi ac _ κ₁ z₁ n).hm j (y n)
    induction y n using Submodule.Quotient.induction_on with
    | H w =>
      rw [IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_mk₃, IwahoriHeckeAction.AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (e i n w.1))

theorem limitHecke_eq_smul_self (κ₃ : 𝒢 → A) (z₃ : 𝒢) (c : ∀ n, 𝔇.H n)
    (o₃ : ∀ i, IwahoriHeckeAction.OkK 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃)
    (e : ∀ i n v, IwahoriHeckeAction.hkF 𝔇 gI V Mi ac (IwahoriHeckeAction.stable_filtration_step V Mi ac hac i) κ₃ z₃ n j v = c n • v) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    IwahoriHeckeAction.hkL 𝔇 gI V Mi ac hac κ₃ z₃ j x = c • x := by
  refine kl_ext 𝔇 V j _ _ fun i => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, limitHecke_apply_filtration 𝔇 gI V Mi ac hac j _ _ o₃]
  unfold IwahoriHeckeAction.hkU
  induction x.1 (IwahoriHeckeAction.FiltrationOpenSubmodule V i) using Submodule.Quotient.induction_on with
  | H y =>
    rw [IwahoriHeckeAction.ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (funext fun n => hm_eq_smul_of_eq_smul _ j (c n) (fun v => e i n v) (y n))

end
end FinitelySupportedKernelOperator
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.FibreDimensionFiniteness
open Function DerivedPatching.ModuleLengths

theorem finite_of_fibre_dim_le {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (Dx : Ob) (x : T)
    (m₁ ξ : Ideal T) [hξ : ξ.IsPrime] (δ : ℕ) (hF : IsFiniteKilledBy 𝒦 I Dx) (hK : Kills 𝒦 x Dx)
    (hξm : ξ ≤ m₁) (hξd : (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ))
    (exists_place_above₆ : ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → x ∈ P → 𝒦.Sup P Dx →
      ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)) : 𝒦.Fin ξ Dx := by
  intro j
  refine lt_top_iff_ne_top.2 (LocalLengthQuotient.lenFin I hF.1 ⟨ξ, hξ⟩ (𝒦.K j Dx) (hF.2 j).1 (hF.2 j).2 ?_)
  intro r hr hrq0
  have hrq : r.1 ≤ ξ := hrq0
  by_contra hne
  have hlt : r.1 < ξ := lt_of_le_of_ne hrq (fun e => hne (PrimeSpectrum.ext e))
  have hl : lgP r.1 (𝒦.K j Dx) ≠ 0 := fun e => (len_zero.1 e) hr
  have hx : x ∈ r.1 := LocalLengthQuotient.memOfKill r.1 _ x (hK j) hl
  obtain ⟨a, haξ, har⟩ := SetLike.exists_of_lt hlt
  have hd := LocalLengthQuotient.dimStep r.1 ξ hrq a haξ har
  have hsup : 𝒦.Sup r.1 Dx := ⟨j, hl⟩
  have hb := exists_place_above₆ r.1 r.2 (hrq.trans hξm) hx hsup
  exact LocalLengthQuotient.noSucc δ (((add_le_add hξd (le_refl 1)).trans hd).trans hb)

end ChangeOfWeight.FibreDimensionFiniteness

end
end
section

noncomputable section
namespace ChangeOfWeight

theorem stepHHolds (h1 : ChangeOfWeight.T.LongExactEulerVanishing) (h2 : ChangeOfWeight.T.LongExactTwoOutOfThree) (h3 : ChangeOfWeight.T.HerbrandQuotientDimOne) : ChangeOfWeight.T.HerbrandParameterLift := by
  intro T _ Ob 𝒦 I D Dx x ξ _ δ hFI hS hx hfin0 hchi0 hdim
  have hvan : (∀ j, lgP ξ (𝒦.K j Dx) = 0) → False := fun h =>
    hchi0 (by simp [DeltaFunctor.chi, alternatingLength, h])
  obtain ⟨hL, hT0⟩ := LocalLengthAdditivity.lgP_deltaFunctor_eq_quo_add_tor 𝒦 ξ x D Dx hS
  have hIξ : I ≤ ξ := by
    intro a ha
    by_contra haξ
    apply hvan
    intro j
    rw [hL j, LocalLengthAdditivity.localLength_eq_zero_of_smul_eq_zero ξ _ a haξ (LocalLengthAdditivity.killQuo x a ((hFI.2 j).2 a ha)),
      LocalLengthAdditivity.localLength_eq_zero_of_smul_eq_zero ξ _ a haξ (LocalLengthAdditivity.killTor x a ((hFI.2 (j + 1)).2 a ha)), add_zero]
  have hQ : ∀ j, lgP ξ (Quo x (𝒦.K j D)) < ⊤ := fun j =>
    lt_of_le_of_lt (by rw [hL j]; exact le_self_add) (hfin0 j)
  have hTr : ∀ j, lgP ξ (Tor x (𝒦.K (j + 1) D)) < ⊤ := fun j =>
    lt_of_le_of_lt (by rw [hL j]; exact le_add_self) (hfin0 j)
  have hTr' : ∀ j, lgP ξ (Tor x (𝒦.K j D)) < ⊤ := by
    intro j
    cases j with
    | zero => rw [hT0]; simp
    | succ j => exact hTr j
  have htop : lgP ξ (Tor x (𝒦.K (𝒦.D + 1) D)) = 0 := by
    have := 𝒦.top (𝒦.D + 1) D (Nat.lt_succ_self _)
    exact LocalLengthAdditivity.lgP_eq_zero_of_forall_eq_zero ξ _ (fun v => Subtype.ext (Subsingleton.elim _ _))
  have hq : (∑ j ∈ Finset.range (𝒦.D + 1), (-1 : ℤ) ^ j *
      (((lgP ξ (Quo x (𝒦.K j D))).toNat : ℤ) - ((lgP ξ (Tor x (𝒦.K j D))).toNat : ℤ))) ≠ 0 := by
    have hid := LocalLengthAdditivity.altId (fun j => ((lgP ξ (𝒦.K j Dx)).toNat : ℤ))
      (fun j => ((lgP ξ (Quo x (𝒦.K j D))).toNat : ℤ))
      (fun j => ((lgP ξ (Tor x (𝒦.K j D))).toNat : ℤ)) (𝒦.D + 1) ?_ ?_ ?_
    · intro h0
      exact hchi0 (hid.trans h0)
    · intro j
      rw [hL j, ENat.toNat_add (hQ j).ne (hTr j).ne]
      push_cast
      rfl
    · simp [hT0]
    · simp [htop]
  have H := h3 T I x ξ 𝒦.D (fun j => 𝒦.K j D) hFI.1 hIξ hx (fun j => hFI.2 j)
    (fun j => ⟨hQ j, hTr' j⟩)
  obtain ⟨P, hP, ⟨-, hIP, hPξ, hxP, -⟩, hfinP, hchiP⟩ := H.1 hq
  refine ⟨P, hP, hIP, hPξ, hxP, hfinP, hchiP, ?_⟩
  have hlt : P < ξ := lt_of_le_of_ne hPξ (fun e => hxP (by rw [e]; exact hx))
  calc (((δ + 1 : ℕ) : WithBot ℕ∞)) = (δ : WithBot ℕ∞) + 1 := by push_cast; rfl
    _ ≤ ringKrullDim (T ⧸ ξ) + 1 := by gcongr
    _ ≤ ringKrullDim (T ⧸ P) := LocalLengthAdditivity.dimStep P ξ hlt

theorem stepDHolds (h1 : ChangeOfWeight.T.LongExactEulerVanishing) (h2 : ChangeOfWeight.T.LongExactTwoOutOfThree) (h3 : ChangeOfWeight.T.HerbrandQuotientDimOne) : ChangeOfWeight.T.ParameterDescent := by
  intro T _ Ob 𝒦 I D Dx x m₁ _ δ Z _ hFD hFDx hS hK hZm hxm hxZ hFZ hχZ hdZ hcat huniq exists_place_above₆
  have hJ : Z ⊔ Ideal.span {x} ≤ m₁ := sup_le hZm ((Ideal.span_singleton_le_iff_mem _).2 hxm)
  obtain ⟨ξ, hξmin, hξm⟩ := Ideal.exists_minimalPrimes_le hJ
  have hξ : ξ.IsPrime := hξmin.1.1
  have hZξ : Z ≤ ξ := le_sup_left.trans hξmin.1.2
  have hxξ : x ∈ ξ := hξmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  have hmin : ∀ Q : Ideal T, Q.IsPrime → Z ⊔ Ideal.span {x} ≤ Q → Q ≤ ξ → Q = ξ :=
    fun Q hQ hle hQξ => le_antisymm hQξ (hξmin.2 ⟨hQ, hle⟩ hQξ)
  have hIZ : I ≤ Z := LocalLengthQuotient.supLe 𝒦 I D Z hFD hχZ
  have hdξ : ringKrullDim (T ⧸ ξ) + 1 = ringKrullDim (T ⧸ Z) :=
    hcat Z ξ inferInstance hξ hIZ hxZ hξmin.1.2 (fun Q' hQ' h1 h2 => hmin Q' hQ' h1 h2)
  have hδξ : (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) :=
    LocalLengthQuotient.dimCancel _ (LocalLengthQuotient.dimNe ξ) δ (hdξ ▸ hdZ)
  have hfin1 : 𝒦.Fin ξ Dx := FibreDimensionFiniteness.finite_of_fibre_dim_le 𝒦 I Dx x m₁ ξ δ hFDx hK hξm hδξ exists_place_above₆
  obtain ⟨hQT, hchi⟩ := LocalLengthQuotient.chiEq 𝒦 ξ x D Dx hS hfin1
  have huq : ∀ (P : Ideal T) (hP : P.IsPrime), (P.IsPrime ∧ I ≤ P ∧ P ≤ ξ ∧ x ∉ P ∧
      ∀ Q : Ideal T, Q.IsPrime → P ⊔ Ideal.span {x} ≤ Q → Q ≤ ξ → Q = ξ) →
      (∀ j, lgP P (𝒦.K j D) < ⊤) → alternatingLength P (𝒦.D + 1) (fun j => 𝒦.K j D) ≠ 0 → P = Z := by
    intro P hP hA hPF hPc
    refine huniq P hP hA.2.1 (hA.2.2.1.trans hξm) hA.2.2.2.1 hPF hPc ?_
    have hd := LocalLengthQuotient.dimStep P ξ hA.2.2.1 x hxξ hA.2.2.2.1
    push_cast
    exact (add_le_add hδξ (le_refl 1)).trans hd
  have hH := h3 T I x ξ 𝒦.D (fun j => 𝒦.K j D) hFD.1 (hIZ.trans hZξ) hxξ (fun j => hFD.2 j) hQT
  have hq := hH.2 Z inferInstance ⟨inferInstance, hIZ, hZξ, hxZ, hmin⟩ hFZ hχZ huq
  refine ⟨ξ, hξ, hξm, hxξ, hδξ, hfin1, ?_⟩
  rw [hchi]
  exact hq

theorem galTopHolds : ChangeOfWeight.T.GalTop := by
  intro T _ Ob 𝒦 I D 𝓔 K _ _ β J₁ Diag₁ δ fr e ζ₀ Z _ hde hIZ hZ0 hFZ hcZ hdZ hFU hEng
  subst hde
  obtain ⟨𝔮, h𝔮, hJ, hco, hq0, hdim⟩ := hFU
  have hqd : ((δ + fr + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) := DimensionCancellation.dimUp _ _ δ fr hdZ hdim
  obtain ⟨ζ₁, h1, hq1⟩ := hEng 𝔮 h𝔮 hJ hq0 hqd
  refine ⟨ζ₁, h1, ?_⟩
  intro y hy
  rw [← hco] at hy
  exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp (hq1 (Ideal.mem_comap.mp hy)))

theorem galStageHolds : ChangeOfWeight.T.GalStage := by
  intro T _ Ob 𝒦 I D Dx x 𝓔 K _ _ β J Jc δ fr e ζ₁ Z _ hde hx hFI hZq hFU hFC hUQ hFib
  subst hde
  obtain ⟨𝔮, h𝔮, hJ, hco, hq1, hqd⟩ := hZq
  refine ⟨?_, ?_⟩
  · intro P hP hIP hP1 hxP hFP hcP hdP
    obtain ⟨𝔮', h𝔮', hJ', hco', hker', hdim'⟩ := hFU P hP hIP hP1 hxP hFP hcP hdP
    have hq : 𝔮' = 𝔮 :=
      hUQ 𝔮' 𝔮 h𝔮' h𝔮 hJ' hJ hker' hq1 (DimensionCancellation.dimUp _ _ δ fr hdP hdim') hqd
    rw [← hco, ← hco', hq]
  · intro P hP hP1 hxP hS
    have hIP : I ≤ P := by
      intro a ha
      obtain ⟨j, hj⟩ := hS
      exact LocalLengthQuotient.memOfKill P _ a ((hFI.2 j).2 a ha) hj
    obtain ⟨𝔮', h𝔮', hJc, hco', hq', hdim'⟩ := hFC P hP hIP hP1 hxP hS
    exact DimensionCancellation.cancelFr _ δ fr (le_trans hdim' (hFib 𝔮' h𝔮' hJc hq'))

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem sup_of_chi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob)
    (h : 𝒦.chi P a ≠ 0) : 𝒦.Sup P a := by
  by_contra hs
  simp only [DeltaFunctor.Sup, not_exists, not_not] at hs
  apply h
  simp [DeltaFunctor.chi, alternatingLength, hs]

theorem mem_of_kills {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob)
    (x : T) (hk : Kills 𝒦 x a) (j : ℕ) (h : lgP P (𝒦.K j a) ≠ 0) : x ∈ P := by
  by_contra hx
  apply h
  unfold lgP
  have : Subsingleton (LocalizedModule P.primeCompl (𝒦.K j a)) := by
    constructor
    intro u v
    induction u using LocalizedModule.induction_on with
    | h m s =>
    induction v using LocalizedModule.induction_on with
    | h m' s' =>
    have e1 : LocalizedModule.mk m s = (0 : LocalizedModule P.primeCompl (𝒦.K j a)) := by
      rw [← LocalizedModule.zero_mk (s := s), LocalizedModule.mk_eq]
      exact ⟨⟨x, hx⟩, by simp only [Submonoid.smul_def, one_smul, smul_zero]; rw [smul_comm, hk j m, smul_zero]⟩
    have e2 : LocalizedModule.mk m' s' = (0 : LocalizedModule P.primeCompl (𝒦.K j a)) := by
      rw [← LocalizedModule.zero_mk (s := s'), LocalizedModule.mk_eq]
      exact ⟨⟨x, hx⟩, by simp only [Submonoid.smul_def, one_smul, smul_zero]; rw [smul_comm, hk j m', smul_zero]⟩
    rw [e1, e2]
  exact Module.length_eq_zero

theorem mem_of_kills_chi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime]
    (a : Ob) (x : T) (hk : Kills 𝒦 x a) (h : 𝒦.chi P a ≠ 0) : x ∈ P := by
  obtain ⟨j, hj⟩ := sup_of_chi 𝒦 P a h
  exact mem_of_kills 𝒦 P a x hk j hj

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem ascent (hH : T.HerbrandParameterLift) {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (Dd : ℕ → Ob) (xx : ℕ → T)
    (r δ : ℕ) (m : Ideal T)
    (hF : ∀ t, t < r → ∃ I : Ideal T, IsFiniteKilledBy 𝒦 I (Dd t))
    (hS : ∀ t, t < r → 𝒦.SesX (xx t) (Dd t) (Dd (t + 1)) ∧ Kills 𝒦 (xx t) (Dd (t + 1)))
    (ξ : Ideal T) (hξ : ξ.IsPrime) (hξm : ξ ≤ m) (hfin : 𝒦.Fin ξ (Dd r)) (hchi : 𝒦.chi ξ (Dd r) ≠ 0)
    (hd : (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ)) :
    ∃ (Z : Ideal T) (_ : Z.IsPrime), Z ≤ m ∧ 𝒦.Fin Z (Dd 0) ∧ 𝒦.chi Z (Dd 0) ≠ 0 ∧
      ((δ + r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) ∧ (0 < r → xx 0 ∉ Z) := by
  have key : ∀ n, n ≤ r → ∃ (Z : Ideal T) (_ : Z.IsPrime), Z ≤ m ∧ 𝒦.Fin Z (Dd (r - n)) ∧
      𝒦.chi Z (Dd (r - n)) ≠ 0 ∧ ((δ + n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) ∧
      (0 < n → xx (r - n) ∉ Z) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ξ, hξ, hξm, by simpa using hfin, by simpa using hchi, by simpa using hd, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨Z, hZ, hZm, hZf, hZc, hZd, -⟩ := ih (by omega)
      have e1 : r - (n + 1) + 1 = r - n := by omega
      have ht : r - (n + 1) < r := by omega
      obtain ⟨I, hI⟩ := hF _ ht
      obtain ⟨hs, hk⟩ := hS _ ht
      rw [e1] at hs hk
      have hx : xx (r - (n + 1)) ∈ Z := mem_of_kills_chi 𝒦 Z _ _ hk hZc
      obtain ⟨Z', hZ', -, hZ'Z, hxZ', hf', hc', hd'⟩ := hH T Ob 𝒦 I _ _ _ Z (δ + n) hI hs hx hZf hZc hZd
      exact ⟨Z', hZ', le_trans hZ'Z hZm, hf', hc', by simpa [Nat.add_assoc] using hd', fun _ => hxZ'⟩
  obtain ⟨Z, hZ, h1, h2, h3, h4, h5⟩ := key r le_rfl
  simp only [Nat.sub_self] at h2 h3 h5
  exact ⟨Z, hZ, h1, h2, h3, h4, h5⟩

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem withBot_natCast_add_le {a b : ℕ} {x y : WithBot ℕ∞} (h : (a : WithBot ℕ∞) ≤ x) (h' : x + (b : WithBot ℕ∞) ≤ y) :
    ((a + b : ℕ) : WithBot ℕ∞) ≤ y := by
  push_cast
  exact le_trans (add_le_add h le_rfl) h'

theorem withBot_false_of_le_of_le_of_lt {a b : ℕ} {x : WithBot ℕ∞} (h : (a : WithBot ℕ∞) ≤ x) (h' : x ≤ (b : WithBot ℕ∞)) (hab : b < a) :
    False := by
  have := le_trans h h'
  exact absurd (by exact_mod_cast this) (not_le.mpr hab)

theorem descent (hD : T.ParameterDescent) {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob)
    (Dd : ℕ → Ob) (xx : ℕ → T) {𝓔 K : Type} [CommRing 𝓔] [Field K] (β : T →+* 𝓔) (ζ₁ : 𝓔 →+* K)
    (Jj : ℕ → Ideal 𝓔) (r δ fr : ℕ)
    (hCut : ∀ (I : Ideal T) (D Dx : Ob) (x : T) (P : Ideal T) [P.IsPrime], IsFiniteKilledBy 𝒦 I D → 𝒦.SesX x D Dx → x ∈ P →
      𝒦.Sup P D → 𝒦.Sup P Dx)
    (hF : ∀ t, t < r → ∃ I : Ideal T, IsFiniteKilledBy 𝒦 I (Dd t) ∧ IsFiniteKilledBy 𝒦 I (Dd (t + 1)) ∧ DimensionFormulaAlongPrimes I (xx t))
    (hS : ∀ t, t < r → 𝒦.SesX (xx t) (Dd t) (Dd (t + 1)) ∧ Kills 𝒦 (xx t) (Dd (t + 1)))
    (hP : ∀ t, t < r → ζ₁ (β (xx t)) = 0)
    (hFUF : ∀ t, t < r → ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ RingHom.ker (ζ₁.comp β) → xx t ∉ P →
      𝒦.Fin P (Dd t) → 𝒦.chi P (Dd t) ≠ 0 → ((δ + (r - t) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) →
      ∃ (𝔮 : Ideal 𝓔) (_ : 𝔮.IsPrime), Jj t ≤ 𝔮 ∧ 𝔮.comap β = P ∧ 𝔮 ≤ RingHom.ker ζ₁ ∧
        ((δ + (r - t) + fr : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮))
    (hU : ∀ t, t < r → ∀ (𝔮 𝔮' : Ideal 𝓔) (_ : 𝔮.IsPrime) (_ : 𝔮'.IsPrime), Jj t ≤ 𝔮 → Jj t ≤ 𝔮' →
      𝔮 ≤ RingHom.ker ζ₁ → 𝔮' ≤ RingHom.ker ζ₁ → ((δ + (r - t) + fr : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮) →
      ((δ + (r - t) + fr : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (𝓔 ⧸ 𝔮') → 𝔮 = 𝔮')
    (hFib : ∀ t, t < r → ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ RingHom.ker (ζ₁.comp β) → xx t ∈ P →
      𝒦.Sup P (Dd (t + 1)) → ringKrullDim (T ⧸ P) ≤ ((δ + (r - (t + 1)) : ℕ) : WithBot ℕ∞))
    (Z : Ideal T) (hZ : Z.IsPrime) (hZm : Z ≤ RingHom.ker (ζ₁.comp β)) (hZf : 𝒦.Fin Z (Dd 0))
    (hZc : 𝒦.chi Z (Dd 0) ≠ 0) (hZd : ((δ + r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z)) :
    ∃ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ RingHom.ker (ζ₁.comp β) ∧ 𝒦.Fin ξ (Dd r) ∧ 𝒦.chi ξ (Dd r) ≠ 0 ∧
      (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) := by
  have key : ∀ t, t ≤ r → ∃ (Z : Ideal T) (_ : Z.IsPrime), Z ≤ RingHom.ker (ζ₁.comp β) ∧ 𝒦.Fin Z (Dd t) ∧
      𝒦.chi Z (Dd t) ≠ 0 ∧ ((δ + (r - t) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨Z, hZ, hZm, hZf, hZc, by simpa using hZd⟩
    | succ t ih =>
      intro ht
      have ht' : t < r := by omega
      obtain ⟨Z, hZ, hZm, hZf, hZc, hZd⟩ := ih (by omega)
      obtain ⟨I, hI, hIx, hC⟩ := hF t ht'
      obtain ⟨hs, hk⟩ := hS t ht'
      have hxZ : xx t ∉ Z := by
        intro hx
        have hsup := hCut I _ _ _ Z hI hs hx (sup_of_chi 𝒦 Z _ hZc)
        exact withBot_false_of_le_of_le_of_lt hZd (hFib t ht' Z hZ hZm hx hsup) (by omega)
      obtain ⟨𝔮, h𝔮, hJ𝔮, hc𝔮, hk𝔮, hd𝔮⟩ := hFUF t ht' Z hZ hZm hxZ hZf hZc hZd
      have hm : (RingHom.ker (ζ₁.comp β)).IsPrime := RingHom.ker_isPrime _
      have hxm : xx t ∈ RingHom.ker (ζ₁.comp β) := by simpa using hP t ht'
      have e1 : δ + (r - (t + 1)) + 1 = δ + (r - t) := by omega
      have hUn : ∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ RingHom.ker (ζ₁.comp β) → xx t ∉ P →
          𝒦.Fin P (Dd t) → 𝒦.chi P (Dd t) ≠ 0 →
          ((δ + (r - (t + 1)) + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) → P = Z := by
        intro P hP' _ h1 h2 h3 h4 h5
        rw [e1] at h5
        obtain ⟨𝔮', h𝔮', hJ', hc', hk', hd'⟩ := hFUF t ht' P hP' h1 h2 h3 h4 h5
        rw [← hc', ← hc𝔮, hU t ht' 𝔮' 𝔮 h𝔮' h𝔮 hJ' hJ𝔮 hk' hk𝔮 hd' hd𝔮]
      obtain ⟨ξ, hξ, hξm, -, hξd, hξf, hξc⟩ := hD T Ob 𝒦 I (Dd t) (Dd (t + 1)) (xx t)
        (RingHom.ker (ζ₁.comp β)) (δ + (r - (t + 1))) Z hI hIx hs hk hZm hxm hxZ hZf hZc (by rw [e1]; exact hZd) hC
        hUn (fun P hP' h1 h2 h3 => hFib t ht' P hP' h1 h2 h3)
      exact ⟨ξ, hξ, hξm, hξf, hξc, hξd⟩
  obtain ⟨ξ, hξ, h1, h2, h3, h4⟩ := key r le_rfl
  exact ⟨ξ, hξ, h1, h2, h3, by simpa using h4⟩

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem cut_sup {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D Dx : Ob) (x : T)
    (P : Ideal T) [hP : P.IsPrime] (hI : IsFiniteKilledBy 𝒦 I D) (hs : 𝒦.SesX x D Dx) (hx : x ∈ P) (hsup : 𝒦.Sup P D) :
    𝒦.Sup P Dx := by
  obtain ⟨j, hj⟩ := hsup
  refine ⟨j, ?_⟩
  intro h0
  apply hj
  obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul x D Dx hs
  obtain ⟨u, u', u'', hu⟩ := hL j
  have : Module.Finite T (𝒦.K j D) := (hI.2 j).1
  unfold lgP at h0 ⊢
  rw [Module.length_eq_zero_iff] at h0 ⊢
  have key : ∀ v : 𝒦.K j D, ∃ s ∉ P, ∃ w : 𝒦.K j D, s • v = x • w := by
    intro v
    have h1 : LocalizedModule.mk (u'' (L.f (3 * j + 1) (u'.symm v))) (1 : P.primeCompl) = 0 :=
      Subsingleton.elim _ _
    rw [← LocalizedModule.zero_mk (s := (1 : P.primeCompl)), LocalizedModule.mk_eq] at h1
    obtain ⟨⟨s, hsP⟩, hs⟩ := h1
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hs
    have h2 : s • u'.symm v ∈ LinearMap.ker (L.f (3 * j + 1)) := by
      rw [LinearMap.mem_ker, map_smul]
      apply u''.injective
      rw [map_smul, map_zero, hs]
    rw [← L.ex (3 * j)] at h2
    obtain ⟨w, hw⟩ := h2
    refine ⟨s, hsP, u w, ?_⟩
    rw [← hu w, hw, map_smul, LinearEquiv.apply_symm_apply]
  have hfin : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl (𝒦.K j D)) :=
    Module.Finite.of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl (𝒦.K j D))
  have hle : (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl (𝒦.K j D))) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime P) • ⊤ := by
    intro z _
    induction z using LocalizedModule.induction_on with
    | h v s =>
    obtain ⟨s', hs', w, hw⟩ := key v
    have e : LocalizedModule.mk v s = (Localization.mk x (s * ⟨s', hs'⟩) : Localization.AtPrime P) •
        LocalizedModule.mk w (1 : P.primeCompl) := by
      rw [LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← hw, smul_smul]
    rw [e]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at hu
    exact hu hx
  have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ⊤
    (Module.finite_def.mp hfin) hle (IsLocalRing.maximalIdeal_le_jacobson _)
  constructor
  intro a b
  have ha : a ∈ (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl (𝒦.K j D))) := trivial
  have hb' : b ∈ (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl (𝒦.K j D))) := trivial
  rw [hb, Submodule.mem_bot] at ha hb'
  rw [ha, hb']

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem sup_mono {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob) (P Q : Ideal T) [P.IsPrime]
    [Q.IsPrime] (hPQ : P ≤ Q) (h : 𝒦.Sup P a) : 𝒦.Sup Q a := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun h0 => hj ?_⟩
  unfold lgP at h0 ⊢
  rw [Module.length_eq_zero_iff] at h0 ⊢
  constructor
  intro u v
  have hz : ∀ z : LocalizedModule P.primeCompl (𝒦.K j a), z = 0 := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h w s =>
    have h1 : LocalizedModule.mk w (1 : Q.primeCompl) = 0 := Subsingleton.elim _ _
    rw [← LocalizedModule.zero_mk (s := (1 : Q.primeCompl)), LocalizedModule.mk_eq] at h1
    obtain ⟨⟨c, hc⟩, hc'⟩ := h1
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hc'
    rw [← LocalizedModule.zero_mk (s := s), LocalizedModule.mk_eq]
    exact ⟨⟨c, fun hcP => hc (hPQ hcP)⟩, by simp [Submonoid.smul_def, smul_comm c, hc']⟩
  rw [hz u, hz v]

theorem ideal_le_of_sup {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (a : Ob)
    (P : Ideal T) [P.IsPrime] (hI : IsFiniteKilledBy 𝒦 I a) (h : 𝒦.Sup P a) : I ≤ P := by
  intro f hf
  obtain ⟨j, hj⟩ := h
  exact mem_of_kills 𝒦 P a f (fun j' v => (hI.2 j').2 f hf v) j hj

theorem withBot_le_of_add_natCast_le {x : WithBot ℕ∞} {a b : ℕ} (h : x + (b : WithBot ℕ∞) ≤ ((a + b : ℕ) : WithBot ℕ∞)) :
    x ≤ (a : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exfalso; norm_cast at h
    | coe n => norm_cast at h ⊢; omega

theorem fibre_down {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (Dd : ℕ → Ob) (xx : ℕ → T)
    (m₁ : Ideal T) [m₁.IsPrime] (r δ : ℕ)
    (hF : ∀ t, t < r → ∃ I : Ideal T, IsFiniteKilledBy 𝒦 I (Dd t) ∧ IsFiniteKilledBy 𝒦 I (Dd (t + 1)) ∧ DimensionFormulaAlongPrimes I (xx t))
    (hS : ∀ t, t < r → 𝒦.SesX (xx t) (Dd t) (Dd (t + 1)))
    (hxm : ∀ t, t < r → xx t ∈ m₁)
    (hLast : 0 < r → ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → xx (r - 1) ∈ P → 𝒦.Sup P (Dd r) →
      ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)) :
    ∀ t, t < r → ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → xx t ∈ P → 𝒦.Sup P (Dd (t + 1)) →
      ringKrullDim (T ⧸ P) ≤ ((δ + (r - (t + 1)) : ℕ) : WithBot ℕ∞) := by
  have claim : ∀ n t, t + 1 + n = r → ∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → xx t ∈ P →
      𝒦.Sup P (Dd (t + 1)) → ringKrullDim (T ⧸ P) ≤ ((δ + n : ℕ) : WithBot ℕ∞) := by
    intro n
    induction n with
    | zero =>
      intro t ht P hP hPm hx hs
      have e : t = r - 1 := by omega
      subst e
      have := hLast (by omega) P hP hPm hx (by rw [show r - 1 + 1 = r by omega] at hs; exact hs)
      simpa using this
    | succ n ih =>
      intro t ht P hP hPm hx hs
      obtain ⟨I, hI, hI', hC⟩ := hF (t + 1) (by omega)
      have hs1 := hS (t + 1) (by omega)
      by_cases hx1 : xx (t + 1) ∈ P
      · have hs2 := cut_sup 𝒦 I _ _ _ P hI hs1 hx1 hs
        exact le_trans (ih (t + 1) (by omega) P hP hPm hx1 hs2) (by exact_mod_cast (by omega : δ + n ≤ δ + (n + 1)))
      · have hle : P ⊔ Ideal.span {xx (t + 1)} ≤ m₁ :=
          sup_le hPm (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxm (t + 1) (by omega))
        obtain ⟨Qm, hQmin, hQm⟩ := Ideal.exists_minimalPrimes_le hle
        have hQp : Qm.IsPrime := hQmin.1.1
        have hPQ : P ⊔ Ideal.span {xx (t + 1)} ≤ Qm := hQmin.1.2
        have hxQ : xx (t + 1) ∈ Qm := hPQ (Ideal.mem_sup_right (Ideal.subset_span rfl))
        have hsQ := sup_mono 𝒦 _ P Qm (le_trans le_sup_left hPQ) hs
        have hsQ2 := cut_sup 𝒦 I _ _ _ Qm hI hs1 hxQ hsQ
        have hdQ := ih (t + 1) (by omega) Qm hQp hQm hxQ hsQ2
        have hcat := hC P Qm hP hQp (ideal_le_of_sup 𝒦 I _ P hI hs) hx1 hPQ
          (fun Q' hQ' h1 h2 => le_antisymm h2 (hQmin.2 ⟨hQ', h1⟩ h2))
        rw [← hcat]
        show _ ≤ (((δ + n) + 1 : ℕ) : WithBot ℕ∞)
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add hdQ le_rfl
  intro t ht P hP hPm hx hs
  exact claim (r - (t + 1)) t (by omega) P hP hPm hx hs

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem catenary_of_module_finite (hDC : T.DimCatC) {l : ℕ} [Fact l.Prime] (E : Cf l) (A' : CompleteNoetherianLocalAlgebra E) (hfd : FiniteDimensional ℚ_[l] E)
    (S : Type) [CommRing S] [Algebra (Localization.Away ((l : ℕ) : A'.R)) S] (I : Ideal S)
    (hfin : Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (S ⧸ I)) (x : S) : DimensionFormulaAlongPrimes I x := by
  intro Z Q hZ hQ hIZ hxZ hZQ hmin
  let φ : A'.R →+* S ⧸ Z := (Ideal.Quotient.mk Z).comp ((algebraMap (Localization.Away ((l : ℕ) : A'.R)) S).comp (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R))))
  have hlu : IsUnit (φ (l : A'.R)) :=
    (IsLocalization.Away.algebraMap_isUnit ((l : ℕ) : A'.R)).map ((Ideal.Quotient.mk Z).comp (algebraMap (Localization.Away ((l : ℕ) : A'.R)) S))
  have h𝔭 : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hl𝔭 : ((l : ℕ) : A'.R) ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker]; exact hlu.ne_zero
  have h𝔭m : RingHom.ker φ ≤ maximalIdeal A'.R := le_maximalIdeal h𝔭.ne_top
  let A₀ : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal A' (RingHom.ker φ) h𝔭m
  let ψ₀ : A₀.R →+* S ⧸ Z := Ideal.Quotient.lift (RingHom.ker φ) φ (fun a ha => ha)
  have hψl : IsUnit (ψ₀ ((l : ℕ) : A₀.R)) := by
    rw [map_natCast]; rw [map_natCast] at hlu; exact hlu
  let alg0 : Algebra (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z) :=
    (IsLocalization.Away.lift ((l : ℕ) : A₀.R) hψl).toAlgebra
  have hdom : IsDomain A₀.R := Ideal.Quotient.isDomain _
  have hl0 : ((l : ℕ) : A₀.R) ≠ 0 := by
    intro h
    apply hl𝔭
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hu0 : IsUnit ((algebraMap A₀.R (Localization.Away ((l : ℕ) : A₀.R))).comp (Ideal.Quotient.mk (RingHom.ker φ)) ((l : ℕ) : A'.R)) := by
    show IsUnit (algebraMap A₀.R (Localization.Away ((l : ℕ) : A₀.R)) (Ideal.Quotient.mk _ ((l : ℕ) : A'.R)))
    rw [map_natCast (Ideal.Quotient.mk _)]
    exact IsLocalization.Away.algebraMap_isUnit ((l : ℕ) : A₀.R)
  let algL : Algebra (Localization.Away ((l : ℕ) : A'.R)) (Localization.Away ((l : ℕ) : A₀.R)) := (IsLocalization.Away.lift ((l : ℕ) : A'.R) hu0).toAlgebra
  have htow : IsScalarTower (Localization.Away ((l : ℕ) : A'.R)) (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z) := by
    apply IsScalarTower.of_algebraMap_eq
    intro y
    have : (algebraMap (Localization.Away ((l : ℕ) : A'.R)) (S ⧸ Z)) = (algebraMap (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z)).comp (algebraMap (Localization.Away ((l : ℕ) : A'.R)) (Localization.Away ((l : ℕ) : A₀.R))) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ((l : ℕ) : A'.R))
      ext a
      simp only [RingHom.comp_apply]
      rw [show algebraMap (Localization.Away ((l : ℕ) : A'.R)) (Localization.Away ((l : ℕ) : A₀.R)) (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) a) = algebraMap A₀.R (Localization.Away ((l : ℕ) : A₀.R)) (Ideal.Quotient.mk _ a) from
        IsLocalization.Away.lift_eq _ _ _]
      rw [show algebraMap (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z) (algebraMap A₀.R (Localization.Away ((l : ℕ) : A₀.R)) (Ideal.Quotient.mk _ a)) = ψ₀ (Ideal.Quotient.mk _ a) from
        IsLocalization.Away.lift_eq _ _ _]
      rfl
    rw [this]; rfl
  have hfinZ : Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (S ⧸ Z) := by
    have hsurj : Function.Surjective (Ideal.Quotient.factorₐ (Localization.Away ((l : ℕ) : A'.R)) hIZ) := Ideal.Quotient.factor_surjective hIZ
    exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ (Localization.Away ((l : ℕ) : A'.R)) hIZ).toLinearMap hsurj
  have hfin0 : Module.Finite (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z) := Module.Finite.of_restrictScalars_finite (Localization.Away ((l : ℕ) : A'.R)) (Localization.Away ((l : ℕ) : A₀.R)) (S ⧸ Z)
  have hQ' : (Q.map (Ideal.Quotient.mk Z)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]; exact le_trans le_sup_left hZQ)
  have hx0 : Ideal.Quotient.mk Z x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hsp : Ideal.span {Ideal.Quotient.mk Z x} ≤ Q.map (Ideal.Quotient.mk Z) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (hZQ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hmin' : ∀ Q' : Ideal (S ⧸ Z), Q'.IsPrime → Ideal.span {Ideal.Quotient.mk Z x} ≤ Q' →
      Q' ≤ Q.map (Ideal.Quotient.mk Z) → Q' = Q.map (Ideal.Quotient.mk Z) := by
    intro Q' hQ'p h1 h2
    have hc : Q'.comap (Ideal.Quotient.mk Z) = Q := by
      apply hmin _ (Ideal.comap_isPrime _ _)
      · apply sup_le
        · intro z hz; rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hz]; exact Q'.zero_mem
        · rw [Ideal.span_le, Set.singleton_subset_iff]; exact h1 (Ideal.subset_span rfl)
      · intro z hz
        exact (Ideal.mem_quotient_iff_mem (le_trans le_sup_left hZQ)).mp (h2 (Ideal.mem_comap.mp hz))
    rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have key := hDC l E A₀ (S ⧸ Z) hfd hdom hl0 (Ideal.Quotient.mk Z x) (Q.map (Ideal.Quotient.mk Z)) hx0 hQ' hsp hmin'
  have hZQ' : Z ≤ Q := le_trans le_sup_left hZQ
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hZQ')] at key
  exact key

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalizedEulerCharacteristic

theorem localLength_congr {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] {M N : Type} [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) : lgP 𝔭 M = lgP 𝔭 N := by
  unfold lgP
  exact (IsLocalizedModule.mapEquiv 𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl M)
    (LocalizedModule.mkLinearMap 𝔭.primeCompl N) (Localization.AtPrime 𝔭) e).length_eq

section
variable {T T' : Type} [CommRing T] [CommRing T'] (f : T' →+* T) (I : Ideal T)
  (hs : Function.Surjective ((Ideal.Quotient.mk I).comp f))

include hs in
theorem localLength_comap_semilinear (hDL : ChangeOfWeight.T.DResLen) {M' M : Type} [AddCommGroup M'] [Module T' M'] [AddCommGroup M]
    [Module T M] (e : M' ≃+ M) (he : ∀ (t : T') (v : M'), e (t • v) = f t • e v)
    (hI : ∀ a ∈ I, ∀ v : M, a • v = 0) (P : Ideal T) [P.IsPrime] (hIP : I ≤ P) :
    lgP (P.comap f) M' = lgP P M := by
  let _ : Module T' M := Module.compHom M f
  have h := hDL T T' f I M hs hI P hIP
  let e' : M' ≃ₗ[T'] M := { e with map_smul' := he }
  exact (localLength_congr (P.comap f) e').trans h

theorem localLength_eq_zero_of_smul_eq_zero {M : Type} [AddCommGroup M] [Module T M] (𝔭 : Ideal T) [𝔭.IsPrime] (t : T) (ht : t ∉ 𝔭)
    (hk : ∀ v : M, t • v = 0) : lgP 𝔭 M = 0 :=
  (CoefficientFunctorAuxiliary.localLength_eq_zero_iff_exists_smul_eq_zero 𝔭 M).2 fun v => ⟨t, ht, hk v⟩

include hs in
theorem surjP (P : Ideal T) (hIP : I ≤ P) : Function.Surjective ((Ideal.Quotient.mk P).comp f) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ := hs (Ideal.Quotient.mk I x)
  refine ⟨t, ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply] at ht ⊢
  exact Ideal.Quotient.eq.2 (hIP (Ideal.Quotient.eq.1 ht))

include hs in
theorem dimEq (P : Ideal T) (hIP : I ≤ P) : ringKrullDim (T' ⧸ P.comap f) = ringKrullDim (T ⧸ P) := by
  have hk : RingHom.ker ((Ideal.Quotient.mk P).comp f) = P.comap f := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hk]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (surjP f I hs P hIP))

def quoBack : T →+* T' ⧸ RingHom.ker ((Ideal.Quotient.mk I).comp f) :=
  (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom.comp (Ideal.Quotient.mk I)

theorem quoBack_f (t : T') : quoBack f I hs (f t) = Ideal.Quotient.mk _ t := by
  apply (RingHom.quotientKerEquivOfSurjective hs).injective
  simp [quoBack]

theorem quoBack_eq {a b : T} (h : quoBack f I hs a = quoBack f I hs b) : a - b ∈ I := by
  apply Ideal.Quotient.eq.1
  simpa [quoBack] using h

include hs in
theorem liftPt {K : Type} [CommRing K] (φ : T' →+* K) (h : RingHom.ker ((Ideal.Quotient.mk I).comp f) ≤ RingHom.ker φ) :
    ∃ z : T →+* K, z.comp f = φ ∧ I ≤ RingHom.ker z := by
  refine ⟨(Ideal.Quotient.lift _ φ (fun a ha => h ha)).comp (quoBack f I hs), ?_, ?_⟩
  · ext t
    simp only [RingHom.coe_comp, Function.comp_apply, quoBack_f]
    exact Ideal.Quotient.lift_mk _ _ _
  · intro a ha
    have h0 : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    simp [RingHom.mem_ker, quoBack, h0]

include hs in
theorem primeUp (ξ : Ideal T') [ξ.IsPrime] (hK : RingHom.ker ((Ideal.Quotient.mk I).comp f) ≤ ξ) :
    ∃ P : Ideal T, P.IsPrime ∧ P.comap f = ξ ∧ I ≤ P ∧ ∀ a ∈ P, ∃ t ∈ ξ, f t - a ∈ I := by
  have hK' : RingHom.ker (Ideal.Quotient.mk (RingHom.ker ((Ideal.Quotient.mk I).comp f))) ≤ ξ := by
    rw [Ideal.mk_ker]; exact hK
  have : (ξ.map (Ideal.Quotient.mk (RingHom.ker ((Ideal.Quotient.mk I).comp f)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hK'
  refine ⟨(ξ.map (Ideal.Quotient.mk _)).comap (quoBack f I hs), Ideal.comap_isPrime _ _, ?_, ?_, ?_⟩
  · ext t
    rw [Ideal.mem_comap, Ideal.mem_comap, quoBack_f]
    exact Ideal.mem_quotient_iff_mem hK
  · intro a ha
    have h0 : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    rw [Ideal.mem_comap]
    simp [quoBack, h0]
  · intro a ha
    rw [Ideal.mem_comap] at ha
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (quoBack f I hs a)
    refine ⟨t, ?_, ?_⟩
    · rw [← ht] at ha
      exact (Ideal.mem_quotient_iff_mem hK).1 ha
    · apply quoBack_eq f I hs
      rw [quoBack_f, ht]

end
end LocalizedEulerCharacteristic
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalizedEulerCharacteristic

section
variable {T T' : Type} [CommRing T] [CommRing T'] {Ob : Type 1}

def jointAnnihilator (𝒦 : DeltaFunctor T Ob) (a b : Ob) : Ideal T :=
  ⨅ j, (Module.annihilator T (𝒦.K j a) ⊓ Module.annihilator T (𝒦.K j b))

theorem mem_jointAnnihilator (𝒦 : DeltaFunctor T Ob) (a b : Ob) (x : T) :
    x ∈ jointAnnihilator 𝒦 a b ↔ ∀ j, (∀ v : 𝒦.K j a, x • v = 0) ∧ ∀ v : 𝒦.K j b, x • v = 0 := by
  simp [jointAnnihilator, Submodule.mem_iInf, Submodule.mem_inf, Module.mem_annihilator]

theorem memOfChi (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob) (x : T)
    (hk : ∀ j (v : 𝒦.K j a), x • v = 0) (h : 𝒦.chi P a ≠ 0) : x ∈ P := by
  by_contra hx
  apply h
  unfold DeltaFunctor.chi alternatingLength
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [localLength_eq_zero_of_smul_eq_zero P x hx (hk j)]
  simp

variable (f : T' →+* T) (𝒦 : DeltaFunctor T Ob) (𝒦' : DeltaFunctor T' Ob)
  (hR : ∀ j a, ∃ e : 𝒦'.K j a ≃+ 𝒦.K j a, ∀ (t : T') v, e (t • v) = f t • e v)
  (a b : Ob) (hs : Function.Surjective ((Ideal.Quotient.mk (jointAnnihilator 𝒦 a b)).comp f))

include hR hs in
theorem localLength_comap_eq_left (hDL : ChangeOfWeight.T.DResLen) (P : Ideal T) [P.IsPrime] (hIP : jointAnnihilator 𝒦 a b ≤ P) (j : ℕ) :
    lgP (P.comap f) (𝒦'.K j a) = lgP P (𝒦.K j a) := by
  obtain ⟨e, he⟩ := hR j a
  exact localLength_comap_semilinear f _ hs hDL e he (fun x hx v => ((mem_jointAnnihilator 𝒦 a b x).1 hx j).1 v) P hIP

include hR hs in
theorem localLength_comap_eq_right (hDL : ChangeOfWeight.T.DResLen) (P : Ideal T) [P.IsPrime] (hIP : jointAnnihilator 𝒦 a b ≤ P) (j : ℕ) :
    lgP (P.comap f) (𝒦'.K j b) = lgP P (𝒦.K j b) := by
  obtain ⟨e, he⟩ := hR j b
  exact localLength_comap_semilinear f _ hs hDL e he (fun x hx v => ((mem_jointAnnihilator 𝒦 a b x).1 hx j).2 v) P hIP

include hR in
theorem killAB (t : T') (ht : t ∈ RingHom.ker ((Ideal.Quotient.mk (jointAnnihilator 𝒦 a b)).comp f)) (j : ℕ) :
    (∀ v : 𝒦'.K j a, t • v = 0) ∧ ∀ v : 𝒦'.K j b, t • v = 0 := by
  have hm : f t ∈ jointAnnihilator 𝒦 a b := by
    simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using ht
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨e, he⟩ := hR j a
    apply e.injective
    rw [he, map_zero]
    exact ((mem_jointAnnihilator 𝒦 a b _).1 hm j).1 (e v)
  · obtain ⟨e, he⟩ := hR j b
    apply e.injective
    rw [he, map_zero]
    exact ((mem_jointAnnihilator 𝒦 a b _).1 hm j).2 (e v)

include hR hs in
theorem eulerChar_comap_eq (hDL : ChangeOfWeight.T.DResLen) (hD : 𝒦'.D = 𝒦.D) (P : Ideal T) [P.IsPrime] (hIP : jointAnnihilator 𝒦 a b ≤ P) :
    𝒦'.chi (P.comap f) a = 𝒦.chi P a := by
  unfold DeltaFunctor.chi alternatingLength
  rw [hD]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [localLength_comap_eq_left f 𝒦 𝒦' hR a b hs hDL P hIP j]

include hR hs in
theorem finiteLength_comap_iff (hDL : ChangeOfWeight.T.DResLen) (P : Ideal T) [P.IsPrime] (hIP : jointAnnihilator 𝒦 a b ≤ P) :
    𝒦'.Fin (P.comap f) a ↔ 𝒦.Fin P a := by
  unfold DeltaFunctor.Fin
  simp only [localLength_comap_eq_left f 𝒦 𝒦' hR a b hs hDL P hIP]

end
end LocalizedEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_completeLocal_image (S : CompleteNoetherianLocalAlgebra E) {ι T : Type} [CommRing T] (P : Ideal T) [P.IsPrime]
    (α : MvPolynomial ι S.R →+* T) (s : Finset (MvPolynomial ι S.R))
    (hfin : ∀ g, ∃ c : MvPolynomial ι S.R → S.R, α (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) ∈ P)
    (z : T →+* Ql l) (hP : P ≤ RingHom.ker z) (hzO : ∀ p, ∃ o : OE E, z (α p) = o)
    (hzS : ∀ o : OE E, z (α (MvPolynomial.C (algebraMap _ _ o))) = o) :
    ∃ (B : CompleteNoetherianLocalAlgebra E) (cB : MvPolynomial ι S.R →+* B.R) (j : B.R →+* T ⧸ P) (z₀ : OPt B),
      Function.Surjective cB ∧ Function.Injective j ∧ (∀ p, j (cB p) = Ideal.Quotient.mk P (α p)) ∧
      IsDomain B.R ∧ (∀ p, ((z₀ (cB p) : OE E) : Ql l) = z (α p)) ∧
      (∀ o : OE E, cB (MvPolynomial.C (algebraMap _ _ o)) = algebraMap _ B.R o) ∧
      (cB.comp MvPolynomial.C).Finite := by
  classical
  let α' : MvPolynomial ι S.R →+* T ⧸ P := (Ideal.Quotient.mk P).comp α
  let C := α'.range
  let e : MvPolynomial ι S.R →+* C := α'.rangeRestrict
  let σ : S.R →+* C := e.comp MvPolynomial.C
  let _ : Algebra S.R C := σ.toAlgebra
  let _ : Algebra (OE E) C := (σ.comp (algebraMap (OE E) S.R)).toAlgebra
  have hσ : algebraMap S.R C = σ := rfl
  have hoC : ∀ o : OE E, algebraMap (OE E) C o = e (MvPolynomial.C (algebraMap _ _ o)) := fun _ => rfl
  let zb : T ⧸ P →+* Ql l := Ideal.Quotient.lift P z (fun a ha => hP ha)
  have hzb : ∀ p, zb (α' p) = z (α p) := fun p => Ideal.Quotient.lift_mk _ _ _
  have hmem : ∀ x : C, (zb.comp C.subtype) x ∈ (OE E) := by
    rintro ⟨x, p, rfl⟩
    obtain ⟨o, ho⟩ := hzO p
    show zb (α' p) ∈ OE E
    rw [hzb, ho]; exact o.2
  let zC : C →+* OE E := (zb.comp C.subtype).codRestrict (OE E) hmem
  have hzC : ∀ p, ((zC (e p) : OE E) : Ql l) = z (α p) := fun p => hzb p
  let zA : C →ₐ[OE E] OE E := { zC with commutes' := fun o => Subtype.ext (by
      show ((zC (algebraMap (OE E) C o) : OE E) : Ql l) = (o : Ql l)
      rw [hoC, hzC, hzS]) }
  have hfinC : Module.Finite S.R C := by
    refine ⟨⟨s.image e, ?_⟩⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨g, rfl⟩ := α'.rangeRestrict_surjective y
    obtain ⟨c, hc⟩ := hfin g
    have heq : e g = ∑ x ∈ s, c x • e x := by
      apply Subtype.ext
      have h1 : α' g = α' (∑ x ∈ s, MvPolynomial.C (c x) * x) := by
        apply Ideal.Quotient.eq.2
        rw [← map_sub]; exact hc
      show α' g = ((∑ x ∈ s, c x • e x : C) : T ⧸ P)
      rw [h1, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Algebra.smul_def, hσ, map_mul]; rfl
    rw [heq]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩
  have : IsNoetherianRing S.R := inferInstance
  have : IsLocalRing S.R := inferInstance
  have hSc : IsAdicComplete (maximalIdeal S.R) S.R := S.complete
  have hw : Function.Surjective ((zA : C →+* OE E).comp (algebraMap S.R C)) := fun o =>
    ⟨algebraMap _ _ o, zA.commutes o⟩
  have hz : ∀ t ∈ maximalIdeal S.R, (zA : C →+* OE E) (algebraMap S.R C t) ∈ maximalIdeal (OE E) :=
    fun t ht => FramedDeformation.FiniteDomainLocalComplete.local_hom _ hw t ht
  have : IsLocalRing C := FramedDeformation.FiniteDomainLocalComplete.local_of (S := S.R) (zA : C →+* OE E) hz
  have : IsNoetherianRing C := isNoetherian_of_tower S.R inferInstance
  have hc := FramedDeformation.FiniteDomainLocalComplete.complete_of (S := S.R) (zA : C →+* OE E) hz
  let B : CompleteNoetherianLocalAlgebra E :=
    { R := C
      complete := hc
      lam := fun o ho => (FramedDeformation.FiniteDomainLocalComplete.mem_max_iff (S := S.R) (zA : C →+* OE E) hz _).2 (by
        simpa using LocalLiftingRing.mem_lam.2 ho)
      res := fun r => ⟨zA r, (FramedDeformation.FiniteDomainLocalComplete.mem_max_iff (S := S.R) (zA : C →+* OE E) hz _).2 (by simp)⟩ }
  exact ⟨B, e, C.subtype, zA, α'.rangeRestrict_surjective, Subtype.val_injective, fun p => rfl,
    inferInstanceAs (IsDomain C), hzC, fun o => rfl, hfinC⟩

end ChangeOfWeight.IntegralAwayDimension

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace ChangeOfWeight.IntegralAwayDimension
variable {l : ℕ} [Fact l.Prime]

theorem extPt {R C : Type} [CommRing R] [CommRing C] [IsDomain C] (ψ : R →+* C) (hinj : Function.Injective ψ)
    (hint : ∀ t, ψ.IsIntegralElem t) (p : R →+* Ql l) : ∃ y : C →+* Ql l, ∀ a, y (ψ a) = p a := by
  let _ : Algebra R C := ψ.toAlgebra
  have : Algebra.IsIntegral R C := ⟨fun t => hint t⟩
  have hker : RingHom.ker (algebraMap R C) ≤ RingHom.ker p := fun a ha => by
    have : ψ a = ψ 0 := by rw [map_zero]; exact ha
    rw [hinj this]; exact zero_mem _
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨Q, -, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker p) ⊥ hker
  let q : R ⧸ Q.comap (algebraMap R C) →+* Ql l :=
    Ideal.Quotient.lift _ p fun a ha => by rw [hc] at ha; exact ha
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hc]
    exact hx
  let _ : Algebra (R ⧸ Q.comap (algebraMap R C)) (Ql l) := q.toAlgebra
  have : FaithfulSMul (R ⧸ Q.comap (algebraMap R C)) (Ql l) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hq
  have : FaithfulSMul (R ⧸ Q.comap (algebraMap R C)) (C ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.quotientMap_injective' le_rfl)
  have : Algebra.IsIntegral (R ⧸ Q.comap (algebraMap R C)) (C ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (R ⧸ Q.comap (algebraMap R C)) (C ⧸ Q) := inferInstance
  let y₀ := IsAlgClosed.lift (M := Ql l) (R := R ⧸ Q.comap (algebraMap R C)) (S := C ⧸ Q)
  refine ⟨(y₀ : C ⧸ Q →+* Ql l).comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have h1 : Ideal.Quotient.mk Q (ψ a) =
      algebraMap (R ⧸ Q.comap (algebraMap R C)) (C ⧸ Q) (Ideal.Quotient.mk _ a) := rfl
  simp only [RingHom.comp_apply]
  rw [h1]
  exact (y₀.commutes _).trans rfl

theorem dimEqInt {R C : Type} [CommRing R] [CommRing C] (ψ : R →+* C) (hinj : Function.Injective ψ)
    (hint : ∀ t, ψ.IsIntegralElem t) : ringKrullDim C = ringKrullDim R := by
  let _ : Algebra R C := ψ.toAlgebra
  have : Algebra.IsIntegral R C := ⟨fun t => hint t⟩
  exact FramedDeformation.FiniteDomainLocalComplete.dim_eq hinj

theorem nzMul {A₀ C : Type} [CommRing A₀] [IsDomain A₀] [CommRing C] [IsDomain C] (l : ℕ)
    (ψ : Localization.Away (l : A₀) →+* C) (_hinj : Function.Injective ψ) (hint : ∀ t, ψ.IsIntegralElem t)
    (t : C) (ht : t ≠ 0) : ∃ b : A₀, b ≠ 0 ∧ ∃ c, ψ (algebraMap A₀ _ b) = t * c := by
  let _ : Algebra (Localization.Away (l : A₀)) C := ψ.toAlgebra
  have : Nontrivial (Localization.Away (l : A₀)) := ψ.domain_nontrivial
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := Localization.Away (l : A₀)) ht
    (Ideal.mem_span_singleton_self t) (hint t)
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (l : A₀)) r
  refine ⟨b, fun hb => hr0 (by simp only [hb]; exact IsLocalization.mk'_zero _), ?_⟩
  have h1 := congrArg ψ (IsLocalization.mk'_spec (Localization.Away (l : A₀)) b s)
  rw [Ideal.mem_comap] at hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr
  refine ⟨c * ψ (algebraMap A₀ _ s), ?_⟩
  rw [← h1, map_mul]
  rw [← mul_assoc, mul_comm t c, hc]; rfl

end ChangeOfWeight.IntegralAwayDimension

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.PathPropagationAssembly
open FramedDeformation FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations FramedDeformation.PropagationAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem engTo (hS : SerEx) (hC : ExistsChart) (hF : Fix) (hM : Family) : ChangeOfWeight.T.PathPropagationBothEnds := by
  intro l _ E ϖ b c N d G R₀ R A u J f Λ _ _ _ x j ξ₀ ξ₁ a₀ a₁ 𝔮 fd hϖ hc hcN hN hu hQ hx0 hx1 ht hch
    hq hJ h0 hd
  obtain ⟨dom, hl, pts⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (hS l E fd).2 R₀ R f
  obtain ⟨K⟩ := hC l E ϖ b N G R₀ R A f Q Λ x j fd hϖ hN dom hl hQ
  have n0 : Near ϖ c N (j.comp x) ξ₀ a₀ := fun r a h => hx0 r a h
  have n1 : Near ϖ c N (j.comp x) ξ₁ a₁ := fun r a h => hx1 r a h
  let z₀ : Fin Q.n → OE E := fun i => (ξ₀.comp Q.g) (Q.S.Y i) - a₀ (K.Yu i)
  let z₁ : Fin Q.n → OE E := fun i => (ξ₁.comp Q.g) (Q.S.Y i) - a₁ (K.Yu i)
  have hz₀ : ∀ i, z₀ i ∈ spanAlgebraMapPow ϖ c (OE E) := fun i => n0 _ _ (K.hY i)
  have hz₁ : ∀ i, z₁ i ∈ spanAlgebraMapPow ϖ c (OE E) := fun i => n1 _ _ (K.hY i)
  let Inv : OPt R₀ × OPt A → Prop := fun y => ∃ ξ : OPt R, ξ.comp f = y.1 ∧
    K.Eqn (ξ.comp Q.g) y.2 (K.Pj.map y.2 *ᵥ z₁) ∧ 𝔮 ≤ RingHom.ker ξ
  have start : Inv (ξ₀.comp f, a₀) := by
    have : ∀ i, ∃ t ∈ spanAlgebraMapPow ϖ (3 * b + 1) (OE E), z₁ i = z₀ i + ϖ * t := fun i => by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1
        (spanAlgebraMapPow_antitone₃ (show 3 * b + 1 + 1 ≤ c by omega) (sub_mem (hz₁ i) (hz₀ i)))
      refine ⟨ϖ ^ (3 * b + 1) * t, Ideal.mem_span_singleton.2 ⟨t, rfl⟩, ?_⟩
      rw [← sub_eq_iff_eq_add', ht, Algebra.algebraMap_self, RingHom.id_apply]; ring
    choose t ht1 ht2 using this
    obtain ⟨b₀, hb₀⟩ := pts 0 (by simp)
    obtain ⟨b₁, hb₁⟩ := pts ϖ hϖ.1
    let o := Algebra.ofId (OE E) A.R
    have ho : ∀ (y : OPt A) s, y (o s) = s := fun y s => y.commutes s
    have hm : ∀ y : OPt A, (fun i => y ((K.Pj.map (o.comp a₀) *ᵥ fun i => o (z₀ i) + u * o (t i)) i)) =
        K.Pj.map a₀ *ᵥ fun i => z₀ i + y u * t i := fun y => by
      rw [← mulVec_map y, comp_of]
      simp only [map_add, map_mul, ho]
    obtain ⟨ξ, e1, e2, e3⟩ := move K hF hM fd hϖ (by omega) hq hJ hd A dom hl (o.comp (ξ₀.comp f))
      (o.comp a₀) (K.Pj.map (o.comp a₀) *ᵥ fun i => o (z₀ i) + u * o (t i))
      (fun r hr => by
        have : ξ₀ (f r) = 0 := h0 (hJ (Ideal.mem_map_of_mem _ hr))
        simp [this])
      (near_map o fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (n0 (f r) a h))
      (mulVec_mem_spanAlgebraMapPow _ fun i => add_mem (map_mem_spanAlgebraMapPow o (spanAlgebraMapPow_antitone₃ (by omega) (hz₀ i)))
        (Ideal.mul_mem_left _ _ (map_mem_spanAlgebraMapPow o (ht1 i))))
      (idem_vec K _ _) b₀ b₁ ξ₀ (comp_of _ _).symm
      (by
        rw [hm, comp_of, hb₀]
        simp only [zero_mul, add_zero]
        exact eqn_self K (near_mono (by omega) n0)) h0 ht
    rw [hm, comp_of, hb₁] at e2
    rw [comp_of] at e1
    exact ⟨ξ, e1, by rw [show z₁ = _ from funext ht2]; exact e2, e3⟩
  have fin : ∀ y, Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) y → Inv y := fun y h => by
    induction h with
    | refl => exact start
    | tail _ h ih =>
      obtain ⟨h4, B, φ, e, b₀, b₁, domB, hlB, hJφ, hφ, p1, p2, p3, p4⟩ := h
      obtain ⟨ξ, e1, e2, e3⟩ := ih
      let o := Algebra.ofId (OE E) B.R
      have hm : ∀ y : OPt B, (fun i => y ((K.Pj.map e *ᵥ fun i => o (z₁ i)) i)) =
          K.Pj.map (y.comp e) *ᵥ z₁ := fun y => by
        rw [← mulVec_map y]
        congr 1
        exact funext fun i => y.commutes _
      obtain ⟨ξ', e1', e2', e3'⟩ := move K hF hM fd hϖ (by omega) hq hJ hd B domB hlB φ e
        (K.Pj.map e *ᵥ fun i => o (z₁ i)) hJφ (fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (hφ r a h))
        (mulVec_mem_spanAlgebraMapPow _ fun i => map_mem_spanAlgebraMapPow o (spanAlgebraMapPow_antitone₃ (by omega) (hz₁ i))) (idem_vec K _ _) b₀ b₁ ξ
        (e1.trans p1.symm) (by rw [hm, p2]; exact e2) e3 (e1 ▸ h4)
      rw [hm, p4] at e2'
      exact ⟨ξ', e1'.trans p3, e2', e3'⟩
  obtain ⟨ξ, e1, e2, e3⟩ := fin _ hch
  have e4 : ξ.comp Q.g = ξ₁.comp Q.g := eq_of_chart_equation K hF fd hϖ (by omega)
    (by rw [comp_f, comp_f, e1]) (by
      rw [comp_f, e1]; exact fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (n1 (f r) a h))
    (mulVec_mem_spanAlgebraMapPow _ fun i => spanAlgebraMapPow_antitone₃ (by omega) (hz₁ i)) e2 (eqn_self K (near_mono (by omega) n1))
  intro r hr
  obtain ⟨p, rfl⟩ := Q.surj r
  exact (AlgHom.congr_fun e4 p).symm.trans (e3 hr)

end ChangeOfWeight.PathPropagationAssembly

theorem ChangeOfWeight.engToHolds : ChangeOfWeight.T.PathPropagationBothEnds :=
  ChangeOfWeight.PathPropagationAssembly.engTo FramedDeformation.UltralimitQuotients.serEx_holds
    (FramedDeformation.UltralimitQuotients.existsChart_holds FramedDeformation.UltralimitQuotients.split_holds (FramedDeformation.UltralimitQuotients.proj_holds FramedDeformation.UltralimitQuotients.derF_holds) FramedDeformation.UltralimitQuotients.idem_holds)
    (FramedDeformation.UltralimitQuotients.fix_holds FramedDeformation.UltralimitQuotients.tayB_holds)
    (FramedDeformation.FamilyVanishing.family (FramedDeformation.smoothPointLift_holds FramedDeformation.htPt_holds) FramedDeformation.UltralimitQuotients.serEx_holds FramedDeformation.UltralimitQuotients.jets_holds
      (FramedDeformation.UltralimitQuotients.tanAdd_holds FramedDeformation.UltralimitQuotients.derF_holds)
      (FramedDeformation.UltralimitQuotients.relTan_holds FramedDeformation.UltralimitQuotients.lin_holds FramedDeformation.UltralimitQuotients.derF_holds)
      (FramedDeformation.UltralimitQuotients.rigid_holds FramedDeformation.UltralimitQuotients.lin_holds FramedDeformation.UltralimitQuotients.tayC_holds))

end

end
section

open scoped Classical
open TensorProduct IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace TensorCoefficientFunctor

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A]

theorem finite_tensor_coefficient (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) (hV : Module.Finite A V.X) (hN : Module.Finite S N) :
    Module.Finite A (KillingAfterLocalization.CoefficientTensorProduct S V N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S N
  have : Module.Finite A (KillingAfterLocalization.RestrictedScalarsCarrier S V) := hV
  have : Module.Finite A (KillingAfterLocalization.RestrictedScalarsCarrier S V ⊗[S] (Fin n → S)) :=
    Module.Finite.equiv (TensorProduct.piScalarRight S A (KillingAfterLocalization.RestrictedScalarsCarrier S V) (Fin n)).symm
  exact Module.Finite.of_surjective (AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) f)
    (LinearMap.lTensor_surjective _ hf)
end

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem finite_quotient_maximalIdeal_pow_smul {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (hk : Finite (A ⧸ maximalIdeal A))
    (i : ℕ) : Finite (M ⧸ ((maximalIdeal A) ^ i • ⊤ : Submodule A M)) := by
  have := hk
  have : Finite (A ⧸ maximalIdeal A ^ i) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) i
  exact Module.finite_of_finite (A ⧸ maximalIdeal A ^ i)

variable {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A]

theorem tensor_filtration_eq_maximalIdeal_pow_smul (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) (hk : Finite (A ⧸ maximalIdeal A))
    (hV : Module.Finite A V.X) (hN : Module.Finite S N) (i : ℕ) :
    (KillingAfterLocalization.tens S (maximalIdeal A) V N).F i = ((maximalIdeal A) ^ i • ⊤ : Submodule A (KillingAfterLocalization.CoefficientTensorProduct S V N)) := by
  have := finite_tensor_coefficient S V N hV hN
  show KillingAfterLocalization.tF S (maximalIdeal A) V N i = _
  unfold KillingAfterLocalization.tF
  rw [if_pos fun j => finite_quotient_maximalIdeal_pow_smul hk j]
end

end TensorCoefficientFunctor
end ChangeOfWeight
end
end
section

open scoped Classical
open TensorProduct IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace TensorCoefficientFunctor

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

def adicHom (I : Ideal A) {M N : ProfiniteCoefficientModule A Δ} (f : M.X →ₗ[A] N.X) (he : ∀ δ v, f (M.act δ v) = N.act δ (f v))
    (hM : ∀ i, M.F i = (I ^ i • ⊤ : Submodule A M.X)) (hN : ∀ i, N.F i = (I ^ i • ⊤ : Submodule A N.X)) :
    ProfiniteCoefficientModule.Hom M N :=
  ⟨f, he, fun i => ⟨i, fun v hv => by
    rw [hM] at hv
    rw [hN]
    have h : Submodule.map f (I ^ i • ⊤ : Submodule A M.X) ≤ I ^ i • ⊤ := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    exact h ⟨v, hv, rfl⟩⟩⟩

theorem shortExact_adic_filtration [IsNoetherianRing A] (I : Ideal A) {M N P : ProfiniteCoefficientModule A Δ} [Module.Finite A N.X] (f : ProfiniteCoefficientModule.Hom M N)
    (g : ProfiniteCoefficientModule.Hom N P) (hM : ∀ i, M.F i = (I ^ i • ⊤ : Submodule A M.X))
    (hN : ∀ i, N.F i = (I ^ i • ⊤ : Submodule A N.X)) (hP : ∀ i, P.F i = (I ^ i • ⊤ : Submodule A P.X))
    (hf : Function.Injective f.1) (hg : Function.Surjective g.1) (hfg : LinearMap.range f.1 = LinearMap.ker g.1) :
    ProfiniteCoefficientModule.Ses f g := by
  refine ⟨hf, hg, hfg, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f.1)
    intro i
    refine ⟨i + c, fun v hv => ?_⟩
    rw [hN] at hv
    have h1 : f.1 v ∈ (I ^ (i + c) • ⊤ ⊓ LinearMap.range f.1 : Submodule A N.X) := ⟨hv, v, rfl⟩
    rw [hc (i + c) (Nat.le_add_left c i), Nat.add_sub_cancel] at h1
    have h2 : f.1 v ∈ (I ^ i • LinearMap.range f.1 : Submodule A N.X) :=
      Submodule.smul_mono le_rfl inf_le_right h1
    rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
    obtain ⟨w, hw, hwv⟩ := h2
    rw [hM, ← hf hwv]
    exact hw
  · intro i
    refine ⟨i, fun w hw => ?_⟩
    rw [hP] at hw
    have h : (I ^ i • ⊤ : Submodule A P.X) = Submodule.map g.1 (I ^ i • ⊤) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg]
    rw [h] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, by rw [hN]; exact hv, rfl⟩
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A]

theorem lTEquiv (V : ProfiniteCoefficientModule A Δ) {N N' : ModuleCat.{0} S} (f : N →ₗ[S] N') (δ : Δ)
    (x : KillingAfterLocalization.CoefficientTensorProduct S V N) :
    AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) f (KillingAfterLocalization.tAct S V N δ x) =
      KillingAfterLocalization.tAct S V N' δ (AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul v n => rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end

end TensorCoefficientFunctor
end ChangeOfWeight
end
end
section

open IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace PatchedNakayamaKilling

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]

theorem map_smulTop {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (I : Ideal A) {v : M} (hv : v ∈ (I • ⊤ : Submodule A M)) : f v ∈ (I • ⊤ : Submodule A N) := by
  have h : Submodule.map f (I • ⊤ : Submodule A M) ≤ I • ⊤ := by
    rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
  exact h ⟨v, hv, rfl⟩

def qAct (V : ProfiniteCoefficientModule A Δ) (𝔞 : Ideal A) : Δ →* Module.End A (V.X ⧸ (𝔞 • ⊤ : Submodule A V.X)) where
  toFun δ := Submodule.mapQ _ _ (V.act δ) fun _ hv => map_smulTop (V.act δ) 𝔞 hv
  map_one' := by ext v; simp
  map_mul' δ δ' := by ext v; simp

variable [IsLocalRing A] [IsNoetherianRing A]

def adicQuotientModule (hk : Finite (A ⧸ maximalIdeal A)) (V : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) (𝔞 : Ideal A) :
    ProfiniteCoefficientModule A Δ where
  X := V.X ⧸ (𝔞 • ⊤ : Submodule A V.X)
  act := qAct V 𝔞
  F i := (maximalIdeal A ^ i • ⊤ : Submodule A (V.X ⧸ (𝔞 • ⊤ : Submodule A V.X)))
  anti := fun _ _ hij => Submodule.smul_mono_left (Ideal.pow_le_pow_right hij)
  stab := fun _ δ _ hv => map_smulTop (qAct V 𝔞 δ) _ hv
  fin := fun i => by haveI := hV; exact TensorCoefficientFunctor.finite_quotient_maximalIdeal_pow_smul hk i

theorem quo_fin (hk : Finite (A ⧸ maximalIdeal A)) (V : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) (𝔞 : Ideal A) :
    Module.Finite A (adicQuotientModule hk V hV 𝔞).X := by
  haveI := hV
  exact (inferInstance : Module.Finite A (V.X ⧸ (𝔞 • ⊤ : Submodule A V.X)))

theorem quo_F (hk : Finite (A ⧸ maximalIdeal A)) (V : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) (𝔞 : Ideal A) (i : ℕ) :
    (adicQuotientModule hk V hV 𝔞).F i = (maximalIdeal A ^ i • ⊤ : Submodule A (adicQuotientModule hk V hV 𝔞).X) := rfl

theorem sesMul (hk : Finite (A ⧸ maximalIdeal A)) (V : ProfiniteCoefficientModule A Δ) (hV : Module.Finite A V.X) (𝔞 : Ideal A) (x : A)
    (hx : IsSMulRegular (V.X ⧸ (𝔞 • ⊤ : Submodule A V.X)) x) :
    ProfiniteCoefficientModule.IsCokernelOfSmul x (adicQuotientModule hk V hV 𝔞) (adicQuotientModule hk V hV (𝔞 ⊔ Ideal.span {x})) := by
  have hle : (𝔞 • ⊤ : Submodule A V.X) ≤ (𝔞 ⊔ Ideal.span {x}) • ⊤ := Submodule.smul_mono_left le_sup_left
  let g : (adicQuotientModule hk V hV 𝔞).X →ₗ[A] (adicQuotientModule hk V hV (𝔞 ⊔ Ideal.span {x})).X := Submodule.factor hle
  have hg : ∀ δ v, g ((adicQuotientModule hk V hV 𝔞).act δ v) = (adicQuotientModule hk V hV (𝔞 ⊔ Ideal.span {x})).act δ (g v) := by
    intro δ v
    induction v using Submodule.Quotient.induction_on
    rfl
  have := quo_fin hk V hV 𝔞
  refine ⟨TensorCoefficientFunctor.adicHom (maximalIdeal A) g hg (fun i => rfl) (fun i => rfl), ?_⟩
  refine TensorCoefficientFunctor.shortExact_adic_filtration (maximalIdeal A) _ _ (fun i => rfl) (fun i => rfl) (fun i => rfl) ?_ ?_ ?_
  · intro a b h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
    exact hx h
  · intro w
    induction w using Submodule.Quotient.induction_on with
    | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
  · ext w
    induction w using Submodule.Quotient.induction_on with
    | H v =>
    change (∃ u, x • u = Submodule.Quotient.mk v) ↔
      Submodule.Quotient.mk (p := ((𝔞 ⊔ Ideal.span {x}) • ⊤ : Submodule A V.X)) v = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.sup_smul, Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu⟩
      induction u using Submodule.Quotient.induction_on with
      | H u =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hu
      refine ⟨v - x • u, ?_, x • u, ?_, by abel⟩
      · have h2 := Submodule.neg_mem _ hu
        rwa [neg_sub] at h2
      · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨u, trivial, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      have h3 : x • u - (a + x • u) = -a := by abel
      rw [h3]
      exact Submodule.neg_mem _ ha

end
end PatchedNakayamaKilling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PatchedNakayamaKilling

theorem noethMod {T : Type} [CommRing T] (K : Ideal T) (h : IsNoetherianRing (T ⧸ K)) :
    IsNoetherian T (T ⧸ K) := by
  refine ⟨fun N => ?_⟩
  have hsur : Function.Surjective (algebraMap T (T ⧸ K)) := Ideal.Quotient.mk_surjective
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Submodule.span (T ⧸ K) (N : Set (T ⧸ K))) : Submodule.FG _)
  refine ⟨s, ?_⟩
  have h1 : (Submodule.span (T ⧸ K) (s : Set (T ⧸ K))).restrictScalars T = Submodule.span T (s : Set (T ⧸ K)) :=
    Submodule.restrictScalars_span T (T ⧸ K) hsur _
  have h2 : (Submodule.span (T ⧸ K) (N : Set (T ⧸ K))).restrictScalars T = Submodule.span T (N : Set (T ⧸ K)) :=
    Submodule.restrictScalars_span T (T ⧸ K) hsur _
  rw [← hs, h1, Submodule.span_eq] at h2
  exact h2

theorem noeth_inf {T : Type} [CommRing T] (I J : Ideal T) (hI : IsNoetherianRing (T ⧸ I))
    (hJ : IsNoetherianRing (T ⧸ J)) : IsNoetherianRing (T ⧸ (I ⊓ J)) := by
  have := noethMod I hI
  have := noethMod J hJ
  let f : (T ⧸ (I ⊓ J)) →ₗ[T] (T ⧸ I) × (T ⧸ J) :=
    LinearMap.prod (Submodule.factor (inf_le_left : I ⊓ J ≤ I)) (Submodule.factor (inf_le_right : I ⊓ J ≤ J))
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Submodule.Quotient.induction_on with
    | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b =>
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    change (Submodule.Quotient.mk a : T ⧸ I) = Submodule.Quotient.mk b at h1
    change (Submodule.Quotient.mk a : T ⧸ J) = Submodule.Quotient.mk b at h2
    rw [Submodule.Quotient.eq] at h1 h2
    exact (Submodule.Quotient.eq _).2 ⟨h1, h2⟩
  have : IsNoetherian T (T ⧸ (I ⊓ J)) := isNoetherian_of_injective f hf
  exact isNoetherian_of_tower T this

theorem finiteModIdeal_of_le {T : Type} [CommRing T] {Ob : Type 1} {𝒦 : DeltaFunctor T Ob} {I I' : Ideal T} {a : Ob}
    (h : IsFiniteKilledBy 𝒦 I a) (hle : I' ≤ I) (hn : IsNoetherianRing (T ⧸ I')) : IsFiniteKilledBy 𝒦 I' a :=
  ⟨hn, fun j => ⟨(h.2 j).1, fun f hf v => (h.2 j).2 f (hle hf) v⟩⟩

theorem exists_common_finiteModIdeal {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (W : ℕ → Ob)
    (h : ∀ i, ∃ I, IsFiniteKilledBy 𝒦 I (W i)) (q : ℕ) : ∃ I, ∀ i ≤ q, IsFiniteKilledBy 𝒦 I (W i) := by
  induction q with
  | zero =>
    obtain ⟨I, hI⟩ := h 0
    exact ⟨I, fun i hi => by rw [Nat.le_zero.1 hi]; exact hI⟩
  | succ q ih =>
    obtain ⟨I, hI⟩ := ih
    obtain ⟨J, hJ⟩ := h (q + 1)
    have hn := noeth_inf I J (hI 0 (Nat.zero_le _)).1 hJ.1
    refine ⟨I ⊓ J, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (q + 1) with h' | h'
    · exact finiteModIdeal_of_le (hI i (Nat.lt_succ_iff.1 h')) inf_le_left hn
    · rw [le_antisymm hi h']
      exact finiteModIdeal_of_le hJ inf_le_right hn

end PatchedNakayamaKilling
end ChangeOfWeight
end
end
section

open scoped Classical
open TensorProduct IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace TensorCoefficientFunctor

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A]

theorem smulEq (V : ProfiniteCoefficientModule A Δ) (N : ModuleCat.{0} S) (s : S) (x : KillingAfterLocalization.CoefficientTensorProduct S V N) :
    (algebraMap S A s) • x = AlgebraTensorModule.lTensor A (KillingAfterLocalization.RestrictedScalarsCarrier S V) (s • LinearMap.id : N →ₗ[S] N) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul v n =>
    rw [AlgebraTensorModule.lTensor_tmul, TensorProduct.smul_tmul', LinearMap.smul_apply, LinearMap.id_apply,
      ← TensorProduct.smul_tmul]
    rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem mulExact (N : ModuleCat.{0} S) (s : S) :
    Function.Exact (s • LinearMap.id : N →ₗ[S] N) (Submodule.mkQ (Ideal.span {s} • ⊤ : Submodule S N)) := by
  intro n
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Set.mem_range, LinearMap.smul_apply, LinearMap.id_apply]

theorem mulInj (N : ModuleCat.{0} S) (s : S) (hs : ∀ n : N, s • n = 0 → n = 0) :
    Function.Injective (s • LinearMap.id : N →ₗ[S] N) := by
  intro a b h
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
  exact sub_eq_zero.1 (hs (a - b) (by rw [smul_sub, h, sub_self]))
end

end TensorCoefficientFunctor
end ChangeOfWeight
end
end
