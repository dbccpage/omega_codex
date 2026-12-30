import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.UniqueFactorisations
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
noncomputable section
namespace NearbyCycles
namespace TangentVectorSplittingAlgebra
open TrivSqZeroExt

variable {R B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k]

def dCo (s : Ω[B⁄R] →ₗ[B] (Ω[B⁄R] →₀ B)) (i : Ω[B⁄R]) (b : B) : B := s (KaehlerDifferential.D R B b) i

variable (s : Ω[B⁄R] →ₗ[B] (Ω[B⁄R] →₀ B)) (i : Ω[B⁄R])

theorem dCo_mul (b c : B) : dCo s i (b * c) = b * dCo s i c + c * dCo s i b := by
  simp only [dCo, Derivation.leibniz, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

theorem dCo_add (b c : B) : dCo s i (b + c) = dCo s i b + dCo s i c := by
  simp only [dCo, map_add, Finsupp.add_apply]

theorem dCo_alg (r : R) : dCo s i (algebraMap R B r) = 0 := by
  simp only [dCo, Derivation.map_algebraMap, map_zero, Finsupp.coe_zero, Pi.zero_apply]

theorem dCo_one : dCo s i 1 = 0 := by
  simp only [dCo, Derivation.map_one_eq_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]

theorem dCo_zero : dCo s i 0 = 0 := by
  simp only [dCo, map_zero, Finsupp.coe_zero, Pi.zero_apply]

def tv (φ : B →+* k) : B →+* DualNumber k where
  toFun b := inl (φ b) + inr (φ (dCo s i b))
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [dCo_one]
  map_mul' b c := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [dCo_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, snd_mul, map_add, map_mul,
        smul_eq_mul, add_zero, zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [dCo_zero]
  map_add' b c := by
    apply TrivSqZeroExt.ext <;> simp [dCo_add]

theorem fst_tv_apply (φ : B →+* k) (b : B) : (tv s i φ b).fst = φ b := by simp [tv]

theorem snd_tv_apply (φ : B →+* k) (b : B) : (tv s i φ b).snd = φ (dCo s i b) := by simp [tv]

theorem tv_algebraMap (φ : B →+* k) (r : R) : tv s i φ (algebraMap R B r) = inl (φ (algebraMap R B r)) := by
  apply TrivSqZeroExt.ext <;> simp [tv, dCo_alg]

theorem exists_ne (hs : Finsupp.linearCombination B id ∘ₗ s = LinearMap.id) (φ : B →+* k)
    (ψ : B →+* DualNumber k) (h1 : ∀ b, (ψ b).fst = φ b) (h2 : ∀ r : R, (ψ (algebraMap R B r)).snd = 0)
    (h : B) (hh : (ψ h).snd ≠ 0) : ∃ j, φ (s (KaehlerDifferential.D R B h) j) ≠ 0 := by
  by_contra hc
  push Not at hc
  let _ : Algebra B k := φ.toAlgebra
  let _ : Algebra R k := (φ.comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsm : ∀ (b : B) (y : k), b • y = φ b * y := fun b y => Algebra.smul_def b y
  have hsn : ∀ b c : B, (ψ (b * c)).snd = φ b * (ψ c).snd + φ c * (ψ b).snd := by
    intro b c
    rw [map_mul, snd_mul, h1, h1, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  let L : B →ₗ[R] k :=
    { toFun := fun b => (ψ b).snd
      map_add' := fun b c => by simp
      map_smul' := fun r b => by
        simp only [RingHom.id_apply, Algebra.smul_def r b, hsn, h2, mul_zero, add_zero]
        rw [Algebra.smul_def r]
        rfl }
  let D' : Derivation R B k := Derivation.mk' L (fun b c => by
    show (ψ (b * c)).snd = b • (ψ c).snd + c • (ψ b).snd
    rw [hsn, hsm, hsm])
  have hD : (ψ h).snd = D'.liftKaehlerDifferential (KaehlerDifferential.D R B h) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have he : KaehlerDifferential.D R B h =
      Finsupp.linearCombination B id (s (KaehlerDifferential.D R B h)) := by
    rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
  rw [he, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hD
  apply hh
  rw [hD]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, hsm, hc j, zero_mul]

end TangentVectorSplittingAlgebra
end NearbyCycles
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace DualNumberPointSmooth

variable {X : Scheme.{0}} {V : X.Opens}

theorem eq_spec (hV : IsAffineOpen V) {R : CommRingCat.{0}} (u : Spec R ⟶ X) (hu : ⊤ ≤ u ⁻¹ᵁ V) :
    u = Spec.map (u.appLE V ⊤ hu ≫ (Scheme.ΓSpecIso R).hom) ≫ hV.fromSpec := by
  have h := hV.SpecMap_appLE_fromSpec u (isAffineOpen_top _) hu
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

theorem top_le (hV : IsAffineOpen V) {R : CommRingCat.{0}} (ψ : Γ(X, V) ⟶ R) :
    ⊤ ≤ (Spec.map ψ ≫ hV.fromSpec) ⁻¹ᵁ V := by
  intro y _
  show (Spec.map ψ ≫ hV.fromSpec) y ∈ (V : Set X)
  rw [← hV.range_fromSpec]
  exact ⟨(Spec.map ψ) y, rfl⟩

theorem appLE_spec (hV : IsAffineOpen V) {R : CommRingCat.{0}} (ψ : Γ(X, V) ⟶ R) :
    (Spec.map ψ ≫ hV.fromSpec).appLE V ⊤ (top_le hV ψ) ≫ (Scheme.ΓSpecIso R).hom = ψ := by
  have h := eq_spec hV (Spec.map ψ ≫ hV.fromSpec) (top_le hV ψ)
  rw [cancel_mono] at h
  exact (Spec.map_injective h).symm

theorem mem_basicOpen (hV : IsAffineOpen V) {R : CommRingCat.{0}} (ψ : Γ(X, V) ⟶ R) (y : Spec R) (g : Γ(X, V)) :
    (Spec.map ψ ≫ hV.fromSpec) y ∈ X.basicOpen g ↔ ψ g ∉ y.asIdeal := by
  have h := hV.fromSpec_preimage_basicOpen g
  have e : (Spec.map ψ ≫ hV.fromSpec) y ∈ X.basicOpen g ↔ (Spec.map ψ) y ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen g :=
    Iff.rfl
  rw [e, h]
  exact Iff.rfl

theorem comp_f (hV : IsAffineOpen V) {T S : CommRingCat.{0}} (f : X ⟶ Spec T) (u : Spec S ⟶ X)
    (hu : ⊤ ≤ u ⁻¹ᵁ V) : u ≫ f = Spec.map ((Scheme.ΓSpecIso T).inv ≫ f.appLE ⊤ V le_top ≫ u.appLE V ⊤ hu ≫
      (Scheme.ΓSpecIso S).hom) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV (le_top : V ≤ f ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  conv_lhs => rw [eq_spec hV u hu]
  rw [Category.assoc, ← h]
  simp only [Spec.map_comp, Category.assoc]

theorem pt_eq {R : Type} [CommRing R] [IsLocalRing R]
    (hR : ∀ p : Ideal R, p.IsPrime → p = IsLocalRing.maximalIdeal R) (y : Spec (CommRingCat.of R)) :
    y = IsLocalRing.closedPoint R :=
  PrimeSpectrum.ext (hR _ y.isPrime)

theorem field_primes {k : Type} [Field k] (p : Ideal k) (hp : p.IsPrime) : p = IsLocalRing.maximalIdeal k := by
  rw [IsLocalRing.maximalIdeal_eq_bot]
  exact (Ideal.eq_bot_or_top p).resolve_right hp.ne_top

theorem dual_primes {k : Type} [Field k] (p : Ideal (DualNumber k)) (hp : p.IsPrime) (x : DualNumber k) :
    x ∈ p ↔ x.fst = 0 := by
  constructor
  · intro hx
    by_contra h0
    have hu : IsUnit x := (TrivSqZeroExt.isUnit_iff_isUnit_fst).2 (isUnit_iff_ne_zero.2 h0)
    exact hp.ne_top (p.eq_top_of_isUnit_mem hx hu)
  · intro hx
    have e : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext (by simp [hx]) (by simp)
    have h2 : x * x ∈ p := by
      rw [e, TrivSqZeroExt.inr_mul_inr]
      exact p.zero_mem
    exact (hp.mem_or_mem h2).elim id id

theorem dual_pt {k : Type} [Field k] (y y' : Spec (CommRingCat.of (DualNumber k))) : y = y' :=
  PrimeSpectrum.ext (Ideal.ext fun x => (dual_primes _ y.isPrime x).trans (dual_primes _ y'.isPrime x).symm)

set_option backward.isDefEq.respectTransparency false in
theorem smooth_appLE {T : Scheme.{0}} [IsAffine T] (f : X ⟶ T) (Y : X.Opens) [Smooth (Y.ι ≫ f)]
    (hVa : IsAffineOpen V) (hVY : V ≤ Y) : (f.appLE ⊤ V le_top).hom.Smooth := by
  have : IsAffine V := hVa
  have : Smooth (V.ι ≫ f) := by
    rw [← X.homOfLE_ι hVY, Category.assoc]; infer_instance
  have hle : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ ⊤ := le_top
  have h1 := Scheme.Hom.smooth_appLE (V.ι ≫ f) (isAffineOpen_top T) (isAffineOpen_top V.toScheme) hle
  have e : (V.ι ≫ f).appLE ⊤ ⊤ hle ≫ (Scheme.Opens.topIso V).hom = f.appLE ⊤ V le_top := by
    simp only [Scheme.Opens.topIso_hom, Scheme.Hom.appLE, Scheme.Hom.comp_app, Scheme.Opens.ι_app, Category.assoc,
      Scheme.Opens.toScheme_presheaf_map]
    simp only [← Functor.map_comp]
    rfl
  rw [← e, CommRingCat.hom_comp]
  exact h1.comp (RingHom.Smooth.of_bijective (Scheme.Opens.topIso V).commRingCatIsoToRingEquiv.bijective)

end DualNumberPointSmooth
end NearbyCycles
end
end
section
open CategoryTheory AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂
namespace DualNumberSectionRestriction

theorem top_le_k {X : Scheme.{0}} {V : X.Opens} {k : Type} [Field k] (u : Sp k ⟶ X) (h : u (closedPoint k) ∈ V) :
    ⊤ ≤ u ⁻¹ᵁ V := fun y _ => by rw [DualNumberPointSmooth.pt_eq DualNumberPointSmooth.field_primes y]; exact h

theorem top_le_d {X : Scheme.{0}} {V : X.Opens} {k : Type} [Field k] (ξ : Sp (DualNumber k) ⟶ X)
    {x : Sp k ⟶ X} (hξ : specMapOfRingHom₂ (TrivSqZeroExt.fstHom k k k).toRingHom ≫ ξ = x) (h : x (closedPoint k) ∈ V) :
    ⊤ ≤ ξ ⁻¹ᵁ V := by
  intro y _
  rw [DualNumberPointSmooth.dual_pt y ((specMapOfRingHom₂ (TrivSqZeroExt.fstHom k k k).toRingHom) (closedPoint k))]
  show (specMapOfRingHom₂ (TrivSqZeroExt.fstHom k k k).toRingHom ≫ ξ) (closedPoint k) ∈ V
  rw [hξ]; exact h

theorem mem_basicOpen_iff_eval_ne_zero₂ {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) {k : Type} [Field k] (u : Sp k ⟶ X)
    (hu : ⊤ ≤ u ⁻¹ᵁ V) (b : Γ(X, V)) :
    u (closedPoint k) ∈ X.basicOpen b ↔ (u.appLE V ⊤ hu ≫ (Scheme.ΓSpecIso _).hom) b ≠ 0 := by
  have e := DualNumberPointSmooth.eq_spec hV u hu
  have h2 := DualNumberPointSmooth.mem_basicOpen hV (u.appLE V ⊤ hu ≫ (Scheme.ΓSpecIso _).hom) (closedPoint k) b
  rw [← e] at h2
  rw [h2]
  show _ ∉ maximalIdeal k ↔ _
  rw [maximalIdeal_eq_bot, Ideal.mem_bot]

theorem ring_f {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) {O S : Type} [CommRing O] [CommRing S]
    (f : X ⟶ Sp O) (u : Sp S ⟶ X) (hu : ⊤ ≤ u ⁻¹ᵁ V) (c : O →+* S) (h : u ≫ f = specMapOfRingHom₂ c) (r : O) :
    (u.appLE V ⊤ hu ≫ (Scheme.ΓSpecIso _).hom) (f.appLE ⊤ V le_top ((Scheme.ΓSpecIso _).inv r)) = c r := by
  rw [DualNumberPointSmooth.comp_f hV f u hu] at h
  have h' := congrArg (fun m => m.hom r) (Spec.map_injective h)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using h'

theorem ring_fst {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) {k : Type} [Field k]
    (ξ : Sp (DualNumber k) ⟶ X) (hξV : ⊤ ≤ ξ ⁻¹ᵁ V) (x : Sp k ⟶ X) (hx : ⊤ ≤ x ⁻¹ᵁ V)
    (h : specMapOfRingHom₂ (TrivSqZeroExt.fstHom k k k).toRingHom ≫ ξ = x) (b : Γ(X, V)) :
    ((ξ.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom) b).fst = (x.appLE V ⊤ hx ≫ (Scheme.ΓSpecIso _).hom) b := by
  have e1 := DualNumberPointSmooth.eq_spec hV ξ hξV
  have e2 := DualNumberPointSmooth.eq_spec hV x hx
  rw [e1, ← Category.assoc, ← Spec.map_comp] at h
  rw [e2, cancel_mono] at h
  have h' := congrArg (fun m => m.hom b) (Spec.map_injective h)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h'
  exact h'

theorem appLE_res {X Y : Scheme.{0}} (u : Y ⟶ X) {V W : X.Opens} (hVW : V ≤ W) (hu : ⊤ ≤ u ⁻¹ᵁ V)
    (hu' : ⊤ ≤ u ⁻¹ᵁ W) (h : Γ(X, W)) :
    u.appLE V ⊤ hu (X.presheaf.map (homOfLE hVW).op h) = u.appLE W ⊤ hu' h := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

end DualNumberSectionRestriction
end NearbyCycles
end
end
section
open CategoryTheory AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂
namespace TangentVectorAtRationalPoint
open DualNumberSectionRestriction

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem tan_of {A : IntegralModel₂ O K} {V W : A.M.Opens} (hV : IsAffineOpen V) (hVW : V ≤ W) (h : Γ(A.M, W))
    [Algebra Γ(Sp O, ⊤) Γ(A.M, V)]
    (hal : algebraMap Γ(Sp O, ⊤) Γ(A.M, V) = (A.f.appLE ⊤ V le_top).hom)
    (s : Ω[Γ(A.M, V)⁄Γ(Sp O, ⊤)] →ₗ[Γ(A.M, V)] (Ω[Γ(A.M, V)⁄Γ(Sp O, ⊤)] →₀ Γ(A.M, V)))
    (j : Ω[Γ(A.M, V)⁄Γ(Sp O, ⊤)]) (x : A.SpecialFibrePoints₂) (hxV : x.pt ∈ V)
    (hne : (x.1.appLE V ⊤ (top_le_k x.1 hxV) ≫ (Scheme.ΓSpecIso _).hom)
      (s (KaehlerDifferential.D _ _ (A.M.presheaf.map (homOfLE hVW).op h)) j) ≠ 0) :
    ∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
      ξ ≫ A.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0 := by
  have hx := top_le_k x.1 hxV
  let φ := (x.1.appLE V ⊤ hx ≫ (Scheme.ΓSpecIso _).hom).hom
  let ψ := TangentVectorSplittingAlgebra.tv s j φ
  have hξV := DualNumberPointSmooth.top_le hV (CommRingCat.ofHom ψ)
  have hξ : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec) ⁻¹ᵁ W := fun y hy => hVW (hξV hy)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, hξ, ?_, ?_, ?_⟩
  · rw [DualNumberPointSmooth.comp_f hV A.f _ hξV, DualNumberPointSmooth.appLE_spec]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [← hal, TangentVectorSplittingAlgebra.tv_algebraMap, hal, TrivSqZeroExt.algebraMap_eq_inl]
    congr 1
    exact ring_f hV A.f x.1 hx (residue O) x.2 r
  · rw [← Category.assoc, ← Spec.map_comp]
    conv_rhs => rw [DualNumberPointSmooth.eq_spec hV x.1 hx]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    exact TangentVectorSplittingAlgebra.fst_tv_apply s j φ b
  · intro h0
    have e1 := appLE_res (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec) hVW hξV hξ h
    have e2 := DualNumberPointSmooth.appLE_spec hV (CommRingCat.ofHom ψ)
    have e3 : ψ (A.M.presheaf.map (homOfLE hVW).op h) = 0 := by
      have e5 := congrArg (fun m => m.hom (A.M.presheaf.map (homOfLE hVW).op h)) e2
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e5
      rw [← e5]
      erw [e1, h0]
      exact map_zero _
    apply hne
    have e4 := congrArg TrivSqZeroExt.snd e3
    rw [TangentVectorSplittingAlgebra.snd_tv_apply] at e4
    exact e4

end TangentVectorAtRationalPoint

theorem trOpen (l : ℕ) : TrOpen l := by
  intro O K _ _ _ _ _ _ _ A n Y _ W h x₀ hx₀Y hx₀W hx₀b htan
  obtain ⟨ξ₀, hξ₀, hξf, hξx, hξh⟩ := htan
  obtain ⟨_, ⟨V, hVa, rfl⟩, hxV, hVWY⟩ := A.M.isBasis_affineOpens.exists_subset_of_mem_open
    (show x₀.pt ∈ ((W ⊓ Y : A.M.Opens) : Set A.M) from ⟨hx₀W, hx₀Y⟩) (W ⊓ Y).2
  have hVW : V ≤ W := fun y hy => (hVWY hy).1
  have hVY : V ≤ Y := fun y hy => (hVWY hy).2
  have hV : IsAffineOpen V := hVa
  have : Smooth (Y.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
  have hsm := DualNumberPointSmooth.smooth_appLE A.f Y hV hVY
  let _ : Algebra Γ(Sp O, ⊤) Γ(A.M, V) := (A.f.appLE ⊤ V le_top).hom.toAlgebra
  have hal : algebraMap Γ(Sp O, ⊤) Γ(A.M, V) = (A.f.appLE ⊤ V le_top).hom := rfl
  have : Algebra.Smooth Γ(Sp O, ⊤) Γ(A.M, V) := hsm
  obtain ⟨s, hs⟩ := Module.projective_def'.mp
    (inferInstance : Module.Projective Γ(A.M, V) Ω[Γ(A.M, V)⁄Γ(Sp O, ⊤)])
  have hx₀ := DualNumberSectionRestriction.top_le_k x₀.1 hxV
  have hξV := DualNumberSectionRestriction.top_le_d ξ₀ hξx hxV
  have h2 : ∀ r : Γ(Sp O, ⊤), ((ξ₀.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom)
      (algebraMap Γ(Sp O, ⊤) Γ(A.M, V) r)).snd = 0 := by
    intro r
    have e := DualNumberSectionRestriction.ring_f hV A.f ξ₀ hξV _ hξf ((Scheme.ΓSpecIso _).hom r)
    have e' : (Scheme.ΓSpecIso (CommRingCat.of O)).inv ((Scheme.ΓSpecIso (CommRingCat.of O)).hom r) = r := by
      simp
    rw [e'] at e
    rw [hal, e, RingHom.comp_apply, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
  have hh : ((ξ₀.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom) (A.M.presheaf.map (homOfLE hVW).op h)).snd ≠ 0 := by
    intro h0
    have hfst : ((ξ₀.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom) (A.M.presheaf.map (homOfLE hVW).op h)).fst = 0 := by
      rw [DualNumberSectionRestriction.ring_fst hV ξ₀ hξV x₀.1 hx₀ hξx]
      by_contra hne
      apply hx₀b
      have hb := (DualNumberSectionRestriction.mem_basicOpen_iff_eval_ne_zero₂ hV x₀.1 hx₀ _).2 hne
      rw [Scheme.basicOpen_res] at hb
      exact hb.2
    have hz := TrivSqZeroExt.ext (x := (ξ₀.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom)
      (A.M.presheaf.map (homOfLE hVW).op h)) (y := 0) hfst h0
    apply hξh
    rw [← DualNumberSectionRestriction.appLE_res ξ₀ hVW hξV hξ₀ h]
    rw [CommRingCat.comp_apply] at hz
    exact (map_eq_zero_iff _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective).1 hz
  obtain ⟨j, hj⟩ := TangentVectorSplittingAlgebra.exists_ne s hs (x₀.1.appLE V ⊤ hx₀ ≫ (Scheme.ΓSpecIso _).hom).hom
    (ξ₀.appLE V ⊤ hξV ≫ (Scheme.ΓSpecIso _).hom).hom (DualNumberSectionRestriction.ring_fst hV ξ₀ hξV x₀.1 hx₀ hξx) h2 _ hh
  refine ⟨⨆ i, A.M.basicOpen (s (KaehlerDifferential.D _ _ (A.M.presheaf.map (homOfLE hVW).op h)) i),
    (TopologicalSpace.Opens.mem_iSup).2 ⟨j, (DualNumberSectionRestriction.mem_basicOpen_iff_eval_ne_zero₂ hV x₀.1 hx₀ _).2 hj⟩,
    iSup_le fun i => (A.M.basicOpen_le _).trans hVW, ?_⟩
  intro x _ hxW' _
  obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).1 hxW'
  have hxV' : x.pt ∈ V := A.M.basicOpen_le _ hi
  exact TangentVectorAtRationalPoint.tan_of hV hVW h hal s i x hxV' ((DualNumberSectionRestriction.mem_basicOpen_iff_eval_ne_zero₂ hV x.1 (DualNumberSectionRestriction.top_le_k x.1 hxV') _).1 hi)

end NearbyCycles
end
end
section
open CategoryTheory AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂

theorem divNbhd (l : ℕ) : DivNbhd l := by
  intro O K _ _ _ _ _ hl hlp A n Y Z _ hdv _ _ x hxY hxZ
  obtain ⟨W, h, hxW, hiff, htan⟩ := hdv x hxY hxZ
  have hxb : x.pt ∉ A.M.basicOpen h := (hiff x hxW).1 hxZ
  obtain ⟨W', hxW', hW'W, htr⟩ := trOpen l O K hl hlp A n Y W h x hxY hxW hxb htan
  refine ⟨W' ⊓ Y, ⟨hxW', hxY⟩, inf_le_right, fun V hV => ?_⟩
  have hVW : V ≤ W := (hV.trans inf_le_left).trans hW'W
  refine ⟨A.M.presheaf.map (homOfLE hVW).op h, fun x' hx' => ?_, fun x' hx' hx'Z => ?_⟩
  · rw [Scheme.basicOpen_res, hiff x' (hVW hx')]
    exact ⟨fun hn hm => hn hm.2, fun hn hm => hn ⟨hx', hm⟩⟩
  · have hx'V : x'.pt ∈ W' ∧ x'.pt ∈ Y := hV hx'
    obtain ⟨ξ, hξ, hf, hfst, hne⟩ := htr x' hx'V.2 hx'V.1 ((hiff x' (hVW hx')).1 hx'Z)
    have hξV := DualNumberSectionRestriction.top_le_d ξ hfst hx'
    refine ⟨ξ, hξV, hf, hfst, ?_⟩
    rw [DualNumberSectionRestriction.appLE_res ξ hVW hξV hξ h]
    exact hne

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Topology
noncomputable section
namespace NearbyCycles
namespace SectionsCoverFibreBound
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ]

theorem exists_sections_cover_of_finite_locallyClosed {G' : SmallScheme₂} (q : G' ⟶ Sp κ) [LocallyOfFiniteType q] (T : Set G') (hT : T.Finite)
    (hlc : IsLocallyClosed T) :
    ∃ S : Finset {w : Sp κ ⟶ G' // w ≫ q = 𝟙 _}, ∀ y ∈ T, ∃ w ∈ S, w.1 (closedPoint κ) = y := by
  have hJ : JacobsonSpace G' := LocallyOfFiniteType.jacobsonSpace q
  have hcl : ∀ y ∈ T, IsClosed ({y} : Set G') := by
    intro y hy
    let W := T ∩ closure {y}
    have hW : IsLocallyClosed W := hlc.inter isClosed_closure.isLocallyClosed
    have hWf : (W ∩ closedPoints G').Finite := (hT.subset Set.inter_subset_left).subset Set.inter_subset_left
    have hWc : IsClosed (W ∩ closedPoints G') := by
      rw [← Set.biUnion_of_singleton (W ∩ closedPoints G')]
      exact hWf.isClosed_biUnion fun z hz => hz.2
    have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure hW
    rw [hWc.closure_eq] at h1
    have hyW : y ∈ closure W := subset_closure ⟨hy, subset_closure rfl⟩
    rw [← h1] at hyW
    exact hyW.2
  classical
  refine ⟨hT.toFinset.attach.image fun y =>
    ⟨pointOfClosedPoint q y.1 (hcl y.1 (hT.mem_toFinset.1 y.2)), pointOfClosedPoint_comp _ _ _⟩, ?_⟩
  intro y hy
  refine ⟨_, Finset.mem_image.2 ⟨⟨y, hT.mem_toFinset.2 hy⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  exact pointOfClosedPoint_apply _ _ _ _

theorem fibre_le {X G : SmallScheme₂} [IsQuasiCompactSeparated X] (fX : X ⟶ Sp κ) (p : G ⟶ X) [LocallyOfFiniteType p] [IsSeparated p]
    (hp : UniversalPushforwardBaseChange Λ p) {JG : D Λ G} (a : ℤ) [JG.IsLE 0] [JG.IsGE a] {P : D Λ X} (φ : DerivedArrowOver p 0 JG P) (hφ : φ.IsPush)
    (E : Set G) (hE : IsLocallyClosed E) (hv : VanOn JG Eᶜ) (x : Sp κ ⟶ X) (hx : x ≫ fX = 𝟙 _)
    (hfin : (E ∩ p ⁻¹' {x (closedPoint κ)}).Finite) : ((derivedEtalePullback Λ x).obj P).IsLE 0 := by
  have : IsQuasiCompactSeparated (Sp κ) := ⟨inferInstance, inferInstance⟩
  have sq : IsPullback (pullback.fst p x) (pullback.snd p x) p x := IsPullback.of_hasPullback p x
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) (DerivedArrowOver.cartesianArrow x P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hbc' : BCAlong Λ p x := hp p (𝟙 G) (𝟙 X) (IsPullback.of_horiz_isIso ⟨by simp⟩) x
  have hφ' : φ'.IsPush := hbc' φ' φ _ _ hbc ⟨a, inferInstance⟩ hφ
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id _ _ hx
  have hinj : Function.Injective (pullback.fst p x) :=
    (pullback.fst p x).isClosedEmbedding.injective
  let T : Set (pullback p x : SmallScheme₂) := {g | pullback.fst p x g ∈ E}
  have hTf : T.Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨hg, ?_⟩
    have e := congrArg (fun h : pullback p x ⟶ X => h g) pullback.condition
    simp only [Scheme.Hom.comp_apply] at e
    show p (pullback.fst p x g) = x (closedPoint κ)
    rw [e, Subsingleton.elim (pullback.snd p x g) (closedPoint κ)]
  have hTl : IsLocallyClosed T := hE.preimage (pullback.fst p x).continuous
  obtain ⟨S, hS⟩ := exists_sections_cover_of_finite_locallyClosed (pullback.snd p x) T hTf hTl
  have hJ' := finSupp Λ κ (pullback p x) (pullback.snd p x) ((derivedEtalePullback Λ (pullback.fst p x)).obj JG) _ φ' S a 0 hφ'
    (fun y hy => by
      have hyT : y.pt ∉ T := fun h => by
        obtain ⟨w, hw, e⟩ := hS _ h
        exact hy w hw e.symm
      have hz := hv (y.map (pullback.fst p x)) hyT
      exact hz.of_iso (PullbackDegreeBounds.pbIso y.x (pullback.fst p x) _ rfl JG))
    (fun w _ => ⟨PullbackDegreeBounds.isGE_pull w.1 a (PullbackDegreeBounds.isGE_pull _ a inferInstance),
      PullbackDegreeBounds.isLE_pull w.1 0 (PullbackDegreeBounds.isLE_pull _ 0 inferInstance)⟩)
  exact hJ'.2.1

end SectionsCoverFibreBound
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Topology
noncomputable section
namespace NearbyCycles
namespace ExtensionByZeroVanishingFinite
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem vanOn_extensionByZero₂ {Γs Gs : SmallScheme₂} (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (T : Set Γs) {QΓ : D Λ Γs} (hv : VanOn QΓ Tᶜ)
    {QG : D Λ Gs} (eQ : DerivedArrowOver jΓs 0 QΓ QG) (he : eQ.IsExt0) : VanOn QG (jΓs.base '' T)ᶜ := by
  intro y hy
  by_cases hr : y.pt ∈ Set.range jΓs
  · obtain ⟨z, hz⟩ := hr
    have hyr : Set.range y.x ⊆ Set.range jΓs := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (closedPoint y.Ω)]
      exact ⟨z, hz⟩
    let y' := IsOpenImmersion.lift jΓs y.x hyr
    have hy' : y' ≫ jΓs = y.x := IsOpenImmersion.lift_fac jΓs y.x hyr
    have hpt : y' (closedPoint y.Ω) = z := by
      apply jΓs.isOpenEmbedding.injective
      rw [hz]
      show (y' ≫ jΓs) (closedPoint y.Ω) = y.pt
      rw [hy']
      rfl
    have hz0 : IsZero ((derivedEtalePullback Λ y').obj QΓ) := hv ⟨y.Ω, y'⟩ fun h => hy ⟨z, hpt ▸ h, hz⟩
    have hc : ((DerivedArrowOver.cartesianArrow y' QΓ).comp eQ (y' ≫ jΓs) 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he.1 _ _
    have := cpt_isZero_of_isCartesianOfDegree hc hz0
    rwa [hy'] at this
  · exact he.2 y hr

theorem fin_E (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (Z : Set A.M) (V V' : A.M.Opens) (hV : V ≤ s.Y)
    (hV' : V' ≤ s.Y) (L : LocalCompactificationData (Λ := Λ) A γ V V') {Xs Gs Γs : SmallScheme₂} (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
    (sqs : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (ig : Gs ⟶ L.G) (p₂s : Gs ⟶ Xs) (sq₂ : IsPullback ig p₂s L.p₂ is)
    (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (sqΓ : IsPullback iΓ jΓs L.jΓ ig)
    (hcl : ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) →
      {t : (pullback γ.c₂ (x ≫ s.Y.ι) : SmallScheme₂) |
        γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) t) ∈ Z ∩ (s.Y : Set A.M)}.Finite)
    (x : Sp (ResidueField O) ⟶ Xs) (hx : x ≫ fs = 𝟙 _) :
    (jΓs.base '' (iΓ.base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z))) ∩
      p₂s ⁻¹' {x (closedPoint (ResidueField O))}).Finite := by
  classical
  have := L.oj
  let Zp : Set Γs := iΓ.base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z))
  let xp := x (closedPoint (ResidueField O))
  let Zx : Set Γs := {z | z ∈ Zp ∧ p₂s (jΓs z) = xp}
  suffices h : Zx.Finite by
    refine (h.image jΓs.base).subset ?_
    rintro _ ⟨⟨z, hz, rfl⟩, h2⟩
    exact ⟨z, ⟨hz, h2⟩, rfl⟩
  rcases Zx.eq_empty_or_nonempty with h | ⟨z₀, -, hz₀⟩
  · rw [h]; exact Set.finite_empty
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion is := MorphismProperty.of_isPullback sqs.flip inferInstance
  have : IsClosedImmersion ig := MorphismProperty.of_isPullback sq₂.flip inferInstance
  have : IsClosedImmersion iΓ := MorphismProperty.of_isPullback sqΓ.flip inferInstance
  have e : jΓs ≫ p₂s ≫ is = iΓ ≫ L.q₂ ≫ L.j := by
    rw [← sq₂.w, ← Category.assoc, ← sqΓ.w, Category.assoc, L.h₂]
  have key : ∀ z : Γs, is (p₂s (jΓs z)) = L.j (L.q₂ (iΓ z)) := fun z => by
    have := congrArg (fun h : Γs ⟶ L.X => h z) e
    simpa only [Scheme.Hom.comp_apply] using this
  have hrange : Set.range (x ≫ is) ⊆ Set.range L.j := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q (closedPoint _)]
    refine ⟨L.q₂ (iΓ z₀), (key z₀).symm.trans ?_⟩
    rw [hz₀]
    rfl
  let x'' := IsOpenImmersion.lift L.j (x ≫ is) hrange
  have hx'' : x'' ≫ L.j = x ≫ is := IsOpenImmersion.lift_fac L.j (x ≫ is) hrange
  let x' := x'' ≫ A.M.homOfLE hV
  have hx'ι : x' ≫ s.Y.ι = x'' ≫ V.ι := by simp [x']
  have hcond : x' ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [← Category.assoc, hx'ι, Category.assoc, ← L.hj, ← Category.assoc, hx'', Category.assoc, sqs.w,
      ← Category.assoc, hx, Category.id_comp]
  have hF := hcl x' hcond
  let g : Γs → γ.C.M := fun z => (γ.Γo V' V).ι (iΓ z)
  have hg : Function.Injective g :=
    (γ.Γo V' V).ι.isOpenEmbedding.injective.comp iΓ.isClosedEmbedding.injective
  refine ((hF.image (pullback.fst γ.c₂ (x' ≫ s.Y.ι)).base).preimage hg.injOn).subset ?_
  rintro z ⟨hzZ, hzx⟩
  have hq : L.q₂ (iΓ z) = x'' (closedPoint (ResidueField O)) := by
    apply L.j.isOpenEmbedding.injective
    rw [← key, hzx]
    show (x ≫ is) (closedPoint (ResidueField O)) = (x'' ≫ L.j) (closedPoint (ResidueField O))
    rw [hx'']
  have hc2 : γ.c₂ (g z) = (x' ≫ s.Y.ι) (closedPoint (ResidueField O)) := by
    have h1 := congrArg (fun h : (γ.Γo V' V).toScheme ⟶ A.M => h (iΓ z)) L.hq₂
    simp only [Scheme.Hom.comp_apply] at h1
    rw [hx'ι]
    show γ.c₂ ((γ.Γo V' V).ι (iΓ z)) = V.ι (x'' (closedPoint (ResidueField O)))
    rw [← h1, hq]
  obtain ⟨t, ht1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := γ.c₂) (g := x' ≫ s.Y.ι) (g z) _ hc2
  refine ⟨t, ⟨?_, ?_⟩, ht1⟩
  · rw [ht1]; exact hzZ
  · rw [ht1]
    have h1 := congrArg (fun h : (γ.Γo V' V).toScheme ⟶ A.M => h (iΓ z)) L.hq₁
    simp only [Scheme.Hom.comp_apply] at h1
    show γ.c₁ ((γ.Γo V' V).ι (iΓ z)) ∈ (s.Y : Set A.M)
    rw [← h1]
    have hm := Set.mem_range_self (f := V'.ι) (L.q₁ (iΓ z))
    rw [Scheme.Opens.range_ι] at hm
    exact hV' hm

end ExtensionByZeroVanishingFinite
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TransportNaturality
variable {Λ : Type} [CommRing Λ]
theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)
end TransportNaturality
open TransportNaturality in
theorem TransportNaturality.trNatY (Λ : Type) [CommRing Λ] (hP : PieceCalculus Λ) {X Y Z : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X}
    (hLe : s'.TruncationPieceLeOver g s) {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K' K) (hbK' : Bdd K') (hbK : Bdd K) (y : Z ⟶ Y)
    (yg : Z ⟶ X) (hyg : y ≫ g = yg) (hy : Set.range y.base ⊆ s'.Y) (hyg' : Set.range yg.base ⊆ s.Y) {N : D Λ Z}
    (β : DerivedArrowOver y 0 N K') (e : DerivedArrowOver y 0 N (s'.ob K')) (he : FibreTransportAtPoint.TrAt Λ s' y β e) :
    FibreTransportAtPoint.TrAt Λ s yg (β.comp φ yg 0 hyg) (e.comp (TruncationPiece.lo s' s φ) yg 0 hyg) := by
  obtain ⟨v'', hv'', a', c', ha', hc', hac'⟩ := he
  subst ha' hc'
  let Fc : X.Opens := ⟨s.Fᶜ, s.cF.isOpen_compl⟩
  let U : Y.Opens := s'.Y ⊓ g ⁻¹ᵁ Fc
  have hUle : U ≤ s'.Y := inf_le_left
  have hUY : U ≤ g ⁻¹ᵁ s.Y := fun p hp => ((hLe p).2 hp.1 hp.2).1
  set vU : U.toScheme ⟶ s'.Y.toScheme := Y.homOfLE hUle with hvUd
  set j : U.toScheme ⟶ Y := vU ≫ s'.Y.ι with hj
  have hvU : j = U.ι := Scheme.homOfLE_ι _ _
  set πY : U.toScheme ⟶ s.Y.toScheme := g.resLE s.Y U hUY with hπYd
  have hπY : πY ≫ s.Y.ι = j ≫ g := by rw [hπYd, hvU, Scheme.Hom.resLE_comp_ι]
  have hT : (s'.t.pre j).ClosedPairMapsTo (πY ≫ s.Y.ι) s.t := by
    have key : ∀ u : U.toScheme, g (j u) ∈ s.Y ∧ (j u ∈ s'.t.T → g (j u) ∈ s.t.T) ∧
        (j u ∈ s'.t.T' → g (j u) ∈ s.t.T') := by
      intro u
      have hu : j u ∈ (U : Set Y) := by
        have hm : U.ι u ∈ Set.range U.ι.base := ⟨u, rfl⟩
        rw [Scheme.Opens.range_ι] at hm
        rw [hvU]; exact hm
      exact (hLe (j u)).2 hu.1 hu.2
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · show (πY ≫ s.Y.ι) u ∈ s.t.T
      rw [hπY]; exact (key u).2.1 hu
    · show (πY ≫ s.Y.ι) u ∈ s.t.T'
      rw [hπY]; exact (key u).2.2 hu
  have hyU : Set.range y.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h1 : g (y z) ∈ (s.Y : Set X) := by
      have h2 := hyg' ⟨z, rfl⟩
      rw [← hyg] at h2; exact h2
    exact ⟨hy ⟨z, rfl⟩, fun hF => Set.disjoint_left.1 s.dj hF h1⟩
  obtain ⟨yU, hyUd⟩ : ∃ yU : Z ⟶ U.toScheme, yU ≫ U.ι = y := ⟨_, IsOpenImmersion.lift_fac _ _ hyU⟩
  have hyj : yU ≫ j = y := by rw [hvU, hyUd]
  have hv''U : yU ≫ vU = v'' := by rw [← cancel_mono s'.Y.ι, Category.assoc, hv'']; exact hyj
  subst hv''U
  have hLo : TruncationPiece.IsLo φ (TruncationPiece.lo s' s φ) := (hP.isLo φ hLe hbK' hbK _).2 rfl
  obtain ⟨a'', ha''⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')).bij vU j rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj K'))).2
      (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K'))
  obtain ⟨a₀, ha₀⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij πY (πY ≫ s.Y.ι) rfl 0 0 (by omega)
    (LocalisedObject (s'.t.pre j) ((derivedEtalePullback Λ j).obj K'))).2
      (lo hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm))
  simp only at ha'' ha₀
  have key := hLo vU πY hπY hT a'' a₀ ha'' ha₀
  obtain ⟨ψ₂, h21, h22⟩ := lo_spec (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K')
  have hψ₂ : ψ₂.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.cartesianArrow j K') (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).hρ
    (lc s'.t K').hρ (DerivedArrowOver.cart_isCartesianOfDegree _ _) h21
  obtain ⟨ψ₁, h11, h12⟩ := lo_spec hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm)
  obtain ⟨c'', hc''⟩ := (hψ₂.bij yU y hyj 0 0 (by omega) N).2 c'
  simp only at hc''
  subst hc''
  have hv : (yU ≫ πY) ≫ s.Y.ι = yg := by rw [Category.assoc, hπY, ← Category.assoc, hyj, hyg]
  have hx2 : yU ≫ (πY ≫ s.Y.ι) = yg := by rw [← Category.assoc]; exact hv
  have hF' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)).comp a'' (yU ≫ vU) 0
      rfl = a' := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t K')).bij (yU ≫ vU) y hv'' 0 0 (by omega) N).1
    simp only
    erw [assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a''
        (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) rfl rfl hv'' hyj, ha'',
      assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι
        (lo (s' := s'.t.pre j) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow j K')) (Category.comp_id yU)
        (Category.id_comp j) hyj hyj, h22,
      ← assoc0 c'' ψ₂ (lc s'.t K').ι hyj (Category.comp_id j) (Category.comp_id y) hyj, hac']
  refine ⟨yU ≫ πY, hv, (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)).comp a₀
    (yU ≫ πY) 0 rfl, c''.comp ψ₁ yg 0 hx2, ?_, ?_, ?_⟩
  · refine (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a₀
        (s.res K) rfl rfl hv hx2).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => (q.comp (s'.res K') y 0 hv'').comp (TruncationPiece.lo s' s φ) yg 0 hyg) hF')
    exact (congrArg (fun q => DerivedArrowOver.comp (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _))
      q yg 0 hx2) key.symm).trans
      ((assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _))
        (a''.comp (s'.res K') j 0 rfl) (TruncationPiece.lo s' s φ) hyj hπY.symm hyg hx2).symm.trans
      (congrArg (fun q => DerivedArrowOver.comp q (TruncationPiece.lo s' s φ) yg 0 hyg)
        (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a'' (s'.res K') rfl rfl
          hv'' hyj).symm))
  · have hB' : (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ρ yU 0 (Category.comp_id _)).comp
        (DerivedArrowOver.cartesianArrow j K') y 0 hyj = (c''.comp ψ₂ y 0 hyj).comp (lc s'.t K').ρ y 0 := by
      rw [assoc0 c'' _ _ (Category.comp_id yU) (Category.id_comp j) hyj hyj, ← h21,
        ← assoc0 c'' ψ₂ _ hyj (Category.comp_id j) (Category.comp_id y) hyj]
    rw [assoc0 c'' ψ₁ _ hx2 (Category.comp_id _) (Category.comp_id _) hx2, h11,
      ← assoc0 c'' _ _ (Category.comp_id yU) (Category.id_comp _) hx2 hx2,
      ← assoc0 _ (DerivedArrowOver.cartesianArrow j K') φ hyj hπY.symm hyg hx2, hB']
  · refine (assoc0 (c''.comp (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι yU 0 (Category.comp_id _)) a₀
      (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl rfl hv hx2).trans ?_
    erw [ha₀]
    refine (assoc0 c'' (lc (s'.t.pre j) ((derivedEtalePullback Λ j).obj K')).ι
      (lo hT ((DerivedArrowOver.cartesianArrow j K').comp φ (πY ≫ s.Y.ι) 0 hπY.symm)) (Category.comp_id yU) (Category.id_comp _) hx2
      hx2).trans ?_
    rw [h12]
    exact (assoc0 c'' ψ₁ (lc s.t K).ι hx2 (Category.comp_id _) (Category.comp_id _) hx2).symm

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointwiseLocalisationCartesian
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)

theorem isCartesianOfDegree_of_points₂ {K P : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 P K)
    (H : ∀ x : GPt X, ((DerivedArrowOver.cartesianArrow x.x P).comp φ x.x 0).IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small φ fun x _ => ?_
  have key : ∀ (fg : Sp x.Ω ⟶ X) (hfg : x.x ≫ 𝟙 X = fg),
      ((DerivedArrowOver.cartesianArrow x.x P).comp φ fg 0 hfg (by norm_num)).IsCartesianOfDegree := by
    intro fg hfg
    obtain rfl : x.x = fg := by simpa using hfg
    exact H x
  exact key _ rfl

theorem loc_iota (s : TruncationPiece X) (hT : s.t.T' = ∅) (K : D Λ X) : (lc (Λ := Λ) s.t K).ι.IsCartesianOfDegree :=
  isCartesianOfDegree_of_points₂ _ fun x => (lc (Λ := Λ) s.t K).hι.2 x (by rw [hT]; exact Set.notMem_empty _)

theorem isPw_pw_of_eq_empty (hP : PieceCalculus Λ) (s : TruncationPiece X) (hT : s.t.T' = ∅) {K : D Λ X} (hK : Bdd K) :
    IsClosedRestriction Λ s K (pw Λ s K) := by
  obtain ⟨r, hr⟩ := ((hP.res s hK).bij (𝟙 _) s.Y.ι (Category.id_comp _) 0 0 (add_zero 0) _).2
    (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K))
  obtain ⟨c, hc⟩ := ((loc_iota s hT K).bij s.Y.ι s.Y.ι (Category.comp_id _) 0 0 (add_zero 0) _).2
    (r.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) s.Y.ι 0)
  exact Classical.epsilon_spec (p := IsClosedRestriction Λ s K) ⟨_, r, c, hr, hc, rfl⟩

theorem trAt_of_isPw {s : TruncationPiece X} {K : D Λ X} {ϖ : DerivedArrowOver s.Y.ι 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob K)) K} (h : IsClosedRestriction Λ s K ϖ) :
    FibreTransportAtPoint.TrAt Λ s s.Y.ι ϖ (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob K)) := by
  obtain ⟨r, c, h1, h2, h3⟩ := h
  exact ⟨𝟙 _, Category.id_comp _, r, c, h1, h3, h2.symm⟩

theorem trAt_pre {X Z W : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} {N : D Λ Z} {β : DerivedArrowOver x 0 N K}
    {e : DerivedArrowOver x 0 N (s.ob K)} (he : FibreTransportAtPoint.TrAt Λ s x β e) (z : W ⟶ Z) {N' : D Λ W} (ζ : DerivedArrowOver z 0 N' N) (zx : W ⟶ X)
    (h : z ≫ x = zx) : FibreTransportAtPoint.TrAt Λ s zx (ζ.comp β zx 0 h) (ζ.comp e zx 0 h) := by
  obtain ⟨v, hv, a, c, ha, hc, hac⟩ := he
  have hv' : (z ≫ v) ≫ s.Y.ι = zx := by rw [Category.assoc, hv, h]
  refine ⟨z ≫ v, hv', ζ.comp a (z ≫ v) 0 rfl, ζ.comp c zx 0 h, ?_, ?_, ?_⟩
  · rw [assoc0 ζ a (s.res K) rfl hv hv' h, ha]
  · rw [assoc0 ζ c (lc s.t K).ρ h (Category.comp_id x) (Category.comp_id zx) h, hc]
  · exact (assoc0 ζ a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl hv hv' h).trans
      ((congrArg (fun q => DerivedArrowOver.comp ζ q zx 0 h) hac).trans
        (assoc0 ζ c (lc s.t K).ι h (Category.comp_id x) (Category.comp_id zx) h).symm)

theorem beta_uniq (hP : PieceCalculus Λ) {Z : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} (hK : Bdd K) (hT : s.t.T' = ∅)
    {N : D Λ Z} {β₁ β₂ : DerivedArrowOver x 0 N K} {e : DerivedArrowOver x 0 N (s.ob K)} (h₁ : FibreTransportAtPoint.TrAt Λ s x β₁ e)
    (h₂ : FibreTransportAtPoint.TrAt Λ s x β₂ e) : β₁ = β₂ := by
  obtain ⟨v₁, hv₁, a₁, c₁, ha₁, hc₁, hac₁⟩ := h₁
  obtain ⟨v₂, hv₂, a₂, c₂, ha₂, hc₂, hac₂⟩ := h₂
  have hv : v₂ = v₁ := by rw [← cancel_mono s.Y.ι, hv₁, hv₂]
  subst hv
  have haa : a₁ = a₂ := by
    have key := ((hP.res s hK).bij v₂ x hv₁ 0 0 (add_zero 0) N).1
    exact key (ha₁.trans ha₂.symm)
  subst haa
  have hcc : c₁ = c₂ := by
    have key := ((loc_iota s hT K).bij x x (Category.comp_id _) 0 0 (add_zero 0) N).1
    exact key (hac₁.symm.trans hac₂)
  subst hcc
  rw [← hc₁, ← hc₂]

end PointwiseLocalisationCartesian
open PointwiseLocalisationCartesian in
theorem PointwiseLocalisationCartesian.pieceRestrictionNaturality_holds (Λ : Type) [CommRing Λ] : PieceRestrictionNaturality Λ := by
  intro hP X Y g s' s hT'' hT' hLe K' K φ hbK' hbK gY yg hgY hyg a ha
  have h1 := trAt_of_isPw (isPw_pw_of_eq_empty hP s' hT'' hbK')
  have hr1 : Set.range s'.Y.ι.base ⊆ s'.Y := by rw [Scheme.Opens.range_ι]
  have hr2 : Set.range yg.base ⊆ s.Y := by
    rintro _ ⟨z, rfl⟩
    have hm : s.Y.ι (gY z) ∈ Set.range s.Y.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at hm
    rw [← hgY]; exact hm
  have h2 := TransportNaturality.trNatY Λ hP hLe φ hbK' hbK s'.Y.ι yg hyg hr1 hr2 _ _ h1
  have h3 := trAt_pre (trAt_of_isPw (isPw_pw_of_eq_empty hP s hT' hbK)) gY a yg hgY
  rw [ha] at h3
  exact beta_uniq hP hbK hT' h3 h2
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceRestrictionPushforward
variable {Λ : Type} [CommRing Λ]
theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)
end PieceRestrictionPushforward
open IntegralModel₂ MiddleDegreeVanishing PieceRestrictionPushforward in
theorem PieceRestrictionPushforward.pwPush (Λ : Type) [CommRing Λ] (l : ℕ) (hLo : PieceRestrictionNaturality Λ) : PieceRestrictionPush Λ l := by
  intro hM hP O K _ _ _ _ _ hl hL A γ n s _ hPB hst hA J hJ σ σ' H
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hL).1 γ.C).2.2.1⟩
  have hc₂ : UniversalPushforwardBaseChange Λ γ.c₂ := WeightedCorrespondence.properBaseChange_leg₂ γ hPB
  have hX : Bdd ((s.pre γ.c₂).ob (γ.C.Ψ Λ)) := by obtain ⟨a, ha⟩ := hΨC; exact ⟨a, (hP.bdd _ a ha).1⟩
  have hpush : (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).IsPush := hP.push s _ hc₂ hΨC (derivedPushArrow_push _ hΨC)
  have hν : (PushforwardPieceComparison.pushforwardPieceComparison₂ Λ γ s).IsPush :=
    DerivedArrowOver.IsPush.of_comp _ _ (by rw [PushforwardPieceComparison.pushforwardPieceComparison₂_spec γ s hX]; exact hpush) (derivedPushArrow_push _ hX)
  have hm := PushforwardPieceComparison.pushforwardPieceComparisonReverse_spec γ s hν
  have hT' : s.t.T' = ∅ := by rw [hst]; rfl
  have hT'' : (s.pre γ.c₂).t.T' = ∅ := by
    show γ.c₂.base ⁻¹' s.t.T' = ∅
    rw [hT']; rfl
  have sq : IsPullback (s.pre γ.c₂).Y.ι (γ.c₂ ∣_ s.Y) γ.c₂ s.Y.ι := (isPullback_morphismRestrict γ.c₂ s.Y).flip
  obtain ⟨φT, hbcT⟩ := exists_isBC sq (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)))
    (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (γ.PP Λ)))
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hTp : φT.IsPush := (baseChangeAlong_etale γ.c₂ s.Y.ι) φT _ _ _ hbcT hX hpush
  have hLe2 : (s.pre γ.c₂).TruncationPieceLeOver γ.c₂ s := fun _ => ⟨fun h => h, fun hy _ => ⟨hy, fun h => h, fun h => h⟩⟩
  have hLo' := hLo hP hT'' hT' hLe2 (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) hΨC ((derivedPushArrow_push γ.c₂ hΨC).bdd hΨC) (γ.c₂ ∣_ s.Y) _ sq.w.symm rfl φT hbcT.w
  have K1 : (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).comp ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) γ.c₂ 0 (Category.comp_id _) = σ.comp (derivedPushArrow γ.c₂ J) γ.c₂ 0 := by
    rw [← PushforwardPieceComparison.pushforwardPieceComparison₂_spec γ s hX,
      assoc0 (derivedPushArrow γ.c₂ ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) (PushforwardPieceComparison.pushforwardPieceComparison₂ Λ γ s) ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) (Category.comp_id _) (Category.id_comp _)
        (Category.comp_id _) (Category.comp_id _),
      ← assoc0 (PushforwardPieceComparison.pushforwardPieceComparison₂ Λ γ s) (PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s) (chosenDerivedPushMap γ.c₂ σ) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _), hm.1, DerivedArrowOver.id_comp, PushforwardActionBijective.pushforwardMap_spec γ.c₂ hX σ]
  have eL := (assoc0 φT (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (γ.PP Λ))) ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) sq.w.symm (Category.comp_id _) (Category.comp_id _) sq.w.symm).symm.trans
    ((congrArg (fun q => DerivedArrowOver.comp q ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) ((s.pre γ.c₂).Y.ι ≫ γ.c₂) 0 (Category.comp_id _)) hbcT.w).trans
    ((assoc0 (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))) ((PushforwardPieceComparison.pushforwardPieceComparisonReverse Λ γ s).comp (chosenDerivedPushMap γ.c₂ σ) (𝟙 _) 0) rfl (Category.comp_id _) (Category.comp_id _) rfl).trans
    ((congrArg (fun q => DerivedArrowOver.comp (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) q ((s.pre γ.c₂).Y.ι ≫ γ.c₂) 0 rfl) K1).trans
    ((assoc0 (DerivedArrowOver.cartesianArrow (s.pre γ.c₂).Y.ι ((s.pre γ.c₂).ob (γ.C.Ψ Λ))) σ (derivedPushArrow γ.c₂ J) (Category.comp_id _) (Category.id_comp _) rfl rfl).symm.trans
    ((congrArg (fun q => DerivedArrowOver.comp q (derivedPushArrow γ.c₂ J) ((s.pre γ.c₂).Y.ι ≫ γ.c₂) 0 rfl) H).trans
    ((assoc0 (pw Λ (s.pre γ.c₂) (γ.C.Ψ Λ)) σ' (derivedPushArrow γ.c₂ J) (Category.comp_id _) (Category.id_comp _) rfl rfl).trans
    (congrArg (fun q => DerivedArrowOver.comp (pw Λ (s.pre γ.c₂) (γ.C.Ψ Λ)) q ((s.pre γ.c₂).Y.ι ≫ γ.c₂) 0 rfl) (PushforwardActionBijective.pushforwardMap_spec γ.c₂ hΨC σ').symm)))))))
  have eR := (assoc0 φT (pw Λ s (γ.PP Λ)) (chosenDerivedPushMap γ.c₂ σ') sq.w.symm (Category.comp_id _) (Category.comp_id _) sq.w.symm).symm.trans
    ((congrArg (fun q => DerivedArrowOver.comp q (chosenDerivedPushMap γ.c₂ σ') ((s.pre γ.c₂).Y.ι ≫ γ.c₂) 0 (Category.comp_id _)) hLo').trans
    (assoc0 (pw Λ (s.pre γ.c₂) (γ.C.Ψ Λ)) (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) (chosenDerivedPushMap γ.c₂ σ') rfl (Category.comp_id _) (Category.comp_id _) rfl))
  apply (hTp.bij s.Y.ι ((s.pre γ.c₂).Y.ι ≫ γ.c₂) sq.w.symm 0 0 (add_zero 0) _).1
  exact eL.trans eR.symm
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialFibreClosedImmersion
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {Z : Set A.M} {V V' : A.M.Opens} {L : LocalCompactificationData (Λ := Λ) A γ V V'} {k : ℕ} [Coef Λ l k]

theorem isClosedImmersion_jse (S : SpecialFibreData Λ l A γ Z L k) : IsClosedImmersion S.jse := by
  have h0 : IsClosedImmersion (specMapOfRingHom₂ (residue O)) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have h1 : IsClosedImmersion S.is := MorphismProperty.of_isPullback (P := @IsClosedImmersion) S.sqs.flip h0
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) S.specialOpenSquare.flip h1

theorem mem_range_jse (S : SpecialFibreData Λ l A γ Z L k) (u : V.toScheme) (hu : V.ι.base u ∈ A.sp) :
    u ∈ Set.range S.jse.base := by
  obtain ⟨q, hq⟩ := GenericPartReduction.structureMap_mem_range_residue A (V.ι.base u) hu
  have e1 : L.f.base (L.j.base u) = (specMapOfRingHom₂ (residue O)).base q := by
    have e := congrArg (fun f : V.toScheme ⟶ Sp O => f.base u) L.hj
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at e
    rw [e, hq]
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := L.f) (g := specMapOfRingHom₂ (residue O)) _ q e1
  set c := S.sqs.isoPullback.inv.base w with hcd
  have hc : S.is.base c = L.j.base u := by
    have e : (S.sqs.isoPullback.inv ≫ S.is) w = pullback.fst L.f (specMapOfRingHom₂ (residue O)) w :=
      congrArg (fun f : pullback L.f (specMapOfRingHom₂ (residue O)) ⟶ L.X => f w) S.sqs.isoPullback_inv_fst
    exact e.trans hw1
  obtain ⟨w', hw1', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := L.j) (g := S.is) u c hc.symm
  refine ⟨S.specialOpenSquare.isoPullback.inv.base w', ?_⟩
  have e : (S.specialOpenSquare.isoPullback.inv ≫ S.jse) w' = pullback.fst L.j S.is w' :=
    congrArg (fun f : pullback L.j S.is ⟶ V.toScheme => f w') S.specialOpenSquare.isoPullback_inv_fst
  exact e.trans hw1'

end SpecialFibreClosedImmersion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialFibrePurity
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def SpecialFibreThomClassFactorisation : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k),
  ∀ (ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme)),
    IsRes (s.Y.ι.base ⁻¹' A.sp) ω →
  ∀ (y' : S.Vs' ⟶ s.Y.toScheme), y' ≫ s.Y.ι = S.specialOpenToSecondOpen ≫ V'.ι →
  ∀ ⦃Q' : D Λ S.Vs'⦄ (ρ' : DerivedArrowOver (𝟙 S.Vs') 0 Q' (done Λ S.Vs')) (hρ' : IsRes (SectionZeroSet S.t') ρ')
    {ζ' : Γ(S.Vs', ⊤)} (hζ' : Prim (l ^ k) ζ'),
  ∀ ⦃M'' : D Λ S.Vs'⦄ (σ' : DerivedArrowOver y' 0 M'' ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))), σ'.IsCartesianOfDegree →
  ∀ (ωs' : DerivedArrowOver (𝟙 S.Vs') 0 M'' (done Λ S.Vs')), ωs'.comp (DerivedArrowOver.u y') y' 0 = σ'.comp ω y' 0 →
  ∃ c : DerivedArrowOver (y' ≫ s.Y.ι) (-2) Q' N,
    σ'.comp ((DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ι s.Y.ι 0) (y' ≫ s.Y.ι) 0 =
      ωs'.comp ((kummerGysinArrow (l ^ k) hζ' S.t' hρ').comp c (y' ≫ s.Y.ι) 0) (y' ≫ s.Y.ι) 0
end SpecialFibrePurity
open IntegralModel₂ MiddleDegreeVanishing in
theorem SpecialFibrePurity.vsPur (Λ : Type) [CommRing Λ] (l : ℕ) (hPN : ConcentratedInDegreeTwo Λ l) : SpecialFibrePurity.SpecialFibreThomClassFactorisation Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hU V V' hV hV' hVa hV'a L S ω hω y' hy' Q' ρ' hρ' ζ' hζ'
    M'' σ' hσ' ωs' hωs'
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  obtain ⟨hge, hle⟩ := hPN k O K hl hL A γ n s Z hY ι hU
  have hMge : ((derivedEtalePullback Λ y').obj ((derivedEtalePullback Λ s.Y.ι).obj N)).IsGE 2 := by have := hge; infer_instance
  have hMle : ((derivedEtalePullback Λ y').obj ((derivedEtalePullback Λ s.Y.ι).obj N)).IsLE 2 := by have := hle; infer_instance
  have hχ : ((DerivedArrowOver.cartesianArrow y' ((derivedEtalePullback Λ s.Y.ι).obj N)).comp (DerivedArrowOver.cartesianArrow s.Y.ι N) (y' ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (add_zero 0)
  have hvan : VanOn ((derivedEtalePullback Λ y').obj ((derivedEtalePullback Λ s.Y.ι).obj N)) (SectionZeroSet S.t')ᶜ := by
    have h1 := VanOn.pull hχ hU.2.1
    intro x hx
    apply h1 x
    intro hmem
    apply hx
    have e := congrArg (fun f : S.Vs' ⟶ A.M => f.base x.pt) hy'
    refine (S.zt' x.pt).2 ?_
    have h2 : (y' ≫ s.Y.ι).base x.pt ∈ Z := hmem.1
    rw [e] at h2
    exact h2
  have hsm0' : SmoothOfRelativeDimension S.n (L.j' ≫ L.f') := by rw [L.hj']; exact S.sm'
  have hsm : SmoothOfRelativeDimension S.n (S.js' ≫ S.fs') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange S.n).of_isPullback (S.secondSpecialOpenSquare.paste_vert S.sqs') hsm0'
  have hqs : IsQuasiCompactSeparated S.Vs' := by
    have : IsAffine V'.toScheme := hV'a
    have : IsAffineHom S.is' := MorphismProperty.of_isPullback S.sqs'.flip inferInstance
    have : IsAffineHom S.specialOpenToSecondOpen := MorphismProperty.of_isPullback S.secondSpecialOpenSquare.flip inferInstance
    have : IsAffine S.Vs' := isAffine_of_isAffineHom S.specialOpenToSecondOpen
    exact IsQuasiCompactSeparated.of_isAffine
  have hlk : ((l : ℕ) : ResidueField O) ≠ 0 := by
    have h := hl.map (residue O)
    simpa using h.ne_zero
  have hbij := smoothDivisorPurity_holds Λ l k (ResidueField O) hlk S.n (S.js' ≫ S.fs') S.t' S.dt' hζ' ρ' hρ'
    ((derivedEtalePullback Λ y').obj ((derivedEtalePullback Λ s.Y.ι).obj N)) 2 2 hMge hMle hvan (-2)
  have : Smooth (S.js' ≫ S.fs') := SmoothOfRelativeDimension.smooth S.n _
  have : LocallyOfFiniteType (S.js' ≫ S.fs') := inferInstance
  have hωc : ωs'.IsCartesianOfDegree := by
    apply DerivedArrowOver.isCartesianOfDegree_of_closed (S.js' ≫ S.fs') ωs'
    intro x hx
    have hx' : (x ≫ y' ≫ s.Y.ι) ≫ A.f = specMapOfRingHom₂ (residue O) := by
      simp only [Category.assoc] at hx ⊢
      rw [reassoc_of% hy', ← L.hj', reassoc_of% S.secondSpecialOpenSquare.w, S.sqs'.w, reassoc_of% hx]
    have hpt := ModelValuativeCriterion.residuePoint_mem_specialFibre hL (A := A) ⟨x ≫ y' ≫ s.Y.ι, hx'⟩
    have c1 := hω.2 ⟨ResidueField O, x ≫ y'⟩ hpt
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.u y') (fg := x ≫ y') (by simp) (add_zero 0) ?_ (DerivedArrowOver.cst_isCartesianOfDegree _)
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x M'') ωs' (DerivedArrowOver.u y') rfl (Category.id_comp y') (by simp)
      (add_zero 0) (add_zero 0) (add_zero 0), hωs',
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x M'') σ' ω rfl (Category.comp_id y') (Category.comp_id _)
      (add_zero 0) (add_zero 0) (add_zero 0)]
    exact (res_comp_iff c1 _).1 ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hσ' rfl (add_zero 0))
  obtain ⟨ωi, hωi⟩ := (hωc.bij (𝟙 _) (𝟙 _) (Category.id_comp _) 0 0 (add_zero 0) (done Λ S.Vs')).2 (DerivedArrowOver.id _)
  simp only at hωi
  have hωi2 : ωs'.comp ωi (𝟙 _) 0 = DerivedArrowOver.id M'' := by
    apply (hωc.bij (𝟙 _) (𝟙 _) (Category.id_comp _) 0 0 (add_zero 0) M'').1
    simp only
    rw [DerivedArrowOver.comp_assoc ωs' ωi ωs' (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (add_zero 0) (add_zero 0), hωi, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  obtain ⟨α, hα⟩ := (hχ.bij (𝟙 S.Vs') (y' ≫ s.Y.ι) (Category.id_comp _) 0 0 (add_zero 0) M'').2
    (σ'.comp ((DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ι s.Y.ι 0) (y' ≫ s.Y.ι) 0)
  simp only at hα
  obtain ⟨c₀, hc₀⟩ := hbij.2 (ωi.comp α (𝟙 _) (2 + -2) (Category.id_comp _) (by norm_num))
  simp only at hc₀
  refine ⟨c₀.comp ((DerivedArrowOver.cartesianArrow y' ((derivedEtalePullback Λ s.Y.ι).obj N)).comp (DerivedArrowOver.cartesianArrow s.Y.ι N) (y' ≫ s.Y.ι) 0) (y' ≫ s.Y.ι) (-2)
    (Category.id_comp _) (by norm_num), ?_⟩
  rw [← hα, ← DerivedArrowOver.comp_assoc (kummerGysinArrow (l ^ k) hζ' S.t' hρ') c₀ _ (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (by norm_num : (2 : ℤ) + -2 = 2 + -2) (by norm_num) (by norm_num), hc₀,
    ← DerivedArrowOver.comp_assoc ωs' (ωi.comp α (𝟙 _) (2 + -2) (Category.id_comp _) (by norm_num)) _ (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _) (by norm_num : (0 : ℤ) + (2 + -2) = 0) (by norm_num) (by norm_num),
    ← DerivedArrowOver.comp_assoc ωs' ωi α (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
      (by norm_num) (by norm_num), hωi2, DerivedArrowOver.id_comp]
end NearbyCycles
end
end
