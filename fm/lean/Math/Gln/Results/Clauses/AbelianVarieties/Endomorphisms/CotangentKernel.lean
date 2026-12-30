import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj IsLocalRing

namespace KernelCotangentSpace

variable {k : Type} [Field k]

theorem exists_derivation (R : Type) [IsAlgClosed k] [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] :
    ∃ (r : R →ₐ[k] k) (δ : R →ₗ[k] (Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → k)),
      Function.Surjective δ ∧ ∀ x y, δ (x * y) = r x • δ y + r y • δ x := by
  have hfin : Module.Finite k (ResidueField R) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k R (ResidueField R)).toLinearMap residue_surjective
  have hb : Function.Bijective (algebraMap k (ResidueField R)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] ResidueField R := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  let r : R →ₐ[k] k := (e.symm : ResidueField R →ₐ[k] k).comp (IsScalarTower.toAlgHom k R (ResidueField R))
  have hr : ∀ x, residue R (algebraMap k R (r x)) = residue R x := fun x => e.apply_symm_apply (residue R x)
  have hm : ∀ x, x - algebraMap k R (r x) ∈ maximalIdeal R := fun x => by
    rw [← residue_eq_zero_iff, map_sub, hr, sub_self]
  have hr0 : ∀ x ∈ maximalIdeal R, r x = 0 := fun x hx => by
    have : residue R x = 0 := (residue_eq_zero_iff _).2 hx
    change e.symm (residue R x) = 0
    rw [this, map_zero]
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  let b := (Module.finBasis (ResidueField R) (CotangentSpace R)).equivFun
  let d : R → CotangentSpace R := fun x => (maximalIdeal R).toCotangent ⟨_, hm x⟩
  have hsm : ∀ (c : k) (v : CotangentSpace R) i, e.symm (b (algebraMap k R c • v) i) = c * e.symm (b v i) := fun c v i => by
    rw [← algebraMap_smul (ResidueField R) (algebraMap k R c) v, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1
    exact e.symm_apply_apply c
  have hadd : ∀ x y, d (x + y) = d x + d y := fun x y => by
    simp only [d, ← map_add]
    congr 1
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  have hmul : ∀ x y, d (x * y) = algebraMap k R (r x) • d y + algebraMap k R (r y) • d x := fun x y => by
    simp only [d, ← map_smul, ← map_add]
    rw [Ideal.toCotangent_eq, pow_two]
    convert Ideal.mul_mem_mul (hm x) (hm y) using 1
    simp only [map_mul, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    ring
  have hc : ∀ c : k, d (algebraMap k R c) = 0 := fun c => by
    simp only [d]
    rw [Ideal.toCotangent_eq_zero]
    simp
  refine ⟨r, ⟨⟨fun x i => e.symm (b (d x) i), fun x y => ?_⟩, fun c x => ?_⟩, fun w => ?_, fun x y => ?_⟩
  · ext i
    rw [hadd, map_add, Pi.add_apply, map_add, Pi.add_apply]
  · ext i
    simp only [Algebra.smul_def c x, hmul, hc, smul_zero, add_zero, hsm, AlgHom.commutes, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Algebra.algebraMap_self]
  · obtain ⟨x, hx⟩ := (maximalIdeal R).toCotangent_surjective (b.symm fun i => e (w i))
    refine ⟨x, ?_⟩
    have : d x = b.symm fun i => e (w i) := by
      rw [← hx]
      simp only [d]
      congr 1
      ext
      simp [hr0 x x.2]
    ext i
    simp [this]
  · ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hmul, map_add, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]

def specMap {S S' : Type} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S'] (a : S →ₐ[k] S') : specAlongRingHom (algebraMap k S') ⟶ specAlongRingHom (algebraMap k S) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (a : S →+* S'))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, a.comp_algebraMap])

theorem specMap_one {S S' : Type} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S'] (a : S →ₐ[k] S') (X : Over (Spec (.of k))) [GrpObj X] :
    Spec.map (CommRingCat.ofHom (a : S →+* S')) ≫ (1 : specAlongRingHom (algebraMap k S) ⟶ X).left = (1 : specAlongRingHom (algebraMap k S') ⟶ X).left :=
  congrArg (·.left) (MonObj.comp_one (M := X) (specMap a))

def dual {S : Type} (a b : S) : DualNumber S := (a, b)
@[simp] theorem fst_dual {S : Type} (a b : S) : (dual a b).fst = a := rfl
@[simp] theorem snd_dual {S : Type} (a b : S) : (dual a b).snd = b := rfl

def dualMap {S S' : Type} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S'] (a : S →ₐ[k] S') (c : S') : DualNumber S →ₐ[k] DualNumber S' where
  toFun z := dual (a z.fst) (c * a z.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  commutes' x := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem i_zero {X : Over (Spec (.of k))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module k Ω] (𝔇 : LieData X Ω) (S : Type) [CommRing S] [Algebra k S] : 𝔇.i S 0 = 1 := by
  obtain ⟨l, hl⟩ := (𝔇.range S 1).2 (specMap_one (TrivSqZeroExt.fstHom k S S) X)
  have h := 𝔇.natural S S (dualMap (AlgHom.id k S) 0 : DualNumber S →ₐ[k] DualNumber S) (AlgHom.id k S) 0 (fun _ => ⟨rfl, rfl⟩) l 0 (fun _ => by simp)
  rw [hl, specMap_one] at h
  exact Over.OverMorphism.ext h

def tangent {R : Type} [CommRing R] [Algebra k R] {n : ℕ} (r : R →ₐ[k] k) (δ : R →ₗ[k] (Fin n → k)) (h : ∀ x y, δ (x * y) = r x • δ y + r y • δ x) :
    R →ₐ[k] DualNumber (TrivSqZeroExt k (Fin n → k)) :=
  have h1 : δ 1 = 0 := by simpa using h 1 1
  { toFun x := dual (TrivSqZeroExt.inl (r x)) (TrivSqZeroExt.inr (δ x))
    map_one' := by ext <;> simp [h1]
    map_mul' x y := by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · rw [DualNumber.snd_mul]
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [h]
    map_zero' := by ext <;> simp
    map_add' x y := by ext <;> simp
    commutes' c := by
      have : δ (algebraMap k R c) = 0 := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [TrivSqZeroExt.algebraMap_eq_inl']
      · simp [TrivSqZeroExt.algebraMap_eq_inl', this] }

section points
variable {X : Over (Spec (.of k))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module k Ω] (𝔇 : LieData X Ω) {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [CommRing S'] [Algebra k S'] (y : specAlongRingHom (algebraMap k R) ⟶ X) (φ : R →ₐ[k] DualNumber S)

theorem exists_lie (r : R →ₐ[k] k) (hr : ∀ x, (φ x).fst = algebraMap k S (r x))
    (h0 : Spec.map (CommRingCat.ofHom (r : R →+* k)) ≫ y.left = (1 : specAlongRingHom (algebraMap k k) ⟶ X).left) : ∃ l, 𝔇.i S l = specMap φ ≫ y := by
  refine (𝔇.range S (specMap φ ≫ y)).2 ?_
  have e : ((TrivSqZeroExt.fstHom k S S).toRingHom.comp (φ : R →+* DualNumber S)) = (Algebra.ofId k S : k →+* S).comp (r : R →+* k) := RingHom.ext hr
  change _ ≫ Spec.map (CommRingCat.ofHom (φ : R →+* DualNumber S)) ≫ y.left = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h0]
  exact specMap_one (Algebra.ofId k S) X

theorem eq_of_mono [Mono y.left] (l : Ω →ₗ[k] S) (hl : 𝔇.i S l = specMap φ ≫ y) (a a' : S →ₐ[k] S') (h : ∀ w, a (l w) = a' (l w)) (x : R) : a (φ x).snd = a' (φ x).snd := by
  have h₁ := 𝔇.natural S S' (dualMap a 1 : DualNumber S →ₐ[k] DualNumber S') a 1 (fun _ => ⟨rfl, rfl⟩) l (a.toLinearMap ∘ₗ l) (fun w => by simp)
  have h₂ := 𝔇.natural S S' (dualMap a' 1 : DualNumber S →ₐ[k] DualNumber S') a' 1 (fun _ => ⟨rfl, rfl⟩) l (a.toLinearMap ∘ₗ l) (fun w => by simp [h])
  rw [h₁, hl] at h₂
  change _ ≫ Spec.map (CommRingCat.ofHom (φ : R →+* DualNumber S)) ≫ y.left = _ ≫ Spec.map (CommRingCat.ofHom (φ : R →+* DualNumber S)) ≫ y.left at h₂
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h₂
  have h₃ := congrArg (fun t => (t.hom x : DualNumber S').snd) h₂
  change 1 * a (φ x).snd = 1 * a' (φ x).snd at h₃
  simpa using h₃
end points

end KernelCotangentSpace

open KernelCotangentSpace in
theorem cotangent_kernel : St_cotangent_kernel := by
  intro k R _ _ _ _ _ _ B g 𝔇 β D y hD hy hβ h0
  obtain ⟨r, δ, hδ, hmul⟩ := exists_derivation (k := k) R
  generalize Module.finrank (ResidueField R) (CotangentSpace R) = n at δ hδ hmul ⊢
  let S := TrivSqZeroExt k (Fin n → k)
  let φ : R →ₐ[k] DualNumber S := tangent r δ hmul
  obtain ⟨l, hl⟩ := exists_lie 𝔇 y φ r (fun _ => rfl) (h0 r)
  have hld : l ∘ₗ Matrix.toLin' D = 0 := 𝔇.inj S (by
    rw [hD S l, hl, Category.assoc, hβ, i_zero]
    exact MonObj.comp_one _)
  let lam : (Fin g → k) →ₗ[k] (Fin n → k) := TrivSqZeroExt.sndHom k (Fin n → k) ∘ₗ l
  have key : ∀ f : (Fin n → k) →ₗ[k] k, f ∘ₗ lam = 0 → f = 0 := fun f hf => by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := hδ v
    have h := eq_of_mono 𝔇 y φ l hl (S' := DualNumber k) (TrivSqZeroExt.map f) (TrivSqZeroExt.map 0) (fun w => TrivSqZeroExt.ext
      (by rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_map]) (by rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_map]; exact LinearMap.congr_fun hf w)) x
    have h' := congrArg TrivSqZeroExt.snd h
    rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_map] at h'
    exact h'
  have hsurj : LinearMap.range lam = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    exact hf (key f (LinearMap.range_le_ker_iff.1 hle))
  have hker : LinearMap.range (Matrix.toLin' D) ≤ LinearMap.ker lam :=
    LinearMap.range_le_ker_iff.2 (by rw [LinearMap.comp_assoc, hld, LinearMap.comp_zero])
  have hrk := LinearMap.finrank_range_add_finrank_ker lam
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  have hle : D.rank ≤ Module.finrank k (LinearMap.ker lam) := Submodule.finrank_mono hker
  omega

end MainClauses.AbelianCuspForms
