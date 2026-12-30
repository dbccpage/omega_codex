import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

set_option autoImplicit false

noncomputable section

namespace SectionsAndComplements.Close.Gb.Fields
variable {K F Ω Ω' : Type} [Field K] [Field F] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra F Ω'] {σ : K ≃+* F} {J : Ω ≃+* Ω'}

def Extends (σ : K ≃+* F) (J : Ω ≃+* Ω') : Prop := ∀ a, J (algebraMap K Ω a) = algebraMap F Ω' (σ a)

theorem Extends.symm (h : Extends σ J) : Extends σ.symm J.symm := fun a => J.injective (by rw [h, J.apply_symm_apply, σ.apply_symm_apply])

def Extends.conj (h : Extends σ J) (g : Gal(Ω/K)) : Gal(Ω'/F) :=
  AlgEquiv.ofRingEquiv (f := (J.symm.trans g.toRingEquiv).trans J) fun a =>
    show J (g (J.symm (algebraMap F Ω' a))) = _ by rw [h.symm a, g.commutes, h, σ.apply_symm_apply]

theorem Extends.groups (h : Extends σ J) : ∃ τ : Gal(Ω/K) ≃* Gal(Ω'/F), ∀ g z, τ g (J z) = J (g z) :=
  ⟨⟨⟨h.conj, h.symm.conj, fun g => AlgEquiv.ext fun z => show J.symm (J (g (J.symm (J z)))) = g z by rw [J.symm_apply_apply, J.symm_apply_apply],
    fun g => AlgEquiv.ext fun z => show J (J.symm (g (J (J.symm z)))) = g z by rw [J.apply_symm_apply, J.apply_symm_apply]⟩,
    fun g g' => AlgEquiv.ext fun z => show J (g (g' (J.symm z))) = J (g (J.symm (J (g' (J.symm z))))) by rw [J.symm_apply_apply]⟩,
    fun g z => show J (g (J.symm (J z))) = J (g z) by rw [J.symm_apply_apply]⟩

theorem Extends.finite (h : Extends σ J) [FiniteDimensional K Ω] : FiniteDimensional F Ω' := Module.Finite.of_equiv_equiv σ J (RingHom.ext fun a => (h a).symm)
theorem Extends.galois (h : Extends σ J) [IsGalois K Ω] : IsGalois F Ω' := IsGalois.of_equiv_equiv (F := K) («E» := Ω) (f := σ) (g := J) (RingHom.ext fun a => (h a).symm)

structure Pair (J : Ω ≃+* Ω') {L : IntermediateField K Ω} {L' : IntermediateField F Ω'} (j : L ≃+* L') (τ : Gal(L/K) ≃* Gal(L'/F)) : Prop where
  val (a) : (j a : Ω') = J a
  act (s a) : τ s (j a) = j (s a)
  finite : FiniteDimensional F L' ↔ FiniteDimensional K L
  galois : IsGalois F L' ↔ IsGalois K L

theorem Extends.pair (h : Extends σ J) {L : IntermediateField K Ω} {L' : IntermediateField F Ω'} (m : ∀ x, J x ∈ L' ↔ x ∈ L) : ∃ (j : L ≃+* L') (τ : _), Pair J j τ := by
  let j : L ≃+* L' := ⟨J.toEquiv.subtypeEquiv fun x => (m x).symm, fun a b => Subtype.ext (map_mul J a.1 b.1), fun a b => Subtype.ext (map_add J a.1 b.1)⟩
  have e : Extends σ j := fun a => Subtype.ext (h a)
  obtain ⟨τ, t⟩ := e.groups
  exact ⟨j, τ, fun _ => rfl, t, ⟨fun _ => e.symm.finite, fun _ => e.finite⟩, fun _ => e.symm.galois, fun _ => e.galois⟩

theorem Extends.preimage (h : Extends σ J) (L' : IntermediateField F Ω') : ∃ L : IntermediateField K Ω, ∀ x, J x ∈ L' ↔ x ∈ L :=
  ⟨(L'.toSubfield.comap J.toRingHom).toIntermediateField fun a => show J (algebraMap K Ω a) ∈ L' from h a ▸ L'.algebraMap_mem _, fun _ => Iff.rfl⟩

theorem Extends.back (h : Extends σ J) (L' : IntermediateField F Ω') : ∃ (L : IntermediateField K Ω) (j : L ≃+* L') (τ : _), Pair J j τ :=
  (h.preimage L').imp fun _ m => h.pair m

theorem Extends.forth (h : Extends σ J) (L : IntermediateField K Ω) : ∃ (L' : IntermediateField F Ω') (j : L ≃+* L') (τ : _), Pair J j τ :=
  (h.symm.preimage L).imp fun _ m => h.pair fun x => by rw [← m, J.symm_apply_apply]

theorem Pair.restricts {L : IntermediateField K Ω} {L' : IntermediateField F Ω'} {j : L ≃+* L'} {τ : Gal(L/K) ≃* Gal(L'/F)} (p : Pair J j τ) {g : Ω → Ω} {g' : Ω' → Ω'}
    (e : ∀ z, g' (J z) = J (g z)) (s) : (∀ a : L', g' a = τ s a) ↔ ∀ a : L, g a = s a :=
  j.surjective.forall.trans (forall_congr' fun a => by rw [p.act, p.val, p.val, e, J.injective.eq_iff])

theorem le_of_fixes [IsGalois K Ω] {L L' : IntermediateField K Ω} (h : ∀ g : Gal(Ω/K), (∀ a : L', g a = a) → ∀ a : L, g a = a) : L ≤ L' := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L', IntermediateField.le_iff_le]
  exact fun g m => h g m

theorem component {A B M : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M] {f : A → M} {i : B → M} (c : Continuous f) (d : Topology.IsInducing i)
    (r : ∀ a, f a ∈ Set.range i) {a a' : A} {b b' : B} (e : f a = i b) (e' : f a' = i b') (m : a' ∈ connectedComponent a) : b' ∈ connectedComponent b := by
  have p : IsPreconnected (i ⁻¹' (f '' connectedComponent a)) := by
    rw [← d.isPreconnected_image, Set.image_preimage_eq_of_subset (by rintro _ ⟨x, -, rfl⟩; exact r x)]
    exact isPreconnected_connectedComponent.image f c.continuousOn
  exact p.subset_connectedComponent ⟨a, mem_connectedComponent, e⟩ ⟨a', m, e'⟩

theorem conjugate {n : ℕ} {Γ Γ' : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace Γ] {S : Set (Matrix.unitaryGroup (Fin n) ℂ)} {X Y : Matrix (Fin n) (Fin n) ℂ} (o : Y * X = 1)
    (s : ∀ y : Γ', y.val ∈ closure S) (r : ∀ u ∈ S, ∃ y : Γ, y.val.val = Y * u.val * X) {a : Γ'} {b : Γ} (e : Y * a.val.val * X = b.val.val) (h : a ∈ connectedComponent 1) : b ∈ connectedComponent 1 := by
  have d : Topology.IsInducing fun y : Γ => y.val.val := Topology.IsInducing.subtypeVal.comp .subtypeVal
  have c : Continuous fun u : Matrix.unitaryGroup (Fin n) ℂ => Y * u.val * X := (continuous_const.mul continuous_subtype_val).mul continuous_const
  have c' : Continuous fun y : Γ' => Y * y.val.val * X := (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
  have l : IsClosed {u : Matrix.unitaryGroup (Fin n) ℂ | ∃ y : Γ, y.val.val = Y * u.val * X} := (isCompact_range d.continuous).isClosed.preimage c
  have w : Y * (1 : Γ').val.val * X = (1 : Γ).val.val := by simp only [OneMemClass.coe_one, mul_one, o]
  exact component (a := 1) (a' := a) (b := 1) (b' := b) c' d (fun y => closure_minimal r l (s y)) w e h

end SectionsAndComplements.Close.Gb.Fields
