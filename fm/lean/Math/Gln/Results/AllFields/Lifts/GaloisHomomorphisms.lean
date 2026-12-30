import Gln.Results.AllFields.Lifts.Charts
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicRepresentation (Fam)

theorem nonempty_closure (k : Fld) : Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) := closure_equiv k Qb ⟨inferInstance, .tower_top (K := ℚ) k⟩

theorem isTransport_galOf {k : Fld} {F : Type} [Field F] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (lies : ∀ a : k, J a = algebraMap F _ (σ a))
    (c : Qb ≃ₐ[k] AlgebraicClosure k) : IsTransport σ ((LGroupGaloisRepresentations.gal c).trans (galOf lies)) :=
  ⟨c.symm.toRingEquiv.trans J, fun a => (congrArg J (c.symm.commutes a)).trans (lies a), fun g z =>
    (galOf_apply lies (LGroupGaloisRepresentations.gal c g) (c.symm z)).trans (congrArg (fun y => J (c.symm (g y))) (c.apply_symm_apply z))⟩

theorem good_iff {k : Fld} [NumberField k] {F : Type} [Field F] {σ : k ≃+* F} {θ} (t : IsTransport σ θ) {ℓ m : ℕ} [Fact ℓ.Prime] (ρ : AdicRepresentation F ℓ m) :
    Geometric ρ ∧ IsSemisimple ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom) ∧ IsSemisimple (ρ.comp θ.toMonoidHom) :=
  and_congr ((geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩) (semisimple_iff θ ρ).1.symm

variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

namespace Chart
variable (C : Chart F E n)

section
variable {R : Type} [Field R] (ρ ρ' : LGroupGaloisRepresentations.Admissible R C.k C.K n)
def push : Admissible R F E n :=
  ⟨(C.Ψ R).toMonoidHom.comp (ρ.1.comp C.gal.symm.toMonoidHom), fun g => (congrArg C.gal (ρ.2 (C.gal.symm g))).trans (C.gal.apply_symm_apply g)⟩

theorem push_gal (g) : (C.push ρ).1 (C.gal g) = C.Ψ R (ρ.1 g) := congrArg (fun y => C.Ψ R (ρ.1 y)) (C.gal.symm_apply_apply g)

theorem push_surjective : Function.Surjective (C.push (R := R)) := fun ρ =>
  ⟨⟨(C.Ψ R).symm.toMonoidHom.comp (ρ.1.comp C.gal.toMonoidHom), fun g => (congrArg C.gal.symm (ρ.2 (C.gal g))).trans (C.gal.symm_apply_apply g)⟩,
    Subtype.ext (MonoidHom.ext fun g => ((C.Ψ R).apply_symm_apply _).trans (congrArg ρ.1 (C.gal.apply_symm_apply g)))⟩

theorem conjugate_iff : IsConjugate (C.push ρ).1 (C.push ρ').1 ↔ LGroupGaloisRepresentations.IsConjugate ρ ρ' := by
  refine (C.Ψ R).surjective.exists.trans (exists_congr fun a => and_congr (map_eq_one_iff _ C.gal.injective) (C.gal.surjective.forall.trans (forall_congr' fun g => ?_)))
  rw [C.push_gal, C.push_gal, ← map_inv, ← map_mul, ← map_mul]
  exact (C.Ψ R).injective.eq_iff

theorem continuous_iff [CharZero F] [TopologicalSpace R] : (Continuous fun g => ((C.push ρ).1 g).left) ↔ Continuous fun g => (ρ.1 g).left :=
  ⟨fun c => ((continuous_reindex fun i => C.emb i).comp (c.comp C.continuous_gal)).congr fun g => funext₂ fun i t =>
    (congrArg (fun y : LGroup R F E n => y.left i (C.emb i t)) (C.push_gal ρ g)).trans (C.Ψ_left _ i t),
    fun c => (continuous_reindex fun i => (C.emb i).symm).comp (c.comp C.continuous_gal_symm)⟩
end

variable {ℓ : ℕ} [Fact ℓ.Prime] (c : Qb ≃ₐ[C.k] AlgebraicClosure C.k) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n)

theorem isTransport : IsTransport C.σ ((LGroupGaloisRepresentations.gal c).trans C.gal) := isTransport_galOf C.lies c

theorem toComplex_push (g) : toComplex ι.toRingHom ((C.push ρ).1 (C.gal g)) = C.Φ (LGroupGaloisRepresentations.toComplex ι.toRingHom (ρ.1 g)) := by rw [C.push_gal, C.toComplex_Ψ]

theorem composite_push {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ) :
    (composite r ι (C.push ρ)).comp ((LGroupGaloisRepresentations.gal c).trans C.gal).toMonoidHom = LGroupGaloisRepresentations.composite c ι ρ (r.comp C.Φ.toMonoidHom) :=
  MonoidHom.ext fun g => congrArg (fun y => GeneralLinearGroup.map ι.symm.toRingHom (r y)) (C.toComplex_push ι ρ (LGroupGaloisRepresentations.gal c g))

theorem geometric_iff [CharZero F] : IsGeometricLValued ι (C.push ρ) ↔ LGroupGaloisRepresentations.IsGeometricLGroupGaloisRep c ι ρ := by
  refine ⟨fun h m r' a => ?_, fun h m r a => (good_iff (C.isTransport c) _).2 ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : LGroup ℂ F E n →* _, r.comp C.Φ.toMonoidHom = r' := ⟨r'.comp C.Φ.symm.toMonoidHom, MonoidHom.ext fun a => congrArg r' (C.Φ.symm_apply_apply a)⟩
    rw [← C.composite_push]
    exact (good_iff (C.isTransport c) _).1 (h m r ((C.algebraic_iff r).2 a))
  · rw [C.composite_push]
    exact h m _ ((C.algebraic_iff r).1 a)
end Chart

variable [NumberField F] [∀ i, NumberField (E i)]

variable (n) in
theorem exists_fitted (j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F) : ∃ (C : Chart F E n) (j' : ∀ i, Qb ≃ₐ[C.K i] AlgebraicClosure (C.K i)) (θ : ∀ i, Γ (C.K i) ≃* Γ (E i)),
    (∀ i, IsTransport (C.τ i) (θ i)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n) τ,
      HasEntries j (C.push ρ) τ ↔ LGroupGaloisRepresentations.HasEntries j' ρ fun i => (τ i).comp (θ i).toMonoidHom := by
  obtain ⟨C, fit⟩ := exists_chart n fun i => (j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)
  have j' (i) := (nonempty_closure (C.K i)).some
  let J (i) : Qb ≃+* AlgebraicClosure (E i) := C.J.trans (j i).symm.toRingEquiv
  have hJ (i z) : j i (J i z) = C.J z := (j i).apply_symm_apply _
  have lies (i) (y : C.K i) : J i y = algebraMap (E i) _ (C.τ i y) := (j i).injective ((hJ i y).trans (fit i y).symm)
  refine ⟨C, j', _, fun i => isTransport_galOf (lies i) (j' i), fun ℓ _ ρ τ => forall_congr' fun i =>
    ((LGroupGaloisRepresentations.gal (j' i)).trans (galOf (lies i))).surjective.forall.trans (forall_congr' fun g => C.gal.surjective.forall.trans (forall_congr' fun γ => imp_congr ?_ ?_))⟩
  · refine (J i).surjective.forall.trans (.trans (forall_congr' fun z => ?_) AlgEquiv.ext_iff.symm)
    rw [MulEquiv.trans_apply, galOf_apply, hJ, hJ, C.gal_apply, C.J.injective.eq_iff]
  · rw [C.push_gal, (C.eq_emb_iff i 1 _).1 (fit i), C.Ψ_left]
    rfl

theorem attached_of {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (M : A_models) {C : Chart F E n} {j' : ∀ i, Qb ≃ₐ[C.K i] AlgebraicClosure (C.K i)} {θ : ∀ i, Γ (C.K i) ≃* Γ (E i)}
    (t : ∀ i, IsTransport (C.τ i) (θ i)) {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) C.k C.K n} {τ : ∀ i, AdicRepresentation (E i) ℓ (n i)} {ψ : ∀ i, Fam (E i) (n i)}
    (e : LGroupGaloisRepresentations.HasEntries j' ρ fun i => (τ i).comp (θ i).toMonoidHom) (co : ∀ i, Corresponds rec ι (τ i) (ψ i)) : ∃ A, (∀ i, Has (C.τ i) (ψ i) (A i)) ∧ LGroupGaloisRepresentations.IsAttached j' ι ρ A := by
  choose A h using fun i => ((s_forms inputs a ε rec L _ _ (C.τ i)).isobaric _ (ψ i)).2.1.1 (co i).2.2.1
  exact ⟨A, h, _, e, fun i => ((M a ε rec L (E i) _ _ _ _ _ (h i)).galois ℓ ι _ _ _ (t i)).1 (co i)⟩

theorem st_attached (M : A_models) : St_attached := fun a ε rec L F _ _ s E _ _ _ n ℓ _ j ι ρ ψ ⟨τ, e, co⟩ => by
  obtain ⟨C, j', θ, t, en⟩ := exists_fitted n j
  obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
  obtain ⟨A, h, att⟩ := attached_of L M t ((en ℓ ρ τ).1 e) co
  exact ⟨C, j', ρ, A, h, att, fun g γ q => (C.eq_gal_iff g γ).1 q ▸ C.toComplex_push ι ρ g⟩

end SectionsAndComplements.Close.FunctorialLifts
