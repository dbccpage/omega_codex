import Gln.Results.Clauses.GaloisRepresentations.Covers.DualTransport
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.EigenformFamilies
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusEigenvalues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

noncomputable section
namespace MainClauses.ArithmeticGeometry.CoverRepresentations
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)

variable {D : Datum} {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ}

variable (K) in
theorem exists_model : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* K) :=
  have e := (IsAlgClosed.lift : K →ₐ[ℚ] Qb).equivFieldRange.toRingEquiv
  ⟨_, .of_ringEquiv _ _ e, ⟨e.symm⟩⟩

omit [NumberField k] [NumberField K] in
theorem ae {p : RamanujanSelberg.Pl k → Prop} : (∀ᶠ v in cofinite, p (plE σ v)) ↔ ∀ᶠ v in cofinite, p v :=
  ⟨fun h => ((plE σ).symm.injective.tendsto_cofinite.eventually h).mono fun v x => (plE σ).apply_symm_apply v ▸ x, (plE σ).injective.tendsto_cofinite.eventually⟩

theorem unr_model {ε : k →+* Qb} {R : D.Z → Mat n} {v a} (h : D.Unr (ε.comp σ.symm.toRingHom) R v a) : D.Unr ε R (plE σ v) a := by
  rintro p x s m c ⟨w, w', d⟩
  have e : Ideal.absNorm (plE σ v).asIdeal = Ideal.absNorm v.asIdeal := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ) (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective _).symm).toEquiv
  exact h p x s m c ⟨fun a => ((AutomorphicRepresentationsGL.over_placeTransport σ v).symm a).trans (w _), fun a => w' _, e ▸ d⟩

theorem exists_forms (B : Base D) (r : Rep D k n) : ∃ (s : ℕ) (g : Fin s → RamanujanSelberg.Form K) (b : RamanujanSelberg.Pl K → Fin s → Multiset ℂ),
    ∀ᶠ v in cofinite, (∀ i, RamanujanSelberg.Sat v (g i).φ (b v i)) ∧ D.Unr (inc k) (mat r) (plE σ v) (∑ i, b v i) := by
  have i := isRep_mat r B
  have m (z) (h : D.H ((inc k).comp σ.symm.toRingHom) z) : D.H (inc k) z := fun a => by simpa using h (σ a)
  obtain ⟨Y, u, -, h⟩ := (B.laws K _).aut n _ ⟨i.one, fun g h s t => i.mul g h (m g s) (m h t), fun g s => i.unitary g (m g s), i.cont.mono m⟩
  refine ⟨Y.r, Y.f, fun v => Classical.epsilon fun b => (∀ i, RamanujanSelberg.Sat v (Y.f i).φ (b i)) ∧ D.Unr (inc k) (mat r) (plE σ v) (∑ i, b i), h.mono ?_⟩
  rintro v ⟨_, ⟨b, s, rfl⟩, x⟩
  exact Classical.epsilon_spec (p := fun b : Fin Y.r → Multiset ℂ => (∀ i, RamanujanSelberg.Sat v (Y.f i).φ (b i)) ∧ D.Unr (inc k) (mat r) (plE σ v) (∑ i, b i)) ⟨b, s, by simpa [u _] using unr_model σ x⟩

end MainClauses.ArithmeticGeometry.CoverRepresentations
