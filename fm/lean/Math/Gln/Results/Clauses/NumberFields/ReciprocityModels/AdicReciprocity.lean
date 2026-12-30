import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicStatement
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicTransport
import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.BaseChangeInduction
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.FrobeniusEigenvalues
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists

set_option autoImplicit false

open NumberField Filter

namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {θ : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure F/F)}
  {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {ψ : Fam F r} {A : Isob k}

theorem closure_equiv (K L : Type) [Field K] [Field L] [Algebra K L] (_ : IsAlgClosure K L) : Nonempty (L ≃ₐ[K] AlgebraicClosure K) := ⟨IsAlgClosure.equiv K _ _⟩

theorem eventually_equiv {α β : Type} (e : α ≃ β) (P : β → Prop) : (∀ᶠ a in cofinite, P (e a)) ↔ ∀ᶠ b in cofinite, P b :=
  ⟨fun h => (e.symm.injective.tendsto_cofinite.eventually h).mono fun b p => e.apply_symm_apply b ▸ p, e.injective.tendsto_cofinite.eventually⟩

theorem semisimple_iff {G G' E : Type} [Group G] [Group G'] [Field E] {n : ℕ} (e : G ≃* G') (τ : G' →* GL (Fin n) E) :
    (IsSemisimple (τ.comp e.toMonoidHom) ↔ IsSemisimple τ) ∧ (IsIrreducible (τ.comp e.toMonoidHom) ↔ IsIrreducible τ) :=
  have s (W : Submodule E (Fin n → E)) := (e.surjective.forall (p := fun g => ∀ v ∈ W, (τ g).val.mulVec v ∈ W)).symm
  ⟨forall_congr' fun W => imp_congr (s W) (exists_congr fun W' => and_congr_left' (s W')), and_congr_right' (forall_congr' fun W => imp_congr_left (s W))⟩

theorem algebraic_iff (e : Transfer.Embeddings) (h : Has σ ψ A) : Algebraic ψ ↔ IsLAlgebraic A := by
  have w (τ l u) : CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ ↔ (l, u) ∈ BaseChangeAndInduction.pE A (τ.comp σ.toRingHom) := by
    have d := CompletedLFunctionTheory.dA CompletedLFunctionTheory.coord CompletedLFunctionTheory.coordW F τ r (ψ.inf τ)
    have i : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      (ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm
    rw [← atEm_family e]
    by_cases c : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · rw [AdmissibleField.In.atEm, dif_pos c]
      exact (d.1 (i.2 c) _ ((h.2 τ).1 c)).2.2 l u
    · exact (d.2 (mt i.1 c) _ ((h.2 τ).2 c)).2.2 l u
  refine ⟨fun a π m s z hz => ?_, fun a τ l u x => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : F →+* ℂ, τ.comp σ.toRingHom = s := ⟨s.comp σ.symm.toRingHom, RingHom.ext fun x => congrArg s (σ.symm_apply_apply x)⟩
    rw [Inf.inf_eq] at hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    exact a τ b.1 b.2 ((w τ _ _).2 (Multiset.mem_bind.2 ⟨π, m, hb⟩))
  · obtain ⟨π, m, hb⟩ := Multiset.mem_bind.1 ((w τ l u).1 x)
    exact a π m (τ.comp σ.toRingHom) _ (by rw [Inf.inf_eq]; exact Multiset.mem_map.2 ⟨_, hb, rfl⟩)

theorem matching_iff (t : IsTransport σ θ) (h : Has σ ψ A) : Matching ι ρ ψ ↔ Matches ι (ρ.comp θ.toMonoidHom) A := by
  have u := (eventually_equiv (plE σ) _).2 (Transfer.Finite.unr_ae A)
  refine .trans ⟨fun ⟨b, f, e⟩ => ?_, fun m => ⟨fun v => AutomorphicTensorProduct.satI A (plE σ v), CompletedLFunctionTheory.FrobeniusEigenvalues.frob_sat σ h.1 u, m.mono fun v p => (eigenvalues_iff t _ _).2 p.2⟩⟩ (eventually_equiv (plE σ) _)
  filter_upwards [u, CompletedLFunctionTheory.FrobeniusEigenvalues.sat_frob σ h.1 f, e, (eventually_equiv (plE σ) _).2 (LocalLanglandsTheory.Loc.sph_ae compatibilityPrerequisites_holds A)] with v a c d s
  exact ⟨fun π m => ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (s π m), (eigenvalues_iff t _ _).1 ((c.2.symm.trans a.2) ▸ d)⟩

theorem iso_flat {x : LocalCorrespondence.LF} (M : LocalCorrespondence.LocalFieldModel x) (W : LocalCorrespondence.WD x r) {y : Pt} (h : M.pt = y) (U : WeilDeligneRep₂ y.k y.P ℂ r) (s : U.IsFrobeniusSemisimple) (e : h ▸ M.par W = U.par) : U.Iso (h ▸ M.fl W) := by
  subst h
  exact (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj M.pt r _ _).2 s (((WeilDeligneDictionary.flat x M).2 r).1 W).1 e.symm

theorem adic (H : ReciprocityModelsHypotheses) (P : AllForms) {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    AdicReciprocity rec F r ι := by
  have E := H.transfers.2.1
  have geo {k : Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : IsTransport σ θ) {r} (ρ : _ →* GL (Fin r) (PadicAlgCl ℓ)) : Geometric ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom) :=
    (geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := H.models.1 F
  obtain ⟨θ, t⟩ := exists_transport σ
  have p := P a ε rec L k F σ
  have has {n} {ψ : Fam F n} := (p.isobaric n ψ).2.1
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  obtain ⟨i⟩ := closure_equiv k CharactersWithLocalConditions.Qb this
  have S := H.semi.2 k i ℓ ι
  refine ⟨fun ψ I g => ?_, fun ρ g s => ?_, fun ρ ψ ψ' I I' m => ?_, fun ρ ρ' ψ I c s c' s' m => ?_, fun ρ ψ g s I m => ?_,
    fun k _ σ => ⟨exists_transport σ, closure_equiv k CharactersWithLocalConditions.Qb ⟨inferInstance, .tower_top (K := ℚ) k⟩, fun θ ρ ψ A t h => ⟨geo t ρ, algebraic_iff E h, matching_iff t h, fun g s m i => ?_⟩⟩⟩
  · obtain ⟨A, h⟩ := has.1 I
    obtain rfl := (p.unique _ ψ A h).1
    obtain ⟨τ, x, y, z⟩ := S.galois A ((algebraic_iff E h).1 g)
    obtain ⟨ρ, rfl⟩ : ∃ ρ : _ →* _, ρ.comp θ.toMonoidHom = τ := ⟨_, comp_symm (θ := θ.symm)⟩
    exact ⟨ρ, (geo t ρ).2 x, (semisimple_iff θ ρ).1.1 y, (matching_iff t h).2 z⟩
  · obtain ⟨A, -, m⟩ := S.automorphic r _ ((geo t ρ).1 g) ((semisimple_iff θ ρ).1.2 s)
    obtain rfl := S.rank r _ A m
    obtain ⟨ψ, h⟩ := p.exist A
    exact ⟨ψ, has.2 ⟨A, h⟩, (matching_iff t h).2 m⟩
  · obtain ⟨A, h⟩ := has.1 I
    obtain ⟨B, h'⟩ := has.1 I'
    have u := (p.unique r ψ A h).2.1 ψ'
    have m := (matching_iff t h).1 m
    exact ⟨fun m' => u.1 (S.form_unique r _ B A ((matching_iff t h').1 m') m ▸ h'), fun e => (matching_iff t (u.2 e)).2 m⟩
  · obtain ⟨A, h⟩ := has.1 I
    exact (matching_iff t h).trans ((S.representation_unique r _ (ρ'.comp θ.toMonoidHom) A (c.comp t.continuous) ((semisimple_iff θ ρ).1.2 s) (c'.comp t.continuous)
      ((semisimple_iff θ ρ').1.2 s') ((matching_iff t h).1 m)).trans (exists_congr fun T => (θ.surjective.forall (p := fun g => ρ' g = T * ρ g * T⁻¹)).symm))
  · obtain ⟨A, h⟩ := has.1 I
    obtain ⟨x, y, -⟩ := S.compatible r _ A ((geo t ρ).1 g) ((semisimple_iff θ ρ).1.2 s) ((matching_iff t h).1 m)
    exact ⟨(algebraic_iff E h).2 x, (semisimple_iff θ ρ).2.symm.trans (y.trans (p.unique r ψ A h).2.2.2)⟩
  · have S := H.semi.2 k i ℓ ι
    have g := (geo t ρ).1 g
    have s := (semisimple_iff θ ρ).1.2 s
    obtain ⟨-, -, wt, x⟩ := S.compatible r _ A g s ((matching_iff t h).1 m)
    exact ⟨⟨wt, x⟩, fun v V M e o w => iso_flat M _ e _ (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := ptV k (plE σ v)) (S.frobenius r _ g s _ V w) _) ((h.1 v M e o).trans ((x.finite _).2 V w).symm)⟩

end MainClauses.ArithmeticGeometry.Model
