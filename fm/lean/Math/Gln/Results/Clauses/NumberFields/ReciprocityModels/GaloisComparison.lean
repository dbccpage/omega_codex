import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.NumberFields.ReciprocityModels.FiniteGroupUnitary
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.GaloisRepresentations
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ} {j : AlgebraicClosure F ≃+* Qb}

instance compactGal : CompactSpace (Gal k) :=
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := inferInstance
  have : FiniteDimensional ℚ k := inferInstance
  isCompact_iff_compactSpace.1 k.fixingSubgroup_isClosed.isCompact

omit [NumberField k] in
theorem level_mem_nhds (N : Fld) [FiniteDimensional ℚ N] : {g : Gal k | (g : GQ) ∈ Gal N} ∈ nhds (1 : Gal k) :=
  (N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (Gal N).one_mem

omit [NumberField k] in
theorem continuous_of_level {M : Type} [MulOneClass M] [TopologicalSpace M] (f : Gal k →* M) (N : Fld) (_ : FiniteDimensional ℚ N)
    (h : ∀ g : Gal k, (g : GQ) ∈ Gal N → f g = 1) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := f x)).congr ?_
  rw [← map_mul_left_nhds_one x]
  exact mem_map.2 (mem_of_superset (level_mem_nhds N) fun g m => ((map_mul f x g).trans (by rw [h g m, mul_one])).symm)

omit [NumberField k] in
theorem continuous_artin {t : Gal k →* LocalLanglandsTheory.Mat n} (h : IsArtin t) : Continuous t ∧ Continuous t.toHomUnits := by
  obtain ⟨-, N, fd, f⟩ := h
  exact ⟨continuous_of_level t N fd f, continuous_of_level _ N fd fun g m => Units.ext (f g m)⟩

section
variable (hj : ∀ a : k, j (algebraMap F _ (σ a)) = a)

def galEquiv : Gal(AlgebraicClosure F/F) ≃* Gal k :=
  (MulEquiv.ofBijective (RamanujanSelberg.AlgebraicClosureModel.Φ j σ.symm (WeilDeligneDictionary.GaloisRepresentationFamily.hh hj)) ⟨fun a b e => Subtype.ext (AlgEquiv.ext fun z => by
    obtain ⟨x, rfl⟩ := j.surjective z
    rw [← RamanujanSelberg.AlgebraicClosureModel.Φ_app j σ.symm (WeilDeligneDictionary.GaloisRepresentationFamily.hh hj), e, RamanujanSelberg.AlgebraicClosureModel.Φ_app]), RamanujanSelberg.AlgebraicClosureModel.Φ_surj _ _ _⟩).symm

omit [NumberField k] in
theorem galEquiv_symm_apply (g : Gal k) (z) : j ((galEquiv hj).symm g z) = g.1 (j z) := RamanujanSelberg.AlgebraicClosureModel.Φ_app j σ.symm (WeilDeligneDictionary.GaloisRepresentationFamily.hh hj) g z

omit [NumberField k] in
theorem galEquiv_apply (g z) : j (g z) = (galEquiv hj g).1 (j z) := by
  rw [← galEquiv_symm_apply hj, MulEquiv.symm_apply_apply]

omit [NumberField k] in
theorem continuous_galEquiv_symm : Continuous (galEquiv hj).symm := RamanujanSelberg.AlgebraicClosureModel.Φ_cont j σ.symm (WeilDeligneDictionary.GaloisRepresentationFamily.hh hj)

theorem continuous_galEquiv : Continuous (galEquiv hj) :=
  have : T2Space Gal(AlgebraicClosure F/F) := krullTopology_t2
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (galEquiv hj).symm.toEquiv) (continuous_galEquiv_symm hj)

omit [NumberField k] in
theorem galM_iff {r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ} {t : Gal k →* LocalLanglandsTheory.Mat n} : WeilDeligneDictionary.IsGaloisRepTransport σ j r t ↔ ∀ g, t (galEquiv hj g) = (r g).val := by
  refine ⟨fun h g => h.2 _ _ (galEquiv_apply hj g), fun h => ⟨hj, fun g g' e => ?_⟩⟩
  obtain rfl : g' = (galEquiv hj).symm g := AlgEquiv.ext fun z => j.injective ((e z).trans (galEquiv_symm_apply hj g z).symm)
  rw [← h, MulEquiv.apply_symm_apply]

include hj

theorem exists_artin (r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) (c : Continuous r) :
    ∃ (a : GL (Fin n) ℂ) (t : Gal k →* LocalLanglandsTheory.Mat n), IsArtin t ∧ WeilDeligneDictionary.IsGaloisRepTransport σ j ((MulAut.conj a).toMonoidHom.comp r) t := by
  let s := r.comp (galEquiv hj).symm.toMonoidHom
  obtain ⟨N, fd, h⟩ := WeilDeligneDictionary.GaloisRepresentationFamily.lev ((Units.coeHom _).comp s) (Units.continuous_val.comp (c.comp (continuous_galEquiv_symm hj)))
  have one (g : Gal k) (m : (g : GQ) ∈ Gal N) : s g = 1 := Units.ext (h g m)
  have : Finite (Gal k ⧸ s.ker) := Subgroup.quotient_finite_of_isOpen _ (s.ker.isOpen_of_mem_nhds (mem_of_superset (level_mem_nhds N) one))
  have : Finite s.range := .of_equiv _ (QuotientGroup.quotientKerEquivRange s).toEquiv
  obtain ⟨a, u⟩ := exists_unitary_conj s.range
  refine ⟨a, (Units.coeHom _).comp ((MulAut.conj a).toMonoidHom.comp s), ⟨fun g => u _ ⟨g, rfl⟩, N, fd, fun g m => ?_⟩, (galM_iff hj).2 fun g => ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, one g m, map_one, map_one]
  · show (MulAut.conj a (r ((galEquiv hj).symm (galEquiv hj g)))).val = _
    rw [MulEquiv.symm_apply_apply]
    rfl

theorem exists_of_artin {t : Gal k →* LocalLanglandsTheory.Mat n} (h : IsArtin t) : ∃ r, WeilDeligneDictionary.IsGaloisRepTransport σ j r t ∧ Continuous r :=
  ⟨t.toHomUnits.comp (galEquiv hj).toMonoidHom, (galM_iff hj).2 fun _ => rfl, (continuous_artin h).2.comp (continuous_galEquiv hj)⟩
end

variable {t : Gal k →* LocalLanglandsTheory.Mat n} {h : IsArtin t} {A : Isob k}

theorem artInf (c : Artin.Corresponds h A) : AdmissibleField.In.IsArtinInfiniteComponent t (family A) := by
  obtain ⟨p, m, s, e⟩ := c.real
  refine ⟨fun w g ⟨φ, a, b⟩ => ?_, c.complex⟩
  have con : Artin.IsConjugation w g := ⟨φ, by
    have re := w.2
    rw [← a] at re ⊢
    exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 re)).symm, b⟩
  have two : g * g = 1 := Subtype.ext (AlgEquiv.ext fun z => φ.injective ((b _).trans ((congrArg conj (b z)).trans (conj_conj _))))
  obtain ⟨i, tr, -⟩ := Artin.involution n (t g) (by rw [← map_mul, two, map_one])
  rw [((s w).2 g con).1, ((s w).2 g con).2] at i tr
  exact ⟨p w, m w, i, tr, e w⟩

theorem gal_of_corresponds (K : AutomorphicRepComparison.AutomorphicHypotheses) {r} {ψ : Fam F n} (g : WeilDeligneDictionary.IsGaloisRepTransport σ j r t) (a : Has σ ψ A) (c : Artin.Corresponds h A) : ψ.Gal r :=
  ⟨fun v => K.df.gal k F σ n r j t v (ψ.fin v) (Artin.atPlace h (plE σ v)) g (continuous_artin h).1 rfl
    (fun _ _ e => congrArg t (Subtype.ext e.symm)) (c.finite _ ▸ a.1 v), K.di.gal k F σ n r j t ψ _ g a (artInf c)⟩

theorem s_galois : St_galois := by
  intro H all k _ F _ _ σ n
  obtain ⟨x, ε, rec, L⟩ := H.xt.1.2.2.1
  have fm := all x ε rec L k F σ
  obtain ⟨j, hj⟩ := WeilDeligneDictionary.GaloisRepresentationFamily.exists_algebraicClosure_equiv_extending₂ σ
  refine ⟨fun r c => ?_, fun t h => ⟨⟨j, exists_of_artin hj h⟩, fun j r ψ A g a => ⟨fun G => ?_, gal_of_corresponds H.auxiliaryHypotheses₂ g a⟩⟩⟩
  · obtain ⟨a, t, e⟩ := exists_artin hj r c
    exact ⟨a, j, t, e⟩
  obtain ⟨⟨B, c, -⟩, p⟩ := (H.artin.2.2.2.1 k).2 n t h
  obtain rfl := (p B c).2.1
  obtain ⟨φ, b⟩ := fm.exist B
  rw [← (fm.unique _ ψ A a).2.2.1 B (((fm.unique _ φ B b).2.1 ψ).2 (CompletedLFunctionTheory.galoisFamilyUniqueness_holds F _ r φ ψ (gal_of_corresponds H.auxiliaryHypotheses₂ g b c) G))]
  exact c

end MainClauses.ArithmeticGeometry.Model
