import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanComponents.Main
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalTheorems

set_option autoImplicit false

open NumberField Matrix NumberField.InfinitePlace.Completion
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (lie infinitePlaceEmbedding)
open AutomorphicRepresentation (Rep UnitaryMatrices rt HasExponentRealPart)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open ContinuousLinearMap (adjoint)

namespace Place
section
variable {𝕜 H H' : Type} [RCLike 𝕜] [Group H] [Group H'] {n : ℕ}

def IsMap (j : GL (Fin n) 𝕜 →* H) (j' : GL (Fin n) 𝕜 →* H') (A : Set (H → ℂ)) (B : Set (H' → ℂ)) (T : (H → ℂ) →ₗ[ℂ] H' → ℂ) : Prop :=
  ∀ f ∈ A, T f ∈ B ∧ (∀ κ ∈ UnitaryMatrices n 𝕜, T (rt (j κ) f) = rt (j' κ) (T f)) ∧ ∀ X, T (lie j X f) = lie j' X (T f)

structure Modelled (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) (M : Set (GL (Fin n) 𝕜 → ℂ)) : Prop where
  stable : ∃ P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), M = P ∧ LanglandsQuotient.IsGKSubmodule P
  span : V ≤ Submodule.span ℂ {φ | ∃ T, IsMap (.id _) j M V T ∧ (∀ f ∈ M, T f = 0 → f = 0) ∧ φ ∈ T '' M}
  back : ∀ φ ∈ V, φ ≠ 0 → ∃ B, IsMap j (.id _) V M B ∧ B φ ≠ 0

open Infinity Infinity.Comp in
theorem modelled (pos : 0 < n) {j : GL (Fin n) 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} {R i} (U : Unitarised j V R i) {σ : SymplecticTransfer.URep (GL (Fin n) 𝕜)} (sp : Spans σ j V)
    {P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (gk : LanglandsQuotient.IsGKSubmodule P) (mo : IsModel σ P) : Modelled j V P := by
  have ex : ∀ T, MapTo σ j V T → ∃ S : σ.E →L[ℂ] R.E, (∀ g u, S (σ.ρ g u) = R.ρ g (S u)) ∧ ∀ u ∈ finite σ, S u = i (T u) :=
    fun T hT => s_extend s_bridge s_module 𝕜 n pos σ R _ (weak U hT)
  obtain ⟨A, hA, bij⟩ := mo
  have inj : ∀ f ∈ P, A f = 0 → f = 0 := fun f m z => bij.injOn m P.zero_mem (z.trans (map_zero A).symm)
  refine ⟨⟨P, rfl, gk⟩, sp.trans (Submodule.span_le.2 ?_), fun φ m ne => ?_⟩
  · rintro _ ⟨T, hT, u, hu, rfl⟩
    by_cases z : T u = 0
    · rw [z]
      exact Submodule.zero_mem _
    obtain ⟨f, hf, rfl⟩ := bij.surjOn hu
    obtain ⟨S, S1, S2⟩ := ex T hT
    refine Submodule.subset_span ⟨T ∘ₗ A, fun f hf => ?_, fun g hg o => inj g hg (by_contra fun g0 => z (U.inj _ (hT _ hu).1 ?_)), f, hf, rfl⟩
    · have a := hT _ (hA f hf).1
      exact ⟨a.1, fun k hk => (congrArg T ((hA f hf).2.1 k hk)).trans (a.2.1 k hk), fun X => a.2.2 X _ ((hA f hf).2.2 X)⟩
    · have := LocalHarmonicAnalysis.hom_zero (A := σ) (π := R) (j := MonoidHom.id _) (T := S) S1 g0 (by
        rw [S2 _ (hA g hg).1, show T (A g) = 0 from o, map_zero])
      rw [← S2 _ hu, this, _root_.zero_apply]
  · obtain ⟨T, hT, u, hu, z⟩ := pick U sp m ne
    obtain ⟨S, S1, S2⟩ := ex T hT
    obtain ⟨Q, hQ⟩ := (s_module 𝕜 n pos σ).1.subspace
    have fin : ∀ ψ ∈ V, adjoint S (i ψ) ∈ finite σ := fun ψ hψ => hQ.ge
      ((Submodule.span_le (p := Q.comap ((adjoint S).toLinearMap ∘ₗ i))).2 (by
        rintro _ ⟨T', hT', v, hv, rfl⟩
        obtain ⟨S', S1', S2'⟩ := ex T' hT'
        show adjoint S (i (T' v)) ∈ Q
        rw [← S2' v hv]
        exact hQ.le (finite_map _ (adj_comp S1' S1) hv)) (sp hψ))
    obtain ⟨L, hL⟩ := (A.domRestrict P).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun f z => Subtype.ext (inj f.1 f.2 z))
    have inv (f) (hf : f ∈ P) : (L (A f)).1 = f := congrArg Subtype.val (LinearMap.congr_fun hL ⟨f, hf⟩)
    refine ⟨P.subtype ∘ₗ L ∘ₗ (adjoint S).toLinearMap ∘ₗ i, fun ψ hψ => ⟨Subtype.prop _, fun k hk => ?_, fun X => ?_⟩, fun o => z ?_⟩
    · obtain ⟨f, hf, e⟩ := bij.surjOn (fin ψ hψ)
      show (L (adjoint S (i (rt (j k) ψ)))).1 = rt k (L (adjoint S (i ψ))).1
      rw [U.compact _ hψ k hk, LocalHarmonicAnalysis.adj_tw S _ _ (S1 k), ← e, ← (hA f hf).2.1 k hk, inv f hf, inv _ ((gk f hf).1 k hk)]
    · obtain ⟨f, hf, e⟩ := bij.surjOn (fin ψ hψ)
      show (L (adjoint S (i (lie j X ψ)))).1 = lie (.id _) X (L (adjoint S (i ψ))).1
      rw [← acts_adj U S1 hψ (e ▸ (hA f hf).2.2 X), ← e, inv f hf, inv _ ((gk f hf).2 X)]
    · obtain ⟨f, hf, e⟩ := bij.surjOn (fin φ m)
      have o : (L (adjoint S (i φ))).1 = 0 := o
      rw [← e, inv f hf] at o
      rw [← S2 u hu, ← ContinuousLinearMap.adjoint_inner_left, ← e, o, map_zero, inner_zero_left]
end

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {π : Rep F n}

open Infinity in
theorem of_component {𝕜 : Type} [RCLike 𝕜] {τ : F →+* ℂ} {rc : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop}
    (pos : 0 < n) (L : Local rc) (k : Standard rc) {j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n} {σ R i} (C : Component rc π j σ) (U : Unitarised j π.V R i) :
    (∃ a, π.RecAt τ a) ∧ ∀ a, π.RecAt τ a → HasExponentRealPart a 0 ∧ rc (Modelled j π.V) a := by
  refine ⟨(L.parameter σ).imp fun a h => (C.parameter a).2 ((h a).2 ⟨.refl a⟩), fun a r => ?_⟩
  have p : HasExponentRealPart a 0 := C.tempered a r _ List.mem_cons_self
  have r' := (C.parameter a).1 r
  obtain ⟨M, -, m⟩ := (k.module _ a).1 r'
  obtain ⟨_, _, P, _, rfl, ad, -⟩ := k.data a M m
  exact ⟨p, (k.module _ a).2 ⟨_, modelled pos U ((C.unique σ).2 ⟨.refl .., fun _ _ => rfl⟩)
    (fun f hf => ⟨fun κ h => (ad.gk f hf).2.2.1 κ ((mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm).1 h), (ad.gk f hf).2.2.2⟩) ((L.quotient σ a _ r' m).2 p), m⟩⟩

theorem unitarised (u : AuxiliaryRepCondition π) : AutomorphicRepresentation.AtInf fun _ _ j => ∃ R i, Infinity.Unitarised j π.V R i := fun w =>
  have g := (Infinity.s_global Infinity.s_bridge Infinity.s_module F n π u.1 u.2).2 w
  ⟨fun e => (g.1 e).2.imp fun _ h => h.imp fun _ => And.left, fun e c => (g.2 e c).2.imp fun _ h => h.imp fun _ => And.left⟩

theorem real (u : AuxiliaryRepCondition π) {τ : F →+* ℂ} {w : InfinitePlace F} (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℝ) :
    (∃ a, π.RecAt τ a) ∧ ∀ a, π.RecAt τ a → HasExponentRealPart a 0 ∧ ArchimedeanLanglandsParameter.IsRealParameterOf (Modelled (infinitePlaceEmbedding w e) π.V) a := by
  subst h
  have r : ComplexEmbedding.IsReal τ := InfinitePlace.isReal_mk_iff.1 (InfinitePlace.not_isComplex_iff_isReal.1 fun c => AutomorphicRepComparison.TemperedInfinitePlace.no_R c e)
  obtain ⟨L, -, C⟩ := (Infinity.result F n τ u.1.1).2.1 r
  obtain ⟨σ, C⟩ := C e π u.1 u.2
  obtain ⟨R, i, U⟩ := (unitarised u _).1 e
  exact of_component u.1.1 L ((Infinity.s_standard Infinity.s_bridge F n τ u.1.1).1 r) C U

theorem complex (u : AuxiliaryRepCondition π) {τ : F →+* ℂ} {w : InfinitePlace F} (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℂ) (c : Continuous e)
    (x : ∀ y : F, e (algebraMap F _ y) = τ y) : (∃ a, π.RecAt τ a) ∧ ∀ a, π.RecAt τ a → HasExponentRealPart a 0 ∧ ArchimedeanLanglandsParameter.IsComplexParameterOf (Modelled (infinitePlaceEmbedding w e) π.V) a := by
  subst h
  have r : ¬ ComplexEmbedding.IsReal τ := fun r => AutomorphicRepComparison.TemperedInfinitePlace.no_C (InfinitePlace.isReal_mk_iff.2 r) e
  obtain ⟨L, -, C⟩ := (Infinity.result F n τ u.1.1).2.2 r
  obtain ⟨σ, C⟩ := C e π c x u.1 u.2
  obtain ⟨R, i, U⟩ := (unitarised u _).2 e c
  exact of_component u.1.1 L ((Infinity.s_standard Infinity.s_bridge F n τ u.1.1).2 r) C U

theorem exists_iso (τ : F →+* ℂ) : Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∨
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y :=
  (em (ComplexEmbedding.IsReal τ)).imp (fun r => ⟨ringEquivRealOfIsReal (InfinitePlace.isReal_mk_iff.2 r)⟩) fun r => (Infinity.exists_iso r).exists

theorem pure (u : AuxiliaryRepCondition π) (τ : F →+* ℂ) : (∃ a, π.RecAt τ a) ∧ ∀ a, π.RecAt τ a → HasExponentRealPart a 0 := by
  obtain ⟨⟨e⟩⟩ | ⟨e, c, x⟩ := exists_iso τ
  · exact (real u rfl e).imp_right fun h a r => (h a r).1
  · exact (complex u rfl e c x).imp_right fun h a r => (h a r).1

omit [NumberField F] in
theorem extends_embedding (w : ComplexPlace F) (y : F) : ringEquivComplexOfIsComplex w.2 (algebraMap F _ y) = w.1.embedding y := extensionEmbedding_coe _ _

theorem atRe (u : AuxiliaryRepCondition π) (w : RealPlace F) (a) (r : π.RecAt w.1.embedding a) : ArchimedeanLanglandsParameter.IsRealParameterOf (Modelled (realPlaceEmbedding₂ w) π.V) a :=
  ((real u w.1.mk_embedding _).2 a r).2
theorem atCo (u : AuxiliaryRepCondition π) (w : ComplexPlace F) (a) (r : π.RecAt w.1.embedding a) : ArchimedeanLanglandsParameter.IsComplexParameterOf (Modelled (complexPlaceAdelicEmbedding w) π.V) a :=
  ((complex u w.1.mk_embedding _ (AutomorphicRepComparison.TemperedInfinitePlace.cont_r w.2) (extends_embedding w)).2 a r).2

theorem infLink : AutomorphicRepresentation.InfLink := (AutomorphicRepComparison.checks2G (UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh)).2.2.2.1

omit [NumberField F] in
theorem flat_data {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b l s} (w : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s)
    (h : ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → a x = 1) (i : Fin n) : l i = 0 ∧ s i = 0 :=
  AutomorphicRepresentationsGL.complexCharacter_injective fun z => by
    have := w.1 (ArchimedeanWeilGroup.WeilGroupStructure.toW τ z) z i rfl
    rw [h _ z rfl, Module.End.one_apply] at this
    refine (smul_left_injective ℂ (b.ne_zero i) (this.symm.trans (one_smul ..).symm)).trans ?_
    simp [AutomorphicRepresentationsGL.chC]

end Place
end MainClauses.ArithmeticGeometry.Congruence
