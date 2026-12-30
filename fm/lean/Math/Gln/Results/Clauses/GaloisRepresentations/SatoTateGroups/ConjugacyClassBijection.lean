import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.FirstPart
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieQuotients

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Function
open GeneralLinearForms.Unique (Cpt IsUnitaryRepCharacter AgreeOnRelated Half componentMapKernel)

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Classes
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {R : G → G' → Prop}

theorem exists_equiv (h : Half R) (h' : Half (flip R)) (c : ∀ g g' a a', R g g' → R a a' → (IsConj g a ↔ IsConj g' a')) :
    ∃ e : ConjClasses G ≃ ConjClasses G', ∀ a b, e (.mk a) = .mk b ↔ R a b := by
  choose φ hφ using h.total
  let F : ConjClasses G → ConjClasses G' := Quotient.lift (fun a => ConjClasses.mk (φ a)) fun a b i =>
    ConjClasses.mk_eq_mk_iff_isConj.2 ((c _ _ _ _ (hφ a) (hφ b)).1 i)
  have hF (a : G) : F (.mk a) = .mk (φ a) := rfl
  have graph (a : G) (b : G') : F (.mk a) = .mk b ↔ R a b := by
    rw [hF, ConjClasses.mk_eq_mk_iff_isConj]
    refine ⟨fun i => ?_, fun r => (c _ _ _ _ (hφ a) r).1 (IsConj.refl a)⟩
    obtain ⟨y, rfl⟩ := isConj_iff.1 i
    exact h'.conj _ _ y (hφ a)
  refine ⟨Equiv.ofBijective F ⟨fun s t i => ?_, fun t => ?_⟩, graph⟩
  · obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective s
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective t
    rw [hF, hF, ConjClasses.mk_eq_mk_iff_isConj] at i
    exact ConjClasses.mk_eq_mk_iff_isConj.2 ((c _ _ _ _ (hφ a) (hφ b)).2 i)
  · obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective t
    obtain ⟨a, r⟩ := h'.total b
    exact ⟨.mk a, (graph a b).2 r⟩

omit [Group G] [Group G'] in
theorem cont [CompactSpace G'] (t : ∀ g, ∃ g', R g g') (c : IsClosed {p : G × G' | R p.1 p.2}) {f : G → ℂ} {f' : G' → ℂ}
    (w : ∀ g g', R g g' → f g = f' g') (k : Continuous f') : Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have e : f ⁻¹' C = Prod.fst '' ({p : G × G' | R p.1 p.2} ∩ (fun p : G × G' => f' p.2) ⁻¹' C) := by
    ext g
    constructor
    · intro m
      obtain ⟨g', r⟩ := t g
      exact ⟨(g, g'), ⟨r, show f' g' ∈ C from w g g' r ▸ m⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨r, m⟩, rfl⟩
      exact show f a ∈ C from (w a b r).symm ▸ m
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (c.inter (hC.preimage (k.comp continuous_snd)))

theorem isCharacter_iff {f : G → ℂ} : IsCharacter f ↔ IsUnitaryRepCharacter f :=
  ⟨fun ⟨d, r, e⟩ => ⟨d, r, funext fun x => (e x).symm⟩, fun ⟨d, r, e⟩ => ⟨d, r, fun x => (congrFun e x).symm⟩⟩

theorem char (h : Half R) (t : ∀ g', ∃ g, R g g') {f : G → ℂ} {f' : G' → ℂ} (w : ∀ g g', R g g' → f g = f' g') (k : IsCharacter f) : IsCharacter f' := by
  obtain ⟨f₁, k₁, w₁⟩ := h.twin f (isCharacter_iff.1 k)
  have e : f' = f₁ := funext fun g' => (t g').elim fun g r => (w g g' r).symm.trans (w₁ g g' r)
  exact isCharacter_iff.2 (e ▸ k₁)

omit [TopologicalSpace G] in
theorem keeps {ι : Type} {H : Cpt} {S : G → H → Prop} {x : ι → G} {y : ι → H} (k : GeneralLinearForms.Unique.Keeps (InConjClassAt x) (InConjClassAt y) S) {d : ℕ} (π : H →ₜ* U d) (i : Injective π) :
    ∀ᶠ v in cofinite, ∀ b, S (x v) b → IsConj (y v) b := by
  have := GeneralLinearForms.Unique.QuotP.lie π
  refine (k (H ⧸ componentMapKernel π) ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩).mono fun v hv b s => ?_
  obtain ⟨z, e⟩ := hv (x v) (y v) b (IsConj.refl _) (IsConj.refl _) s
  have m : b⁻¹ * (z * y v * z⁻¹) ∈ componentMapKernel π := QuotientGroup.eq.1 e
  have o : b⁻¹ * (z * y v * z⁻¹) = 1 := i (m.trans (map_one π).symm)
  exact isConj_iff.2 ⟨z, (inv_mul_eq_one.1 o).symm⟩

theorem units {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (K : Subgroup Aˣ) : IsTopologicalGroup K ∧ T2Space K :=
  have : IsTopologicalGroup Aˣ := inferInstance
  have : T2Space Aˣ := Units.isEmbedding_embedProduct.t2Space
  ⟨Topology.IsInducing.subtypeVal.isTopologicalGroup K.subtype, Topology.IsEmbedding.subtypeVal.t2Space⟩

end Classes

theorem s_classes : St_classes := by
  intro ι n K Γ _ _ x y h
  have := secondGL n
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology (U n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing
  have : IsTopologicalRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.topologicalRing
  have : T2Space (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (T2Space (Fin n → Fin n → ℂ))
  obtain ⟨_, _⟩ := Classes.units K
  have : IsTopologicalGroup Γ := Topology.IsInducing.subtypeVal.isTopologicalGroup Γ.subtype
  obtain ⟨m, k⟩ := GeneralLinearForms.Unique.t_match ι (Cpt.mk K) (Cpt.mk Γ) (InConjClassAt x) (InConjClassAt y) h
  have c := GeneralLinearForms.Unique.t_classes (Cpt.mk K) (Cpt.mk Γ) _ m
  obtain ⟨e, he⟩ := Classes.exists_equiv (G := K) (G' := Γ) m.1 m.2 c.classes
  refine ⟨e, fun f => ?_, he, ?_⟩
  · have w (a : K) (b : Γ) (r : GeneralLinearForms.Unique.Rel (InConjClassAt x) (InConjClassAt y) a b) : f (e (.mk a)) = f (.mk b) := congrArg f ((he a b).2 r)
    have c₁ : (Continuous fun b : Γ => f (.mk b)) → Continuous fun a : K => f (e (.mk a)) := Classes.cont (G := K) (G' := Γ) m.1.total c.closed w
    refine ⟨⟨Classes.cont (G := Γ) (G' := K) m.2.total (c.closed.preimage continuous_swap) fun b a r => (w a b r).symm, c₁⟩,
      ⟨Classes.char (G := K) (G' := Γ) m.1 m.2.total w, Classes.char (G := Γ) (G' := K) m.2 m.1.total fun b a r => (w a b r).symm⟩, ?_⟩
    intro _ _ ν _ _ _ _ μ _ _ j
    exact GeneralLinearForms.Unique.Classes.haar (G := K) (G' := Γ) c ν μ _ _ (c₁ j) j w
  · refine (Classes.keeps (G := K) (H := Cpt.mk Γ) k ⟨Γ.subtype, continuous_subtype_val⟩ Subtype.val_injective).mono fun v hv => ?_
    obtain ⟨b, r⟩ := m.1.total (x v)
    exact ((he _ b).2 r).trans (ConjClasses.mk_eq_mk_iff_isConj.2 (hv b r).symm)

end MainClauses.ArithmeticGeometry.Name
