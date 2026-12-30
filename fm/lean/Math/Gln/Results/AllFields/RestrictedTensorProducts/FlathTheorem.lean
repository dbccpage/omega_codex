import Gln.Results.AllFields.RestrictedTensorProducts.IrreducibleModuleMaps
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.Uniqueness

set_option autoImplicit false

open NumberField Filter Matrix Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LanglandsQuotient (IsGKSubmodule)
open Factor

structure FlathHypotheses : Prop where
  admissible : Admissibility
  datum : ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec
  allRec : AllRec
  recUnique : RecUnique
  locUnique : LocUnique
  std : LanglandsQuotient.StdAll
  symm : Symmetric
  same : IrreducibleQuotientUnique
  restrict : Restrict
  transport : Transport
  ofProduct : OfProduct
  standard : Standard
  recIso : RecIso
  project : Project
  product : Product
  determined : Determined

namespace Join
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem maps_of {π : Rep F n} {j : GL (Fin n) 𝕜 →* G F n} {M} : π.Receives j M → HasNonzeroGKModuleMap j π.W π.V ⊥ M := by
  rintro ⟨T, a, b⟩
  refine ⟨T, a, ?_, fun f hf => ⟨(b f hf).1, fun o => o.rec (fun k => (b f hf).2.1 k.1 k.2) fun X => (b f hf).2.2 X⟩⟩
  rintro f (rfl : f = 0)
  rw [map_zero]
  exact zero_mem _

theorem realReciprocity_iff_exists {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {R : Set (GL (Fin n) ℝ → ℂ) → Prop} :
    ArchimedeanLanglandsParameter.IsRealParameterOf R a ↔ ∃ M, ArchimedeanLanglandsParameter.IsRealParameterOf (· = M) a ∧ R M :=
  ⟨fun ⟨b, l, u, e, x, p, q, r, s⟩ => ⟨_, ⟨b, l, u, e, x, p, q, r, rfl⟩, s⟩,
    fun ⟨_, ⟨b, l, u, e, x, p, q, r, s⟩, t⟩ => ⟨b, l, u, e, x, p, q, r, s.symm ▸ t⟩⟩

theorem recC_iff {τ : F →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {R : Set (GL (Fin n) ℂ → ℂ) → Prop} :
    ArchimedeanLanglandsParameter.IsComplexParameterOf R a ↔ ∃ M, ArchimedeanLanglandsParameter.IsComplexParameterOf (· = M) a ∧ R M :=
  ⟨fun ⟨b, l, u, p, s⟩ => ⟨_, ⟨b, l, u, p, rfl⟩, s⟩, fun ⟨_, ⟨b, l, u, p, s⟩, t⟩ => ⟨b, l, u, p, s.symm ▸ t⟩⟩

theorem loc_iso {π : Rep F n} {v} {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} : σ.Iso σ' → π.Loc v σ.π → π.Loc v σ'.π := by
  rintro ⟨e, he⟩ ⟨T, ⟨y, hy⟩, hT⟩
  refine ⟨T ∘ₗ e.symm.toLinearMap, ⟨e y, by simpa using hy⟩, fun z => ⟨(hT _).1, fun g => ?_⟩⟩
  obtain ⟨z, rfl⟩ := e.surjective z
  have h : σ'.π g (e z) = e (σ.π g z) := by simpa using he g z
  rw [h]
  simpa using (hT z).2 g

theorem place (same : IrreducibleQuotientUnique) {π : Rep F n} {j : GL (Fin n) 𝕜 →* G F n} {S : Set (GL (Fin n) 𝕜 → ℂ) → Prop}
    (hW : ∀ o, ∀ φ ∈ π.W, act j o φ ∈ π.W)
    (mod : ∀ M, S M → (∃ P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), IsMod P ∧ M = P) ∧ ∀ π : Rep F n, π.Receives j M → ∃ c : IrreducibleGKModule 𝕜 n, HasNonzeroGKModuleMap j π.W π.V c.N c.Q)
    (one : ∀ M, S M → LanglandsQuotient.OneQuot M ∧ ∀ M', S M' → LanglandsQuotient.IsQuot M' M)
    (proj : ∀ (c : IrreducibleGKModule 𝕜 n) N Q, IsMod Q → IsGKSubmodule N → N ≤ Q → HasNonzeroGKModuleMap j π.W π.V c.N c.Q → HasNonzeroGKModuleMap j π.W π.V N Q → HasNonzeroGKModuleMap (.id _) c.N c.Q N Q)
    (h : ∃ M, S M ∧ π.Receives j M) (c : IrreducibleGKModule 𝕜 n) : HasNonzeroGKModuleMap j π.W π.V c.N c.Q ↔ ∃ M, S M ∧ HasNonzeroGKModuleMap (.id _) c.N c.Q ⊥ M := by
  obtain ⟨M, s, r⟩ := h
  obtain ⟨⟨P, hP, rfl⟩, ex⟩ := mod M s
  have to' := fun (c : IrreducibleGKModule 𝕜 n) h => proj c ⊥ P hP stable_bot bot_le h (maps_of r)
  refine ⟨fun h => ⟨_, s, to' c h⟩, fun ⟨M', s', m⟩ => ?_⟩
  obtain ⟨⟨P', hP', rfl⟩, -⟩ := mod M' s'
  obtain ⟨c₀, h₀⟩ := ex π r
  exact compose 𝕜 n _ j _ _ _ _ c₀ hW (same 𝕜 n c₀ c _ P' hP' (one _ s').1 ((one _ s).2 _ s') (to' c₀ h₀) m) h₀

variable (H : FlathHypotheses)
include H

theorem of_iso {π π' : Rep F n} {c : Components F n} (h : c.HasLocalComponents π) (i : π'.IsoTo π.W π.V) : c.HasLocalComponents π' :=
  have t := H.transport F n π π' i
  have u := (H.restrict F n).2.2.1 _ t.2
  ⟨fun v => t.1 v _ (h.1 v), fun w => (u.1 w).2 _ _ (c.re w).irr.2.1 (c.re w).irr.2.2.1.le (h.2.1 w),
    fun w => (u.2 w).2 _ _ (c.co w).irr.2.1 (c.co w).irr.2.2.1.le (h.2.2 w)⟩

theorem iso_of {π π' : Rep F n} {c : Components F n} (h : c.HasLocalComponents π) (h' : c.HasLocalComponents π') : π'.IsoTo π.W π.V := by
  obtain ⟨⟨e, s⟩, t⟩ := H.product F n π c h
  obtain ⟨T, p⟩ := t e s
  obtain ⟨T', p'⟩ := (H.product F n π' c h').2 e s
  exact H.determined F n π π' c e T T' p p'

theorem exists_of (π : Rep F n) : ∃ c : Components F n, c.HasLocalComponents π := by
  obtain ⟨a, ε, rec, l⟩ := H.datum
  obtain ⟨φ, h⟩ := H.allRec a ε rec l F n π
  obtain ⟨-, r, c⟩ := H.recIso F n rec π φ h
  choose σ hσ using h.1
  choose A hA using fun w => (realReciprocity_iff_exists.1 (r w)).elim fun M m => ((H.standard F n).1 w _ M m.1).2 π m.2
  choose B hB using fun w => (recC_iff.1 (c w)).elim fun M m => ((H.standard F n).2 w _ M m.1).2 π m.2
  exact ⟨⟨σ, A, B⟩, fun v => (hσ v).1, hA, hB⟩

theorem of_iff {a ε rec} (l : LocalCorrespondence.IsLocalLanglandsData a ε rec) {π : Rep F n} {φ} (h : π.Rec rec φ) (c : Components F n) : c.HasLocalComponents π ↔ c.Rec rec φ := by
  obtain ⟨-, r, s⟩ := H.recIso F n rec π φ h
  have hW := (H.restrict F n).2.2.2 _ π.irr.1
  refine and_congr (forall_congr' fun v => ?_) (and_congr (forall_congr' fun w => ?_) (forall_congr' fun w => ?_))
  · obtain ⟨σ, o, i⟩ := h.1 v
    exact ⟨fun o' => AutomorphicRepComparison.ParameterUniqueness.wd_trans ((l.2.2.inj _ _ _ _).1 (H.locUnique F n π v _ _ o' o)) i,
      fun i' => loc_iso ((l.2.2.inj _ _ _ _).2 (AutomorphicRepComparison.ParameterUniqueness.wd_trans i (AutomorphicRepComparison.ParameterUniqueness.wd_symm i'))) o⟩
  · exact (place H.same (hW (.inr (.inl w))) ((H.standard F n).1 w _)
      (fun M m => H.std.2 F _ n _ M (InfinitePlace.isReal_iff.1 w.2) trivial m) ((H.project F n π).1 w) (realReciprocity_iff_exists.1 (r w)) _).trans realReciprocity_iff_exists.symm
  · exact (place H.same (hW (.inr (.inr w))) ((H.standard F n).2 w _)
      (fun M m => H.std.1 F _ n _ M (InfinitePlace.isComplex_iff.1 w.2) m) ((H.project F n π).2 w) (recC_iff.1 (s w)) _).trans recC_iff.symm

theorem rec_of_iso {rec} {π π' : Rep F n} {φ} (h : π.Rec rec φ) (i : π'.IsoTo π.W π.V) : π'.Rec rec φ :=
  have t := H.transport F n π π' i
  ⟨fun v => (h.1 v).imp fun σ o => ⟨t.1 v σ o.1, o.2⟩, fun τ =>
    ⟨fun e => realReciprocity_iff_exists.2 ((realReciprocity_iff_exists.1 ((h.2 τ).1 e)).imp fun M m => ⟨m.1, ((t.2 _).1 e).1 M m.2⟩),
      fun e c d => recC_iff.2 ((recC_iff.1 ((h.2 τ).2 e c d)).imp fun M m => ⟨m.1, ((t.2 _).2 e c).1 M m.2⟩)⟩⟩

variable (F)
theorem factorisation : Factorisation F := fun n π => by
  have hW := (H.restrict F n).2.2.2 _ π.irr.1
  refine ⟨H.admissible F n π, exists_of H π, fun c => ⟨H.ofProduct F n π c, fun h => ⟨(H.product F n π c h).1, (H.product F n π c h).2,
    fun c' => ⟨fun h' => ⟨fun v => H.locUnique F n π v _ _ (h.1 v) (h'.1 v), fun w => ?_, fun w => ?_⟩,
      fun i => ⟨fun v => loc_iso (i.1 v) (h.1 v), fun w => ?_, fun w => ?_⟩⟩, fun π' => ⟨iso_of H h, of_iso H h⟩⟩⟩⟩
  · exact (H.project F n π).1 w _ _ _ (isMod _) (c.re w).irr.1 (c.re w).irr.2.2.1.le (h'.2.1 w) (h.2.1 w)
  · exact (H.project F n π).2 w _ _ _ (isMod _) (c.co w).irr.1 (c.co w).irr.2.2.1.le (h'.2.2 w) (h.2.2 w)
  · exact compose _ n _ _ _ _ _ _ _ (hW (.inr (.inl w))) (H.symm _ n _ _ (i.2.1 w)) (h.2.1 w)
  · exact compose _ n _ _ _ _ _ _ _ (hW (.inr (.inr w))) (H.symm _ n _ _ (i.2.2 w)) (h.2.2 w)

theorem uniqueness {a ε rec} (l : LocalCorrespondence.IsLocalLanglandsData a ε rec) : Uniqueness F rec := fun n π =>
  ⟨H.allRec a ε rec l F n π, fun φ h => ⟨fun φ' => ⟨H.recUnique a ε rec l F n π φ φ' h, (H.recIso F n rec π φ h).1 φ'⟩, of_iff H l h,
    fun _ => ⟨fun h' => (exists_of H π).elim fun c o => iso_of H o ((of_iff H l h' c).2 ((of_iff H l h c).1 o)), rec_of_iso H h⟩⟩⟩
end Join

end MainClauses.ArithmeticGeometry.FlathDecomposition
