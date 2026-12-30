import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactGroupImages
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ParameterExistence
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ImageComparison

set_option autoImplicit false

noncomputable section

open NumberField Function
open GeneralLinearForms.Unique (Cpt CentralIsogenyKernel IrrOn componentMapKernel)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)
open Lift (U)
open Transfer (Grp)

namespace ConjugacyCaseCondition

theorem flat_of_commute {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (h : ∀ x ∈ connectedComponent (1 : G), ∀ y ∈ connectedComponent (1 : G), Commute x y) : CentralIsogenyKernel G = ⊥ :=
  le_bot_iff.1 (inf_le_left.trans (inf_le_right.trans (Subgroup.topologicalClosure_minimal _
    (Subgroup.commutator_le.2 fun x a y b => Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_commute.2 (h x a y b))) isClosed_singleton)))

variable {D : Datum} {k : Fld} [NumberField k] (P : Param.OverField D k)
include P

theorem exists_parameter {A : Isob k} (u : AutomorphicTensorProduct.Unit A) : ∃ ρ : Rep D k (AutomorphicTensorProduct.rank A), IsParameter A ρ := by
  obtain ⟨b, hb⟩ := (P.bijection (AutomorphicTensorProduct.rank A)).sums
  obtain ⟨ρ, e⟩ := Quot.exists_rep (b ⟨A, u, rfl⟩)
  exact ⟨ρ, (hb _ ρ).1 e.symm⟩

theorem irreducible {n : ℕ} {π : CF k} {τ : Rep D k n} (p : IsParameter {π} τ) : n = π.rk ∧ IrrOn Set.univ τ := by
  have e : n = π.rk := ((P.bijection n).rank _ _ p).symm.trans (by simp [AutomorphicTensorProduct.rank])
  subst e
  obtain ⟨b, hb⟩ := (P.bijection π.rk).cuspidal π.2
  have u := p.unitary π (Multiset.mem_singleton_self π)
  have i := (b ⟨π.f, u⟩).2 τ ((hb ⟨π.f, u⟩ τ).2 p)
  exact ⟨rfl, π.2, fun M h => Exists.schur i M fun z => h z trivial⟩

theorem flat_le {G : Cpt} (φ : Grp D k →ₜ* G) (d : DenseRange φ) (B : Isob k) : ∀ (n : ℕ) (r : G →ₜ* U n), IsParameter B (r.comp φ) → (∀ π ∈ B, Squarefree π.rk) → CentralIsogenyKernel G ≤ componentMapKernel r := by
  induction B using Multiset.induction_on with
  | empty =>
    intro n r p _ x _
    obtain rfl : 0 = n := (P.bijection n).rank _ _ p
    exact Subtype.ext (Subsingleton.elim _ _)
  | cons π B ih =>
    intro n r p s x hx
    have := compact_unitary
    obtain ⟨a, pa⟩ := exists_parameter P (A := {π}) fun π' h => p.unitary π' (Multiset.mem_cons.2 (.inl (Multiset.mem_singleton.1 h)))
    obtain ⟨b, pb⟩ := exists_parameter P (A := B) fun π' h => p.unitary π' (Multiset.mem_cons_of_mem h)
    obtain ⟨X, Y, xy, yx, h⟩ := (P.operations _ _ _ _ _ _ a b _ pa pb p).1.1 (Multiset.singleton_add π B).symm
    obtain ⟨t, ht, one⟩ := split d r a b X Y xy yx fun z => by
      have := h z.val
      simp only [mat_coe] at this
      exact this
    obtain ⟨e, pos, i⟩ := irreducible P pa
    refine one x (Prod.ext (GeneralLinearForms.Unique.OpenP.squarefree (ρ := (ContinuousMonoidHom.fst _ _).comp t) ⟨pos, fun M c => i M fun z _ => ?_⟩ (e ▸ s π (Multiset.mem_cons_self _ _)) hx)
      (ih _ ((ContinuousMonoidHom.snd _ _).comp t) ?_ (fun π' h => s π' (Multiset.mem_cons_of_mem h)) hx))
    · have : Commute M (t (φ z)).1.val := c (φ z) trivial
      rwa [ht] at this
    · rwa [show ((ContinuousMonoidHom.snd _ _).comp t).comp φ = b from ContinuousMonoidHom.ext fun z => congrArg Prod.snd (ht z)]

end ConjugacyCaseCondition

theorem s_cases : St_cases := fun D k _ I n B ρ p h => by
  have : T2Space (U n) := inferInstance
  rcases h with h | ⟨c, h⟩ | h
  · have := compact_unitary
    have := compact_image ρ
    have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
    have : SecondCountableTopology (U n) := TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology (image ρ) := TopologicalSpace.Subtype.secondCountableTopology _
    exact .inl (le_bot_iff.1 fun x hx => Subgroup.mem_bot.2 (Subtype.ext (ConjugacyCaseCondition.flat_le I.par (G := Cpt.mk (image ρ)) (toImage ρ) (dense_toImage ρ) B n (standard _) p h hx)))
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 c
    obtain ⟨-, pos, i⟩ := ConjugacyCaseCondition.irreducible I.par p
    exact .inr ⟨⟨pos, fun M c => i M fun z _ => c (toImage ρ z) trivial⟩, .inr h⟩
  · exact .inl (ConjugacyCaseCondition.flat_of_commute h)

end MainClauses.ArithmeticGeometry.Name
