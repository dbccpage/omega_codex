import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Defs
import Gln.GaussianModel.SteinbergForms.Model.Main

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass CM
open RankTwoForms (IsPart)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) [C.Large]

theorem TrueCover.exists_hasSpecialPoints {K : SubField (LegField C.N)} (part : IsPart K) {J : Set (NeutralPattern O)} (c : J.Countable)
    (h : ∀ p ∈ J, p.AtLevel ∧ ∃ S : Set Site, S.Finite ∧ p.In (On S)) : ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (𝔰 : Scope C E), 𝔰.HasRationalSpecialPoints ∧
      IsPart 𝔰.incl.range ∧ 𝔰.patterns.Countable ∧ C.Separates 𝔰.patterns ∧ (∀ p ∈ 𝔰.patterns, ∃ S : Set Site, S.Finite ∧ p.In (On S)) ∧
        K ≤ 𝔰.incl.range ∧ J ⊆ 𝔰.patterns := by
  obtain ⟨_, _, _, _, 𝔱, -, c, sep, fin, -, sub⟩ := C.exists_scope part c h
  have := c.to_subtype
  obtain ⟨E, _, _, _, 𝔰, e, a, b⟩ := Scope.exists_small C (fun _ => 𝔱.level) c fin
    (K := K ⊔ ⨆ i : Finset (Ideles.Place F) × 𝔱.patterns, .gen (C.cmValue (torus i.1) i.2)) <| part.sup <| .iSup fun i =>
      .of_separable (TopologicalSpace.isSeparable_range (C.continuous_cmValue ..)) fun _ => (fin _ i.2.2).imp fun _ h => ⟨h.1, Model.on_cmValue C h.1.countable h.2 ..⟩
  exact ⟨E, _, _, ‹_›, 𝔰, fun T p m l => b (SubField.sup_right (SubField.mem_iSup (T, ⟨p, e ▸ m⟩) (SubField.gen_self (C.cmValue _ _) l))), a,
    e ▸ ⟨c, sep, fin, le_sup_left.trans b, sub⟩⟩

end SteinbergForms
