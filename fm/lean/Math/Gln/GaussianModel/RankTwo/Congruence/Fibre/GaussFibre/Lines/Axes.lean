import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Proportions.AlgebraicKernelProduct

namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Points
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {T : Set Site}

instance : (axes F).NeBot := by
  have : Nonempty {T : Set Site // T.Countable} := ⟨∅, by simp⟩
  refine iInf_neBot_of_directed' (fun a b => ⟨⟨_, a.2.union b.2⟩, by simp +contextual⟩) fun T => principal_neBot_iff.2 ?_
  obtain ⟨P, p⟩ := F.exists_polys T.2
  obtain ⟨Λ, l, g⟩ := ((Grid.eventually_disjoint (W := W) (T.2.union P.low.countable)).and
    (show ∀ᶠ Λ in Grid.fresh W, ∃ g, Λ = (Grid.levels W).move g from eventually_map.2 (.of_forall fun g => ⟨g, rfl⟩))).exists
  rw [Set.disjoint_union_right] at l
  exact ⟨⟨P, Λ, l.2.symm, g⟩, Set.disjoint_union_left.2 ⟨p.symm, l.1⟩⟩

theorem eventually_avoids (c : T.Countable) : ∀ᶠ x in axes F, Disjoint x.sites T := mem_iInf_of_mem ⟨T, c⟩ (mem_principal_self _)

instance : CountableInterFilter (axes F) := ⟨fun S c h => by
  have : Nonempty {T : Set Site // T.Countable} := ⟨∅, by simp⟩
  have := c.to_subtype
  choose T k using fun s : S => (mem_iInf_of_directed (by exact fun a b => ⟨⟨_, a.2.union b.2⟩, by simp +contextual⟩) _).1 (h s s.2)
  exact (eventually_avoids (Set.countable_iUnion fun s => (T s).2)).mono fun x d s m => k ⟨s, m⟩ (Set.disjoint_iUnion_right.1 d _)⟩

theorem eventually_off {P ι : Type} [Finite ι] {K : Lin} [Tensor K] (A : P → K.Sub ι) [h : HasLim A] : ∀ᶠ x in axes F, ∀ z, On x.sitesᶜ (A z) :=
  let ⟨_, c, o⟩ := h.out; (eventually_avoids c).mono fun _ d z => On.compl (o z) d

end RankTwoForms.Congruence.Fibre.Lines
