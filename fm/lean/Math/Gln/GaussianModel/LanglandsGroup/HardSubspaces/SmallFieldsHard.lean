import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardnessEmbedding
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.HardSeparating

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter
open SteinbergRankThree (SmallField)

variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow}

theorem eventually_small (h : Hard (constants L)) (N : Cover Θ Z) : ∀ᶠ 𝔽 : SmallField N in atTop, Hard (𝔽.field ⊓ constants L) := by
  obtain ⟨C, one, h⟩ := h
  have all : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ (η : ℚ) (n : ℕ), Nonempty (HardFlag (constants L) C n (η / Real.log n)) →
      Nonempty (HardFlag (𝔽.field ⊓ constants L) C n (η / Real.log n)) := by
    iterate 3 refine eventually_countable_forall.2 fun H => ?_
    obtain ⟨H⟩ := H
    have := H.finite.to_subtype
    let X := Sum.elim H.Q.event (Subtype.val : Set.range H.F → _)
    have x : ∀ i, Neutral (X i) | .inl π => H.Q_mem π | .inr ⟨_, τ, e⟩ => show Neutral _ by subst e; exact H.F_mem τ
    obtain ⟨T, t, -, q, o⟩ := RankTwoForms.exists_merge X Set.countable_empty (Set.notMem_empty (Classical.arbitrary Site))
    have y i := Neutral.turn t (x i)
    filter_upwards [eventually_all.2 fun i => SmallField.eventually_mem (N.act.constants_le (y i)) (Set.finite_empty.insert _) (o i)] with 𝔽 m
    exact H.map ((SteinbergRankThree.Constants.Small.turnEmb q).toPartialRankEmbedding _) (fun π => ⟨m (.inl π), y (.inl π)⟩) fun τ => ⟨m (.inr ⟨_, τ, rfl⟩), y (.inr ⟨_, τ, rfl⟩)⟩
  refine all.mono fun 𝔽 all => ⟨C, one, fun η p => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_rat_btwn p
  exact (h δ d).mono fun n H => (all δ n H).map fun H => { H with still := H.still.trans (by gcongr) }

end LanglandsGroupTheory.Hard
