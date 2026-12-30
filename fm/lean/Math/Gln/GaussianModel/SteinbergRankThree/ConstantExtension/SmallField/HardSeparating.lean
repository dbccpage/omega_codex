import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import Gln.GaussianModel.SteinbergRankThree.Labels.GroundFields
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.HardSubspace₂ Filter
open RankTwoForms.Hybrid (Strong)

namespace Constants.Small
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem moved_emb [Ranked L] [Ranked K] (e : Emb L K) (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved (e X) g = moved X g := by
  simp only [moved, ← e.map_right, ← e.map_map, e.excess_hom_eq]

theorem separating_of_moved [Ranked L] [Ranked K] {P : Class L} {Q : Class K} (sep : Separating P)
    (f : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → ∃ Y, Q Y ∧ ∀ (κ : Type) [Finite κ] g, moved (κ := κ) Y g = moved X g) : Separating Q := by
  obtain ⟨c, p, sep⟩ := sep
  refine ⟨c, p, fun J ε q => (sep J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, y, e⟩ := f X x
  exact ⟨Y, y, by simpa only [e] using h⟩

theorem separating_emb [Ranked L] [Ranked K] {P : Class L} (sep : Separating P) (e : Emb L K) : Separating (⊤ : Class K) :=
  separating_of_moved sep fun X _ => ⟨e X, trivial, fun _ _ => moved_emb e X⟩

theorem separating_lin [Tensor L] [Complete L] {F : SubField L} (sep : Separating F.toClass) : Separating (⊤ : Class F.lin) :=
  separating_of_moved sep fun X x => by
    obtain ⟨Y, rfl⟩ := F.exists_incl x
    exact ⟨Y, trivial, fun _ _ g => (moved_emb F.incl.toEmb Y g).symm⟩

end Constants.Small

open Constants.Small

namespace SmallField
variable {L : Lin} [World L] [HasCopies L] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem eventually_separating_constants (sep : Separating (Neutral : Class L)) :
    ∀ᶠ 𝔽 : SmallField N in atTop, Separating (𝔽.field ⊓ constants L).toClass := by
  obtain ⟨c, p, sep⟩ := sep
  let Good (J : ℕ) (ε : ℚ) (n : ℕ) (k : Fin J → ℕ) (g : ∀ j, Mat ((Fin (k j) → Bool) × (Fin n → Bool)) ((Fin (k j) → Bool) × (Fin n → Bool)))
    (X : L.Sub (Fin n → Bool)) := c ≤ moved X (.pull Prod.swap) ∧ ∀ j, c * moved X (g j) ≤ ε + (k j / n : ℝ) ^ c
  have all : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ J ε n k g, (∃ X, Neutral X ∧ Good J ε n k g X) → ∃ X, (𝔽.field ⊓ constants L) X ∧ Good J ε n k g X := by
    iterate 6 refine eventually_countable_forall.2 fun h => ?_
    obtain ⟨X, x, h⟩ := h
    obtain ⟨T, t, -, q, o⟩ := RankTwoForms.exists_merge (fun _ : Unit => X) Set.countable_empty (Set.notMem_empty (Classical.arbitrary Site))
    have y := Neutral.turn t x
    refine (eventually_mem (N.act.constants_le y) (Set.finite_empty.insert _) (o ())).mono fun 𝔽 m => ⟨Constants.Small.turnEmb q X, ⟨m, y⟩, ?_⟩
    simpa only [Good, moved_emb] using h
  refine all.mono fun 𝔽 all => ⟨c, p, fun J ε q => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_rat_btwn q
  refine (sep J δ d).mono fun n h k g => (all J δ n k g (h k g)).imp fun X ⟨x, a, b⟩ => ⟨x, a, fun j => (b j).trans (by gcongr)⟩

end SmallField

namespace Origin
variable (O : Origin) {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} (N : Cover Θ Z)

theorem eventually_separating : ∀ᶠ 𝔽 : SmallField N in atTop, Separating 𝔽.field.toClass :=
  (SmallField.eventually_separating_constants N O.separating).mono fun _ h => separating_of_moved h fun X x => ⟨X, x.1, fun _ _ _ => rfl⟩

theorem eventually_separating_lin : ∀ᶠ 𝔽 : SmallField N in atTop, Separating (⊤ : Class 𝔽.field.lin) :=
  (O.eventually_separating N).mono fun _ => separating_lin

theorem eventually_strong : ∀ᶠ 𝔽 : SmallField N in atTop, Strong 𝔽.field.lin :=
  (O.eventually_separating N).mono fun 𝔽 h => RankTwoForms.Hybrid.strong_of_separating h 𝔽.rich.packings (halves O.W.rat)

theorem eventually_strong_of_emb : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ {K : Lin} [Tensor K], SitedFieldEmbedding 𝔽.field.lin K → Strong K :=
  (O.eventually_strong N).mono fun _ h _ _ => h.map

end Origin
end SteinbergRankThree
