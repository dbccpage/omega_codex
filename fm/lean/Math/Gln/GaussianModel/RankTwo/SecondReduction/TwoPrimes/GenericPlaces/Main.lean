import Gln.GaussianModel.RankTwo.SecondReduction.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.Points.TypicalPrime

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter

theorem IsPart.isSeparable_on {Ω : Lin} [Sited Ω] {k : SubField Ω} (h : IsPart k) {U : Set Site} (u : U.Countable) (ι : Type) [Finite ι] :
    TopologicalSpace.IsSeparable {X : Ω.Sub ι | k X ∧ On U X} := by
  obtain ⟨D, d, -, f, dense⟩ := h.exists_dense
  obtain ⟨V, c, v, apart⟩ := exists_infinite_off u
  have := (d ι).to_subtype
  choose S s o using fun X : {X : Ω.Sub ι | D X} => f X.2
  choose G _ all using fun X => exists_positions (s X) (u.union c) (v.mono Set.subset_union_right)
  refine ⟨_, Set.countable_range fun x : _ × ℕ => perm (G x.1 x.2) x.1.1, fun X x => Metric.mem_closure_range_iff.2 fun ε p => ?_⟩
  obtain ⟨g, Y, y, near⟩ := dense x.1 ε p
  obtain ⟨σ, fix, into⟩ := exists_perm_into u ((s ⟨Y, y⟩).image g).countable v apart
  obtain ⟨n, e⟩ := all ⟨Y, y⟩ (σ * g) (by rwa [Equiv.Perm.coe_mul, Set.image_comp])
  rw [← (perm σ).dist_eq, On.fixed x.2 fix, ← perm_mul, ← On.congr (o ⟨Y, y⟩) e] at near
  exact ⟨(⟨Y, y⟩, n), near⟩

namespace Integers
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) (same : ∀ p, Θ.primes.div p = W.primes.div p) (part : IsPart (⊤ : SubField Ω))
include Q same part

theorem typical_reflects_all (Λ : Planes.Levels W) : ∀ᶠ F in typicalFar W, ∀ X, Levels.Reflects F Λ R X := by
  have := Points.Main.reciprocal Y Q same
  obtain ⟨U, u, infinite, d⟩ := exists_infinite_off Set.countable_empty
  obtain ⟨C, c, dense⟩ := (part.isSeparable_on u Unit).prod (part.isSeparable_on u Unit)
  filter_upwards [Levels.typical_reflects_closure Λ R same c] with F h X
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨T, t, n, a⟩ := Sys.exists_sites N A
  obtain ⟨g, -, into⟩ := exists_perm_into Set.countable_empty t infinite d
  rw [Set.empty_union] at into
  exact sys_perm g N A ▸ h (perm g N, perm g A) (dense ⟨⟨trivial, On.mono (On.image n g) into⟩, trivial, On.mono (On.image a g) into⟩)

theorem typical_columns_all (Λ : Planes.Levels W) : ∀ᶠ F in typicalFar W, ∀ X : Sys Ω, X.Over S.const ⊤ → Levels.ColumnsFromRows Λ R F X :=
  (typical_reflects_all R Q same part Λ).mono fun _ h X x _ _ _ e generic => (h X).columnRule x e generic

theorem typical_columns_piece : ∀ᶠ F in typicalFar W, ∀ N : Piece S, 0 < N.sys.rank → Levels.ColumnsFromRows (Grid.levels W) R F N.sys :=
  (typical_columns_all R Q same part _).mono fun _ h N pos => h _ (Sys.over_sys.2 ⟨S.const.incl_mem _, trivial, by simpa [Piece.sys] using pos⟩)

end RankTwoForms.Integers
