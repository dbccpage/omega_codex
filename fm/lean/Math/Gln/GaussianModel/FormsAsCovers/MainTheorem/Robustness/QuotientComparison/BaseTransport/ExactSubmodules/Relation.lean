import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TransportableSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Along (Obeys Stem IsMatrixImage)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

namespace Summands
variable {s : Summands N W H A h f κ c} {m : ℕ} {Q : Inner 𝕏.self H A} (site : ∀ l, (s.term l).Q.site = Q.site)

theorem isScalar_values [Countable I] {T R} (count : T.Countable) (sub : c.IsSub T R) :
    Robustness.Along.IsScalar (Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide)) (Q.site ⁻¹' B.sites) (s.values Q R m) := by
  obtain ⟨same, other, all⟩ := (exists_siteMap_odd_even Q).choose_spec
  have each (l) {V} : (s.term l).S.tuple.IsTrue (s.cell l) V → ∃ T : Set Site, T.Countable ∧ (Robustness.Along.fixedCell c).IsSub (ι := Unit) T V :=
    fun ⟨_, few, _, k, _⟩ => ⟨_, (B.countable.mono Set.subset_union_left).union few, Robustness.Along.isSub_along (c := c) (s.on l) k⟩
  exact (Robustness.Along.isMatrixImage_boxes (c := c) (m := m) (φ := s.O.φ m) (G := (exists_siteMap_odd_even Q).choose) (X := s.X) (Y := s.Y) (fun l => each l (s.low l)) (fun l => each l (s.high l))
    count sub).isScalar (Robustness.Along.screens Q Set.subset_union_left same other) fun _ fix x => odd_mod s.O ((lies_move _ (Nominal.lies x)).mono (Set.image_subset_iff.2 fun t _ => all t)) fix

include site in
theorem isFair_relation {V} (key : Robustness.Along.IsScalar (Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide)) (Q.site ⁻¹' B.sites) V)
    {r : ∀ l, (s.leaf m l).Row (s.O.φ m (od (proj (c := s.cell l) (s.X l) m))) (s.O.φ m (od (proj (c := s.cell l) (s.Y l) m))) a}
    (rows : ∀ l, ∃ n q e, r l = Term.row (i := n) m (s.outlet l) (s.low l) (s.high l) (s.le l) q (s.term l).p.one e) (along : ∀ l, (s.term l).IsAlong 𝓑 Z)
    (_ : V ≤ ideals fun l => s.O.φ m (od (proj (c := s.cell l) (s.Y l) m))) : s.IsStableUnderFixedScalars m Q (relation r V) :=
  key.relation (s.stem m along) r (.heap fun l => by
    rw [← hide_eq site l]; exact Term.isScalar m (s.outlet l) (s.le l) (s.high l) (rows l).choose_spec.1 _) fun l => by
    obtain ⟨n, q, e, eq⟩ := rows l
    rw [eq, ← hide_eq site l]
    exact Term.marks m (s.outlet l) (s.le l) (s.low l) (s.high l) q (s.term l).p.one e

end Summands
end FormsAsCovers.Summit.Prime.Inner.Folding
