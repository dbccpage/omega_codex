import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.Flatness
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.PlaneSampling
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.BoundedChains

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Filter Topology Zeros Zeros.Spectrum SlopeInstability
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N} {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)]
  [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)] [∀ ω, RankLattice (α ω)] {M : ∀ ω, Member e (I ω) (α ω)} [∀ ω, CompleteSpace (α ω)]
  (minimal : N.Minimal π e) {w : ℕ → Mixture Ω} (h : HasBoundedMoments M w)
include minimal h

theorem HasBoundedMoments.exists_flat : ∃ D > 0, ∃ W : ℕ → Mixture (View M), IsFlat W D ∧ IsFlat (fun n => Mixture.map View.split (W n)) 0 ∧
    ∀ n, ∃ k ≥ n, ∀ p ∈ (W n).support, p.ω ∈ (w k).support ∧ ∀ i j, ∃ q : ℚ, p.L i j = q :=
  let ⟨D, pos, W, g, s⟩ := Limit.exists_good minimal h
  ⟨D, pos, W, g.isFlat minimal, g.split.isFlat minimal, fun n => (s n).imp fun _ k => ⟨k.1, fun p m => ⟨k.2 p m, g.rational n p m⟩⟩⟩

theorem HasBoundedMoments.exists_flat_bounded_for {Q : ∀ ω, Matrix (I ω) (Fin 2) ℝ → Mixture (Dir e (I ω))} (positive : ∀ ω L, (Q ω L).Positive (dirs e _).forms) :
    ∃ D > 0, ∃ W : ℕ → Mixture (View M), IsFlat W D ∧ IsFlat (fun n => Mixture.map View.split (W n)) 0 ∧
      ∀ n, ∃ k ≥ n, ∀ p ∈ (W n).support, p.ω ∈ (w k).support ∧ (∀ i j, ∃ q : ℚ, p.L i j = q) ∧
        ∀ j, SlopeInstability.Bounded (M p.ω).V.Fin ((M p.ω).V.along ((dirs e _).mix (Q p.ω p.L))) (p.chain j) := by
  obtain ⟨D, pos, _, g, s⟩ := Limit.exists_good minimal h
  obtain ⟨W, g, b⟩ := g.exists_bounded positive
  exact ⟨D, pos, W, g.isFlat minimal, g.split.isFlat minimal, fun n => (s n).imp fun _ k => ⟨k.1, fun p m =>
    let ⟨q, r, e⟩ := (b n p m).1; ⟨e ▸ k.2 q r, g.rational n p m, (b n p m).2⟩⟩⟩

theorem HasBoundedMoments.exists_flat_bounded : ∃ D > 0, ∃ W : ℕ → Mixture (View M), IsFlat W D ∧ IsFlat (fun n => Mixture.map View.split (W n)) 0 ∧
    ∀ n, ∃ k ≥ n, ∀ p ∈ (W n).support, p.ω ∈ (w k).support ∧ (∀ i j, ∃ q : ℚ, p.L i j = q) ∧
      ∃ P : Mixture _, P.Positive (dirs e (I p.ω)).forms ∧ ∀ j, SlopeInstability.Bounded (M p.ω).V.Fin ((M p.ω).V.along ((dirs e _).mix P)) (p.chain j) := by
  choose Q positive using fun ω => (dirs e (I ω)).exists_positive
  obtain ⟨D, pos, W, a, b, s⟩ := h.exists_flat_bounded_for minimal fun ω _ => positive ω
  exact ⟨D, pos, W, a, b, fun n => (s n).imp fun _ k => ⟨k.1, fun p m => let ⟨x, y, z⟩ := k.2 p m; ⟨x, y, _, positive _, z⟩⟩⟩

end GaussianFoundations.Points.Construction.Plane
