import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Filter Topology Set

variable {k K L : Lin} [Sited k] [Sited K] [Sited L]

def ExistsFlatSpecialisation : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (E : Extension K) (ρ : RankOneConstantFlag E.Ω), IsState (P.sites {0}) ρ →
  ∃ (E' : Extension K) (ρ' : RankOneConstantFlag E'.Ω), E'.IsFlat ∧ IsState (P.sites {0}) ρ' ∧
    (∀ b, ρ.LawSupportedIn (Iic b) → ρ'.LawSupportedIn (Iic b)) ∧ entropy ρ ≤ entropy ρ' ∧
    ∀ d C, P.IsTest d C → Flag.pair (P.statePower ρ d) (img E.j.toEmb C) ≤ Flag.pair (P.statePower ρ' d) (img E'.j.toEmb C)

structure ClosedSystem (K : Lin) [Sited K] where
  P : Spins
  bounds : Set ℝ
  nonempty : bounds.Nonempty
  entropies : Set ℝ
  I : Type
  d : I → ℕ
  C : I → RankOneConstantFlag K
  isTest (i) : P.IsTest (d i) (C i)
  θ : I → ℝ

structure ClosedSystem.Solves (s : ClosedSystem K) (j : SitedFieldEmbedding K L) (ρ : RankOneConstantFlag L) : Prop where
  state : IsState (s.P.sites {0}) ρ
  bound : ∀ b ∈ s.bounds, ρ.LawSupportedIn (Iic b)
  entropy : ∀ h ∈ s.entropies, h ≤ entropy ρ
  pair (i) : s.θ i ≤ Flag.pair (s.P.statePower ρ (s.d i)) (img j.toEmb (s.C i))

def ConsistentSystemHasFlatSolution : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K →
  (∀ s : ClosedSystem K, (∃ (E : Extension K) (ρ : _), s.Solves E.j ρ) → ∃ (E : Extension K) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ) ∧
  ∀ l : List (ClosedSystem K), (∀ s ∈ l, ∃ (E : Extension K) (ρ : _), s.Solves E.j ρ) → ∃ E : Extension K, E.IsFlat ∧
    (∀ s ∈ l, ∃ ρ, s.Solves E.j ρ) ∧ ∀ F : Extension K, ∃ (C : Extension F.Ω) (τ : SitedFieldEmbedding E.Ω C.Ω), τ.comp E.j = C.j.comp F.j

def Family.steps [Complete L] {I : Type} (C : I → RankOneConstantFlag L) : Family (fun _ => I × ℝ) L := fun n a => ((C a.1).above a.2).pow (Fin n)

structure ClosedSystem.Approximate [Complete K] (s : ClosedSystem K) (c : SitedFieldEmbedding k K) {N : Type} (l : Filter N) (E : N → Extension k)
    (C : ∀ n, s.I → RankOneConstantFlag (E n).Ω) (ρ : ∀ n, RankOneConstantFlag (E n).Ω) : Prop where
  state (n) : IsState (s.P.sites {0}) (ρ n)
  tests (i) : ∃ (S : Set Site) (a b : ℝ), S.Countable ∧ ∀ n, (∀ t, On S (C n i t)) ∧ (C n i).LawSupportedIn (Icc a b)
  type : Tendsto (fun n => typeOver (E n).j (.steps (C n))) l (𝓝 (typeOver c (.steps s.C)))
  bound : ∀ b ∈ s.bounds, ∀ ε > 0, ∀ᶠ n in l, (ρ n).LawSupportedIn (Iic (b + ε))
  entropy : ∀ h ∈ s.entropies, ∀ ε > 0, ∀ᶠ n in l, h - ε ≤ entropy (ρ n)
  pair (i) : ∀ ε > 0, ∀ᶠ n in l, s.θ i - ε ≤ Flag.pair (s.P.statePower (ρ n) (s.d i)) (C n i)

def SolutionOfApproximateSolutions : Prop := ∀ (k K : Lin) [Tensor k] [Complete k] [Tensor K] [Complete K] (c : SitedFieldEmbedding k K), c.range.HasPackings → HasNoNewConstants c →
  ∀ (s : ClosedSystem K) (N : Type) (l : Filter N) [l.NeBot] (E C ρ), s.Approximate c l E C ρ →
    ∃ (E : Extension K) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ

variable {J : Type} {ι : J → Type} [∀ a, Finite (ι a)]

variable (ι) in
@[reducible] def WordIndex : List J → Type
  | [] => Unit
  | a :: w => WordIndex w × ι a

instance WordIndex.finite : ∀ w, Finite (WordIndex ι w)
  | [] => inferInstanceAs (Finite Unit)
  | a :: w => have := finite w; inferInstanceAs (Finite (WordIndex ι w × ι a))

def Spins.word (P : Spins) (X : ∀ a, L.Sub (ι a)) : ∀ w, L.Sub (WordIndex ι w)
  | [] => ⊤
  | a :: w => (P.word X w).tens (P.copy w.length (X a))

def SubspacesOfConstantSums : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ (P : Spins) (J : Type) [Finite J] (ι : J → Type) [∀ a, Finite (ι a)]
  (S : J → Set Site) (E : Extension K) (X : ∀ a, E.Ω.Sub (ι a)), (∀ a, S a ⊆ P.sites {0} ∧ On (S a) (X a)) →
    ∃ (E' : Extension K) (X' : ∀ a, E'.Ω.Sub (ι a)), E'.IsFlat ∧ (∀ a, On (S a) (X' a) ∧ rk (X a) ≤ rk (X' a)) ∧
      ∀ w Z, P.word X w ≤ E.j Z → P.word X' w ≤ E'.j Z

end GaussianFoundations.Nullstellensatz
