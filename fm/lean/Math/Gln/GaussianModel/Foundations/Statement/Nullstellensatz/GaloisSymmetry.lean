import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

namespace GaussianFoundations.Nullstellensatz
open Galois Set
open scoped Matrix

section
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {n : ℕ}

structure Spins.IsSpin (P : Spins) (i : SitedFieldEmbedding K L) (γ : Galois.Action G L) (u : Label L G) : Prop where
  faithful : γ.Faithful
  fixed : γ.fixed = i.range
  normal : γ.Normal u
  «on» : u.In (On (P.sites {0}))

def Spins.IsCoupling (P : Spins) (π : G →* Matrix.unitaryGroup (Fin n) ℂ) (β : ℝ) (u : Label L G) (C : RankOneConstantFlag L) : Prop :=
  ∃ w : Label L (G × G), w.map Prod.fst = u ∧ w.map Prod.snd = u.image (P.copy 1) ∧ ∀ t, C t = w {p | t ≤ β * ((π p.1).1ᴴ * (π p.2).1).trace.re}

structure Spins.Breaks (P : Spins) (C : RankOneConstantFlag K) (i : SitedFieldEmbedding K L) (γ : Galois.Action G L) : Prop where
  nonempty : ∃ ρ, P.Maximises 2 C i ρ
  lies (E : Extension L) (ρ' : RankOneConstantFlag E.Ω) : P.Maximises 2 C (E.j.comp i) ρ' ↔ ∃ ρ, P.Maximises 2 C i ρ ∧ img E.j.toEmb ρ = ρ'
  generates (ρ) : P.Maximises 2 C i ρ → i.range ⊔ ⨆ t, .single (ρ t) = ⊤
  transitive (ρ) : P.Maximises 2 C i ρ → BijOn (fun g => img (γ g).toEmb ρ) univ {ρ' | P.Maximises 2 C i ρ'}

end

def CompactGroupAsGaloisGroup : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (n : ℕ) (π : G →* Matrix.unitaryGroup (Fin n) ℂ), Continuous π → Function.Injective π → ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (K L : Lin) [Tensor K] [Complete K] [Tensor L] [Complete L] (P : Spins) (i : SitedFieldEmbedding K L) (γ : Galois.Action G L) (u : Label L G),
      Rich K → P.IsSpin i γ u → ∃ C : RankOneConstantFlag K, P.IsTest 2 C ∧ P.IsCoupling π β u (img i.toEmb C) ∧ P.Breaks C i γ

def CompactLieGroupMeetsHypotheses : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G], NoSmallSubgroups G → (∃ (n : ℕ) (π : G →* Matrix.unitaryGroup (Fin n) ℂ), Continuous π ∧ Function.Injective π) ∧
    ∃ (K L : Lin) (_ : Tensor K) (_ : Complete K) (_ : Tensor L) (_ : Complete L) (P : Spins) (i : SitedFieldEmbedding K L) (γ : Galois.Action G L) (u : Label L G),
      Rich K ∧ P.IsSpin i γ u

end GaussianFoundations.Nullstellensatz
