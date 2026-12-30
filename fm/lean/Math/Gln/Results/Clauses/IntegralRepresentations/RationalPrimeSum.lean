import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.Results.Clauses.IntegralRepresentations.PrimeSumLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open GaussianFoundations.SlidingFunctions

namespace JSum
variable {G : Type} [Group G]

theorem occurrences_eq {I : Type} [Fintype I] {d : I → ℕ} (T : ∀ i, G →* Mat (d i) ℂ) (hT : ∀ i, Irred (T i)) (f ψ : G → ℂ)
    (hf : ∀ g, f g = ∑ i, (T i g).trace) (hψ : ψ 1 = 1) :
    Consequences.occurrences f {ψ} = Nat.card {i // ∀ g, T i g = ψ g • 1} := by
  obtain ⟨n, ρ, hρ⟩ := exists_sum T
  have e : f = fun g => (ρ g).trace := funext fun g => (hf g).trans (hρ g).symm
  have hu : ∃! s, Consequences.Splits f s := by
    rw [e]
    exact GaussianFoundations.Fourth.consequences.choices.splits G n ρ
  have hs : Consequences.Splits f (Finset.univ.val.map fun (i : I) (g : G) => (T i g).trace) := by
    refine And.intro (sum_family (fun (i : I) (g : G) => (T i g).trace) hf) fun u m => ?_
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 m
    exact ⟨d i, T i, hT i, hi.symm⟩
  have hc : Classical.epsilon (Consequences.Splits f) = Finset.univ.val.map fun (i : I) (g : G) => (T i g).trace :=
    ExistsUnique.unique hu (Classical.epsilon_spec (p := Consequences.Splits f) ⟨_, hs⟩) hs
  unfold Consequences.occurrences
  rw [hc]
  refine countP_family fun i => ?_
  have k : (fun g => (T i g).trace) = ψ ↔ ∀ g, (T i g).trace = ψ g := funext_iff
  exact k.trans (trace_eq_iff (T i) (hT i) ψ hψ)

end JSum

theorem adicRepresentationSum_holds : AdicPrimeSum := by
  intro ℓ r _ R ι θ C a N I _ d T hθ hN hT hR
  have hE : Consequences.HasExponent R θ := by
    refine ⟨hθ, ?_, ⟨C, ?_⟩⟩
    · filter_upwards [Filter.eventually_ge_atTop N] with p hp pp σ hσ
      exact (hN p hp pp).1 σ hσ
    · filter_upwards [Filter.eventually_ge_atTop N] with p hp pp σ hσ
      exact ⟨a p, (hN p hp pp).2.2.1 σ hσ, (hN p hp pp).2.2.2⟩
  obtain ⟨b, hb, hO⟩ := GaussianFoundations.Fourth.consequences.cancellation ℓ r R θ ι hE
  have hm := JSum.occurrences_eq T hT (fun σ => ι (R σ).trace) (GaussianFoundations.SlidingFunctions.cyclo ι ^ ⌊θ⌋₊) hR (JSum.cyclotomic_one ι ⌊θ⌋₊)
  have he (p : ℕ) (hp : N + ℓ < p) : (Consequences.IsGoodPrime R p → p.Prime ∧ N ≤ p) ∧
      (p.Prime ∧ N ≤ p → Consequences.IsGoodPrime R p ∧ b p = a p) := by
    refine ⟨fun h => ⟨h.1, by omega⟩, fun h => ?_⟩
    obtain ⟨h₁, ⟨σ, hσ⟩, h₂, -⟩ := hN p h.2 h.1
    have hg : Consequences.IsGoodPrime R p := ⟨h.1, by omega, h₁⟩
    exact ⟨hg, Int.cast_injective (α := ℚ_[ℓ]) ((hb p σ hg hσ).symm.trans (h₂ σ hσ))⟩
  exact JSum.isBigO_congr (P := fun p => Consequences.IsGoodPrime R p) (Q := fun p => p.Prime ∧ N ≤ p) (a := b) (b := a)
    (f := fun x => x ^ (⌊θ⌋₊ + 1)) hθ hO hm (N + ℓ) he

end MainClauses.IntegralRep
