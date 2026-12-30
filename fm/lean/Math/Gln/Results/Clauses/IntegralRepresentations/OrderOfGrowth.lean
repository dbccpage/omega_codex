import Gln.Results.Clauses.IntegralRepresentations.AdmissibleSystems
import Gln.Results.Clauses.IntegralRepresentations.OrderOfGrowthLemmas

set_option autoImplicit false

namespace MainClauses.IntegralRep
namespace OrderOfGrowthLemmas

theorem unit_factorAtInfinity (hinf : St_infinity_bound) {a : ℝ → ℂ} {B : ℝ} (ha : Measurable a) (hB : ∀ ξ, ‖a ξ‖ ≤ B) :
    GrowthUnit (GaussianFoundations.Statement.factorAtInfinity a) := by
  have h := unit_exp (hinf a B ha hB)
  exact h

theorem unit_factorAt {a : ℝ → ℂ} {B : ℝ} (hB : ∀ ξ, ‖a ξ‖ ≤ B) {p : ℕ} (hp : p.Prime) : GrowthUnit (GaussianFoundations.Statement.factorAt a p) := by
  have hc := fun j : ℕ+ => norm_div_pnat_le (hB (((j : ℕ) : ℝ) * Real.log p)) j
  have h := unit_exp_of_bounded (series_bounded hp.two_le hc)
  exact h

variable {k : IntermediateField ℚ Qbar} [NumberField k]

theorem unit_factorsOver (hpl : St_places) (X : Set (Place k)) {α : Place k → Multiset ℂ} (hα : ∀ v, ∀ z ∈ α v, ‖z‖ ≤ 1) {p : ℕ}
    (hp : p.Prime) : GrowthUnit (GaussianFoundations.SlidingFunctions.Consequences.factorsOver X α p) := by
  have hu := fun v : Place k => unit_factorOf ((hpl k).two_le v) (hα v)
  have h := unit_finprod (finite_over hpl X hp) hu
  exact h

theorem growth_of_isLFunction (hinf : St_infinity_bound) (hpl : St_places) {X : Set (Place k)} {α : Place k → Multiset ℂ} {d m : ℕ}
    {F : ℂ → ℂ} (hF : GaussianFoundations.SlidingFunctions.Consequences.IsLFunction X α d m F) (hα : ∀ v, ∀ z ∈ α v, ‖z‖ ≤ 1) : Growth F (1 / 2) := by
  obtain ⟨a, N, Q, _, Λ, ha, hB, hQ, _, hΛ, _, ho, _⟩ := hF.completed
  have hp := fun (p : ℕ) (hp : p ∈ N.primesBelow) =>
    (unit_factorAt hB (Nat.prime_of_mem_primesBelow hp)).div (unit_factorsOver hpl X hα (Nat.prime_of_mem_primesBelow hp))
  have hu := (((unit_pow m).mul (unit_cpow hQ)).mul (unit_factorAtInfinity hinf ha hB)).mul (unit_prod N.primesBelow hp)
  exact hu.cancel (growth_of_plane ho) F fun s hs => (hΛ s hs).2

end OrderOfGrowthLemmas

theorem adicLFunctionGrowth_of_hypotheses (h₁ : St_infinity_bound) (h₂ : St_places) (h₃ : St_sub_facts) (h₄ : St_series) (h₅ : St_flag_charpoly)
    (h₆ : St_split_unique) (h₇ : St_iso_charpoly) : AdicLFunctionGrowth := by
  intro k _ ℓ r d _ R ι T B α F hR hT hB hg hα hF
  obtain ⟨S, hS, U, hU⟩ := AdmissibleSystemComparison.exists_motive (k := k) h₃ h₄ h₅ h₆ R ι T hR hT
  obtain ⟨G, hG⟩ := GaussianFoundations.Fourth.riemann.1 k ℓ S ι U
  have hc := (GaussianFoundations.Fourth.consequences.choices.good k ℓ S).2
  have hL := AdmissibleSystemComparison.isPartialLWithoutPole_compl_weight_zero (AdmissibleSystemComparison.unitaryFactor (k := k) U.ρ (GaussianFoundations.SlidingFunctions.Consequences.frobAt (k := k))) {v : Place k | S.GoodAt v} G
    hG.hasProd hG.holomorphic hG.riemann hG.count
  have ho := OrderOfGrowthLemmas.growth_of_isLFunction (k := k) h₁ h₂ hG fun v =>
    OrderOfGrowthLemmas.norm_le_of_mem_map (U.ρ (GaussianFoundations.SlidingFunctions.Consequences.frobAt (k := k) v)).charpoly.roots
  have h := OrderOfGrowthLemmas.growth_of_iso (k := k) h₂ h₃ h₇ ι T U.ρ hU B {v : Place k | S.GoodAt v} hB (fun v hv => hS.good v (hg v hv))
    (GaussianFoundations.SlidingFunctions.Consequences.frobAt (k := k)) (fun v hv σ hσ => (hc v σ (hS.good v (hg v hv)) hσ).2 ι U) U.IsPower Iff.rfl G hL ho
  exact h α F hα hF

end MainClauses.IntegralRep
