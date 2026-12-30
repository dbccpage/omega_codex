import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.CauchyLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.SingleLeaf

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H] [Fintype κ]
  {μ : Line P Γ H} {w : ℝ} {q : κ → σ → H → P → Cl}

theorem IsNet.local_generate (h : IsNet μ w q) (o : 0 < w) (R g) {τ : P → ℝ≥0} (s : IsSemiample τ) {y} (fn : ∀ i, IsFn ⊥ (y i))
    (b : y ∈ bounded σ w R (μ.ω g ^ (Fintype.card κ + 1) * τ)) : ∃ a : κ → σ → P → Cl, (∀ c i, IsFn ⊥ (a c i)) ∧
      (∀ c, a c ∈ bounded σ w R (μ.ω g ^ Fintype.card κ * τ)) ∧
        y - ∑ c, a c * (q c · g) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • (μ.ω g ^ (Fintype.card κ + 1) * τ)) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT κ
  have : Nonempty {g : P → Cl // IsFn ⊥ g} := ⟨_, isFn_zero⟩
  suffices ∀ᶠ i in σ.𝒰, ∃ a : κ → {g : P → Cl // IsFn ⊥ g}, (∀ c, ∀ z ∈ region P R, ‖(a c).1 z‖₊ ≤ (μ.ω g z ^ Fintype.card κ * τ z) ^ expo w i) ∧
      ∀ z ∈ region P R, ‖y i z - ∑ c, (a c).1 z * q c i g z‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ * (μ.ω g z ^ (Fintype.card κ + 1) * τ z)) ^ expo w i by
    obtain ⟨a, k⟩ := Filter.skolem.1 this
    exact ⟨fun c i => a i c, fun c i => (a i c).2, fun c => k.mono fun _ h => h.1 c, k.mono fun _ h => by simpa using h.2⟩
  filter_upwards [h.exact o o (g := g) (ρ := fun i _ z => τ z ^ expo w i) (s.nefSeq R w), mem_bounded.1 b] with i k b
  unfold Line.term at k
  obtain ⟨x, u, v⟩ := k (expo w i) (Pi.single .univ (y i))
    (fun S => by
      obtain rfl | n := eq_or_ne S .univ
      exacts [by rw [Pi.single_eq_same]; exact ⟨fn i, fun z r => (b z r).trans_eq (by simp; ring)⟩, by simp [n]])
    fun S => by
      rw [Half.koszul, Finset.sum_eq_zero fun c _ => by rw [Pi.single_eq_of_ne (fun e => by simpa using congrArg (c ∈ ·) e), mul_zero]]; simp
  refine ⟨fun c => ⟨fun z => (-1) ^ (Finset.univ.filter (· < c)).card * x (Finset.univ.erase c) z, (isFn_one.neg.pow _).mul (u _).1⟩,
    fun c z r => ?_, fun z r => ?_⟩
  · have := (u (Finset.univ.erase c)).2 z r
    rw [← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ c)]
    generalize (Finset.univ.erase c).card = j at this; convert this using 1 <;> simp; ring
  · convert (v .univ).2 z r using 1
    · simp [Half.koszul, mul_right_comm]
    · simp; ring

end SteinbergRankThree.Picard
