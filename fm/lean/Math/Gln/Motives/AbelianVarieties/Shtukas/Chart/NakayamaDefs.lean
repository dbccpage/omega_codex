import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs

namespace ShtukaTheory
open Filter MeasureTheory

class Nakayama : Prop where
  out {W : HeightedPlaceSystem} {I : Index} {R P M κ : Type} [CommRing R] [Adic R] [Fintype κ]
    [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {X Q : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] {n t : I → ℕ} {Z : ∀ i, W.Flag (X i)}
    {H Δ : I → ℝ} {k e : ℕ} (φ : I → κ → P →ₗ[R] M) (d : ∀ i, X i →+ Q i) (p : ∀ i, X i →+ Res R P (n i))
    (μ : κ → I → Measure W.Place) : I.Modulus n → t ≤ n →
    Module.finrank R P = Fintype.card κ * Module.finrank R M →
    (∀ᶠ i in I.𝒰, ∀ y : κ → M, ∃ x, ∀ j, φ i j x = (Adic.L R : R) ^ e • y j) →
    (∀ i, Set.BijOn (p i) (d i).ker (Res.down R P (n i) (t i)).ker) →
    (W.generic I).State Z → W.Light Z H → 4 ≤ k → (∀ j, W.Load (μ j) Δ fun i => H i * I.U i ^ k) →
    (∀ j, ∃ᶠ ω in I.nearly (μ j), ∃ g : I → P →ₗ[R] M,
      (∀ᶠ i in I.𝒰, ∃ c : κ → R, g i = φ i j + (Adic.L R : R) • ∑ l, c l • φ i l) ∧
      (W.fibre I ω Δ).rk Z (fun i => (d i).prod ((Res.map (n i) (g i)).comp (p i))) ≤ (W.fibre I ω Δ).rk Z d) →
    (W.generic I).rk Z (fun i => .id (X i)) ≤ (W.generic I).rk Z d

theorem HeightedPlaceSystem.nakayama [Nakayama] (W : HeightedPlaceSystem) {I : Index} {R P M κ : Type} [CommRing R] [Adic R] [Fintype κ]
    [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {X Q : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] {n t : I → ℕ} {Z : ∀ i, W.Flag (X i)}
    {H Δ : I → ℝ} {k e : ℕ} (φ : I → κ → P →ₗ[R] M) (d : ∀ i, X i →+ Q i) (p : ∀ i, X i →+ Res R P (n i))
    (μ : κ → I → Measure W.Place) (hn : I.Modulus n) (ht : t ≤ n)
    (rank : Module.finrank R P = Fintype.card κ * Module.finrank R M)
    (onto : ∀ᶠ i in I.𝒰, ∀ y : κ → M, ∃ x, ∀ j, φ i j x = (Adic.L R : R) ^ e • y j)
    (bij : ∀ i, Set.BijOn (p i) (d i).ker (Res.down R P (n i) (t i)).ker)
    (state : (W.generic I).State Z) (light : W.Light Z H) (hk : 4 ≤ k)
    (load : ∀ j, W.Load (μ j) Δ fun i => H i * I.U i ^ k)
    (kills : ∀ j, ∃ᶠ ω in I.nearly (μ j), ∃ g : I → P →ₗ[R] M,
      (∀ᶠ i in I.𝒰, ∃ c : κ → R, g i = φ i j + (Adic.L R : R) • ∑ l, c l • φ i l) ∧
      (W.fibre I ω Δ).rk Z (fun i => (d i).prod ((Res.map (n i) (g i)).comp (p i))) ≤ (W.fibre I ω Δ).rk Z d) :
    (W.generic I).rk Z (fun i => .id (X i)) ≤ (W.generic I).rk Z d :=
  Nakayama.out φ d p μ hn ht rank onto bij state light hk load kills

end ShtukaTheory
