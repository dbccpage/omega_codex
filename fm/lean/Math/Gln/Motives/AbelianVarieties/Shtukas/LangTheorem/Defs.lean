import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice

noncomputable section
namespace ShtukaTheory
open Filter

variable {I : Index} {S : I → System} {R M Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [Fintype κ]

variable (I R) in
def Index.Independent (x : κ → I → M) : Prop := ∀ m : κ → I → ℤ, (∀ j, I.Moderate fun i => m j i) →
  I.Null R (fun i => ∑ j, m j i • x j i) → ∀ j, ∀ᶠ i in I.𝒰, m j i = 0

namespace Fibre
variable [NoisesExist] (φ : Fibre I S) (Z : ∀ i, (S i).Boxes R M) (g : I → M →ₗ[R] Q) (x : κ → I → M) (τ : κ → ℝ)

abbrev part (T : ℝ) : AddSubgroup (φ.Hat R M) := φ.ball Z T ⊓ (φ.act g).ker

abbrev partMod (n t : I → ℕ) : AddSubgroup (φ.E fun i => Res R M (n i)) :=
  (φ.N fun i => Z i (n i) (t i)) ⊓ (φ.hom fun i => Res.map (n i) (g i)).ker

structure Spans (T : ℝ) : Prop where
  mem (j) : ∀ᶠ i in I.𝒰, g i (x j i) = 0
  vec (j) : φ.Vec Z (x j) (τ j)
  independent : I.Independent R x
  span {T' y} : T' ≤ T → y ∈ φ.ball Z T' → φ.act g y = 0 → ∃ c : κ → φ.Hat R R,
    (∀ j, c j ∈ φ.ball (fun i => (S i).β R) (T' - τ j)) ∧ ∑ j, φ.act (fun i => .toSpanSingleton R M (x j i)) (c j) = y
  direct {a} {c : κ → φ.Hat R R} : (∀ j, c j ∈ φ.ball (fun i => (S i).β R) a) →
    ∑ j, φ.act (fun i => .toSpanSingleton R M (x j i)) (c j) = 0 → c = 0
  stable : ∃ n, I.Modulus n ∧ ∀ y ∈ φ.ball Z T, φ.proj n (φ.act g y) = 0 → φ.act g y = 0

structure IsBasis : Prop where
  spans (T) : φ.Spans Z g x τ T
  inverse : ∃ (m : I → ℤ) (a : ℝ) (c : κ → I → M →ₗ[R] R), I.IntSize m a ∧ a ≤ ∑ j, τ j ∧ ∀ᶠ i in I.𝒰,
    (∀ y, g i y = 0 → ∑ j, c j i y • x j i = m i • y) ∧ ∀ j, c j i (x j i) = m i ∧ ∀ k ≠ j, c j i (x k i) = 0
  coords {y : I → M} {a : ℝ} : I.Null R (fun i => g i (y i)) → φ.Vec Z y a → ∃ (d : I → ℤ) (u : κ → I → ℤ),
    (∀ i, 0 < d i) ∧ I.IntSize d 0 ∧ (∀ j, I.SizeLE (fun i => u j i) (a - τ j)) ∧
    I.Null R fun i => d i • y i - ∑ j, u j i • x j i

end Fibre

open Shtuka in
class HeightedPlaceSystem.HasLang [NoisesExist] (W : HeightedPlaceSystem) : Prop where
  lang {I : Index} {R O Q : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
      [Module.Free R Q] [Module.Finite R Q] {V : I → GalRep R O} {tr} {g : I → O →ₗ[R] Q} {v : I → AlgebraicPrime} {σ : I → GalQ}
      {ω : I → W.Place} {T : ℝ} :
    Shtuka.Small V tr → Anchored W V v σ ω → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) →
    (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (v i).frob) z) → 0 < T →
    (W.fibre I ω 0).Closed (Z W V 1) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) →
    (∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ (v i).p) →
      (W.fibre I ω 0).partMod (Z W V s) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) n t =
      (W.fibre I ω 0).partMod (Z W V 1) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) n t) →
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), k + Module.finrank R Q ≤ Module.finrank R O ∧
      (∀ j i, g i (x j i) = 0) ∧ (∀ j, τ j ∈ Set.Ico 0 T) ∧
      ∑ j, (T - τ j) = (W.fibre I ω 0).hdim ((W.fibre I ω 0).part (Z W V 1) (fun i => g i ∘ₗ (V i).conj (σ i)⁻¹) T) ∧
      ∀ σ' ω' Δ, Anchored W V v σ' ω' → I.Negligible Δ → (W.fibre I ω' Δ).Spans (Z W V 1)
        (fun i => g i ∘ₗ (V i).conj (σ' i)⁻¹) (fun j i => (V i).conj (σ' i) (x j i)) τ T
  isBasis {I : Index} {R M Q : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [Module.Free R M]
      [Module.Finite R M] [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q] {φ : W.Fibre I}
      {Y : I → W.Boxes R M} {g : I → M →ₗ[R] Q} {k : ℕ} {x : Fin k → I → M} {τ : Fin k → ℝ} {T : ℝ} :
    φ.IsLattice Y → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) → φ.Spans Y g x τ T → (∀ j, τ j < T) →
    k + Module.finrank R Q = Module.finrank R M → φ.IsBasis Y g x τ

end ShtukaTheory
