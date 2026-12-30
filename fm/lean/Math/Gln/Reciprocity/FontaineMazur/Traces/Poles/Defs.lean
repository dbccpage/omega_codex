import Gln.Reciprocity.FontaineMazur.Traces.Representation
import Gln.Reciprocity.FontaineMazur.Traces.Digits
import Gln.Reciprocity.FontaineMazur.Traces.Poles.RandomSeeds

open Finset Real PadicInt
open scoped Pointwise

namespace FontaineMazurTheory.Traces

structure Rep.HiddenShifts (R : Rep) (C : ℕ) where
  n : ℕ
  S : Digits R.ℓ n
  primes : Finset ℕ
  e : ℕ
  u : primes → ZMod (R.ℓ ^ e) → ZMod (R.ℓ ^ n)
  K : Set (ZMod (R.ℓ ^ n))
  Λ₀ : ℝ
  Λ : ℝ
  nonempty : primes.Nonempty
  card_le : C * #primes ≤ Λ₀
  pow_le : Λ₀ ^ C ≤ Λ
  good : ∀ p ∈ primes, R.Good p
  large : ∀ p ∈ primes, log Λ₀ ^ C ≤ log p
  le_k : C ≤ S.k
  le_logCardTops : C ≤ S.logCardTops
  level_le : n ≤ Λ * S.logCardTops
  carry_one : S.carry S.diff ≤ S.logCardTops / C
  carry_trace : ∀ q, R.Good q → q ≤ Λ ^ C → S.carry (toZModPow n (R.trace q 1) • S.diff) ≤ S.logCardTops / C
  zero_mem : 0 ∈ K
  carry_le : #primes * S.carry K ≤ S.logCardTops / C
  seeds_le : #primes * (e * log R.ℓ) ≤ 3 * S.logCardTops
  unseen : ∀ p : primes, ∃ s : Finset ℕ, #primes * weight s ≤ 1 / C ∧
    ∀ q, R.Good q → q ≤ 3 * ((p : ℕ) * Λ₀ ^ C) → q ∉ s → ∀ x, toZModPow n (R.trace q 1) * u p x ∈ K
  collision_le : Poles.collision (fun s : primes → ZMod (R.ℓ ^ e) =>
    ∑ p : primes, S.top (toZModPow n (R.trace p 1) * u p (s p))) ≤ exp (S.logCardTops / C - S.logCardTops)

end FontaineMazurTheory.Traces
