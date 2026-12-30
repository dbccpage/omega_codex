import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.Frobenius
import Gln.Motives.AbelianVarieties.Weights.Defs.ClassFunction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Galois
open NumberField Weights.Statement
open Motives.Galois (Qbar eq_of_sub_mem)
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem continuous_cyc : Continuous (cyc ℓ) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ ℚ Qbar)

theorem cyc_eq {p e : ℕ} (hp : p.Prime) (h2 : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} {P : Ideal (𝓞 Qbar)} (hP : P.IsPrime)
    (hpP : ↑p ∈ P) (h : ∀ x, σ • x - x ^ e ∈ P) : cyc ℓ σ = e := by
  have := NeZero.pos ℓ
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ n)
  let z : 𝓞 Qbar := ⟨ζ, hζ.isIntegral (by positivity)⟩
  have hz : z ^ ℓ ^ n = 1 := RingOfIntegers.ext hζ.1
  have hn : ((ℓ ^ n : ℕ) : 𝓞 Qbar) ∉ P := by
    intro hn
    have c : IsCoprime (p : 𝓞 Qbar) ((ℓ ^ n : ℕ) : 𝓞 Qbar) :=
      (((Nat.coprime_primes hp Fact.out).2 h2).pow_right n).cast
    obtain ⟨a, b, c⟩ := c
    exact hP.one_notMem (c ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hn))
  have h1 : σ ζ = ζ ^ e := RingOfIntegers.ext_iff.1 (eq_of_sub_mem
    (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hn (h z))
  have h3 : σ ζ = ζ ^ ((cyc ℓ σ).toZModPow n).val := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h1)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

theorem cyc_frobenius {p : ℕ} (hp : p.Prime) (h2 : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ) : cyc ℓ σ = p := by
  obtain ⟨P, hP, hpP, h⟩ := h
  exact cyc_eq hp h2 hP hpP h

theorem cyc_inertia {p : ℕ} (hp : p.Prime) (h2 : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsInertia p σ) : cyc ℓ σ = 1 := by
  obtain ⟨P, hP, hpP, h⟩ := h
  simpa using cyc_eq (e := 1) hp h2 hP hpP (by simpa using h)

end Weights.Galois
