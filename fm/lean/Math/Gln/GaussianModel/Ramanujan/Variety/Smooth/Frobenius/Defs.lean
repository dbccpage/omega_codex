import Mathlib

noncomputable section
namespace RamanujanBound
variable (R : Type*) [CommRing R] (p : ℕ) {ι : Type*}

class CharDvd : Prop where
  out : (p : R) = 0

instance (priority := low) [CharP R p] : CharDvd R p := ⟨CharP.cast_eq_zero R p⟩

variable {R} in
theorem CharDvd.map [h : CharDvd R p] {S : Type*} [CommRing S] (f : R →+* S) : CharDvd S p := ⟨by rw [← map_natCast f, h.out, map_zero]⟩

instance [CharDvd R p] (S : Submonoid R) : CharDvd (Localization S) p := .map p (algebraMap R _)
instance [CharDvd R p] (I : Ideal R) : CharDvd (R ⧸ I) p := .map p (algebraMap R _)

def frob [hp : Fact p.Prime] [h : CharDvd R p] (n : ℕ) : R →+* R where
  toMonoidHom := powMonoidHom (p ^ n)
  map_zero' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
  map_add' a b := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out a b n
    simpa [h.out] using e

@[simp] theorem frob_apply [Fact p.Prime] [CharDvd R p] (n : ℕ) (a : R) : frob R p n a = a ^ p ^ n := rfl

class FFinite : Prop where
  out : ∃ (n : ℕ) (e : Fin n → R), ∀ a, ∃ c : Fin n → R, ∑ i, c i ^ p * e i = a

variable {R}

def smallMonomial [Fintype ι] (v : ι → R) {Q : ℕ} (α : ι → Fin Q) : R := ∏ i, v i ^ (α i : ℕ)

def IsFrobBasis [Fintype ι] (Q : ℕ) (e : ι → R) : Prop := Function.Bijective fun c : ι → R => ∑ i, c i ^ Q * e i

abbrev IsPBasis [Fintype ι] [DecidableEq ι] (v : ι → R) : Prop := IsFrobBasis p (smallMonomial (Q := p) v)

structure FrobDual [Fintype ι] (Q : ℕ) (e : ι → R) (s : R) where
  θ : ι → R →+ R
  θ_mul (i : ι) (a f : R) : θ i (a ^ Q * f) = a * θ i f
  θ_self (i : ι) : θ i (e i) = s
  θ_ne {i j : ι} : i ≠ j → θ i (e j) = 0
  sum_θ (f : R) : ∑ i, θ i f ^ Q * e i = s ^ Q * f

end RamanujanBound
