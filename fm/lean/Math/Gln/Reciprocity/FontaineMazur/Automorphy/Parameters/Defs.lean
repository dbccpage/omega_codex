import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Defs

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters

def rationals : CharactersWithLocalConditions.Fld := ⊥

def ratEquiv : rationals ≃+* ℚ := (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).toRingEquiv

instance : NumberField rationals := .of_ringEquiv ℚ _ ratEquiv.symm

instance : IsTotallyReal rationals := IntermediateField.isTotallyReal_bot CharactersWithLocalConditions.Qb

def intEquiv : 𝓞 rationals ≃+* ℤ := (RingOfIntegers.mapRingEquiv ratEquiv).trans Rat.ringOfIntegersEquiv

theorem prime_natCast (p : Nat.Primes) : Prime ((p : ℕ) : 𝓞 rationals) :=
  (MulEquiv.prime_iff intEquiv).1 (by rw [map_natCast]; exact Nat.prime_iff_prime_int.1 p.2)

def placeAt (p : Nat.Primes) : HeightOneSpectrum (𝓞 rationals) :=
  ⟨.span {((p : ℕ) : 𝓞 rationals)}, (Ideal.span_singleton_prime (prime_natCast p).ne_zero).2 (prime_natCast p),
    mt Ideal.span_singleton_eq_bot.1 (prime_natCast p).ne_zero⟩

def realPlace : AutomorphicRepresentationsGL.RP rationals := ⟨.mk ((Rat.castHom ℂ).comp ratEquiv.toRingHom), IsTotallyReal.isReal _⟩

abbrev pointAt (p : Nat.Primes) : WeilDeligneTheory.Pt := WeilDeligneTheory.ptV rationals (placeAt p)

def chosen (p : Nat.Primes) : PrimeAbove CharactersWithLocalConditions.Qb p := ⟨(pointAt p).P, (pointAt p).max,
  map_natCast (algebraMap (𝓞 rationals) CharactersWithLocalConditions.Zb) p ▸ (pointAt p).ov.ge (Ideal.mem_span_singleton_self _)⟩

structure IsBlockOf {p : Nat.Primes} (b : Block (chosen p)) (a : WeilDeligneTheory.IrrF (pointAt p) × ℝ) : Prop where
  power : b.power = a.1.2
  shift : b.shift.re = a.2
  trace : ∀ {j φ}, HasDegree j φ → a.1.1.1 φ.val = (b.rep φ).trace * (((p : ℕ) : ℂ) ^ (-(b.shift.im * Complex.I))) ^ j

def realBlock : SymmetricPowerDeduction.RI × ℝ → RealType × ℂ
  | (.inl (e, t), x) => (.character e, x + t * Complex.I)
  | (.inr (k, t), x) => (.induced k, x + t * Complex.I)

structure Writes (P : Parameter chosen) (φ : TotallyRealAndCMFunctoriality.Fam rationals) : Prop where
  finite : ∀ p, Multiset.Rel IsBlockOf (P.finite p) (φ.fin (placeAt p))
  real : P.real = (φ.re realPlace).map realBlock

def cuspidal : Set (Parameter chosen) := {P | ∃ π : AutomorphicRepresentationsGL.UC rationals, TotallyRealAndCMFunctoriality.Tempered π ∧ Writes P (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π)}

end FontaineMazurTheory.Automorphy.Parameters
