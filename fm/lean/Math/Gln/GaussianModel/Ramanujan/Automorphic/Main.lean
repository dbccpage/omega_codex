import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Main
import Gln.GaussianModel.Ramanujan.Automorphic.QuadraticExtension
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Existence
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import Gln.GaussianModel.Ramanujan.Automorphic.Tempered

namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement
variable {n : ℕ}

theorem infinite_places (E : Type) [Field E] [NumberField E] : Infinite (Place E) := by
  refine ⟨fun _ => ?_⟩
  choose below prime m using exists_below (E := E)
  obtain ⟨p, h, new⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finite (Set.finite_range below)
  have := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.1 h)
  obtain ⟨P, _, o⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)))
  have mem : (p : 𝓞 E) ∈ P := by simpa using o.over.le (Ideal.mem_span_singleton_self _)
  let v : Place E := ⟨P, ‹_›, fun z => h.ne_zero (by simpa [z] using mem)⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem ((Nat.coprime_primes (prime v) h).2 fun e => new ⟨v, e⟩).cast (m v) mem

theorem ramanujan_of_beyond (h : RamanujanBeyondDegreeOne n) (change : QuadraticBaseChange n) : Ramanujan n := fun E _ _ v _ α c s i => by
  obtain ⟨φ, c, s, central, all⟩ := exists_central c s
  have := infinite_places E
  obtain ⟨u, ⟨_, un⟩, ne⟩ := (all.and (Filter.eventually_cofinite_ne v)).exists
  obtain ⟨L, _, _, _, d, ⟨t, ramified⟩, w, inert⟩ := exists_quadratic ne
  obtain ⟨Φ, c, s⟩ := change E L d u v t w ramified inert φ α c central un.1 s
  have := h L w Φ _ c s (by rw [← inert, absNorm_map d]; exact Nat.Prime.not_prime_pow le_rfl) i
  rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this

theorem beyond_of_ne_two [LocalLaw] (ne : n ≠ 2) : RamanujanBeyondDegreeOne n :=
  (le_or_gt 3 n).elim beyond_of_three_le fun _ E _ _ v φ α c s _ => ramanujan_of_le_one (by omega) E v φ α c s

end RamanujanBound.Cusp
