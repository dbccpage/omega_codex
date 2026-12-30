import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Forms
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Unramified
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Defs

open NumberField IsDedekindDomain Filter FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc

namespace FontaineMazurTheory.Automorphy.Parameters

theorem residueChar_placeAt (p : Nat.Primes) : (placeAt p).residueChar = p :=
  (Nat.prime_dvd_prime_iff_eq (placeAt p).residueChar_prime p.2).1 ((Completion.natCast_mem_iff _ _).1 (Ideal.mem_span_singleton_self _))

private theorem primesEquiv_eq (v : HeightOneSpectrum (𝓞 ℚ)) : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = v.residueChar :=
  (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv v).2 v.residueChar_prime).1 <| (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).2 <| by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) ((Completion.natCast_mem_iff v _).2 dvd_rfl)

variable [Correspondence]

theorem tempered_of_sat {π : AutomorphicRepresentationsGL.UC rationals} {p : Nat.Primes} (unr : Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (placeAt p)))
    (unit : ∀ z ∈ sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (placeAt p)), ‖z‖ = 1) : TotallyRealAndCMFunctoriality.Tempered π := by
  refine Correspondence.transfers.c3c rationals π (.inl ⟨placeAt p, fun c mem => ?_⟩)
  obtain ⟨a : WeilDeligneTheory.IrrF (pointAt p) × ℝ, ha, mem⟩ := Multiset.mem_bind.1 mem
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 mem
  obtain ⟨zero, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a ha
  have lt : i < a.1.2 + 1 := Multiset.mem_range.1 hi
  have one : ‖a.1.1.1 (WeilDeligneTheory.Phi (pointAt p).k (pointAt p).P) * ((pointAt p).q : ℂ) ^ (-(a.2 : ℂ))‖ = 1 := unit _ (Multiset.mem_map_of_mem _ ha)
  rw [norm_mul, unr.norm WeilDeligneTheory.weil _, one_mul, q_pointAt, Complex.norm_natCast_cpow_of_pos p.2.pos, ← Real.rpow_zero (p : ℕ),
    Real.rpow_right_inj (mod_cast p.2.pos) (mod_cast p.2.ne_one)] at one
  change a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) = 0
  simpa [zero, show i = 0 by omega] using one

theorem exists_isOf (f : RamanujanSelberg.Form ℚ) (almost : f.IsTemperedAtAlmostAllPlaces) : ∃ P ∈ cuspidal, P.IsOf f := by
  obtain ⟨n, pos, ψ, cusp⟩ := f
  obtain ⟨place, π₀, -, char, unitary, -, down, -⟩ := Completion.Equations.exists_copy ratEquiv pos cusp
  let π : AutomorphicRepresentationsGL.UC rationals := ⟨⟨n, π₀⟩, pos, unitary⟩
  have satake {p Y} (h : RamanujanSelberg.Sat (Rat.HeightOneSpectrum.primesEquiv.symm p) ψ Y) :
      Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (placeAt p)) ∧ sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (placeAt p)) = Y := by
    obtain ⟨q, e⟩ := placeAt_bijective.2 (place (Rat.HeightOneSpectrum.primesEquiv.symm p))
    obtain rfl : q = p := Subtype.ext (by rw [← residueChar_placeAt q, e, char, ← primesEquiv_eq, Equiv.apply_symm_apply])
    obtain ⟨α, hecke, rfl⟩ : Completion.Equations.HasSatake (placeAt q) π₀ Y := e ▸ down _ _ h
    exact sat_of_heckeM (π := π) hecke
  replace almost := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective.tendsto_cofinite.eventually almost
  obtain ⟨P, writes⟩ := exists_writes (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π)
  obtain ⟨p, Y, h, unit⟩ := almost.exists
  exact ⟨P, ⟨π, tempered_of_sat (satake h).1 ((satake h).2.symm ▸ unit), writes⟩, almost.mono fun p k =>
    ⟨k.imp fun _ => And.left, fun Y h j g deg => by rw [writes.trace_of_unr (satake h).1 deg, (satake h).2]⟩⟩

end FontaineMazurTheory.Automorphy.Parameters
