import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.ThetaCodes

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Ideles NumberField Filter Topology
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] (f : K →+* F) {w : Ideles.Place F} {M : ℕ}

theorem under_mem_above {p} : primeUnder f w ∈ primesAbove K p ↔ w ∈ primesAbove F p := by simp [mem_primeUnder]

theorem eventually_notMem {a : 𝓞 F} (n : a ≠ 0) : ∀ᶠ w : Ideles.Place F in cofinite, a ∉ w.asIdeal := by
  simpa using Ideal.finite_factors (I := Ideal.span {a}) (by simpa)

theorem norm_mem_units {u} (m : u ∈ U F 1) : classNorm f u ∈ U K 1 := by
  obtain ⟨u, m, rfl⟩ := m
  have eq (v) : ‖ev v (adeleNorm f u.1)‖ = 1 := (norm_ev_adeleNorm f v u).trans (Finset.prod_eq_one fun w _ => (m.2 w).1)
  refine ⟨ideleNorm f u, mem_level.2 ⟨(arch_adeleNorm_congr f (y := 1) (by simp [(mem_level.1 m).1])).trans (by simp), fun v => ⟨eq v, ?_⟩⟩, by simp⟩
  simpa [eq, ideleNorm, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max (ev v (adeleNorm f u.1)) (-1)

theorem norm_degOne (w : DegOne F) : classNorm f (primeClass w.1) / primeClass (primeUnder f w.1) ∈ U K 1 := by
  obtain ⟨n, -, e⟩ := exists_pnorm_eq_under f w.1
  obtain rfl := Nat.Prime.eq_one_of_pow (e ▸ w.2)
  obtain ⟨u, one, h⟩ := classNorm_primeClass f e
  exact ⟨_, atFin_mem_level.2 ⟨one, by simpa [one, sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u.1 (-1)⟩, by simp [h]⟩

theorem eq_of_pow_mem {v w : Ideles.Place F} {k : ℕ} (n : k ≠ 0) {c d} (a : c / primeClass v ∈ U F 1) (b : d / primeClass w ∈ U F 1)
    (h : c ^ k / d ^ k ∈ U F 1) : v = w := by_contra fun ne => n <| Int.natCast_eq_zero.1 <| And.left <| independent (N := 1) (m := k) (n := k) ne <| by
  rw [← QuotientGroup.eq_iff_div_mem] at *
  simpa [a, b] using h

theorem eq_of_under_eq {f g : K →+* F} (h : ∀ w : DegOne F, primeUnder f w.1 = primeUnder g w.1) : f = g := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun a => ?_)
  suffices RingOfIntegers.mapRingHom g a - RingOfIntegers.mapRingHom f a = 0 from congrArg Subtype.val (sub_eq_zero.1 this).symm
  by_contra n
  obtain ⟨R, b⟩ := ((eventually_cofinite.1 (eventually_notMem n)).image fun w => (pnorm w : ℝ)).bddAbove
  obtain ⟨x, ⟨w, l, -⟩, l'⟩ := ((PrimeFacts.exists_prime (K := F) 2 one_lt_two).and (eventually_gt_atTop R)).exists
  refine (l'.trans l).not_ge (b ⟨w.1, not_not.2 ?_, rfl⟩)
  obtain ⟨m, e⟩ : ∃ m : ℤ, RingOfIntegers.mapRingHom f a - m ∈ w.1.asIdeal := by
    have := Fact.mk w.2
    obtain ⟨m, e⟩ := mem_zmultiples_of_prime_card (G := 𝓞 F ⧸ w.1.asIdeal) (p := pnorm w.1) rfl (g' := Ideal.Quotient.mk _ (RingOfIntegers.mapRingHom f a)) one_ne_zero
    exact ⟨m, Ideal.Quotient.eq.1 (by simpa using e.symm)⟩
  have k : a - m ∈ (primeUnder g w.1).asIdeal := by rwa [← h, mem_primeUnder, map_sub, map_intCast]
  simpa using sub_mem ((mem_primeUnder g).1 k) e

theorem exists_under_eq [IsGalois ℚ F] (f : K →+* F) {p v} (a : w ∈ primesAbove F p) (b : v ∈ primesAbove K p) : ∃ g, primeUnder g w = v := by
  let := f.toAlgebra
  obtain ⟨Q, _, ⟨e⟩⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  have lies (P : Ideal (𝓞 F)) [P.IsPrime] (m : (p.1 : 𝓞 F) ∈ P) : P.LiesOver (.span {(p.1 : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.1 p.2)).2 (by simpa)
  have := lies _ (mem_primesAbove.1 a)
  have := lies Q (by simpa [e] using b)
  obtain ⟨σ, k⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (.span {(p.1 : ℤ)}) Q w.asIdeal Gal(F/ℚ)
  refine ⟨(σ : F →+* F).comp f, IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)⟩
  rw [mem_primeUnder, ← k, e]
  exact Ideal.smul_mem_pointwise_smul_iff (a := σ) (x := algebraMap _ (𝓞 F) x)

end SteinbergRankThree.Weil
