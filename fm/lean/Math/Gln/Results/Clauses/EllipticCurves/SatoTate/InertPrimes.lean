import Gln.Results.Clauses.EllipticCurves.SatoTate.ArithmeticSteps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.PureRepresentations
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.NormalisedTraces

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic

namespace MainClauses.ArithmeticGeometry.Law

theorem sign_cases {K : Type} [Field K] {D : ℤ} {s : AlgebraicClosure K} (sq : s ^ 2 = D) (g : Gal(AlgebraicClosure K/K)) : g s = s ∨ g s = -s :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sq, map_intCast])

theorem st_inert : St_inert := by
  classical
  intro K _ _ D s sq out
  have := FontaineMazurTheory.DeRham.Kummer.isGalois_rat K (AlgebraicClosure K)
  have s0 : s ≠ 0 := fun e => out ⟨0, by rw [e, map_zero]⟩
  have ne : -s ≠ s := fun e => s0 (by linear_combination (-1 / 2 : AlgebraicClosure K) * e)
  obtain ⟨ε, hε⟩ : ∃ ε : Gal(AlgebraicClosure K/K) →* ℤˣ, ∀ g, ε g = if g s = s then 1 else -1 :=
    ⟨MonoidHom.mk' (fun g => if g s = s then 1 else -1) fun g h => by
      rcases sign_cases sq g with a | a <;> rcases sign_cases sq h with b | b <;> simp [AlgEquiv.mul_apply, a, b, ne], fun _ => rfl⟩
  let ρ : Gal(AlgebraicClosure K/K) →* GL (Fin 1) (PadicAlgCl 2) := (Units.map (Int.castRingHom (Matrix (Fin 1) (Fin 1) (PadicAlgCl 2))).toMonoidHom).comp ε
  have val (g) : (ρ g).val = ((ε g).val : Matrix (Fin 1) (Fin 1) (PadicAlgCl 2)) := rfl
  have tr (g) : (ρ g).val.trace = (ε g).val := by
    rw [val, hε]
    split_ifs <;> simp
  have ch (g) : (ρ g).val.charpoly = X - C ((ε g).val : PadicAlgCl 2) := by
    rw [← tr]
    simp [Matrix.charpoly, Matrix.trace]
  have one {g} (h : g s = s) : ρ g = 1 := by
    show Units.map _ (ε g) = 1
    rw [hε, if_pos h, map_one]
  have cont : Continuous ρ := continuous_of_continuousAt_one ρ ((continuousAt_const (y := 1)).congr
    (mem_of_superset ((stabilizer_isOpen_of_isIntegral (K := K) s).mem_nhds (one_mem _)) fun g h => (one h).symm))
  have D0 : D ≠ 0 := fun e => s0 (by simpa [e] using sq)
  have fin : {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ Ideal.span {((4 * D : ℤ) : 𝓞 K)}}.Finite :=
    Ideal.finite_factors (by simpa using D0)
  have int : IsIntegral ℤ s := IsIntegral.of_pow two_pos (sq ▸ isIntegral_algebraMap (R := ℤ))
  have unr (𝔭) (h : 𝔭 ∉ fin.toFinset) : IsUnramified ρ 𝔭 := fun 𝔓 max lies σ mem => one ((sign_cases sq σ).resolve_right fun e => h (by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_span_singleton, lies.over, Ideal.under_def, Ideal.mem_comap]
    have m := 𝔓.pow_mem_of_mem (mem ⟨s, int⟩) 2 two_pos
    convert m using 1
    apply RingOfIntegers.coe_injective
    rw [map_intCast, map_intCast]
    show _ = (σ s - s) ^ 2
    rw [e]
    push_cast
    linear_combination -4 * sq))
  have arith : IsArithmeticTrace 0 fun σ => (ρ σ).val.trace := isArithmeticTrace_of_polynomials (j := algebraMap ℚ (PadicAlgCl 2)) (S := fin.toFinset)
    (P := fun 𝔭 => (X - C (ε (frob (AlgebraicClosure K) 𝔭)).val).map (Int.castRingHom ℚ)) cont (fun 𝔭 h 𝔓 max lies => ⟨unr 𝔭 h 𝔓 max lies, fun σ hσ => by
      obtain ⟨γ, e⟩ := (isFrobenius_frob (AlgebraicClosure K) 𝔭).exists_conj (φ' := σ⁻¹) ⟨𝔓, max, lies, by rwa [inv_inv]⟩ (unr 𝔭 h)
      rw [e, ch, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      simp⟩)
    (fun 𝔭 _ n => by
      rw [coeff_map]
      exact isIntegral_algebraMap (R := ℤ))
    fun 𝔭 _ e α root => by
      have := isRoot_of_mem_roots root
      rw [hε] at this
      split_ifs at this
      · simp [sub_eq_zero] at this
        simp [this]
      · simp [add_eq_zero_iff_eq_neg] at this
        simp [this]
  obtain ⟨ι⟩ := Etale.nonempty_embedding 2
  have mean := arith.hasNaturalMean_zero ⟨fun g h => (h trivial).elim, 1, one_pos, ((Units.coeHom _).comp ρ).comp (Subgroup.subtype ⊤), ?_, fun _ => rfl⟩ (fun k e => ?_) ι
  · refine ⟨{𝔭 | frob (AlgebraicClosure K) 𝔭 s = -s}, hasDensity_iff.2 ?_, Eventually.of_forall fun 𝔭 h => ⟨_, isFrobenius_frob _ 𝔭, h⟩⟩
    have := (HasNaturalMean.const (F := K) (1 / 2)).add (mean.const_mul (-1 / 2))
    convert this using 1
    · funext 𝔭
      rw [frobeniusTrace, tr, hε]
      rcases sign_cases sq (frob (AlgebraicClosure K) 𝔭) with a | a
      · simp [Set.indicator, a, ne.symm]
        norm_num
      · simp [Set.indicator, a, ne]
        norm_num
    · simp
  · refine eq_top_iff.2 fun M _ => ?_
    have : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl 2)) := by
      ext i j
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩)
  · have := infinite_primes K
    obtain ⟨𝔭, h⟩ := (eventually_natCast_notMem K 2).exists
    have a := congrFun e (frob (AlgebraicClosure K) 𝔭)
    rw [tr, MonoidHom.pow_apply, (isFrobenius_frob _ 𝔭).tate_eq h] at a
    have b : (ε (frob (AlgebraicClosure K) 𝔭)).val = (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ k := by exact_mod_cast a
    have c := congrArg Int.natAbs b
    rw [Int.units_natAbs, Int.natAbs_pow, Int.natAbs_natCast, eq_comm, Nat.pow_eq_one] at c
    obtain rfl : k = 0 := c.resolve_left fun c => 𝔭.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 c)
    refine out ((InfiniteGalois.mem_range_algebraMap_iff_fixed s).2 fun g => by_contra fun no => ?_)
    have a := congrFun e g
    rw [tr, hε, if_neg no] at a
    norm_num at a

end MainClauses.ArithmeticGeometry.Law
