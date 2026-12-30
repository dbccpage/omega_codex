import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Parameter
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.AlmostAllPrimes
import Gln.Reciprocity.FontaineMazur.Automorphy.Main
import Gln.Reciprocity.FontaineMazur.Character.Main

open NumberField IsDedekindDomain Filter Topology
open scoped ComplexConjugate

namespace FontaineMazurTheory

namespace Automorphy.Sharp

open Character Character.Euler Local.Parameters HasseWeil
open Local.Parameters.Parameter.Factors (factor)

section

variable {F : Type} [Field F] [NumberField F]

noncomputable def below (𝔭 : HeightOneSpectrum (𝓞 F)) : Nat.Primes := ⟨𝔭.residueChar, 𝔭.residueChar_prime⟩

theorem tprod_eq {T : Finset Nat.Primes} {A : HeightOneSpectrum (𝓞 F) → Prop} {e : Nat.Primes → ℂ} {f : HeightOneSpectrum (𝓞 F) → ℂ} {L : ℂ}
    (iff : ∀ 𝔭, A 𝔭 ↔ below 𝔭 ∈ T) (eq : ∀ p ∉ T, e p = ∏ 𝔭 ∈ primesAbove F {(p : ℕ)}, f 𝔭) (h : HasProd (fun 𝔭 : {𝔭 // ¬A 𝔭} => f 𝔭) L) :
    ∏' p, e p = (∏ p ∈ T, e p) * L := by
  refine ((T.hasProd e).mul_compl (((Equiv.sigmaSubtypeFiberEquivSubtype below (q := (· ∉ T)) fun 𝔭 => (iff 𝔭).not).hasProd_iff.2 h).sigma
    fun p => ?_)).tprod_eq
  rw [Function.comp_apply, eq p p.2]
  have fibre := (primesAbove F {(p.1 : ℕ)}).hasProd f
  rw [show SetLike.coe (primesAbove F {(p.1 : ℕ)}) = {𝔭 | below 𝔭 = p.1} from
    Set.ext fun 𝔭 => mem_primesAbove_singleton.trans (Nat.Primes.coe_nat_inj (below 𝔭) p)] at fibre
  exact fibre

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {P : Parameter 𝔔} {N m : ℕ} {Λ : ℂ → ℂ}

theorem exists_isCompleted (equation : P.HasEquation N) (shifts : ∀ a ∈ P.gamma, 0 ≤ a.re) (half : IsHalf (fun s => ∏' p, (factor P p s)⁻¹) m Λ) :
    ∃ ξ, IsCompleted (fun s => ∏' p, (factor P p s)⁻¹) N P.gamma m ξ := by
  obtain ⟨pos, f, ε, mero, far, fe⟩ := equation
  have same : ∀ᶠ s in 𝓝[≠] (1 / 2), gammaFactor P.gamma s * Λ s - (s - 1) ^ m * f s = 0 := by
    have on : MeromorphicOn (fun s => gammaFactor P.gamma s * Λ s - (s - 1) ^ m * f s) {s | 0 < s.re} := fun s hs => by
      simp only [gammaFactor_eq]
      exact (((differentiable_invGamma _).analyticAt s).meromorphicAt.inv.mul
        (half.differentiable.analyticOnNhd isOpen_half s hs).meromorphicAt).sub (.mul (by fun_prop) (mero s))
    obtain ⟨z, hz, near⟩ := ((Order.eventually_gt 0).and (Order.eventually_near ((Order.eventually_right.2 far).and (Order.eventually_gt 1)))).exists
    refine meromorphicOrderAt_eq_top_iff.1 (by_contra fun ne => on.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt 0).isPreconnected (by simp) hz ne (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds (near.mono fun s h => ?_))))
    change _ - _ = (0 : ℂ)
    rw [h.1, half.eq s h.2, Parameter.Factors.completed_eq, gammaFactor]; ring
  have reflect := Order.tendsto_isometry (e := fun s => 1 - conj s) (Order.norm_mirror (1 / 2))
  rw [show 1 - conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]; norm_num] at reflect
  refine half.exists_isCompleted (ε := ε) (X := fun s => s ^ m * ((N : ℝ) : ℂ) ^ (s / 2) * (gammaFactor P.gamma s * Λ s)) (by positivity) shifts
    (fun s => by ring) (Eventually.frequently ?_)
  filter_upwards [same, reflect.eventually same, Order.of_codiscrete fe _] with s h₁ h₂ fe
  rw [HasseWeil.mirror, sub_eq_zero.1 h₁, sub_eq_zero.1 h₂, fe]
  simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_conj, conj_cpow_ofReal (Nat.cast_pos.2 pos), map_div₀, map_ofNat]
  rw [show (1 - s) / 2 = s / 2 + (1 / 2 - s) by ring, Complex.ofReal_natCast, Complex.cpow_add _ _ (mod_cast pos.ne')]
  have : s ^ m * (s - 1) ^ m = (1 - s) ^ m * (1 - s - 1) ^ m := by rw [← mul_pow, ← mul_pow]; congr 1; ring
  linear_combination (ε * (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (1 / 2 - s) * conj (f (1 - conj s))) * this

theorem factor_ne_zero {p : Nat.Primes} (le : ∀ α ∈ P.roots p, ‖α‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) : factor P p s ≠ 0 :=
  Multiset.prod_ne_zero fun mem => by
    obtain ⟨α, mem, e⟩ := Multiset.mem_map.1 mem
    have := congrArg norm (sub_eq_zero.1 e)
    rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos p.2.pos] at this
    exact this.not_gt (mul_lt_one_of_nonneg_of_lt_one_right (le α mem) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.2.one_lt) (by simpa)))

theorem of_system [IsAlgClosed Ω] [Inputs.EllipticCurves] {𝒮 : Set (Parameter 𝔔)} (system : IsSystem 𝒮)
    (all : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ), MatchesAll σ 𝒮) : HasseWeilWithTrueFactors := by
  classical
  intro F E _ _ _ _ ℓ hℓ j ι w r ρ S A cont polynomials integral pure
  obtain ⟨Q, hQ⟩ := exists_hasFactors ρ
  obtain ⟨_⟩ : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift (R := ℚ) (S := F) (M := Ω)).toAlgebra⟩
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  have cont' : Continuous (ρ.comp e.autCongr.toMonoidHom) := cont.comp (Euler.continuous_autCongr e)
  obtain ⟨P, N, μ, equation, gamma, hμ, roots, factors⟩ := exists_parameter (w := w) (system.isComplete (all ℓ ι)) cont'
    ((HasPolynomials.comp polynomials e).isArithmetic cont' integral (by simpa only [absNorm_rpow] using pure)) (hQ.comp e)
  let l : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let T := insert l (S.image below)
  obtain ⟨S', hS⟩ : ∃ S' : Finset (HeightOneSpectrum (𝓞 F)), ∀ 𝔭, 𝔭 ∈ S' ↔ below 𝔭 ∈ T :=
    ⟨primesAbove F (T.image (↑)), fun 𝔭 => mem_primesAbove.trans (Nat.Primes.coe_nat_injective.mem_finset_image (a := below 𝔭))⟩
  have ell (𝔭 : HeightOneSpectrum (𝓞 F)) : (ℓ : 𝓞 F) ∈ 𝔭.asIdeal ↔ below 𝔭 = l :=
    ((Completion.natCast_mem_iff 𝔭 ℓ).trans (Nat.prime_dvd_prime_iff_eq 𝔭.residueChar_prime hℓ.out)).trans (Nat.Primes.coe_nat_inj (below 𝔭) l)
  have good {𝔭} (h : 𝔭 ∉ S') : 𝔭 ∉ S := fun mem => h ((hS 𝔭).2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem)))
  obtain ⟨m, Λ, diff, product, zeros, order⟩ := riemannHypothesisWithOrderOfPole F E ℓ j (ι.comp j) w r ρ S' A cont
    (fun 𝔭 h => polynomials 𝔭 (good h)) (fun 𝔭 h => integral 𝔭 (good h)) fun 𝔭 h => pure 𝔭 (good h)
  replace product (s hs) : HasProd (fun 𝔭 : {𝔭 // 𝔭 ∉ S'} => localFactor w 𝔭.1 ((Q 𝔭).map ι) s) (Λ s / (s - 1) ^ m) :=
    (product s hs).congr_fun fun 𝔭 => by
      obtain ⟨𝔓, σ, max, lies, frob⟩ := exists_frobenius (AlgebraicClosure F) 𝔭.1
      obtain ⟨unramified, eq⟩ := polynomials 𝔭 (good 𝔭.2) 𝔓 max lies
      rw [← charpoly_eq (hQ _ _ _ max lies frob) fun v τ mem => by simp [unramified τ mem], eq σ frob, Polynomial.map_map, localFactor]
  replace factors {T : Finset Nat.Primes} (mem : l ∈ T) (s p) (h : p ∉ T) :=
    factors p (fun eq => h ((Nat.Primes.coe_nat_inj p l).1 eq ▸ mem)) s
  have half : IsHalf (fun s => ∏' p, (factor P p s)⁻¹) m fun s => (∏ p ∈ T, (factor P p s)⁻¹) * Λ s := by
    refine ⟨.mul (.fun_finsetProd fun p _ => .inv (Order.differentiable_prod (fun α => ?_) _).differentiableOn
      fun s => factor_ne_zero (roots p).2) diff, fun s hs zero => zeros s hs ((mul_eq_zero.1 zero).resolve_left
      (Finset.prod_ne_zero_iff.2 fun p _ => inv_ne_zero (factor_ne_zero (roots p).2 hs))), fun s hs => ?_⟩
    · exact ((differentiable_neg.const_cpow (.inl (Parameter.Factors.cast_ne p))).const_mul α).const_sub 1
    · rw [tprod_eq hS (factors (Finset.mem_insert_self ..) s) (product s hs), mul_left_comm,
        mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; simp at hs)))]
  obtain ⟨ξ, hξ⟩ := exists_isCompleted equation (gamma ▸ Multiset.forall_mem_map_iff.2 fun k _ => by simp; positivity) half
  obtain ⟨ε, unit, fe⟩ := hξ.equation
  refine ⟨Q, P.roots l, μ, N, m, ε, ξ, hQ, roots l, hμ, equation.1, unit, hξ.entire, fun s hs => ?_, fe, hξ.zeros, order⟩
  have whole := hasProd_subtype_iff_mulIndicator.2 <|
    (S'.hasProd ({𝔭 : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∉ 𝔭.asIdeal}.mulIndicator fun 𝔭 => localFactor w 𝔭 ((Q 𝔭).map ι) s)).mul_compl
      ((product s hs).congr_fun fun 𝔭 => if_pos fun mem => 𝔭.2 ((hS _).2 (Finset.mem_insert.2 (.inl ((ell _).1 mem)))))
  refine ⟨_, whole, ?_⟩
  rw [hξ.eq s hs, tprod_eq (fun 𝔭 => (ell 𝔭).trans Finset.mem_singleton.symm) (factors (Finset.mem_singleton_self l) s) whole,
    Finset.prod_singleton, factor, Multiset.prod_map_inv, gammaFactor, gamma, Multiset.map_map]
  exact (mul_assoc ..).symm

end Automorphy.Sharp

open Local.Parameters in
theorem hasseWeilWithTrueFactors_of [Automorphy.Borrowed] [Inputs.EllipticCurves] {𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p}
    {𝒮 : Set (Parameter 𝔔)} (h : IsLocalLanglands 𝒮) : HasseWeilWithTrueFactors :=
  @Automorphy.Sharp.of_system (AlgebraicClosure ℚ) _ _ (@IsAlgClosure.isGalois ℚ _ _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _) 𝔔 _ _ 𝒮 h.1
    fun _ _ σ => pureRepresentationsAreAutomorphic.matchesAll σ h

end FontaineMazurTheory
