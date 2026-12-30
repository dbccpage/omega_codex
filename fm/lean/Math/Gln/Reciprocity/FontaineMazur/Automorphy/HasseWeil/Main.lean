import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.Conductor
import Gln.Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Main
import Gln.Reciprocity.FontaineMazur.Character.Main

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter

namespace FontaineMazurTheory

namespace Automorphy.HasseWeil

open Completion Completion.Equations Character Character.Euler Traces.Galois

section

variable {b : ℕ → ℕ → ℂ} {B B' : ℕ → Multiset ℂ} {n n' p : ℕ} {s : ℂ} {C : ℝ}

theorem norm_sums_le (h : IsBounded n B) (p j : ℕ) : ‖sums B p j‖ ≤ n :=
  le_trans (by simpa [powerSum, sums] using norm_powerSum_le (f := 1) (h.2 p) j) (Nat.cast_le.2 (h.1 p))

theorem exp_localLog_sums (h : IsBounded n B) (hp : p.Prime) (hs : 0 < s.re) :
    Complex.exp (localLog (sums B p) p s) = ((B p).map fun β => (1 - β * (p : ℂ) ^ (-s))⁻¹).prod := by
  have := exp_localLog hp one_pos (h.2 p) hs
  simp only [powerSum, one_dvd, if_true, Nat.div_one, Nat.cast_one, one_mul, pow_one] at this
  exact this

theorem hasProd_sums (h : IsBounded n B) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((B p).map fun β => (1 - β * ((p : ℕ) : ℂ) ^ (-s))⁻¹).prod) (eulerProduct (sums B) s) :=
  (summable_localLog (fun p _ j _ => norm_sums_le h p j) hs).hasSum.cexp.congr_fun fun p => (exp_localLog_sums h p.2 (one_pos.trans hs)).symm

theorem eulerProduct_split {T : Finset ℕ} (prime : ∀ p ∈ T, p.Prime) (hb : SumsLE b C) (zero : ∀ p ∈ T, ∀ j, b p j = 0)
    (same : ∀ p, p.Prime → p ∉ T → sums B p = b p) (hs : 1 < s.re) :
    eulerProduct (sums B) s = (∏ p ∈ T, Complex.exp (localLog (sums B p) p s)) * eulerProduct b s := by
  have finite : HasSum (fun p : ℕ => if p ∈ T then localLog (sums B p) p s else 0) (∑ p ∈ T, localLog (sums B p) p s) := by
    simpa using hasSum_sum (s := T) fun p _ => hasSum_ite_eq p (localLog (sums B p) p s)
  rw [eulerProduct_eq, eulerProduct_eq, ← Complex.exp_sum, ← Complex.exp_add]
  refine congrArg _ ((((Nat.Primes.coe_nat_injective.hasSum_iff fun p no => if_neg fun mem => no ⟨⟨p, prime p mem⟩, rfl⟩).2 finite).add
    (summable_localLog hb hs).hasSum).congr_fun fun p => ?_).tsum_eq
  by_cases mem : (p : ℕ) ∈ T
  · simp [mem, localLog, term, zero]
  · simp [mem, same p p.2 mem]

end

section

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

def IsComplete (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∃ (B : ℕ → Multiset ℂ) (N m : ℕ) (μ : Multiset ℂ) (ξ : ℂ → ℂ), τ 1 = μ.card ∧ IsBounded μ.card B ∧ IsExact σ bad w τ B ∧
    N ∈ Nat.factoredNumbers bad ∧ IsCompleted (eulerProduct (sums B)) N μ m ξ

theorem IsComplete.zero {σ : PadicAlgCl ℓ →+* ℂ} : IsComplete (Ω := Ω) σ bad w 0 :=
  ⟨0, 1, 0, 0, 1, by simp, ⟨by simp, by simp⟩, fun _ _ => by simp [sums], by simp [Nat.mem_factoredNumbers],
    Nat.cast_one (R := ℝ) ▸ IsCompleted.one.congr (by simp [eulerProduct, sums])⟩

theorem IsComplete.add {σ : PadicAlgCl ℓ →+* ℂ} (h : IsComplete σ bad w τ) (h' : IsComplete σ bad w τ') : IsComplete σ bad w (τ + τ') := by
  obtain ⟨B, N, m, μ, ξ, rank, bounded, eq, mem, h⟩ := h
  obtain ⟨B', N', m', μ', ξ', rank', bounded', eq', mem', h'⟩ := h'
  have both : IsBounded (μ + μ').card (B + B') := ⟨fun p => by simpa using add_le_add (bounded.1 p) (bounded'.1 p),
    fun p z hz => (Multiset.mem_add.1 hz).elim (bounded.2 p z) (bounded'.2 p z)⟩
  exact ⟨B + B', N * N', m + m', μ + μ', ξ * ξ', by simp [rank, rank'], both, fun hφ i => by simp [add_div, eq hφ, eq' hφ, sums],
    Nat.mul_mem_factoredNumbers mem mem', Nat.cast_mul (α := ℝ) N N' ▸ (h.mul h').congr fun s hs =>
      ((hasProd_sums bounded hs).mul (hasProd_sums bounded' hs)).unique ((hasProd_sums both hs).congr_fun fun p => by
        rw [Pi.add_apply, Multiset.map_add, Multiset.prod_add])⟩

variable [Borrowed] [IsGalois ℚ Ω] [IsAlgClosed Ω] (σ : PadicAlgCl ℓ ≃+* ℂ)

theorem isComplete_of_irreducible (h : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ) : IsComplete σ.toRingHom bad w τ := by
  obtain ⟨n, hn, rank, -⟩ := irr.exists_rank
  obtain ⟨a, unit, eq⟩ := exists_isExact σ.toRingHom h rank
  have rational : IsRational σ.toRingHom w τ (ofFn a) := ⟨⟨bad, h⟩, bad.eventually_cofinite_notMem.mono fun p good hp φ hφ => eq ⟨hp, good, hφ⟩⟩
  obtain ⟨φ, cusp, sat⟩ := rational.exists_exact hn unit (rational.isCuspidal irr hn unit)
  obtain ⟨E, _, ⟨e⟩⟩ : ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E), Nonempty (E ≃+* ℚ) :=
    have e : (⊥ : CharactersWithLocalConditions.Fld) ≃+* ℚ := (IntermediateField.botEquiv ℚ _).toRingEquiv
    ⟨⊥, .of_ringEquiv ℚ _ e.symm, ⟨e⟩⟩
  have one : Module.finrank ℚ E = 1 := (AlgEquiv.ofRingEquiv (R := ℚ) (f := e) (by simp)).toLinearEquiv.finrank_eq.trans (by simp)
  have degree (v : Place E) : residueDegree v = 1 :=
    le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_primesAbove_singleton.2 rfl)).trans
      ((sum_residueDegree_le E v.residueChar_prime).trans_eq one)) (residueDegree_pos v)
  have alone (v : Place E) : {v} = primesAbove E {v.residueChar} := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.2 (mem_primesAbove_singleton.2 rfl)) (by simpa [degree] using (sum_residueDegree_le E v.residueChar_prime).trans_eq one)
  have unramified (v : Place E) : SymplecticTransfer.Unram v (AutomorphicTensorProduct.ψv v) := unram (by
    rw [discr_eq_discr_of_ringEquiv E e, Rat.numberField_discr]; exact v.residueChar_prime.not_dvd_one)
  have : Nonempty (Place E) := inferInstance
  choose! above char using fun p (hp : p.Prime) => (Poles.above_nonempty E hp).imp fun v hv =>
    (Nat.prime_dvd_prime_iff_eq v.residueChar_prime hp).1 ((natCast_mem_iff v p).1 ((Poles.mem_above hp.pos).1 hv))
  obtain ⟨place, π, -, same, u, -, down, -⟩ := exists_copy e hn cusp
  have satake : ∀ v : Place E, v.residueChar ∉ bad → HasSatake v π (ofFn a v.residueChar) := place.surjective.forall.2 fun v => by
    rw [same]; exact fun good => down _ _ (sat v (IsExact.isRegular eq h irr v.residueChar_prime good))
  have almost : ∀ᶠ v in cofinite, HasSatake v π (baseChange E (ofFn a) v) :=
    (tendsto_residueChar.eventually bad.eventually_cofinite_notMem).mono fun v k => by simpa [baseChange, degree] using satake v k
  have bounded := isBounded_inverseRoots hn u almost (rational.obeysRiemann E)
  obtain ⟨m, μ, ξ, card, completed⟩ := exists_isCompleted hn u almost (rational.obeysRiemann E)
  rw [one, mul_one] at card
  obtain ⟨N, mem, hN⟩ : ∃ N ∈ Nat.factoredNumbers bad, conductorOf π = N := by
    have unit : ∃ N ∈ Nat.factoredNumbers bad, (1 : ℝ) = N := ⟨1, by simp [Nat.mem_factoredNumbers]⟩
    refine finprod_induction (fun x : ℝ => ∃ N ∈ Nat.factoredNumbers bad, x = N) unit
      (fun _ _ ⟨N, a, b⟩ ⟨N', c, d⟩ => ⟨N * N', Nat.mul_mem_factoredNumbers a c, by simp [b, d]⟩) fun v => ?_
    by_cases! good : v.residueChar ∉ bad
    · rwa [exponent, (satake v good).exponent_eq_zero (hasSatake_trivial v) hn one_pos (unramified v), zpow_zero]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (exponent_nonneg hn u (unramified v) (bounded.2 v))
    exact ⟨v.residueChar ^ k, Nat.mem_factoredNumbers'.2 fun p hp d => Nat.prime_eq_prime_of_dvd_pow hp v.residueChar_prime d ▸ good,
      by simp [hk, residueCard_eq_pow_residueDegree₄, degree]⟩
  refine ⟨fun p => inverseRoots π (above p), N, m, μ, ξ, card ▸ rank, ⟨fun _ => (bounded.1 _).trans card.ge, fun _ => bounded.2 _⟩, fun {p φ} hφ i => ?_,
    mem, hN ▸ completed.congr fun s _ => congrArg _ (tsum_congr fun p => tsum_congr fun j => ?_)⟩
  · rw [eq hφ, sums, sums, (satake _ ((char p hφ.prime).symm ▸ hφ.good)).inverseRoots_eq hn, char p hφ.prime]
  · have := alone (above p)
    rw [char p p.2] at this
    simp [fieldSums, ← this, degree, powerSum, sums]

theorem isComplete (h : IsArithmetic bad ⊤ w τ) : IsComplete σ.toRingHom bad w τ := by
  obtain ⟨_, ρ, trace⟩ := h.isTrace.exists_rep
  obtain ⟨r, part, hpart, sum, -⟩ := Completion.exists_constituents ρ h.isTrace.zero trace
  exact sum ▸ Finset.sum_induction part _ (fun _ _ => IsComplete.add) .zero fun i _ => isComplete_of_irreducible σ (h.of_isSummand (hpart i).2) (hpart i).1

end

theorem main [Borrowed] (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] : HasseWeilForPureRepresentations := by
  classical
  intro F E _ _ _ _ ℓ prime j ι w r ρ S P hρ polynomials integral pure M pos ell discr hS
  obtain ⟨m, Λ, dΛ, value, zeros, pole⟩ := riemannHypothesisWithOrderOfPole F E ℓ j ι w r ρ S P hρ polynomials integral pure
  replace hS (𝔭) : 𝔭 ∈ S ↔ 𝔭.residueChar ∈ M.primeFactors := by simp [hS, natCast_mem_iff, 𝔭.residueChar_prime, pos.ne']
  have c : Covers M.primeFactors ℓ S := ⟨Nat.mem_primeFactors.2 ⟨prime.out, ell, pos.ne'⟩,
    fun hp no d => no (Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd_natCast.1 (d.trans discr), pos.ne'⟩), mt (hS _).1⟩
  simp only [absNorm_rpow] at pure
  obtain ⟨_⟩ : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom.toAlgebra⟩
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  replace polynomials := HasPolynomials.comp polynomials e
  have arithmetic := c.isArithmetic polynomials (hρ.comp (Euler.continuous_autCongr e)) integral pure
  obtain ⟨σ, rfl⟩ := exists_equiv_comp j ι
  obtain ⟨R, hR⟩ := polynomials.exists_natDegree_le
  let Z (𝔭 : HeightOneSpectrum (𝓞 F)) : Multiset ℂ := if 𝔭 ∈ S then 0 else
    ((P 𝔭).map (σ.toRingHom.comp j)).roots.map (· / ((√𝔭.residueChar : ℝ) : ℂ) ^ (residueDegree 𝔭 * w))
  have card (𝔭) : (Z 𝔭).card ≤ R := by
    by_cases mem : 𝔭 ∈ S
    · simp [Z, mem]
    · simp only [Z, if_neg mem, Multiset.card_map]
      exact (card_roots' _).trans (by simpa using hR 𝔭)
  have norm (𝔭) : ∀ z ∈ Z 𝔭, ‖z‖ ≤ 1 := by
    by_cases mem : 𝔭 ∈ S
    · simp [Z, mem]
    · simp only [Z, if_neg mem, Multiset.forall_mem_map_iff]
      intro α hα
      rw [norm_div, pure 𝔭 mem _ α hα, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_self_le_one _
  have product {s : ℂ} (hs : 1 < s.re) : Λ s / (s - 1) ^ m = eulerProduct (fieldSums Z) s := by
    refine (value s hs).unique ((((Subtype.val_injective (p := (· ∉ S))).hasProd_iff fun 𝔭 mem => ?_).2
      (hasProd_fieldSums card norm hs)).congr_fun fun 𝔭 => ?_)
    · simp [Z, show 𝔭 ∈ S by simpa using mem]
    · simp only [absNorm_cpow]
      simp only [Z, Function.comp_apply, if_neg 𝔭.2, Multiset.map_map, div_eq_mul_inv, mul_assoc]
  obtain ⟨B, N, m', μ, ξ, rank, bounded, eq, mem, completed⟩ := isComplete σ arithmetic.induce
  rw [ind_one, extendedTrace_one, mul_comm, ← Nat.cast_mul, Nat.cast_inj] at rank
  replace completed := completed.congr fun s => eulerProduct_split (T := M.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors)
    (IsBounded.sumsLE ⟨card, norm⟩) (fun p hp => fieldSums_eq_zero fun 𝔭 e => if_pos ((hS 𝔭).2 (e ▸ hp))) fun p hp good => funext fun i => by
      have hφ := isGoodFrobenius_frob Ω hp good
      rw [← eq hφ, ind_pow_eq_sum arithmetic.isTrace.conj hp (c.unramified hp good) hφ.isFrobenius
        fun 𝔭 ψ char above => (c.trace_pow polynomials (char ▸ good) above).2 i, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun 𝔭 mem => ?_
      obtain rfl := mem_primesAbove_singleton.1 mem
      simp only [Z, if_neg (c.notMem good)]
      rw [← Polynomial.map_map, (IsAlgClosed.splits ((P 𝔭).map j)).roots_map, powerSum_map_div _ (residueDegree_pos 𝔭), map_mul, map_natCast, mul_div_assoc]
  obtain rfl : m' = m := completed.order_eq ⟨dΛ, zeros, fun s hs => by
      rw [← product hs, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 fun eq => by simp [eq] at hs))]⟩
    (tendsto_finsetProd _ fun p hp => (differentiableAt_localLog (s := 1) (Nat.prime_of_mem_primeFactors hp)
      (fun j _ => norm_sums_le bounded p j) one_pos).continuousAt.cexp) (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _)
  obtain ⟨ε, equation⟩ := completed.equation
  refine ⟨m', N, μ, B, ε, ξ, (Nat.mem_factoredNumbers_iff_primeFactors_subset.1 mem).imp_left Nat.pos_of_ne_zero, ⟨rank.symm, completed.shifts⟩,
    fun p _ => ⟨rank ▸ bounded.1 p, bounded.2 p⟩, completed.entire, fun s hs => ⟨_, value s hs, ?_⟩, equation, completed.zeros, pole⟩
  rw [completed.eq s hs, product hs, ← mul_assoc, Finset.prod_congr rfl fun p hp =>
    exp_localLog_sums bounded (Nat.prime_of_mem_primeFactors hp) (one_pos.trans hs)]
  rfl

end Automorphy.HasseWeil

theorem hasseWeilForPureRepresentations [Automorphy.Borrowed] : HasseWeilForPureRepresentations :=
  @Automorphy.HasseWeil.main _ (AlgebraicClosure ℚ) _ _ (@IsAlgClosure.isGalois ℚ _ _ _ _ (AlgebraicClosure.instIsAlgClosure ℚ) _) _

end FontaineMazurTheory
