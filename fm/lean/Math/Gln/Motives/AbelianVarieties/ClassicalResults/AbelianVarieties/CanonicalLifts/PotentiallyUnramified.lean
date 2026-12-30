import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.DiscreteFrobeniusConjugationWildInertia
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.InertiaOfValuationBound

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Filter Topology ShtukaTheory.Abelian
open ComplexMultiplication (Mx)
open scoped Pointwise

namespace Tame

theorem exists_frob {p : ℕ} {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) {U : Set GalQ} (hU : U ∈ 𝓝 (1 : GalQ)) :
    ∃ (d : ℕ) (φ : GalQ), 0 < d ∧ φ ∈ U ∧ ∀ τ, IsFrob v 1 τ → ∀ V ∈ 𝓝 (1 : GalQ),
      ∃ a : ℕ, (φ * τ * φ⁻¹ * (τ ^ p ^ d)⁻¹) ^ p ^ a ∈ V := by
  obtain ⟨O, hO, hm, hu, -⟩ := VersalFamily.val p v hv
  have : Fact p.Prime := ⟨hv.prime⟩
  have pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hv.prime
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 pr.ne_zero
  have : I.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance ne
  let R := Localization.subalgebra.ofField ℚ I.primeCompl I.primeCompl_le_nonZeroDivisors
  have loc : IsLocalization.AtPrime R I := Localization.subalgebra.isLocalization_ofField ℚ _ _
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ ne R
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  have : Finite (IsLocalRing.ResidueField R) := Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal I R).toEquiv
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    have := (IsLocalization.AtPrime.to_map_mem_maximal_iff R I (p : ℤ)).2 (Ideal.mem_span_singleton_self _)
    rwa [map_natCast] at this
  have hA (r : R) : algebraMap ℚ Qbar (algebraMap R ℚ r) ∈ O := by
    obtain ⟨r, a, s, hs, rfl⟩ := r
    have n : ¬ p ∣ s.natAbs := fun h => hs (Ideal.mem_span_singleton.2 (Int.natCast_dvd.2 h))
    have u : IsUnit (s : O) := by
      rcases Int.natAbs_eq s with h | h <;> rw [h]
      · rw [Int.cast_natCast]; exact hu _ n
      · rw [Int.cast_neg, IsUnit.neg_iff, Int.cast_natCast]; exact hu _ n
    obtain ⟨t, ht⟩ := u.exists_right_inv
    have e : (s : Qbar)⁻¹ = t := inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg ((↑) : O → Qbar) ht)
    change algebraMap ℚ Qbar ((a : ℚ) * (s : ℚ)⁻¹) ∈ O
    rw [map_mul, map_inv₀, map_intCast, map_intCast, e]
    exact O.mul_mem _ _ (intCast_mem O a) t.2
  have top : O ≠ ⊤ := fun h => by
    have := (hO (p : Qbar)⁻¹).1 (h ▸ ValuationSubring.mem_top _)
    rw [map_inv₀, hv.apply_eq, inv_inv] at this
    exact hv.prime.one_lt.not_ge (by exact_mod_cast this)
  obtain ⟨F, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  obtain ⟨d, φ, hd, fix, -, h⟩ :=
    ValuationSubring.exists_isFrobeniusAt_pow_forall_inertiaSubgroupIn_conj_mul_pow_inv_wild_of_isDiscreteValuationRing
      (R := R) (K := ℚ) (Ω := Qbar) p hp O hA top F
  refine ⟨d, φ, hd, le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fix), fun τ hτ V hV => ?_⟩
  have mem : τ ∈ O.inertiaSubgroupIn ℚ := by
    refine O.mem_inertiaSubgroupIn_of_valuation_sub_lt_one ?_ fun a ha => ?_
    · ext a
      obtain ⟨b, rfl⟩ := τ.surjective a
      rw [hO, hτ.abs_apply hv one_ne_zero, ← hO]
      exact ValuationSubring.smul_mem_pointwise_smul_iff (g := τ)
    · have k := hτ a ((hO a).1 ha)
      rw [pow_one] at k
      exact (O.valuation_lt_one_iff ⟨_, (hO _).2 k.le⟩).1 ((hm _).2 k)
  obtain ⟨F', _, _, le'⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).1 hV
  obtain ⟨a, ha⟩ := (h τ mem).2.2 F'
  exact ⟨a, le' ((IntermediateField.mem_fixingSubgroup_iff _ _).2 ha)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

def Cong (k : ℕ) (A : Mx g ℤ_[ℓ]) : Prop := ∃ w, A = 1 + (ℓ : ℤ_[ℓ]) ^ k • w

theorem cong_iff {k : ℕ} {A : Mx g ℤ_[ℓ]} : (∃ w, A = 1 + ℓ ^ k • w) ↔ Cong k A :=
  exists_congr fun w => by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]

theorem binomial (c : ℤ_[ℓ]) (w : Mx g ℤ_[ℓ]) (n : ℕ) : ∃ y, (1 + c • w) ^ n = 1 + (n * c) • w + c ^ 2 • y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, h⟩ := ih
    refine ⟨y + (n : ℤ_[ℓ]) • (w * w) + c • (y * w), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
    module

theorem Cong.pow {k : ℕ} {A : Mx g ℤ_[ℓ]} (h : Cong k A) (n : ℕ) : Cong k (A ^ n) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨y, h⟩ := binomial ((ℓ : ℤ_[ℓ]) ^ k) w n
  exact ⟨(n : ℤ_[ℓ]) • w + (ℓ : ℤ_[ℓ]) ^ k • y, by rw [h]; module⟩

theorem eq_one {A : Mx g ℤ_[ℓ]} (h : ∀ k, Cong (k + 2) A) : A = 1 := by
  ext i j
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' ((tendsto_inv_pow (ℓ := ℓ)).comp (tendsto_add_atTop_nat 2)) fun k => ?_
  obtain ⟨w, rfl⟩ := h k
  simp only [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, PadicInt.norm_p,
    Function.comp_apply]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem Cong.of_pow {k n : ℕ} {A : Mx g ℤ_[ℓ]} (h : Cong (k + 1) A) (c : ℓ.Coprime n) (h' : Cong (k + 2) (A ^ n)) :
    Cong (k + 2) A := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨y, h⟩ := binomial ((ℓ : ℤ_[ℓ]) ^ (k + 1)) w n
  obtain ⟨z, h'⟩ := h'
  obtain ⟨m, hm⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 c)).exists_left_inv
  refine ⟨m • (z - (ℓ : ℤ_[ℓ]) ^ k • y), ?_⟩
  have e := h.symm.trans h'
  linear_combination (norm := module) m • e - (hm • ((ℓ : ℤ_[ℓ]) ^ (k + 1) • w))

theorem Cong.of_pow_prime {k : ℕ} {A : Mx g ℤ_[ℓ]} (h : Cong (k + 2) A) (h' : A ^ ℓ = 1) : Cong (k + 3) A := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨y, h⟩ := binomial ((ℓ : ℤ_[ℓ]) ^ (k + 2)) w ℓ
  refine ⟨-((ℓ : ℤ_[ℓ]) ^ k • y), ?_⟩
  have e := h.symm.trans h'
  have n : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  ext i j
  have e := congrFun (congrFun e i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at e ⊢
  refine mul_left_cancel₀ n ?_
  linear_combination e

theorem Cong.eq_one_of_pow {A : Mx g ℤ_[ℓ]} (h : Cong 2 A) {n : ℕ} (hn : n ≠ 0) (e : A ^ n = 1) : A = 1 := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => rwa [pow_one] at e
  | prime_mul r m hr ih =>
    rw [mul_comm, pow_mul] at e
    refine ih (right_ne_zero_of_mul hn) (eq_one fun k => ?_)
    induction k with
    | zero => exact h.pow m
    | succ k ih =>
      by_cases q : ℓ = r
      · exact ih.of_pow_prime (q ▸ e)
      · exact Cong.of_pow (k := k + 1) ih ((Nat.coprime_primes Fact.out hr).2 q) ⟨0, by rw [e, smul_zero, add_zero]⟩

end Tame
open Tame

theorem aTame (ℓ : ℕ) [Fact ℓ.Prime] : AbelianAdicRepresentationUnramified ℓ := by
  intro g p v H ρ hv ne op comm near two σ hσ
  simp only [cong_iff] at near two
  obtain ⟨d, φ, hd, mem, h⟩ := exists_frob hv (op.mem_nhds H.one_mem)
  lift φ to H using mem
  have wild : ρ (φ * σ * φ⁻¹ * (σ ^ p ^ d)⁻¹) = 1 := eq_one fun k => by
    induction k with
    | zero => exact two _
    | succ k ih =>
      obtain ⟨V, hV, le⟩ := (mem_nhds_induced _ _ _).1 (near (k + 3))
      obtain ⟨a, ha⟩ := h σ hσ V hV
      refine Cong.of_pow (k := k + 1) (n := p ^ a) ih
        (((Nat.coprime_primes Fact.out hv.prime).2 ne.symm).pow_right a) ?_
      rw [← map_pow]
      exact le (a := (φ * σ * φ⁻¹ * (σ ^ p ^ d)⁻¹) ^ p ^ a) ha
  have lt : 1 < p ^ d := Nat.one_lt_pow hd.ne' hv.prime.one_lt
  refine (two σ).eq_one_of_pow (n := p ^ d - 1) (by omega) ?_
  have c : ρ (φ * σ * φ⁻¹) = ρ σ := by
    rw [map_mul, map_mul, (comm φ σ).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [map_mul, c, ← map_mul] at wild
  have e : σ * (σ ^ p ^ d)⁻¹ * σ ^ (p ^ d - 1) = 1 := by
    obtain ⟨n, hn⟩ : ∃ n, p ^ d = n + 1 := ⟨p ^ d - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    group
  have := congrArg ρ e
  rwa [map_mul, wild, one_mul, map_pow, map_one] at this

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
