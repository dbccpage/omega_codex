import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Basic

noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix Filter Topology
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)

def adic : ℤ_[ℓ] →+* ℂ := σ.toRingHom.comp (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))

theorem adic_apply (z : ℤ_[ℓ]) : adic σ z = σ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) z) :=
  congrArg σ (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] _ z)

theorem adic_injective : Function.Injective (adic σ) :=
  σ.injective.comp ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.val_injective)

theorem isAdic : IsAdic ℓ fun c => ∃ a, c = adic σ a where
  two := (Fact.out : ℓ.Prime).two_le
  prime a b e := ((Nat.prime_mul_iff.1 ((show a * b = ℓ from e) ▸ Fact.out)).imp And.right And.right).symm
  whole := by rintro _ ⟨m, rfl⟩; exact ⟨m, by simp⟩
  add := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (map_add ..).symm⟩
  mul := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, (map_mul ..).symm⟩
  nonunit := by
    rintro _ ⟨a, rfl⟩ e
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one a (adic_injective σ (by simpa using e)))
  dense := by
    rintro _ m ⟨x, rfl⟩
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x)
    exact ⟨x.appr m, _, ⟨y, rfl⟩, by simpa using congrArg (adic σ) (sub_eq_iff_eq_add'.1 e)⟩
  separated x h := by
    obtain ⟨_, ⟨a, rfl⟩, e⟩ := h 0
    obtain rfl : x = adic σ a := by simpa using e
    rw [(PadicInt.ext_of_toZModPow (x := a) (y := 0)).1 fun m => ?_, map_zero]
    obtain ⟨_, ⟨y, rfl⟩, e⟩ := h m
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ⟨y, adic_injective σ (by simpa using e)⟩
  complete a h := by
    have hi (m) : (ℓ : ℤ) ^ m ∣ a (m + 1) - a m := (h m).imp fun b e => by
      rw [sub_eq_iff_eq_add']
      simp only [int_eq, pow_eq, nat_eq] at e
      exact_mod_cast e
    refine ⟨adic σ (PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub a ℓ hi)), fun m => ?_⟩
    have e := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub a ℓ hi m
    rw [← map_intCast (PadicInt.toZModPow m), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at e
    obtain ⟨y, e⟩ := e
    exact ⟨_, ⟨y, rfl⟩, by simpa using congrArg (adic σ) (sub_eq_iff_eq_add'.1 e)⟩
  algebraic x := by
    have : (σ.toRingHom.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).IsIntegralElem x := by
      obtain ⟨p, m, e⟩ := Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) (σ.symm x)
      exact ⟨p, m, by simpa using (hom_eval₂ p _ σ.toRingHom (σ.symm x)).symm.trans (by rw [e, map_zero])⟩
    refine ((integral_iff _ x).2 this).mono ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(ℓ : ℚ_[ℓ]) ^ m * c‖ ≤ 1 := by
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const c).norm
      rw [zero_mul, norm_zero] at this
      exact (this.eventually_le_const one_pos).exists
    obtain ⟨z, hz⟩ : ∃ z : ℤ_[ℓ], (z : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ m * c := ⟨⟨_, hm⟩, rfl⟩
    refine ⟨m, z, ?_⟩
    rw [adic_apply, hz]
    simp

theorem norm_le_one {y : PadicAlgCl ℓ} (h : IsIntegral ℤ_[ℓ] y) : ‖y‖ ≤ 1 := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) y)
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralValue_le_one_iff m, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[ℓ] h]
  exact fun k => by rw [coeff_map]; exact PadicInt.norm_le_one _

end ReciprocityAllWeights.RankinSelbergTransfers
