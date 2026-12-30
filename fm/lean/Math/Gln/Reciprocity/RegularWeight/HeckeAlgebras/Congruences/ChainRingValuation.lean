import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ChainRingValuation
variable {p : ℕ} [Fact p.Prime]

theorem mkT_zero_iff (E' : Cf p) (K : ℕ) (a : OE E') :
    NormFunctor.mkT E' K a = 0 ↔ ‖(a : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have e : (a : Ql p) = (p : Ql p) ^ K * (c : Ql p) := by rw [hc]; push_cast; rfl
    rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (LocalLiftingRing.nle c)
  · intro h
    have hp : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hpK : (p : Ql p) ^ K ≠ 0 := pow_ne_zero _ hp
    refine ⟨⟨(a : Ql p) / (p : Ql p) ^ K, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, ?_⟩⟩, ?_⟩
    · exact E'.div_mem (LocalLiftingRing.mem_coefficientRing_iff.1 a.2).1 (pow_mem (E'.natCast_mem p) K)
    · rw [norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · apply Subtype.ext
      show (a : Ql p) = ((p : OE E') ^ K : OE E') * ((a : Ql p) / (p : Ql p) ^ K)
      push_cast
      field_simp

theorem truncationReduction_mk_eq (E' : Cf p) {K' K : ℕ} (h : K' ≤ K) (a : OE E') :
    truncationReduction₂ E' h (NormFunctor.mkT E' K a) = NormFunctor.mkT E' K' a := Ideal.Quotient.factor_mk _ _

theorem norm_p_le : ‖(p : Ql p)‖ ≤ 1 := (LocalLiftingRing.norm_l (l := p)).le
theorem norm_p_pos : 0 < ‖(p : Ql p)‖ :=
  norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

end ChainRingValuation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ChainRingAnnihilation
open ChainRingValuation

theorem killPr : ProductIdealAnnihilationHalfPrecision := by
  intro p _ ι P E E' K K' h x I₁ I₂ hK hk
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  simp only [KillP, not_forall] at h1 h2
  obtain ⟨t₁, v₁, m₁, n₁⟩ := h1
  obtain ⟨t₂, v₂, m₂, n₂⟩ := h2
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (x t₁)
  obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (x t₂)
  have e₁ : x t₁ = NormFunctor.mkT E' K a₁ := ha₁.symm
  have e₂ : x t₂ = NormFunctor.mkT E' K a₂ := ha₂.symm
  rw [RingHom.comp_apply, e₁, truncationReduction_mk_eq, mkT_zero_iff, not_le] at n₁
  rw [RingHom.comp_apply, e₂, truncationReduction_mk_eq, mkT_zero_iff, not_le] at n₂
  have z : x (t₁ * t₂) = 0 := by
    apply hk
    · intro v hv
      rcases Finset.mem_union.1 (MvPolynomial.vars_mul t₁ t₂ hv) with hv | hv
      · exact v₁ v hv
      · exact v₂ v hv
    · rw [map_mul]; exact Ideal.mul_mem_mul m₁ m₂
  rw [map_mul, e₁, e₂, ← map_mul, mkT_zero_iff] at z
  push_cast at z
  rw [norm_mul] at z
  have lt : ‖(p : Ql p)‖ ^ K' * ‖(p : Ql p)‖ ^ K' < ‖(a₁ : Ql p)‖ * ‖(a₂ : Ql p)‖ :=
    mul_lt_mul'' n₁ n₂ (by positivity) (by positivity)
  have le : ‖(p : Ql p)‖ ^ K ≤ ‖(p : Ql p)‖ ^ K' * ‖(p : Ql p)‖ ^ K' := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_le (by omega)
  linarith


theorem killDiv : KillDiv := by
  intro p _ ι P E E' K N e₁ e₂ K' x g a I A h hN hK hg ha haA hgo hao hk t ht htI
  obtain ⟨og, hog, hng⟩ := hgo
  obtain ⟨oa, hoa, hna⟩ := hao
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x t)
  have ey : x t = NormFunctor.mkT E' K y := hy.symm
  rw [RingHom.comp_apply, ey, truncationReduction_mk_eq, mkT_zero_iff]
  have z : x ((g * t * a) ^ N) = 0 := by
    apply hk
    · intro v hv
      have hv' := MvPolynomial.vars_pow (g * t * a) N hv
      rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv') with hv | hv
      · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with hv | hv
        · exact hg v hv
        · exact ht v hv
      · exact ha v hv
    · rw [map_pow, map_mul, map_mul]
      exact Ideal.pow_mem_pow (Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) htI) haA) N
  rw [map_pow, map_mul, map_mul, ← hog, ← hoa, ey, ← map_mul, ← map_mul, ← map_pow, mkT_zero_iff] at z
  push_cast at z
  rw [norm_pow, norm_mul, norm_mul] at z
  by_contra hlt
  rw [not_le] at hlt
  have pp := norm_p_pos (p := p)
  have lt1 : ‖(p : Ql p)‖ ^ e₁ * ‖(p : Ql p)‖ ^ K' < ‖(og : Ql p)‖ * ‖(y : Ql p)‖ :=
    mul_lt_mul' hng hlt (by positivity) (lt_of_lt_of_le (by positivity) hng)
  have lt2 : ‖(p : Ql p)‖ ^ e₁ * ‖(p : Ql p)‖ ^ K' * ‖(p : Ql p)‖ ^ e₂ <
      ‖(og : Ql p)‖ * ‖(y : Ql p)‖ * ‖(oa : Ql p)‖ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right lt1 (by positivity)) (mul_le_mul_of_nonneg_left hna (by positivity))
  have lt3 := pow_lt_pow_left₀ lt2 (by positivity) (Nat.pos_iff_ne_zero.1 hN)
  rw [← pow_add, ← pow_add, ← pow_mul] at lt3
  have le : ‖(p : Ql p)‖ ^ K ≤ ‖(p : Ql p)‖ ^ ((e₁ + K' + e₂) * N) :=
    pow_le_pow_of_le_one (norm_nonneg _) norm_p_le (by nlinarith)
  linarith

end ChainRingAnnihilation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ChainRingSplitAnnihilation

theorem splitVariableAnnihilation_proof : SplitVariableAnnihilation := by
  intro L _ _ l m q _ E₀ S' E E' K x I I'
  constructor
  · constructor
    · intro hS t hv ht
      apply hS t ht
      intro z hz
      exact hv _ hz
    · intro hP t ht hs
      apply hP t _ ht
      rintro (z | z) hz
      · exact hs z hz
      · trivial
  · intro hS t hv ht
    show x (rename Sum.inl t) = 0
    apply hS
    · rw [MvPolynomial.map_rename]
      exact Ideal.mem_map_of_mem _ ht
    · intro z hz
      obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ t hz)
      rw [Sum.inl_injective e] at hw
      exact hv z hw

end ChainRingSplitAnnihilation
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem killDiv_holds : KillDiv := ChainRingAnnihilation.killDiv
theorem killPr_holds : ProductIdealAnnihilationHalfPrecision := ChainRingAnnihilation.killPr
theorem splitVariableAnnihilation_holds : SplitVariableAnnihilation := ChainRingSplitAnnihilation.splitVariableAnnihilation_proof

end WeightedShifting

end
