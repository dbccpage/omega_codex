import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs

noncomputable section

open NumberField
open AdelicSymplecticBasics (Fv toV)
open SymplecticTransfer (qv)

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : Type} [Field E] [NumberField E] {r M N : ℕ}

namespace Lift

variable {w : Place E}

theorem norm_int_le (w : Place E) (x : 𝓞 E) : ‖toV w (x : E)‖ ≤ 1 := FinitePlace.norm_le_one E w x

theorem norm_int_eq_one {x : 𝓞 E} : ‖toV w (x : E)‖ = 1 ↔ x ∉ w.asIdeal := FinitePlace.norm_eq_one_iff_notMem E w x

theorem norm_nat_le (w : Place E) (N : ℕ) : ‖(N : Fv E w)‖ ≤ 1 := by simpa using norm_int_le w N

theorem norm_nat_eq_one : ‖(N : Fv E w)‖ = 1 ↔ ¬Divides w N := by
  simpa [Divides] using norm_int_eq_one (w := w) (x := N)

theorem norm_nat_lt_one (h : Divides w N) : ‖(N : Fv E w)‖ < 1 :=
  (norm_nat_le w N).lt_of_ne fun e => norm_nat_eq_one.1 e h

theorem divides_mul_iff : Divides w (M * N) ↔ Divides w M ∨ Divides w N := by
  rw [Divides, Nat.cast_mul]; exact w.isPrime.mul_mem_iff_mem_or_mem

theorem divides_of_dvd (h : Divides w M) (d : M ∣ N) : Divides w N := by
  obtain ⟨k, rfl⟩ := d; exact divides_mul_iff.2 (.inl h)

theorem not_divides_of_coprime (h : Divides w M) (c : M.Coprime N) : ¬Divides w N := fun k =>
  let ⟨a, b, e⟩ := c.cast (R := 𝓞 E)
  w.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ a h) (Ideal.mul_mem_left _ b k))

theorem finite_places (hM : 0 < M) : {w : Place E | Divides w M}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(M : 𝓞 E)}) (by simpa using hM.ne')).subset fun _ h =>
    Ideal.dvd_span_singleton.2 h

variable (E) in
theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ w : Place E, Divides w p := by
  have := Fact.mk hp
  obtain ⟨P, max, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  have mem : (p : 𝓞 E) ∈ P := by simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) p).1 (by simp)
  exact ⟨⟨P, max.isPrime, fun h => by simp [h, hp.ne_zero] at mem⟩, mem⟩

theorem inv_le_norm {x : 𝓞 E} (h : x ∉ w.asIdeal ^ 2) : (qv w)⁻¹ ≤ ‖toV w (x : E)‖ := by
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  rw [← w.intValuation_le_pow_iff_mem, w.intValuation_if_neg x0, WithZero.exp_le_exp] at h
  refine le_of_le_of_eq ?_ (FinitePlace.norm_embedding_int E w x).symm
  rw [w.intValuation_if_neg x0, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, NNReal.coe_zpow, ← zpow_neg_one]
  refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w).le ?_
  rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]; omega

theorem divides_discr (h : differentIdeal ℤ (𝓞 E) ≤ w.asIdeal) : Divides w (discr E).natAbs := by
  rw [← absNorm_differentIdeal E (𝓞 E)]
  exact h (Ideal.absNorm_mem _)

theorem inv_le_norm_prime (hw : ¬Divides w (discr E).natAbs) {p : ℕ} (hp : p.Prime) : (qv w)⁻¹ ≤ ‖(p : Fv E w)‖ := by
  have := Fact.mk hp
  simpa using inv_le_norm (w := w) (x := p) fun h => hw <| divides_discr <| Ideal.le_of_dvd <| by
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) w.asIdeal 2 (by simp [hp.ne_zero])
      (by simpa [Ideal.map_span] using h)

theorem unram_psi (hw : ¬Divides w (discr E).natAbs) : SymplecticTransfer.Unram w (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) := by
  refine ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv w, ?_⟩
  by_contra! h
  refine hw (divides_discr ((differentialIdeal_le_iff (K := ℚ) (L := E) w.ne_bot).2 ?_))
  rintro _ ⟨x, hx, rfl⟩
  have le (u : Place E) (y) (hy : y ∈ w.asIdeal) : ‖toV u x‖ * ‖toV u (y : E)‖ ≤ 1 := by
    obtain ⟨z, e⟩ := (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff
      (FractionalIdeal.coeIdeal_ne_zero.2 w.ne_bot)).1 hx _ (FractionalIdeal.mem_coeIdeal_of_mem _ hy))
    rw [← norm_mul, ← map_mul, ← e]; exact norm_int_le u z
  have one := h (toV w x) <| by
    obtain ⟨y, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ w.asIdeal w.ne_bot w.isPrime.ne_top 1
    exact (div_le_one (one_pos.trans (SymplecticTransfer.one_lt_residueCard₇ w))).1
      ((mul_le_mul_of_nonneg_left (inv_le_norm h2) (norm_nonneg _)).trans (le w y (by simpa using h1)))
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_eq (q := x) ⟨by simp, fun u hu => ?_⟩] at one
  · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 one
    refine Submodule.mem_one.2 ⟨-k, Rat.cast_injective (α := ℝ) ?_⟩
    simp at hk ⊢
    nlinarith [Real.pi_pos]
  · obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun k =>
      hu (IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top k).symm)
    simpa only [norm_int_eq_one.2 h2, mul_one] using le u y h1

variable [IsCMField E]

theorem norm_completion_star (w : Place E) (x : E) : ‖toV w (star x)‖ = ‖toV (UnitaryLift.cP w) x‖ := by
  have := UnitaryLift.norm_semilocalEval_star (UnitaryLift.atO w) (UnitaryLift.prA _ (LocalHarmonicAnalysis.FlathNumberField.φK E x))
  rwa [← UnitaryLift.adeleProjection_star, ← UnitaryLift.φK_star] at this

theorem loc_eq_psi {ψ : UnitaryLift.UnramifiedTraceCharacter E} (hψ : ψ.χ = psi E) (w : Place E) : ψ.loc w = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w := by
  ext x
  rw [← ψ.loc_eq, hψ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap]
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]

end Lift

variable [IsCMField E] {v : UnitaryLift.V E} {ψ : UnitaryLift.UnramifiedTraceCharacter E}

theorem isOver_iff (w : UnitaryLift.Ov v) : IsOver M v ↔ Divides w.1 M := by
  rcases UnitaryLift.placeOver_eq_or_eq_conj (UnitaryLift.chosenPlaceAbove₂ v) w with rfl | rfl
  · rfl
  have := Lift.norm_completion_star (UnitaryLift.chosenPlaceAbove₂ v).1 (M : E)
  rw [star_natCast, map_natCast, map_natCast] at this
  rw [IsOver, ← not_iff_not, ← Lift.norm_nat_eq_one, ← Lift.norm_nat_eq_one, this]
  rfl

theorem finite_isOver (hM : 0 < M) : {v : UnitaryLift.V E | IsOver M v}.Finite :=
  ((Lift.finite_places hM).image UnitaryLift.orb).subset fun v h => ⟨_, h, UnitaryLift.orb_val (UnitaryLift.chosenPlaceAbove₂ v)⟩

theorem exists_isOver (hM : 2 ∣ M) : ∃ v : UnitaryLift.V E, IsOver M v :=
  let ⟨w, h⟩ := Lift.exists_place E Nat.prime_two
  ⟨_, (isOver_iff (UnitaryLift.atO w)).2 (Lift.divides_of_dvd h hM)⟩

theorem exists_standardPsi (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : ∃ ψ : UnitaryLift.UnramifiedTraceCharacter E, ψ.χ = psi E :=
  ⟨UnitaryLift.PsiM.traceAdditiveCharacter E, rfl⟩

theorem odd_of_not_isOver (hψ : ψ.χ = psi E) (two : 2 ∣ M) (disc : (discr E).natAbs ∣ M) (hv : ¬IsOver M v) :
    UnitaryLift.Odd (ψ.at v) := fun w => by
  rw [isOver_iff w] at hv
  refine ⟨by simpa using Lift.norm_nat_eq_one.2 (mt (Lift.divides_of_dvd · two) hv), ?_⟩
  rw [UnitaryLift.UnramifiedTraceCharacter.at, Lift.loc_eq_psi hψ]
  exact Lift.unram_psi (mt (Lift.divides_of_dvd · disc) hv)

theorem IsCuspidalTest.quotientNorm_lt_top_of_isCuspidalTest {χ : UnitaryLift.Psi v} {f : UnitaryLift.LocalOddUnitary r v → ℂ} (hf : IsCuspidalTest χ f) :
    UnitaryLift.doubleCosetNormIntegral (UnitaryLift.OddUnitaryBorelRadical r _) (UnitaryLift.OddUnitaryIntegralPoints r v) f < ⊤ :=
  UnitaryConverseTheorem.LocalSectionFamily.quotientNorm_lt_top_of_compact_support hf.smooth hf.whittaker hf.support

end FontaineMazurTheory.Automorphy.Twists
