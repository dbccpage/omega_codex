import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Mathlib.RingTheory.PowerSeries.Inverse
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.WeightedBounds
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.AnalyticWeight
import Mathlib.RingTheory.Filtration
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.TorusKernelBound
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation

variable {O : Type} [CommRing O] [IsLocalRing O]

theorem mem_max_iff (s : PowerSeries O) :
    s ∈ IsLocalRing.maximalIdeal (PowerSeries O) ↔
      PowerSeries.constantCoeff s ∈ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]

theorem mem_max_pow_of_dvd {ϖ : O} (hϖ : ¬ IsUnit ϖ) (K : ℕ) (f : PowerSeries O)
    (h : ∀ n, ϖ ^ K ∣ PowerSeries.coeff n f) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries O) ^ K := by
  classical
  have hf : f = _root_.PowerSeries.C ϖ ^ K * PowerSeries.mk (fun n => (h n).choose) := by
    ext n
    rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (h n).choose_spec
  rw [hf]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ K)
  rw [mem_max_iff, PowerSeries.constantCoeff_C]
  exact (IsLocalRing.mem_maximalIdeal _).mpr hϖ

def coefIdeal (M : Ideal O) (K : ℕ) : Ideal (PowerSeries O) where
  carrier := {f | ∀ n, PowerSeries.coeff n f ∈ M ^ (K - n)}
  add_mem' {f g} hf hg n := by rw [map_add]; exact Ideal.add_mem _ (hf n) (hg n)
  zero_mem' n := by simp
  smul_mem' c f hf n := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    refine Submodule.sum_mem _ (fun q hq => Ideal.mul_mem_left _ _ ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    exact Ideal.pow_le_pow_right (by omega) (hf q.2)

theorem max_pow_le (K : ℕ) :
    IsLocalRing.maximalIdeal (PowerSeries O) ^ K ≤ coefIdeal (IsLocalRing.maximalIdeal O) K := by
  induction K with
  | zero => intro f _ n; simp
  | succ K ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr s hs n
    have hr' := ih hr
    have hs0 : PowerSeries.coeff 0 s ∈ IsLocalRing.maximalIdeal O := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (mem_max_iff s).mp hs
    rw [PowerSeries.coeff_mul]
    refine Submodule.sum_mem _ (fun q hq => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases hq2 : q.2 = 0
    · have hq1 : q.1 = n := by omega
      rw [hq2]
      have := Ideal.mul_mem_mul (hr' q.1) hs0
      rw [← pow_succ] at this
      exact Ideal.pow_le_pow_right (by omega) this
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hr' q.1))

theorem isHausdorff_max [IsHausdorff (IsLocalRing.maximalIdeal O) O] :
    IsHausdorff (IsLocalRing.maximalIdeal (PowerSeries O)) (PowerSeries O) := by
  refine ⟨fun x hx => ?_⟩
  have hmem : ∀ K, x ∈ IsLocalRing.maximalIdeal (PowerSeries O) ^ K := by
    intro K
    have := hx K
    rwa [SModEq.sub_mem, sub_zero, TateRestrictedSeries.smul_top_pow] at this
  ext n
  rw [map_zero]
  refine TateRestrictedSeries.eq_zero_of_forall_mem (IsLocalRing.maximalIdeal O) (fun K => ?_)
  have := max_pow_le (K + n) (hmem (K + n)) n
  rwa [Nat.add_sub_cancel] at this

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

variable {O : Type} [CommRing O] {ι : Type} {ϖ : O} {w : ι → ℕ}

theorem trunc_coeff (q : O) (b : ℕ → O) (N n : ℕ) :
    (trunc q b N).coeff n = ∑ k ∈ Finset.range N, b k * (fall q k).coeff n := by
  simp [trunc, Polynomial.coeff_C_mul]

theorem binCoef_eq (p e d : ℕ) (ϖ u z : O) (k : ℕ) :
    binCoef p e d ϖ u z k = binCoef p e d ϖ u 1 k * z ^ k := by
  unfold binCoef; rw [one_pow]; ring

def colSer (p e c1 d : ℕ) (ϖ u : O) (W : MvPowerSeries ι O) (j : ι →₀ ℕ) : PowerSeries O :=
  seriesLim ϖ (ϖ ^ c1) (fun k => binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k))

def slice (p e c1 d : ℕ) (ϖ u : O) (W : MvPowerSeries ι O) (n : ℕ) : MvPowerSeries ι O :=
  fun j => PowerSeries.coeff n (colSer p e c1 d ϖ u W j)

theorem colSer_spec (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ) (W : MvPowerSeries ι O) (j : ι →₀ ℕ)
    (n N : ℕ) : ϖ ^ N ∣ (∑ k ∈ Finset.range N, (binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k)) *
      (fall (ϖ ^ c1) k).coeff n) - PowerSeries.coeff n (colSer p e c1 d ϖ u W j) := by
  have h := seriesLim_spec ϖ (ϖ ^ c1) (fun k => binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k)) hC
    (fun k => dvd_mul_of_dvd_left (binCoef_dvd p e d ϖ u 1 k) (MvPowerSeries.coeff j (W ^ k))) n N
  rw [trunc_coeff] at h
  exact h

theorem slice_sh (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ) {W : MvPowerSeries ι O} (hW : ShiftB ϖ w 0 W)
    (n : ℕ) : ShiftB ϖ w 0 (slice p e c1 d ϖ u W n) := by
  intro j
  show ϖ ^ (weightedDegree w j + 0) ∣ PowerSeries.coeff n (colSer p e c1 d ϖ u W j)
  rw [add_zero]
  have h := colSer_spec p e c1 d u hC W j n (weightedDegree w j)
  have hT : ϖ ^ weightedDegree w j ∣ ∑ k ∈ Finset.range (weightedDegree w j),
      (binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k)) * (fall (ϖ ^ c1) k).coeff n := by
    refine Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _)
    have := (hW.pow k) j
    rwa [zero_mul, add_zero] at this
  have := dvd_sub hT h
  rwa [sub_sub_cancel] at this

variable [IsAdicComplete (Ideal.span {ϖ}) O]

theorem ev_dvd [Finite ι] (hw : ∀ i, 0 < w i) {a M : ℕ} {f : MvPowerSeries ι O} (hf : ShiftB ϖ w a f)
    (hM : UniformlyDivisible ϖ M f) (x : ι → O) : ϖ ^ M ∣ TateRestrictedSeries.evF (Ideal.span {ϖ}) f x := by
  rw [dvd_pow_iff_mem]
  exact TateRestrictedSeries.nsum_mem_pow ((hf.isRes hw).isNull_terms x)
    (fun j => (dvd_pow_iff_mem _ _).mp (dvd_mul_of_dvd_left (hM j) _))

theorem ev_approx [Finite ι] (hw : ∀ i, 0 < w i) {f : MvPowerSeries ι O} (hf : ShiftB ϖ w 0 f)
    (x : ι → O) (K : ℕ) : ϖ ^ K ∣ (∑ j ∈ (finite_setOf_wdeg_lt w hw K).toFinset,
      MvPowerSeries.coeff j f * TateRestrictedSeries.monomialValue₄ x j) - TateRestrictedSeries.evF (Ideal.span {ϖ}) f x := by
  rw [dvd_pow_iff_mem]
  refine (TateRestrictedSeries.isLimSum_nsum ((hf.isRes hw).isNull_terms x)).sub_mem (fun j hj => ?_)
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hj
  refine (dvd_pow_iff_mem _ _).mp (dvd_mul_of_dvd_left ((pow_dvd_pow ϖ hj).trans ?_) _)
  simpa using hf j

theorem isRes_pow {I : Ideal O} {f : MvPowerSeries ι O} (hf : TateRestrictedSeries.IsRes I f) (k : ℕ) :
    TateRestrictedSeries.IsRes I (f ^ k) := by
  induction k with
  | zero => simpa using TateRestrictedSeries.isRes_C (I := I) (ι := ι) (1 : O)
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem evF_pow {I : Ideal O} [IsAdicComplete I O] {f : MvPowerSeries ι O} (hf : TateRestrictedSeries.IsRes I f)
    (x : ι → O) (k : ℕ) : TateRestrictedSeries.evF I (f ^ k) x = TateRestrictedSeries.evF I f x ^ k := by
  induction k with
  | zero =>
    have := TateRestrictedSeries.restricted_eval_C (I := I) (1 : O) x
    rw [map_one] at this
    simpa using this
  | succ k ih => rw [pow_succ, TateRestrictedSeries.restricted_eval_mul (isRes_pow hf k) hf, ih, pow_succ]

theorem evF_sum_C_mul_pow {I : Ideal O} [IsAdicComplete I O] {f : MvPowerSeries ι O}
    (hf : TateRestrictedSeries.IsRes I f) (x : ι → O) (r : ℕ → O) (K : ℕ) :
    TateRestrictedSeries.IsRes I (∑ k ∈ Finset.range K, MvPowerSeries.C (r k) * f ^ k) ∧
      TateRestrictedSeries.evF I (∑ k ∈ Finset.range K, MvPowerSeries.C (r k) * f ^ k) x =
        ∑ k ∈ Finset.range K, r k * TateRestrictedSeries.evF I f x ^ k := by
  induction K with
  | zero =>
    have := TateRestrictedSeries.restricted_eval_C (I := I) (0 : O) x
    rw [map_zero] at this
    simpa [this] using TateRestrictedSeries.isRes_C (I := I) (ι := ι) (0 : O)
  | succ K ih =>
    have ht : TateRestrictedSeries.IsRes I (MvPowerSeries.C (r K) * f ^ K) := (TateRestrictedSeries.isRes_C _).mul (isRes_pow hf K)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨ih.1.add ht, ?_⟩
    rw [TateRestrictedSeries.restricted_eval_add ih.1 ht, ih.2, TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (isRes_pow hf K), TateRestrictedSeries.restricted_eval_C,
      evF_pow hf]

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

variable {O : Type} [CommRing O] {ι : Type} [Finite ι] {ϖ : O} {w : ι → ℕ}
  [IsAdicComplete (Ideal.span {ϖ}) O] [IsDomain O]

omit [IsAdicComplete (Ideal.span {ϖ}) O] [Finite ι] in
theorem coef_eq_of_mul (p e c1 d : ℕ) (u ζ : O) (hϖ : ϖ ≠ 0) (k : ℕ) :
    coef p e c1 d ϖ u (ϖ ^ (c1 + 1 + d) * ζ) k = binCoef p e d ϖ u 1 k * ζ ^ k := by
  have h := quotOf_spec (c1 + 1 + d) ϖ (ϖ ^ (c1 + 1 + d) * ζ) (dvd_mul_right _ _)
  have hq : quotOf (c1 + 1 + d) ϖ (ϖ ^ (c1 + 1 + d) * ζ) = ζ :=
    (mul_left_cancel₀ (pow_ne_zero _ hϖ) h).symm
  rw [coef, hq, binCoef_eq]

theorem ev_slice (p e c1 d : ℕ) (u : O) (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0) (hw : ∀ i, 0 < w i)
    {W : MvPowerSeries ι O} (hW : ShiftB ϖ w 0 W) (x : ι → O) (n : ℕ) :
    TateRestrictedSeries.evF (Ideal.span {ϖ}) (slice p e c1 d ϖ u W n) x =
      PowerSeries.coeff n (pow p e c1 d ϖ u (ϖ ^ (c1 + 1 + d) * TateRestrictedSeries.evF (Ideal.span {ϖ}) W x)) := by
  have hC : AdicCompl ϖ := hS.2.2.2.2
  set ζ := TateRestrictedSeries.evF (Ideal.span {ϖ}) W x with hζ
  have hWr : TateRestrictedSeries.IsRes (Ideal.span {ϖ}) W := hW.isRes hw
  refine sub_eq_zero.mp (hC.2 _ (fun K => ?_))
  set r : ℕ → O := fun k => binCoef p e d ϖ u 1 k * (fall (ϖ ^ c1) k).coeff n with hr
  set Q : MvPowerSeries ι O := ∑ k ∈ Finset.range K, MvPowerSeries.C (r k) * W ^ k with hQ
  have hQs : ShiftB ϖ w 0 Q := by
    refine ShiftB.sum (fun k _ => ?_)
    have := (ShiftB.C (ϖ := ϖ) (w := w) (ι := ι) (a := 0) (r := r k) (by rw [pow_zero]; exact one_dvd _)).mul (hW.pow k)
    simpa using this
  have hD : UniformlyDivisible ϖ K (slice p e c1 d ϖ u W n - Q) := by
    intro j
    have h := colSer_spec p e c1 d u hC W j n K
    have e1 : MvPowerSeries.coeff j (slice p e c1 d ϖ u W n - Q) =
        -((∑ k ∈ Finset.range K, (binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k)) *
          (fall (ϖ ^ c1) k).coeff n) - PowerSeries.coeff n (colSer p e c1 d ϖ u W j)) := by
      rw [map_sub, hQ, map_sum]
      have e2 : ∀ k ∈ Finset.range K, MvPowerSeries.coeff j (MvPowerSeries.C (r k) * W ^ k) =
          (binCoef p e d ϖ u 1 k * MvPowerSeries.coeff j (W ^ k)) * (fall (ϖ ^ c1) k).coeff n := by
        intro k _
        rw [MvPowerSeries.coeff_C_mul, hr]; ring
      rw [Finset.sum_congr rfl e2]
      show PowerSeries.coeff n (colSer p e c1 d ϖ u W j) - _ = _
      ring
    rw [e1]; exact h.neg_right
  have hsl := slice_sh p e c1 d u hC hW n
  have h1 := ev_dvd hw (hsl.sub hQs) hD x
  obtain ⟨hQr, hQe⟩ := evF_sum_C_mul_pow hWr x r K
  have hsplit : TateRestrictedSeries.evF (Ideal.span {ϖ}) (slice p e c1 d ϖ u W n) x =
      TateRestrictedSeries.evF (Ideal.span {ϖ}) Q x + TateRestrictedSeries.evF (Ideal.span {ϖ}) (slice p e c1 d ϖ u W n - Q) x := by
    rw [← TateRestrictedSeries.restricted_eval_add hQr ((hsl.sub hQs).isRes hw), add_sub_cancel]
  have h2 := pow_coeff_congr p e c1 d ϖ u (ϖ ^ (c1 + 1 + d) * ζ) hS n K
  rw [trunc_coeff] at h2
  have e3 : ∑ k ∈ Finset.range K, coef p e c1 d ϖ u (ϖ ^ (c1 + 1 + d) * ζ) k * (fall (ϖ ^ c1) k).coeff n =
      TateRestrictedSeries.evF (Ideal.span {ϖ}) Q x := by
    rw [hQe]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [coef_eq_of_mul p e c1 d u ζ hϖ k, hr]; ring
  rw [e3] at h2
  rw [hsplit]
  have := dvd_add h1 h2
  convert this using 1
  ring

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation

variable {O : Type} [CommRing O] {ι : Type} {ϖ : O} {w : ι → ℕ}

theorem ShiftB.shiftB_zero_of_sub_one {c : ℕ} {U : MvPowerSeries ι O} (h : ShiftB ϖ w c (U - 1)) : ShiftB ϖ w 0 U := by
  have e : U = 1 + (U - 1) := by ring
  rw [e]; exact ShiftB.one.add (h.mono (Nat.zero_le _))

theorem sh_mul_sub_one {c : ℕ} {U U' : MvPowerSeries ι O} (h : ShiftB ϖ w c (U - 1)) (h' : ShiftB ϖ w c (U' - 1)) :
    ShiftB ϖ w c (U * U' - 1) := by
  have e : U * U' - 1 = (U - 1) * U' + (U' - 1) := by ring
  rw [e]; exact (h.mul h'.shiftB_zero_of_sub_one).add h'

theorem sh_prod {J : Type*} (s : Finset J) (U : J → (MvPowerSeries ι O)ˣ) {c : ℕ}
    (h : ∀ j, ShiftB ϖ w c (((U j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1)) :
    ShiftB ϖ w c (((∏ j ∈ s, U j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ShiftB.zero (ϖ := ϖ) (w := w) (ι := ι) c
  | insert i s hi ih => rw [Finset.prod_insert hi, Units.val_mul]; exact sh_mul_sub_one (h i) ih

theorem dvd_zpow_sub_one {c : ℕ} (t : Oˣ) (h : ϖ ^ c ∣ (t : O) - 1) (z : ℤ) :
    ϖ ^ c ∣ ((t ^ z : Oˣ) : O) - 1 := by
  have hi : ϖ ^ c ∣ ((t⁻¹ : Oˣ) : O) - 1 := by
    have e : ((t⁻¹ : Oˣ) : O) - 1 = -(((t : O) - 1) * ((t⁻¹ : Oˣ) : O)) := by
      rw [sub_mul, Units.mul_inv, one_mul]; ring
    rw [e]; exact (dvd_mul_of_dvd_left h _).neg_right
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    have e : ((t ^ (n : ℤ) : Oˣ) : O) * t - 1 = (((t ^ (n : ℤ) : Oˣ) : O) - 1) * t + ((t : O) - 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left ih _) h
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    have e : ((t ^ (-(n : ℤ)) : Oˣ) : O) * ((t⁻¹ : Oˣ) : O) - 1 =
        (((t ^ (-(n : ℤ)) : Oˣ) : O) - 1) * ((t⁻¹ : Oˣ) : O) + (((t⁻¹ : Oˣ) : O) - 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left ih _) hi

section ev
variable [Finite ι] [IsAdicComplete (Ideal.span {ϖ}) O]

omit [Finite ι] in
theorem evF_one (x : ι → O) : TateRestrictedSeries.evF (Ideal.span {ϖ}) (1 : MvPowerSeries ι O) x = 1 := by
  have := TateRestrictedSeries.restricted_eval_C (I := Ideal.span {ϖ}) (1 : O) x
  rwa [map_one] at this

theorem ev_inv (hw : ∀ i, 0 < w i) {c : ℕ} (hc : 1 ≤ c) (U : (MvPowerSeries ι O)ˣ)
    (hU : ShiftB ϖ w c ((U : MvPowerSeries ι O) - 1)) (x : ι → O) (t : Oˣ)
    (ht : TateRestrictedSeries.evF (Ideal.span {ϖ}) (U : MvPowerSeries ι O) x = t) :
    TateRestrictedSeries.evF (Ideal.span {ϖ}) ((U⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x = ((t⁻¹ : Oˣ) : O) := by
  have hi : ShiftB ϖ w 0 ((U⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) :=
    inv_sh hc hU (by rw [add_sub_cancel, Units.inv_mul])
  have h := TateRestrictedSeries.restricted_eval_mul (hi.isRes hw) (hU.shiftB_zero_of_sub_one.isRes hw) x
  rw [Units.inv_mul, evF_one, ht] at h
  exact Units.eq_inv_of_mul_eq_one_right h.symm

theorem ev_zpow (hw : ∀ i, 0 < w i) {c : ℕ} (hc : 1 ≤ c) (U : (MvPowerSeries ι O)ˣ)
    (hU : ShiftB ϖ w c ((U : MvPowerSeries ι O) - 1)) (x : ι → O) (t : Oˣ)
    (ht : TateRestrictedSeries.evF (Ideal.span {ϖ}) (U : MvPowerSeries ι O) x = t) (z : ℤ) :
    TateRestrictedSeries.evF (Ideal.span {ϖ}) ((U ^ z : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x = ((t ^ z : Oˣ) : O) := by
  have hi := ev_inv hw hc U hU x t ht
  have hi0 : ShiftB ϖ w 0 ((U⁻¹ : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) :=
    inv_sh hc hU (by rw [add_sub_cancel, Units.inv_mul])
  induction z using Int.induction_on with
  | zero => simpa using evF_one (ϖ := ϖ) x
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, TateRestrictedSeries.restricted_eval_mul ((zpow_sh hc U hU n).2.isRes hw) (hU.shiftB_zero_of_sub_one.isRes hw), ih,
      ht, zpow_add_one, Units.val_mul]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, TateRestrictedSeries.restricted_eval_mul ((zpow_sh hc U hU _).2.isRes hw) (hi0.isRes hw), ih,
      hi, zpow_sub_one, Units.val_mul]

theorem ev_prod (hw : ∀ i, 0 < w i) {c : ℕ} {J : Type*} (s : Finset J) (U : J → (MvPowerSeries ι O)ˣ)
    (hU : ∀ j, ShiftB ϖ w c (((U j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1)) (x : ι → O) (t : J → Oˣ)
    (ht : ∀ j, TateRestrictedSeries.evF (Ideal.span {ϖ}) ((U j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x = t j) :
    TateRestrictedSeries.evF (Ideal.span {ϖ}) ((∏ j ∈ s, U j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x =
      ((∏ j ∈ s, t j : Oˣ) : O) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evF_one (ϖ := ϖ) x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Units.val_mul, TateRestrictedSeries.restricted_eval_mul ((hU i).shiftB_zero_of_sub_one.isRes hw)
      ((sh_prod s U hU).shiftB_zero_of_sub_one.isRes hw), ih, ht, Finset.prod_insert hi, Units.val_mul]

end ev

def evComp (J : Type*) (j : J) : (J → Oˣ) →* Oˣ := Pi.evalMonoidHom (fun _ => Oˣ) j

def congSub (ϖ : O) (c : ℕ) : Subgroup Oˣ where
  carrier := {t | ϖ ^ c ∣ (t : O) - 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    show ϖ ^ c ∣ ((a * b : Oˣ) : O) - 1
    have e : ((a * b : Oˣ) : O) - 1 = ((a : O) - 1) * (b : O) + ((b : O) - 1) := by
      rw [Units.val_mul]; ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  inv_mem' {a} ha := by
    show ϖ ^ c ∣ ((a⁻¹ : Oˣ) : O) - 1
    have := dvd_zpow_sub_one a ha (-1)
    rwa [zpow_neg_one] at this

theorem mem_congSub {c : ℕ} (t : Oˣ) : t ∈ congSub ϖ c ↔ ϖ ^ c ∣ (t : O) - 1 := Iff.rfl

def goodSub {J : Type*} [Fintype J] (ϖ : O) (c : ℕ) (δ : J → ℤ) : Subgroup (J → Oˣ) :=
  (congSub ϖ c).comap (algChar (evComp J) δ)

theorem mem_goodSub {J : Type*} [Fintype J] {c : ℕ} (δ : J → ℤ) (t : J → Oˣ) :
    t ∈ goodSub ϖ c δ ↔ ϖ ^ c ∣ ((algChar (evComp J) δ t : Oˣ) : O) - 1 := Iff.rfl

theorem mval_comp_ringHom {A : Type*} [CommRing A] (f : O →+* A) (x : ι → O) (l : ι →₀ ℕ) :
    TateRestrictedSeries.monomialValue₄ (fun i => f (x i)) l = f (TateRestrictedSeries.monomialValue₄ x l) := by
  unfold TateRestrictedSeries.monomialValue₄ Finsupp.prod
  rw [map_prod]
  simp [map_pow]

theorem mem_span_of_dvd (ϖ : O) (M : ℕ) (f : PowerSeries O) (h : ∀ n, ϖ ^ M ∣ PowerSeries.coeff n f) :
    f ∈ Ideal.span {PowerSeries.C ϖ ^ M} := by
  classical
  rw [Ideal.mem_span_singleton]
  refine ⟨PowerSeries.mk (fun n => (h n).choose), ?_⟩
  ext n
  rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact (h n).choose_spec

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

variable {O : Type} [CommRing O] {ι : Type} {ϖ : O} {w : ι → ℕ}

def colSeries (p e c1 d : ℕ) (ϖ u : O) (W : MvPowerSeries ι O) : MvPowerSeries ι (PowerSeries O) :=
  fun l => colSer p e c1 d ϖ u W l

def kSer (p e c1 d : ℕ) (ϖ u : O) (E0 W : MvPowerSeries ι O) : MvPowerSeries ι (PowerSeries O) :=
  MvPowerSeries.map (PowerSeries.C : O →+* PowerSeries O) E0 * colSeries p e c1 d ϖ u W

theorem kSer_slice (p e c1 d : ℕ) (u : O) (E0 W : MvPowerSeries ι O) (n : ℕ) (l : ι →₀ ℕ) :
    PowerSeries.coeff n (MvPowerSeries.coeff l (kSer p e c1 d ϖ u E0 W)) =
      MvPowerSeries.coeff l (E0 * slice p e c1 d ϖ u W n) := by
  classical
  rw [kSer, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [MvPowerSeries.coeff_map, PowerSeries.coeff_C_mul]
  rfl

theorem kSer_dvd (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ) {E0 W : MvPowerSeries ι O}
    (hE0 : ShiftB ϖ w 0 E0) (hW : ShiftB ϖ w 0 W) (l : ι →₀ ℕ) (n : ℕ) :
    ϖ ^ weightedDegree w l ∣ PowerSeries.coeff n (MvPowerSeries.coeff l (kSer p e c1 d ϖ u E0 W)) := by
  rw [kSer_slice]
  exact (hE0.mul (slice_sh p e c1 d u hC hW n)) l

theorem algebraMap_ps (r : O) : algebraMap O (PowerSeries O) r = PowerSeries.C r := by
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem hasWeightedBound_kSer (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ) {E0 W : MvPowerSeries ι O}
    (hE0 : ShiftB ϖ w 0 E0) (hW : ShiftB ϖ w 0 W) :
    HasWeightedBound (algebraMap O (PowerSeries O) ϖ) w 0 (kSer p e c1 d ϖ u E0 W) := by
  intro l
  rw [Nat.sub_zero, algebraMap_ps]
  exact mem_span_of_dvd ϖ _ _ (kSer_dvd p e c1 d u hC hE0 hW l)

variable [IsLocalRing O]

theorem kSer_mem (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ) (hϖu : ¬ IsUnit ϖ) {E0 W : MvPowerSeries ι O}
    (hE0 : ShiftB ϖ w 0 E0) (hW : ShiftB ϖ w 0 W) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (kSer p e c1 d ϖ u E0 W) ∈
      IsLocalRing.maximalIdeal (PowerSeries O) ^ weightedDegree w l :=
  mem_max_pow_of_dvd hϖu _ _ (kSer_dvd p e c1 d u hC hE0 hW l)

theorem kSer_isRes [Finite ι] (hw : ∀ i, 0 < w i) (p e c1 d : ℕ) (u : O) (hC : AdicCompl ϖ)
    (hϖu : ¬ IsUnit ϖ) {E0 W : MvPowerSeries ι O} (hE0 : ShiftB ϖ w 0 E0) (hW : ShiftB ϖ w 0 W) :
    TateRestrictedSeries.IsRes (IsLocalRing.maximalIdeal (PowerSeries O)) (kSer p e c1 d ϖ u E0 W) := by
  intro K
  refine (finite_setOf_wdeg_lt w hw K).subset (fun l hl => ?_)
  simp only [Set.mem_ofPred_eq] at hl ⊢
  by_contra h
  exact hl (Ideal.pow_le_pow_right (by omega) (kSer_mem p e c1 d u hC hϖu hE0 hW l))

variable [Finite ι] [IsAdicComplete (Ideal.span {ϖ}) O] [IsDomain O]

theorem kSer_limSum (hw : ∀ i, 0 < w i) (p e c1 d : ℕ) (u : O) (hS : BinSetting p e ϖ u) (hϖ : ϖ ≠ 0)
    (hϖu : ¬ IsUnit ϖ) {E0 W : MvPowerSeries ι O} (hE0 : ShiftB ϖ w 0 E0) (hW : ShiftB ϖ w 0 W) (x : ι → O) :
    TateRestrictedSeries.IsLimSum (IsLocalRing.maximalIdeal (PowerSeries O))
      (fun l => MvPowerSeries.coeff l (kSer p e c1 d ϖ u E0 W) *
        TateRestrictedSeries.monomialValue₄ (fun i => algebraMap O (PowerSeries O) (x i)) l)
      (PowerSeries.C (TateRestrictedSeries.evF (Ideal.span {ϖ}) E0 x) *
        pow p e c1 d ϖ u (ϖ ^ (c1 + 1 + d) * TateRestrictedSeries.evF (Ideal.span {ϖ}) W x)) := by
  have hC : AdicCompl ϖ := hS.2.2.2.2
  intro K
  refine ⟨(finite_setOf_wdeg_lt w hw K).toFinset, fun l hl => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hl
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hl (kSer_mem p e c1 d u hC hϖu hE0 hW l))
  · refine mem_max_pow_of_dvd hϖu K _ (fun n => ?_)
    have hsl := slice_sh p e c1 d u hC hW n
    have h := ev_approx hw (hE0.mul hsl) x K
    rw [TateRestrictedSeries.restricted_eval_mul (hE0.isRes hw) (hsl.isRes hw), ev_slice p e c1 d u hS hϖ hw hW x n] at h
    rw [map_sub, map_sum, PowerSeries.coeff_C_mul]
    convert h using 2
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mval_comp_ringHom, algebraMap_ps, PowerSeries.coeff_mul_C, kSer_slice]

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight.AlgebraicCharacterApproximation
open ChangeOfWeight.BinomialWeightLine

theorem notUnit_of_adicCompl {O : Type*} [CommRing O] [Nontrivial O] {ϖ : O} (hC : AdicCompl ϖ) :
    ¬ IsUnit ϖ := fun hu => one_ne_zero (hC.2 1 (fun n => (hu.pow n).dvd))

theorem nsum_eq_of_isLimSum_of_isHausdorff {A : Type*} [CommRing A] {I : Ideal A} [IsHausdorff I A] {J : Type*}
    {g : J → A} {L : A} (h : TateRestrictedSeries.IsLimSum I g L) : TateRestrictedSeries.adicSum₂ I g = L := by
  unfold TateRestrictedSeries.adicSum₂
  rw [dif_pos ⟨L, h⟩]
  exact (Exists.choose_spec (⟨L, h⟩ : ∃ L, TateRestrictedSeries.IsLimSum I g L)).unique h

variable {O : Type} [CommRing O] {ι : Type} {ϖ : O} {w : ι → ℕ}

theorem isUnit_one_add [IsLocalRing O] {c : ℕ} (hc : 1 ≤ c) (hϖu : ¬ IsUnit ϖ)
    {v : MvPowerSeries ι O} (hv : ShiftB ϖ w c v) : IsUnit (1 + v) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one]
  have h0 : MvPowerSeries.constantCoeff v ∈ IsLocalRing.maximalIdeal O := by
    have := hv 0
    rw [weightedDegree_zero_eq_zero, zero_add, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    obtain ⟨r, hr⟩ := this
    rw [hr]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖu) c (by omega))
  by_contra h
  have h1 : 1 + MvPowerSeries.constantCoeff v ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).mpr h
  have := Ideal.sub_mem _ h1 h0
  rw [add_sub_cancel_right] at this
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)

variable {J : Type} [Fintype J]

def subgroupComponentChar (ϖ : O) (c : ℕ) (δ : J → ℤ) : J → (goodSub ϖ c δ) →* Oˣ :=
  fun j => (evComp J j).comp (goodSub ϖ c δ).subtype

theorem algChar_subgroupComponentChar (c : ℕ) (δ ν : J → ℤ) (t : goodSub ϖ c δ) :
    algChar (subgroupComponentChar ϖ c δ) ν t = algChar (evComp J) ν (t : J → Oˣ) := rfl

theorem good_hyp (c : ℕ) (δ : J → ℤ) (t : goodSub ϖ c δ) :
    ϖ ^ c ∣ ((algChar (subgroupComponentChar ϖ c δ) δ t : Oˣ) : O) - 1 := by
  rw [algChar_subgroupComponentChar]; exact t.2

variable [IsDomain O] [CharZero O]

def binWeight (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0) (hd : e ≤ d * (p - 1))
    (ν0 δ : J → ℤ) : goodSub ϖ (c1 + 1 + d) δ →* (PowerSeries O)ˣ :=
  kapBin p e c1 d ϖ uB (subgroupComponentChar ϖ (c1 + 1 + d) δ) ν0 δ hS hϖ hd (good_hyp (c1 + 1 + d) δ)

theorem binWeight_val (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (ν0 δ : J → ℤ) (t : goodSub ϖ (c1 + 1 + d) δ) :
    ((binWeight p e c1 d uB hS hϖ hd ν0 δ t : (PowerSeries O)ˣ) : PowerSeries O) =
      PowerSeries.C ((algChar (evComp J) ν0 (t : J → Oˣ) : Oˣ) : O) *
        pow p e c1 d ϖ uB (((algChar (evComp J) δ (t : J → Oˣ) : Oˣ) : O) - 1) := rfl

end ChangeOfWeight.AlgebraicCharacterApproximation

end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ϖ : O} {J : Type} [Fintype J]

theorem binWeight_special (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (hc1 : 1 ≤ c1) (ν0 δ : J → ℤ) (t : goodSub ϖ (c1 + 1 + d) δ) (j : ℕ) :
    evalAt ϖ ((binWeight p e c1 d uB hS hϖ hd ν0 δ t : (PowerSeries O)ˣ) : PowerSeries O)
        (ϖ ^ (c1 - 1) * j) = ((algChar (evComp J) (ν0 + j • δ) (t : J → Oˣ) : Oˣ) : O) :=
  kap_special p e c1 d ϖ uB (subgroupComponentChar ϖ (c1 + 1 + d) δ) ν0 δ hS hϖ hd hc1 (good_hyp (c1 + 1 + d) δ) t j

variable [IsLocalRing O] [IsHausdorff (IsLocalRing.maximalIdeal O) O] [IsAdicComplete (Ideal.span {ϖ}) O]

theorem binWeight_isAnalyticJointWeight (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (ν0 δ : J → ℤ) :
    LoFn.IsAnalyticJointWeight O (PowerSeries O) ϖ (c1 + 1 + d) (goodSub ϖ (c1 + 1 + d) δ)
      (binWeight p e c1 d uB hS hϖ hd ν0 δ) := by
  intro ι _ w u v hw hv
  have hc : 1 ≤ c1 + 1 + d := by omega
  have hC : AdicCompl ϖ := hS.2.2.2.2
  have hϖu : ¬ IsUnit ϖ := notUnit_of_adicCompl hC
  have hvS : ∀ j, ShiftB ϖ w (c1 + 1 + d) (v j) := fun j l => Ideal.mem_span_singleton.mp (hv j l)
  have hyg : ∀ (x : ι → O) (y : J → Oˣ), (∀ j, (y j : O) = 1 + TateRestrictedSeries.evF (Ideal.span {ϖ}) (v j) x) →
      y ∈ goodSub ϖ (c1 + 1 + d) δ := by
    intro x y hy
    rw [mem_goodSub]
    refine algChar_dvd (evComp J) δ ϖ _ y (fun j => dvd_zpow_sub_one (y j) ?_ (δ j))
    rw [hy j, add_sub_cancel_left]
    exact ev_dvd hw (hvS j) (hvS j).dv x
  by_cases hu : u ∈ goodSub ϖ (c1 + 1 + d) δ
  swap
  · refine ⟨0, fun K => by simp, fun l => by simp, fun x y hy h => absurd ?_ hu⟩
    have := (goodSub ϖ (c1 + 1 + d) δ).mul_mem h ((goodSub ϖ (c1 + 1 + d) δ).inv_mem (hyg x y hy))
    rwa [mul_inv_cancel_right] at this
  have hu' := (mem_goodSub δ u).mp hu
  let V : J → (MvPowerSeries ι O)ˣ := fun j => (isUnit_one_add hc hϖu (hvS j)).unit
  have hVv : ∀ j, ((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) = 1 + v j :=
    fun j => IsUnit.unit_spec _
  have hV : ∀ j, ShiftB ϖ w (c1 + 1 + d) (((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
    intro j; rw [hVv, add_sub_cancel_left]; exact hvS j
  have hVd : ShiftB ϖ w (c1 + 1 + d)
      (((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) :=
    sh_prod _ _ (fun j => (zpow_sh hc (V j) (hV j) (δ j)).1)
  have hV0 : ShiftB ϖ w (c1 + 1 + d)
      (((∏ j, V j ^ ν0 j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) :=
    sh_prod _ _ (fun j => (zpow_sh hc (V j) (hV j) (ν0 j)).1)
  set E0 : MvPowerSeries ι O := MvPowerSeries.C ((algChar (evComp J) ν0 u : Oˣ) : O) *
    ((∏ j, V j ^ ν0 j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) with hyp131
  set Z : MvPowerSeries ι O := MvPowerSeries.C ((algChar (evComp J) δ u : Oˣ) : O) *
    ((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1 with hZdef
  have hE0 : ShiftB ϖ w 0 E0 :=
    (ShiftB.C (a := 0) (by rw [pow_zero]; exact one_dvd _)).mul hV0.shiftB_zero_of_sub_one
  have hZ : ShiftB ϖ w (c1 + 1 + d) Z := by
    have e : Z = MvPowerSeries.C (((algChar (evComp J) δ u : Oˣ) : O) - 1) *
        ((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) +
        (((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
      rw [hZdef, map_sub, map_one]; ring
    rw [e]; exact ((ShiftB.C hu').mul hVd.shiftB_zero_of_sub_one).add hVd
  obtain ⟨hWZ, hW⟩ := quotSh_spec hZ
  refine ⟨kSer p e c1 d ϖ uB E0 (quotSh ϖ w (c1 + 1 + d) Z), kSer_isRes hw p e c1 d uB hC hϖu hE0 hW,
    hasWeightedBound_kSer p e c1 d uB hC hE0 hW, ?_⟩
  intro x y hy h
  have hVx : ∀ j, TateRestrictedSeries.evF (Ideal.span {ϖ}) ((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x = y j := by
    intro j
    rw [hVv, TateRestrictedSeries.restricted_eval_add (ShiftB.one.isRes hw) ((hvS j).isRes hw), evF_one, hy j]
  have hPx : ∀ ν : J → ℤ, TateRestrictedSeries.evF (Ideal.span {ϖ}) ((∏ j, V j ^ ν j : (MvPowerSeries ι O)ˣ) :
      MvPowerSeries ι O) x = ((algChar (evComp J) ν y : Oˣ) : O) := fun ν =>
    ev_prod hw Finset.univ (fun j => V j ^ ν j) (fun j => (zpow_sh hc (V j) (hV j) (ν j)).1) x
      (fun j => y j ^ ν j) (fun j => ev_zpow hw hc (V j) (hV j) x (y j) (hVx j) (ν j))
  have hE0x : TateRestrictedSeries.evF (Ideal.span {ϖ}) E0 x = ((algChar (evComp J) ν0 (u * y) : Oˣ) : O) := by
    rw [hyp131, TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hV0.shiftB_zero_of_sub_one.isRes hw), TateRestrictedSeries.restricted_eval_C, hPx, map_mul, Units.val_mul]
  have hZx : ϖ ^ (c1 + 1 + d) * TateRestrictedSeries.evF (Ideal.span {ϖ}) (quotSh ϖ w (c1 + 1 + d) Z) x =
      ((algChar (evComp J) δ (u * y) : Oˣ) : O) - 1 := by
    rw [← TateRestrictedSeries.restricted_eval_C (I := Ideal.span {ϖ}) (ϖ ^ (c1 + 1 + d)) x, ← TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hW.isRes hw), hWZ]
    have h1 := TateRestrictedSeries.restricted_eval_add (hZ.isRes hw) (ShiftB.one.isRes hw) x
    rw [hZdef, sub_add_cancel, evF_one, TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hVd.shiftB_zero_of_sub_one.isRes hw), TateRestrictedSeries.restricted_eval_C, hPx] at h1
    rw [hZdef, map_mul, Units.val_mul]
    linear_combination -h1
  have hL := kSer_limSum hw p e c1 d uB hS hϖ hϖu hE0 hW x
  rw [hE0x, hZx] at hL
  have := isHausdorff_max (O := O)
  rw [binWeight_val]
  exact nsum_eq_of_isLimSum_of_isHausdorff hL

end ChangeOfWeight

end
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation IsLocalRing

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ϖ : O} {J : Type} [Fintype J]
  [IsLocalRing O] [IsAdicComplete (Ideal.span {ϖ}) O]
  {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] [IsAdicComplete (maximalIdeal A) A]

theorem binWeight_isAnalytic (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (ν0 δ : J → ℤ) (φ : PowerSeries O →+* A)
    (hφC : ∀ a, φ (PowerSeries.C a) = algebraMap O A a)
    (hφm : ∀ f ∈ maximalIdeal (PowerSeries O), φ f ∈ maximalIdeal A) :
    LoFn.IsAnalyticJointWeight O A ϖ (c1 + 1 + d) (goodSub ϖ (c1 + 1 + d) δ)
      ((Units.map φ.toMonoidHom).comp (binWeight p e c1 d uB hS hϖ hd ν0 δ)) := by
  intro ι _ w u v hw hv
  have hc : 1 ≤ c1 + 1 + d := by omega
  have hC : AdicCompl ϖ := hS.2.2.2.2
  have hϖu : ¬ IsUnit ϖ := notUnit_of_adicCompl hC
  have hvS : ∀ j, ShiftB ϖ w (c1 + 1 + d) (v j) := fun j l => Ideal.mem_span_singleton.mp (hv j l)
  have hyg : ∀ (x : ι → O) (y : J → Oˣ), (∀ j, (y j : O) = 1 + TateRestrictedSeries.evF (Ideal.span {ϖ}) (v j) x) →
      y ∈ goodSub ϖ (c1 + 1 + d) δ := by
    intro x y hy
    rw [mem_goodSub]
    refine algChar_dvd (evComp J) δ ϖ _ y (fun j => dvd_zpow_sub_one (y j) ?_ (δ j))
    rw [hy j, add_sub_cancel_left]
    exact ev_dvd hw (hvS j) (hvS j).dv x
  by_cases hu : u ∈ goodSub ϖ (c1 + 1 + d) δ
  swap
  · refine ⟨0, fun K => by simp, fun l => by simp, fun x y hy h => absurd ?_ hu⟩
    have := (goodSub ϖ (c1 + 1 + d) δ).mul_mem h ((goodSub ϖ (c1 + 1 + d) δ).inv_mem (hyg x y hy))
    rwa [mul_inv_cancel_right] at this
  have hu' := (mem_goodSub δ u).mp hu
  let V : J → (MvPowerSeries ι O)ˣ := fun j => (isUnit_one_add hc hϖu (hvS j)).unit
  have hVv : ∀ j, ((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) = 1 + v j :=
    fun j => IsUnit.unit_spec _
  have hV : ∀ j, ShiftB ϖ w (c1 + 1 + d) (((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
    intro j; rw [hVv, add_sub_cancel_left]; exact hvS j
  have hVd : ShiftB ϖ w (c1 + 1 + d)
      (((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) :=
    sh_prod _ _ (fun j => (zpow_sh hc (V j) (hV j) (δ j)).1)
  have hV0 : ShiftB ϖ w (c1 + 1 + d)
      (((∏ j, V j ^ ν0 j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) :=
    sh_prod _ _ (fun j => (zpow_sh hc (V j) (hV j) (ν0 j)).1)
  set E0 : MvPowerSeries ι O := MvPowerSeries.C ((algChar (evComp J) ν0 u : Oˣ) : O) *
    ((∏ j, V j ^ ν0 j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) with hyp131
  set Z : MvPowerSeries ι O := MvPowerSeries.C ((algChar (evComp J) δ u : Oˣ) : O) *
    ((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1 with hZdef
  have hE0 : ShiftB ϖ w 0 E0 :=
    (ShiftB.C (a := 0) (by rw [pow_zero]; exact one_dvd _)).mul hV0.shiftB_zero_of_sub_one
  have hZ : ShiftB ϖ w (c1 + 1 + d) Z := by
    have e : Z = MvPowerSeries.C (((algChar (evComp J) δ u : Oˣ) : O) - 1) *
        ((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) +
        (((∏ j, V j ^ δ j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) - 1) := by
      rw [hZdef, map_sub, map_one]; ring
    rw [e]; exact ((ShiftB.C hu').mul hVd.shiftB_zero_of_sub_one).add hVd
  obtain ⟨hWZ, hW⟩ := quotSh_spec hZ
  have hφa : ∀ a : O, φ (algebraMap O (PowerSeries O) a) = algebraMap O A a := fun a => by
    rw [algebraMap_ps, hφC]
  have hwt := hasWeightedBound_map φ (hasWeightedBound_kSer p e c1 d uB hC hE0 hW)
  rw [hφa] at hwt
  refine ⟨MvPowerSeries.map φ (kSer p e c1 d ϖ uB E0 (quotSh ϖ w (c1 + 1 + d) Z)),
    isRes_map φ hφm (kSer_isRes hw p e c1 d uB hC hϖu hE0 hW), hwt, ?_⟩
  intro x y hy h
  have hVx : ∀ j, TateRestrictedSeries.evF (Ideal.span {ϖ}) ((V j : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) x = y j := by
    intro j
    rw [hVv, TateRestrictedSeries.restricted_eval_add (ShiftB.one.isRes hw) ((hvS j).isRes hw), evF_one, hy j]
  have hPx : ∀ ν : J → ℤ, TateRestrictedSeries.evF (Ideal.span {ϖ}) ((∏ j, V j ^ ν j : (MvPowerSeries ι O)ˣ) :
      MvPowerSeries ι O) x = ((algChar (evComp J) ν y : Oˣ) : O) := fun ν =>
    ev_prod hw Finset.univ (fun j => V j ^ ν j) (fun j => (zpow_sh hc (V j) (hV j) (ν j)).1) x
      (fun j => y j ^ ν j) (fun j => ev_zpow hw hc (V j) (hV j) x (y j) (hVx j) (ν j))
  have hE0x : TateRestrictedSeries.evF (Ideal.span {ϖ}) E0 x = ((algChar (evComp J) ν0 (u * y) : Oˣ) : O) := by
    rw [hyp131, TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hV0.shiftB_zero_of_sub_one.isRes hw), TateRestrictedSeries.restricted_eval_C, hPx, map_mul, Units.val_mul]
  have hZx : ϖ ^ (c1 + 1 + d) * TateRestrictedSeries.evF (Ideal.span {ϖ}) (quotSh ϖ w (c1 + 1 + d) Z) x =
      ((algChar (evComp J) δ (u * y) : Oˣ) : O) - 1 := by
    rw [← TateRestrictedSeries.restricted_eval_C (I := Ideal.span {ϖ}) (ϖ ^ (c1 + 1 + d)) x, ← TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hW.isRes hw), hWZ]
    have h1 := TateRestrictedSeries.restricted_eval_add (hZ.isRes hw) (ShiftB.one.isRes hw) x
    rw [hZdef, sub_add_cancel, evF_one, TateRestrictedSeries.restricted_eval_mul (TateRestrictedSeries.isRes_C _) (hVd.shiftB_zero_of_sub_one.isRes hw), TateRestrictedSeries.restricted_eval_C, hPx] at h1
    rw [hZdef, map_mul, Units.val_mul]
    linear_combination -h1
  have hL := kSer_limSum hw p e c1 d uB hS hϖ hϖu hE0 hW x
  rw [hE0x, hZx] at hL
  have hL2 := isLimSum_map φ hφm hL
  have hfun : (fun l => MvPowerSeries.coeff l (MvPowerSeries.map φ (kSer p e c1 d ϖ uB E0
      (quotSh ϖ w (c1 + 1 + d) Z))) * TateRestrictedSeries.monomialValue₄ (fun i => algebraMap O A (x i)) l) =
      (fun l => φ (MvPowerSeries.coeff l (kSer p e c1 d ϖ uB E0 (quotSh ϖ w (c1 + 1 + d) Z)) *
        TateRestrictedSeries.monomialValue₄ (fun i => algebraMap O (PowerSeries O) (x i)) l)) := by
    funext l
    rw [map_mul, MvPowerSeries.coeff_map, mval_comp_ringHom, mval_comp_ringHom, hφa]
  unfold TateRestrictedSeries.evF
  rw [hfun, nsum_eq_of_isLimSum_of_isHausdorff hL2]
  simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [binWeight_val]

end ChangeOfWeight.BinomialWeightCongruence
end
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open IsLocalRing

theorem krull_mem {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (I : Ideal A) (D : A)
    (h : ∀ N : ℕ, ∃ m ∈ maximalIdeal A ^ N, D - m ∈ I) : D ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal A) (M := A ⧸ I)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hmem : (Ideal.Quotient.mk I D) ∈ (⨅ i : ℕ, maximalIdeal A ^ i • ⊤ : Submodule A (A ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨m, hm, hD⟩ := h N
    have e : Ideal.Quotient.mk I D = m • Ideal.Quotient.mk I 1 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one, Ideal.Quotient.eq]; exact hD
    rw [e]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] {σ : A} (hσ : σ ∈ maximalIdeal A)

theorem evSer_spec {ϖ : O} (hϖ : algebraMap O A ϖ ∈ maximalIdeal A) (hC : ChangeOfWeight.BinomialWeightLine.AdicCompl ϖ) (I : Ideal A)
    (y : O) (hI : σ - algebraMap O A (ϖ * y) ∈ I) (f : PowerSeries O) :
    evSer (maximalIdeal A) hσ f - algebraMap O A (ChangeOfWeight.BinomialWeightLine.evalAt ϖ f y) ∈ I := by
  refine krull_mem I _ (fun N => ?_)
  have h1 := evSer_sub_mem (maximalIdeal A) hσ f N
  obtain ⟨q, hq⟩ := ChangeOfWeight.BinomialWeightLine.evalAt_spec ϖ hC f y N
  have h3 : algebraMap O A (∑ n ∈ Finset.range N, PowerSeries.coeff n f * (ϖ * y) ^ n) -
      algebraMap O A (ChangeOfWeight.BinomialWeightLine.evalAt ϖ f y) ∈ maximalIdeal A ^ N := by
    rw [← map_sub, hq, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ N)
  have h2 : trVal σ N f - algebraMap O A (∑ n ∈ Finset.range N, PowerSeries.coeff n f * (ϖ * y) ^ n) ∈ I := by
    rw [trVal_eq, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ (fun n _ => ?_)
    rw [map_mul, map_pow, ← mul_sub]
    obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow σ (algebraMap O A (ϖ * y)) n
    rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hI)
  refine ⟨(evSer (maximalIdeal A) hσ f - trVal σ N f) + (algebraMap O A (∑ n ∈ Finset.range N,
    PowerSeries.coeff n f * (ϖ * y) ^ n) - algebraMap O A (ChangeOfWeight.BinomialWeightLine.evalAt ϖ f y)), Ideal.add_mem _ h1 h3, ?_⟩
  convert h2 using 1
  ring

end ChangeOfWeight.BinomialWeightCongruence
end
end
section

noncomputable section
namespace ChangeOfWeight.EmptyCoordinateFiniteness
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}

theorem emptyCo : IsEmpty {e // e ∈ (Finset.univ : Finset L.Emb)ᶜ} :=
  ⟨fun x => by simpa using x.2⟩

def oneF : PointFunctionSpace L s (Finset.univ : Finset L.Emb)ᶜ O := fun _ => 1

def ptZ : Pt L s (Finset.univ : Finset L.Emb)ᶜ :=
  (Quotient.mk _ ⟨1, ChangeOfWeight.LowerUpperIntegrality.uni_one⟩, fun _ _ => 0)

theorem clFn_co (lam : L.Emb → Fin L.m → ℤ) (c : ∀ e : ((Finset.univ : Finset L.Emb)ᶜ : Finset L.Emb),
    Mono (wMult (lam e))) : clFn lam s (Finset.univ : Finset L.Emb)ᶜ c = oneF := by
  have := emptyCo (L := L)
  funext p
  simp [clFn, oneF]

theorem classicalSpace_co (lam : L.Emb → Fin L.m → ℤ) :
    classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ = Submodule.span O {oneF} := by
  have := emptyCo (L := L)
  have : Nonempty (∀ e : ((Finset.univ : Finset L.Emb)ᶜ : Finset L.Emb), Mono (wMult (lam e))) :=
    ⟨fun e => isEmptyElim e⟩
  unfold classicalSpace
  rw [show clFn lam s (Finset.univ : Finset L.Emb)ᶜ = fun _ => oneF from funext (clFn_co lam),
    Set.range_const]

theorem const_co {lam : L.Emb → Fin L.m → ℤ} {f : PointFunctionSpace L s (Finset.univ : Finset L.Emb)ᶜ O}
    (hf : f ∈ classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ) (p q : Pt L s (Finset.univ : Finset L.Emb)ᶜ) :
    f p = f q := by
  rw [classicalSpace_co, Submodule.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  rfl

theorem oneF_mem_classicalSpace (lam : L.Emb → Fin L.m → ℤ) : (oneF : PointFunctionSpace L s (Finset.univ : Finset L.Emb)ᶜ O) ∈
    classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ := by
  rw [classicalSpace_co]; exact Submodule.subset_span rfl

def bU (lam : L.Emb → Fin L.m → ℤ) : Module.Basis Unit O (classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ) :=
  Module.Basis.mk (v := fun _ => ⟨oneF, oneF_mem_classicalSpace lam⟩)
    (linearIndependent_unique_iff.2 fun h => by
      have := congrArg (fun x : classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ => x.1 ptZ) h
      simp [oneF] at this)
    (by
      rintro ⟨f, hf⟩ -
      have hf' := hf
      rw [classicalSpace_co, Submodule.mem_span_singleton] at hf'
      obtain ⟨a, ha⟩ := hf'
      have : (⟨f, hf⟩ : classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ) = a • ⟨oneF, oneF_mem_classicalSpace lam⟩ :=
        Subtype.ext ha.symm
      rw [this]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨(), rfl⟩))

end ChangeOfWeight.EmptyCoordinateFiniteness
end
end
section

noncomputable section
namespace ChangeOfWeight.EmptyCoordinateFiniteness
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}

theorem algebraicWeightChar_compl_univ (lam : L.Emb → Fin L.m → ℤ) (x : ((Finset.univ : Finset L.Emb)ᶜ : Finset L.Emb) × Fin L.m → Oˣ) :
    algebraicWeightChar lam (Finset.univ : Finset L.Emb)ᶜ x = 1 := by
  have := emptyCo (L := L)
  simp [algebraicWeightChar]

theorem act_co (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (γ : L.IwahoriTorusMonoid) :
    hL.act lam hlam (Finset.univ : Finset L.Emb)ᶜ γ = LinearMap.id := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun p => ?_)
  change ((wtFac ⊤ (algebraicWeightCharTop lam (Finset.univ : Finset L.Emb)ᶜ) γ.1 p : Oˣ) : O) * f.1 (ptAct γ.1 p) = f.1 p
  rw [wtFac_top, algebraicWeightChar_compl_univ, Units.val_one, one_mul]
  exact const_co f.2 _ _

theorem rho_co (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {β : Type}
    [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ)) (B : Type)
    [CommRing B] [Algebra O B] (γ : L.IntegralMatrix₂) : hL.rho lam hlam (Finset.univ : Finset L.Emb)ᶜ b B γ = 1 := by
  unfold LocalHypotheses₂.rho
  split_ifs with h
  · rw [act_co, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
  · rfl

theorem clW_compl_univ_eq_twW (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e))
    (b : Module.Basis Unit O (classicalSpace lam s (Finset.univ : Finset L.Emb)ᶜ)) (B : Type) [CommRing B] [Algebra O B]
    (γ : L.IntegralMatrix₂) :
    clW B Unit (fun e : (Finset.univ : Finset L.Emb) => lam e.1) (hL.rho lam hlam (Finset.univ : Finset L.Emb)ᶜ b B) γ =
      fun p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam lam γ p := by
  have hr : hL.rho lam hlam (Finset.univ : Finset L.Emb)ᶜ b B = fun _ => 1 := funext (rho_co hL lam hlam b B)
  funext p x y
  simp [clW, hr, PhiModuleTheory.O.twW]

end ChangeOfWeight.EmptyCoordinateFiniteness
end
end
section

noncomputable section

namespace ChangeOfWeight.ClassicalEvaluationDivisibility

theorem ev_le (e v : ℕ) : e * v ≤ 2 ^ v + e * e := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases hv : v + 1 ≤ e
    · exact (Nat.mul_le_mul_left e hv).trans (Nat.le_add_left _ _)
    · have h2 : v < 2 ^ v := Nat.lt_two_pow_self
      rw [pow_succ, Nat.mul_succ]
      omega

theorem dvd_p_pow {O : Type} [CommRing O] {ϖ : O} {p e : ℕ} (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w)
    (hdvr : ∀ x : O, x ≠ 0 → ∃ c : ℕ, x ∣ ϖ ^ c) (he : 0 < e) :
    ∀ d : O, d ≠ 0 → ∃ n : ℕ, d ∣ ((p : ℕ) : O) ^ n := by
  intro d hd
  obtain ⟨c, hc⟩ := hdvr d hd
  obtain ⟨w, hw⟩ := hram
  refine ⟨c, hc.trans ?_⟩
  rw [hw, mul_pow, ← pow_mul]
  exact (pow_dvd_pow ϖ (by nlinarith)).trans (dvd_mul_right _ _)

theorem poincare_exists_succ_mul_eq_uniformizer_pow_mul {O : Type} [CommRing O] {ϖ : O} {p e : ℕ} (hp : p.Prime)
    (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) (hu : ∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O)) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ a : O, ((n : O) + 1) * a = ϖ ^ (n + 1) * ((p : ℕ) : O) ^ c := by
  obtain ⟨w, hw⟩ := hram
  refine ⟨e, fun n => ?_⟩
  obtain ⟨v, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero n) p hp.ne_one
  have hpv : 2 ^ v ≤ n + 1 := by
    have h1 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
    have h2 : p ^ v ≤ p ^ v * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p))
    omega
  have hev : e * v ≤ n + 1 + e * e := (ev_le e v).trans (by omega)
  obtain ⟨mu, hmu⟩ := hu m hm
  refine ⟨(mu⁻¹ : Oˣ) * ϖ ^ (n + 1 + e * e - e * v) * ((w ^ e : Oˣ) : O) * ((w⁻¹ ^ v : Oˣ) : O), ?_⟩
  have hn : (n : O) + 1 = ((p : ℕ) : O) ^ v * (m : O) := by
    have : ((n + 1 : ℕ) : O) = ((p ^ v * m : ℕ) : O) := congrArg _ hnm
    push_cast at this; exact this
  rw [hn, hw, ← hmu]
  have hsplit : ϖ ^ (n + 1) * (ϖ ^ e) ^ e = ϖ ^ (e * v) * ϖ ^ (n + 1 + e * e - e * v) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hw1 : ((w : O) ^ v) * ((w⁻¹ ^ v : Oˣ) : O) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  have hm1 : (mu : O) * ((mu⁻¹ : Oˣ) : O) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc (ϖ ^ e * ↑w) ^ v * ↑mu * (↑mu⁻¹ * ϖ ^ (n + 1 + e * e - e * v) * ↑(w ^ e) * ↑(w⁻¹ ^ v))
      = ϖ ^ (e * v) * ϖ ^ (n + 1 + e * e - e * v) * (↑w ^ e) * ((↑mu * ↑mu⁻¹) * ((↑w ^ v) * ↑(w⁻¹ ^ v))) := by
        rw [Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]; ring
    _ = ϖ ^ (n + 1) * (ϖ ^ e * ↑w) ^ e := by
        rw [hm1, hw1, ← hsplit, mul_pow]; ring

end ChangeOfWeight.ClassicalEvaluationDivisibility
end
end
section

noncomputable section

namespace ChangeOfWeight.ClassicalEvaluationDivisibility

theorem inj_A {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)
    (h : Function.Injective (algebraMap O (A ⧸ I))) : Function.Injective (algebraMap O A) := by
  refine Function.Injective.of_comp (f := algebraMap A (A ⧸ I)) ?_
  rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  exact h

theorem parV_injective {F : Type} [Field F] [CharZero F] {O : Subring F} {A : Type} [CommRing A] [Algebra O A]
    {ϖ : O} (hne : ϖ ≠ 0) (hinj : Function.Injective (algebraMap O A)) (c₁ : ℕ) {k : ℕ} :
    Function.Injective (parameterValues A ϖ c₁ (k := k)) := by
  intro n n' h
  funext i
  have h1 := hinj (congrFun h i)
  have h3 : ((n i : ℕ) : O) = ((n' i : ℕ) : O) := mul_left_cancel₀ (pow_ne_zero c₁ hne) h1
  have h4 := congrArg Subtype.val h3
  push_cast at h4
  exact_mod_cast h4

theorem exists_eq_parV_of_mem_range {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {ϖ : O} {c₁ k : ℕ}
    {a : Fin k → A} (h : ∀ i, a i ∈ Set.range (fun j : ℕ => algebraMap O A (ϖ ^ c₁ * (j : O)))) :
    ∃ n : Fin k → ℕ, a = parameterValues A ϖ c₁ n := by
  choose n hn using h
  exact ⟨n, funext fun i => (hn i).symm⟩

theorem exists_poincare_denominator_bound {O : Type} [CommRing O] {ϖ : O} {p e : ℕ} (hp : p.Prime)
    (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) (hu : ∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O))
    (B : Type) [CommRing B] [Algebra O B] :
    ∃ c : ℕ, ∀ n : ℕ, ∃ a : B, ((n : B) + 1) * a = algebraMap O B ϖ ^ (n + 1) * ((p : ℕ) : B) ^ c := by
  obtain ⟨c, hc⟩ := poincare_exists_succ_mul_eq_uniformizer_pow_mul hp hram hu
  refine ⟨c, fun n => ?_⟩
  obtain ⟨a, ha⟩ := hc n
  refine ⟨algebraMap O B a, ?_⟩
  have := congrArg (algebraMap O B) ha
  simpa [map_mul, map_add, map_pow, map_natCast] using this

theorem eq_zero_of_algebraMap_mul_eq_zero₂ {O : Type} [CommRing O] {B : Type} [CommRing B] [IsDomain B] [Algebra O B] {ϖ : O} (hne : ϖ ≠ 0)
    (hinj : Function.Injective (algebraMap O B)) : ∀ b : B, algebraMap O B ϖ * b = 0 → b = 0 := by
  intro b hb
  rcases mul_eq_zero.mp hb with h | h
  · exact absurd (hinj (h.trans (map_zero _).symm)) hne
  · exact h

theorem exists_natCast_eq_algebraMap_pow_mul_unit {O : Type} [CommRing O] {ϖ : O} {p e : ℕ} {A : Type} [CommRing A] [Algebra O A]
    (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) : ∃ w : Aˣ, ((p : ℕ) : A) = algebraMap O A ϖ ^ e * w := by
  obtain ⟨w, hw⟩ := hram
  refine ⟨Units.map (algebraMap O A).toMonoidHom w, ?_⟩
  have := congrArg (algebraMap O A) hw
  simpa using this

theorem isUniformizerNormalization_of {O : Type} [CommRing O] {ϖ : O} {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] {u : A}
    {p h e : ℕ} (hC : IsCoefficientRingSlope ϖ A u p h e) : PhiModuleTheory.O.IsUniformizerNormalization u p :=
  ⟨algebraMap O A ϖ, h, e, Or.inr hC.pos, hC.slope, exists_natCast_eq_algebraMap_pow_mul_unit hC.ram⟩

end ChangeOfWeight.ClassicalEvaluationDivisibility
end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm PhiModuleTheory.D IsLocalRing

namespace EmptyCoordinateFiniteness

theorem gen_mono {A Δ : Type} [CommRing A] [Monoid Δ] {S S' : ProfiniteCoefficientModule A Δ → Prop} (h : ∀ M, S M → S' M)
    {M : ProfiniteCoefficientModule A Δ} (hM : Gen S M) : Gen S' M := by
  induction hM with
  | base hb => exact Gen.base (h _ hb)
  | mid hs _ _ i1 i2 => exact Gen.mid hs i1 i2
  | left hs _ _ i1 i2 => exact Gen.left hs i1 i2
  | right hs _ _ i1 i2 => exact Gen.right hs i1 i2

theorem inBox_self {m : ℕ} (a : Fin m → ℤ) : PhiModuleTheory.O.InBox a a := fun k => ⟨k, k, by omega⟩

end EmptyCoordinateFiniteness

theorem stdFullHolds (h1 : PhiModuleTheory.O.ClEnd) (h2 : ChangeOfWeight.T.ClCmp) (h3 : ChangeOfWeight.T.StdEx) : ChangeOfWeight.T.StdFull := by
  intro F _ _ O _ L s ϖ hL A _ _ _ I p h e u lam hlam V Tp _ U 𝔇 t Fu hp hC hI hinj hu hD hcls hV hFu
  have := hI
  have := hC.noe
  obtain ⟨K, ε, hK, hDM, hR⟩ := hFu lam (fun _ => ⟨⟨rfl, fun _ => le_rfl⟩, ChangeOfWeight.EmptyCoordinateFiniteness.inBox_self _⟩)
  let b := ChangeOfWeight.EmptyCoordinateFiniteness.bU (s := s) lam
  have hRc : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A (A ⧸ I) (algebraMap O A ϖ)) (cosetMonomialValue L s Finset.univ (A ⧸ I))
      (ptAct γ.1) (clW (A ⧸ I) Unit (fun e : (Finset.univ : Finset L.Emb) => lam e.1)
        (hL.rho lam hlam (Finset.univ : Finset L.Emb)ᶜ b (A ⧸ I)) γ.1) (K γ) := fun γ => by
    rw [ChangeOfWeight.EmptyCoordinateFiniteness.clW_compl_univ_eq_twW]; exact hR γ
  have hϖB : algebraMap O (A ⧸ I) ϖ = algebraMap A (A ⧸ I) (algebraMap O A ϖ) :=
    IsScalarTower.algebraMap_apply O A (A ⧸ I) ϖ
  have hπ0 : algebraMap A (A ⧸ I) (algebraMap O A ϖ) ≠ 0 := by
    rw [← hϖB]; exact fun h0 => hL.ne (hinj (by rw [h0, map_zero]))
  have hdiv : ∀ e, ϖ ∣ L.τ e L.ϖp := fun e => Ideal.mem_span_singleton.mp (hL.loc.inSpan e)
  have ht0 := ChangeOfWeight.EmptyCoordinateFiniteness.t0_full L s hL.hyp (algebraMap O A ϖ) ϖ hdiv hϖB hπ0 hK.cpl lam lam
    (K ⟨L.t0, L.t0_mem⟩) hK.lev (hK.wt _) (hR _)
  have hAlg : hL.IsAlg lam hlam Finset.univ b I lam K (Fu lam) ε := ⟨hK, hDM, hRc, fun j l => ht0 j l⟩
  have hfin : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  obtain ⟨c0, hc0⟩ := ChangeOfWeight.ClassicalEvaluationDivisibility.exists_poincare_denominator_bound hp hC.ram hu (A ⧸ I)
  obtain ⟨N, hN, hNeq, hGen, hSes⟩ := h1 F O L s Finset.univ A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) Unit
    lam (hL.rho lam hlam (Finset.univ : Finset L.Emb)ᶜ b (A ⧸ I)) K (Fu lam) ε Tp U 𝔇 t u p Fu hL.hyp hlam
    (hL.low _) b ϖ claimMatHolds hinj hC.noe inferInstance hfin hL.pid (hL.low _)
    (ChangeOfWeight.ClassicalEvaluationDivisibility.dvd_p_pow hC.ram hL.dvr hC.pos) hϖB hdiv
    (fun γ b' b0 => by
      rw [ChangeOfWeight.EmptyCoordinateFiniteness.rho_co]
      show (1 : Matrix Unit Unit (A ⧸ I)) b' b0 =
        algebraMap O (A ⧸ I) (b.repr (hL.act lam hlam (Finset.univ : Finset L.Emb)ᶜ γ (b b0)) b')
      rw [ChangeOfWeight.EmptyCoordinateFiniteness.act_co]
      simp)
    hK hDM hRc hD hcls (fun x hx => ChangeOfWeight.ClassicalEvaluationDivisibility.eq_zero_of_algebraMap_mul_eq_zero₂ hL.ne hinj x (by rw [hϖB]; exact hx)) (ChangeOfWeight.ClassicalEvaluationDivisibility.isUniformizerNormalization_of hC)
    ⟨c0, fun n => by rw [← hϖB]; exact hc0 n⟩ (fun i hi => hFu i hi.2)
  obtain ⟨C, c, hSesC, hCk⟩ := h2 F O L s ϖ hL Finset.univ A I p h e u lam hlam lam hlam Unit b K (Fu lam) ε
    N hN V hC hI hinj (fun e he => absurd (Finset.mem_univ e) he) hAlg hNeq hV
  have hSm : SmallSl 𝔇 t u p C :=
    Or.inr ⟨algebraMap O A ϖ, c, h, e, Or.inr hC.pos, hC.slope, ChangeOfWeight.ClassicalEvaluationDivisibility.exists_natCast_eq_algebraMap_pow_mul_unit hC.ram, fun _ _ _ => hCk _⟩
  have g1 := ChangeOfWeight.EmptyCoordinateFiniteness.gen_mono (S' := fun M' => SmallSl 𝔇 t u p M' ∨
      ∃ w, (∀ e, PhiModuleTheory.O.DomLe (w e) (lam e) ∧ PhiModuleTheory.O.InBox (w e) (lam e)) ∧ M' = Fu w)
    (fun M hM => hM.elim Or.inl fun ⟨i, hi, hM⟩ => Or.inr ⟨i, hi.2, hM⟩) hGen
  have g2 : Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e, PhiModuleTheory.O.DomLe (w e) (lam e) ∧ PhiModuleTheory.O.InBox (w e) (lam e)) ∧ M' = Fu w) (Fu lam) :=
    Gen.base (Or.inr ⟨lam, fun _ => ⟨⟨rfl, fun _ => le_rfl⟩, ChangeOfWeight.EmptyCoordinateFiniteness.inBox_self _⟩, rfl⟩)
  exact Gen.mid hSesC (Gen.right hSes g1 g2) (Gen.base (Or.inl hSm))


end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation IsLocalRing

section
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
  [IsAdicComplete (maximalIdeal A) A] {ϖ : O} {c : ℕ} {J : Type} {H : Subgroup (J → Oˣ)}

theorem isAnalyticWeight_one : LoFn.IsAnalyticJointWeight O A ϖ c H (1 : H →* Aˣ) := by
  classical
  intro ι _ w u v hw hv
  refine ⟨MvPowerSeries.C 1, TateRestrictedSeries.isRes_C 1, fun j => ?_, fun x y hy h => ?_⟩
  · rw [map_one, MvPowerSeries.coeff_one]
    split_ifs with hj
    · subst hj; simp [weightedDegree]
    · exact Ideal.zero_mem _
  · rw [TateRestrictedSeries.restricted_eval_C]; simp

theorem isAnalyticJointWeight_mul {κ₁ κ₂ : H →* Aˣ} (h₁ : LoFn.IsAnalyticJointWeight O A ϖ c H κ₁) (h₂ : LoFn.IsAnalyticJointWeight O A ϖ c H κ₂) :
    LoFn.IsAnalyticJointWeight O A ϖ c H (κ₁ * κ₂) := by
  intro ι _ w u v hw hv
  obtain ⟨k₁, r₁, b₁, e₁⟩ := h₁ ι w u v hw hv
  obtain ⟨k₂, r₂, b₂, e₂⟩ := h₂ ι w u v hw hv
  have b₃ : HasWeightedBound (algebraMap O A ϖ) w 0 (k₁ * k₂) := LoFn.hasWeightedBound_mul (d₁ := 0) (d₂ := 0) b₁ b₂
  refine ⟨k₁ * k₂, r₁.mul r₂, b₃, fun x y hy h => ?_⟩
  show _ = ((κ₁ ⟨u * y, h⟩ * κ₂ ⟨u * y, h⟩ : Aˣ) : A)
  rw [Units.val_mul, ← e₁ x y hy h, ← e₂ x y hy h]
  exact TateRestrictedSeries.restricted_eval_mul r₁ r₂ _

theorem isAnalyticJointWeight_prod {ι' : Type} (s : Finset ι') (κ : ι' → H →* Aˣ)
    (h : ∀ i ∈ s, LoFn.IsAnalyticJointWeight O A ϖ c H (κ i)) : LoFn.IsAnalyticJointWeight O A ϖ c H (∏ i ∈ s, κ i) :=
  Finset.prod_induction _ _ (fun _ _ => isAnalyticJointWeight_mul) isAnalyticWeight_one h

omit [IsAdicComplete (maximalIdeal A) A] in
theorem isAnalyticJointWeight_comp_inclusion {H' : Subgroup (J → Oˣ)} (hle : H' ≤ H) {κ : H →* Aˣ} (hκ : LoFn.IsAnalyticJointWeight O A ϖ c H κ) :
    LoFn.IsAnalyticJointWeight O A ϖ c H' (κ.comp (Subgroup.inclusion hle)) := by
  intro ι _ w u v hw hv
  obtain ⟨k, r, b, e⟩ := hκ ι w u v hw hv
  exact ⟨k, r, b, fun x y hy h => e x y hy (hle h)⟩
end

theorem mem_goodSub_of {O : Type} [CommRing O] {J : Type} [Fintype J] {ϖ : O} {c : ℕ} (δ : J → ℤ)
    (y : J → Oˣ) (h : ∀ q, ϖ ^ c ∣ (y q : O) - 1) : y ∈ goodSub ϖ c δ := by
  rw [mem_goodSub]
  exact algChar_dvd (evComp _) _ ϖ c y (fun q => dvd_zpow_sub_one (y q) (h q) _)

theorem mem_goodSub_prod {O : Type} [CommRing O] {J : Type} [Fintype J] {ϖ : O} {c : ℕ} (δ : J → ℤ)
    (y : J → Oˣ) (h : ϖ ^ c ∣ ((∏ q, y q ^ δ q : Oˣ) : O) - 1) : y ∈ goodSub ϖ c δ := by
  rw [mem_goodSub, algChar_apply]; exact h

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb} {ϖ : O} {r c : ℕ}

def dExp (μ : L.Emb → Fin L.m → ℤ) : S × Fin L.m → ℤ := fun q => μ q.1.1 q.2.rev

def gSub (ϖ : O) (c : ℕ) (δ : Fin r → L.Emb → Fin L.m → ℤ) : Subgroup (S × Fin L.m → Oˣ) :=
  ⨅ i, goodSub ϖ c (dExp (S := S) (δ i))

theorem containsUnitParts_gSub (δ : Fin r → L.Emb → Fin L.m → ℤ) (hcs : c ≤ s)
    (hcong : ∀ (i : Fin r) (b : Fin L.m → L.Op), (∀ j, ∃ k : ℕ, b j ∣ L.ϖp ^ k) → ϖ ^ c ∣
      ((∏ q : S × Fin L.m, LoFn.upart (L.τ q.1 L.ϖp) ((L.τ q.1 (b q.2) : O) : F) ^ δ i q.1.1 q.2.rev : Oˣ) : O)
        - 1) :
    LoFn.ContainsUnitParts L s S ϖ (gSub ϖ c δ) := by
  intro b hb y hy
  rw [gSub, Subgroup.mem_iInf]
  intro i
  have hy1 : y ∈ goodSub ϖ c (dExp (S := S) (δ i)) := by
    refine mem_goodSub_of _ y (fun q => ?_)
    have := hy q
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    exact (pow_dvd_pow ϖ hcs).trans this
  have hu1 : (fun q : S × Fin L.m => LoFn.upart (L.τ q.1 L.ϖp) ((L.τ q.1 (b q.2) : O) : F)) ∈
      goodSub ϖ c (dExp (S := S) (δ i)) := by
    exact mem_goodSub_prod _ _ (hcong i b hb)
  exact (goodSub ϖ c _).mul_mem hu1 hy1

end ChangeOfWeight.BinomialWeightCongruence
end
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open PhiModuleTheory.D ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Type} [Fintype J]

theorem kapPow_apply (μ : J → ℤ) (t : J → Oˣ) :
    kapPow (A := A) μ t = ∏ j, Units.map (algebraMap O A).toMonoidHom (t j) ^ μ j := rfl

theorem kapPow_add (μ μ' : J → ℤ) (t : J → Oˣ) :
    kapPow (A := A) (μ + μ') t = kapPow (A := A) μ t * kapPow (A := A) μ' t := by
  simp only [kapPow_apply, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem kapPow_sum {ι : Type} (s : Finset ι) (μ : ι → J → ℤ) (t : J → Oˣ) :
    kapPow (A := A) (∑ i ∈ s, μ i) t = ∏ i ∈ s, kapPow (A := A) (μ i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, kapPow_apply, Pi.zero_apply, zpow_zero,
      Finset.prod_const_one]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, kapPow_add, ih]

theorem kapPow_mk (I : Ideal A) (μ : J → ℤ) (t : J → Oˣ) :
    Units.map (Ideal.Quotient.mk I).toMonoidHom (kapPow (A := A) μ t) = kapPow (A := A ⧸ I) μ t := by
  rw [kapPow_apply, kapPow_apply, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_zpow]
  congr 1

theorem algChar_kapPow (ν : J → ℤ) (t : J → Oˣ) :
    Units.map (algebraMap O A).toMonoidHom (algChar (evComp J) ν t) = kapPow (A := A) ν t := by
  rw [algChar_apply, kapPow_apply, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_zpow]
  rfl

end ChangeOfWeight.BinomialWeightCongruence
end
end
section

noncomputable section
namespace ChangeOfWeight.BinomialWeightCongruence
open ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation IsLocalRing PhiModuleTheory.D

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ϖ : O} {J : Type} [Fintype J]
  {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [Algebra O A] [IsAdicComplete (maximalIdeal A) A]

theorem binWeight_mod_eq_kapPow (p e c1 d : ℕ) (uB : O) (hS : BinSetting p e ϖ uB) (hϖ : ϖ ≠ 0)
    (hd : e ≤ d * (p - 1)) (hc1 : 1 ≤ c1) (δ : J → ℤ) {σ : A} (hσ : σ ∈ maximalIdeal A)
    (hϖA : algebraMap O A ϖ ∈ maximalIdeal A) (I : Ideal A) (n : ℕ)
    (hI : σ - algebraMap O A (ϖ ^ c1 * (n : O)) ∈ I) (t : goodSub ϖ (c1 + 1 + d) δ) :
    Units.map (Ideal.Quotient.mk I).toMonoidHom (Units.map (evSer (maximalIdeal A) hσ).toMonoidHom
      (binWeight p e c1 d uB hS hϖ hd 0 δ t)) = kapPow (A := A ⧸ I) (n • δ) (t : J → Oˣ) := by
  have hI' : σ - algebraMap O A (ϖ * (ϖ ^ (c1 - 1) * (n : O))) ∈ I := by
    rwa [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hc1]
  have hsp := evSer_spec hσ hϖA hS.2.2.2.2 I _ hI'
    ((binWeight p e c1 d uB hS hϖ hd 0 δ t : (PowerSeries O)ˣ) : PowerSeries O)
  rw [binWeight_special p e c1 d uB hS hϖ hd hc1 0 δ t n, zero_add] at hsp
  rw [← algChar_kapPow]
  ext
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact hsp

end ChangeOfWeight.BinomialWeightCongruence
end
end
