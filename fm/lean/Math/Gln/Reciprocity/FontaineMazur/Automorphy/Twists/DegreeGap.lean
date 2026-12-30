import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Siegel
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeReduction

noncomputable section

open NumberField Matrix MeasureTheory Filter Topology Real
open UnitaryLift (GG OddUnitaryBorelRadical UQ mG uG uX mat whittakerArgument rationalPointsToAdelic₂)
open UnitaryWhittaker (ht)
open UnitaryWhittaker.AdelicUnitaryHeight (one_le_ht)
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm φK)
open AutomorphicRepresentationsGL (dK)
open FontaineMazurTheory.Automorphy.Geometry
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists

open LocalHarmonicAnalysis.FlathNumberField (eA)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

omit [IsCMField E] in
theorem degree_eq_zero_of_unitriangular {ν : G E r} (h : SymplecticTransfer.UniT ν) : degree ν = 0 := upper_val h ▸ degree_upper _

theorem low_minor {u : UnitaryLift.AdelicOddUnitary E r} (hu : u ∈ OddUnitaryBorelRadical r (Adele E)) (y : G E r) :
    IsUnit ((mat (u * mG y)).submatrix low low).det ∧ LogIdeleNorm ((mat (u * mG y)).submatrix low low).det = degree y := by
  obtain ⟨ν, hν, -, eq⟩ := exists_blocks hu y
  rw [eq, det_conjTranspose, UnitaryWhittaker.Red.LK_star_eq, ← neg_neg (LogIdeleNorm _), ← degree_eq_neg_logIdeleNorm_det, degree_inv, degree_mul, degree_eq_zero_of_unitriangular hν]
  exact ⟨(isUnits_det_units _).star, by ring⟩

variable (E r) in
theorem exists_degree_le_modHt : ∃ C : ℕ, ∀ y : G E r, degree y ≤ C * (modHt (mG y) + 2) := by
  obtain ⟨C, hC⟩ := exists_logIdeleNorm_minor_le E r
  refine ⟨C, fun y => ?_⟩
  obtain ⟨u, hu, lt⟩ := exists_modHt (mG y)
  exact (low_minor hu y).2.ge.trans ((hC _ _ _ (low_minor hu y).1).trans (by gcongr _ * ?_; linarith))

variable (E r) in
theorem exists_neg_degree_le_modHt : ∃ C : ℕ, ∀ y : G E r, -degree y ≤ C * (modHt (mG y) + 2) := by
  obtain ⟨C, hC⟩ := exists_logIdeleNorm_minor_le E r
  refine ⟨C, fun y => ?_⟩
  obtain ⟨u, hu, lt⟩ := exists_modHt (mG y)
  obtain ⟨ν, hν, eq, -⟩ := exists_blocks hu y
  have h := hC (u * mG y) high high (eq ▸ isUnits_det_units _)
  rw [eq, ← neg_neg (LogIdeleNorm _), ← degree_eq_neg_logIdeleNorm_det, degree_mul, degree_eq_zero_of_unitriangular hν, zero_add] at h
  exact h.trans (by gcongr _ * ?_; linarith)

def lengths (t : Fin r → ℝ) : UnitaryLift.OddUnitaryIndex r → ℝ := Sum.elim (Sum.elim (-t) t) 0

theorem mat_leviElement_lines (t : Fin r → ℝ) : mat (mG (lines E t)) = diagonal fun j => eA (lengths t j / dK E) := by
  have one : (eA 0 : Adele E) = 1 := by simp [eA]
  rw [UnitaryLift.mat_oddLevi, ← lines_neg, lines_val, lines_val, diagonal_conjTranspose]
  refine Matrix.ext ?_
  rintro ((i | i) | i) ((j | j) | j) <;> simp [lengths, diagonal_apply, UnitaryWhittaker.Red.star_realAdeleElement, one]

theorem exists_minor {γ : GG r E} (h : ¬IsParabolic γ) :
    ∃ f : Fin r → UnitaryLift.OddUnitaryIndex r, f.Injective ∧ (∃ i, ∀ a, f i ≠ low a) ∧ ((mat γ).submatrix low f).det ≠ 0 := by
  let c (j : UnitaryLift.OddUnitaryIndex r) (i : Fin r) : E := mat γ (low i) j
  obtain ⟨j, hj, ne⟩ : ∃ j, (∀ a, j ≠ low a) ∧ c j ≠ 0 := by
    by_contra! k
    exact h ⟨fun i j => congrFun (k (high j) (by simp)) i, congrFun (k (.inr ()) (by simp))⟩
  obtain ⟨s, -, mem, span, indep⟩ :=
    exists_linearIndepOn_extension (LinearIndepOn.singleton (R := E) (v := c) ne) (Set.subset_univ _)
  have top : ⊤ ≤ Submodule.span E (Set.range fun j : s => c j) := by
    rw [← (Pi.basisFun E (Fin r)).span_eq, Submodule.span_le, ← Set.image_eq_range]
    rintro _ ⟨i, rfl⟩
    have : Pi.basisFun E (Fin r) i = ∑ j, mat γ⁻¹ j (low i) • c j := by
      ext a
      have := congrFun₂ (UnitaryLift.mat_mul_inv γ) (low a) (low i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, mul_comm (mat γ⁻¹ _ _), ← Matrix.mul_apply, this]
      simp [Matrix.one_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (span ⟨j, trivial, rfl⟩)
  let e := (Pi.basisFun E (Fin r)).indexEquiv (.mk indep top)
  refine ⟨fun i => e i, Subtype.val_injective.comp e.injective, ⟨e.symm ⟨j, mem rfl⟩, by simpa only [e.apply_symm_apply]⟩, ?_⟩
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (LinearIndependent.comp indep e e.injective))).ne_zero

theorem sum_lengths_ge {t : Fin r → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (le : ∀ i, t i ≤ -ρ) {f : Fin r → UnitaryLift.OddUnitaryIndex r} (inj : f.Injective)
    {i : Fin r} (hi : ∀ a, f i ≠ low a) : ∑ a, t a + ρ ≤ ∑ a, lengths t (f a) := by
  have h := Finset.sum_le_sum (s := .univ)
    (f := fun j : UnitaryLift.OddUnitaryIndex r => Sum.elim (Sum.elim (0 : Fin r → ℝ) fun a => t a + ρ) 0 j + if j = f i then ρ else 0)
    (g := fun j => if j ∈ Finset.univ.image f then lengths t j + ρ else 0) fun j _ => by
      have mem : j = f i → j ∈ Finset.univ.image f := fun e => e ▸ Finset.mem_image_of_mem _ (by simp)
      generalize Finset.univ.image f = s at mem
      rcases j with (a | a) | a <;> simp only [lengths, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply]
      · have := le a; grind
      · have := le a; have := hi a; grind
      · grind
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image inj.injOn, Finset.sum_add_distrib, Finset.sum_ite_eq'] at h
  simp [Finset.sum_add_distrib] at h
  linarith

variable (E r) in
theorem exists_gap_lines : ∃ C : ℕ, ∀ (t : Fin r → ℝ), ∀ ρ ≥ 0, (∀ i, t i ≤ -ρ) → ∀ γ : GG r E, ¬IsParabolic γ →
    ∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ y k, rationalPointsToAdelic₂ γ * mG (lines E t) = u * mG y * k → ∑ i, t i + ρ ≤ degree y + C * (logHt k + 1) := by
  obtain ⟨C, hC⟩ := exists_logIdeleNorm_minor_le E r
  refine ⟨C, fun t ρ hρ le γ hγ u hu y k eq => ?_⟩
  obtain ⟨f, inj, ⟨i, hi⟩, ne⟩ := exists_minor hγ
  have h := ((isParabolic_of_mem hu).mul (isParabolic_leviElement y)).minor_mul k f
  have left : (mat (rationalPointsToAdelic₂ γ * mG (lines E t))).submatrix low f =
      (φK E).mapMatrix ((mat γ).submatrix low f) * (lines E fun a => -lengths t (f a)).val := by
    refine Matrix.ext fun a b => ?_
    rw [UnitaryLift.mat_mul, mat_leviElement_lines, lines_val, submatrix_apply, mul_diagonal, mul_diagonal, neg_neg]; rfl
  rw [← eq, left, det_mul, ← RingHom.map_det] at h
  have unit := isUnit_of_mul_isUnit_right (h ▸ (ne.isUnit.map (φK E)).mul (isUnits_det_units _))
  replace h := congrArg LogIdeleNorm h
  rw [logIdeleNorm_mul₃ (ne.isUnit.map _) (isUnits_det_units _), logIdeleNorm_mul₃ (low_minor hu y).1 unit, (low_minor hu y).2, logIdelicNorm_rat ne] at h
  have deg := degree_eq_neg_logIdeleNorm_det (lines E fun a => -lengths t (f a))
  rw [degree_lines, Finset.sum_neg_distrib] at deg
  linarith [hC k low f unit, sum_lengths_ge hρ le inj hi]

theorem exists_reduce (hE : UnitaryLift.Unr E) (r : ℕ) : ∃ C, ∀ y : G E r, (∀ i, slopes y i ≤ 0) → ∀ x,
    ∃ δ k, IsParabolic δ ∧ logHt k ≤ C ∧ rationalPointsToAdelic₂ δ * (mG y * uX x) = mG (lines E (slopes y)) * k := by
  obtain ⟨N, red, pos⟩ := ((eventually_reduced (K := E) (n := r)).and (eventually_ge_nat 1)).exists
  obtain ⟨C₁, h₁⟩ := (isCompact_ball (K := E) (n := r) pos).bddAbove_image (continuous_logHt.comp UnitaryLift.continuous_oddLevi).continuousOn
  obtain ⟨C₂, h₂⟩ := exists_reduce_radical hE (UnitaryLift.wG (SymplecticTransfer.maximalParabolicWeight r r))
    (by rintro ((i | i) | i) <;> simp [UnitaryWhittaker.unitaryDatumG, UnitaryLift.wG, SymplecticTransfer.maximalParabolicWeight])
    (by rintro ((i | i) | i) ((j | j) | j) <;> simp [UnitaryWhittaker.unitaryDatumG, UnitaryLift.wG, SymplecticTransfer.maximalParabolicWeight, SymplecticTransfer.wtB] <;> omega)
  obtain ⟨C₃, h₃⟩ := exists_logHt_le_of_entries E r
  refine ⟨C₃ + 0 + C₂ + C₁, fun y le x => ?_⟩
  obtain ⟨γ, κ, hκ, eq⟩ := red y
  generalize slopes y = t at *
  obtain ⟨δ, hδ, small⟩ := h₂ _ (UnitaryLift.vectorUnipotent_mem_UQ (x ᵥ* (rat E γ * y).valᴴ))
  obtain ⟨u, hu, e⟩ : ∃ u ∈ UQ r r (Adele E), rationalPointsToAdelic₂ δ * uX (x ᵥ* (rat E γ * y).valᴴ) = u :=
    ⟨_, mul_mem (rationalPoint_mem_unipotentRadical_iff.2 hδ) (UnitaryLift.vectorUnipotent_mem_UQ _), rfl⟩
  have entry (i j) : mat (mG (lines E (-t)) * u * mG (lines E t)) i j =
      eA (lengths (-t) i / dK E) * mat u i j * eA (lengths t j / dK E) := by
    rw [UnitaryLift.mat_mul, UnitaryLift.mat_mul, mat_leviElement_lines, mat_leviElement_lines, mul_diagonal, diagonal_mul]
  refine ⟨δ * mG γ, mG (lines E (-t)) * u * mG (lines E t) * mG κ,
    (isParabolic_of_mem (UnitaryLift.UQ_le_NG_of_le r le_rfl hδ)).mul (isParabolic_leviElement γ),
    (logHt_mul_le ..).trans (add_le_add ?_ (h₁ ⟨κ, hκ, rfl⟩)), ?_⟩
  · refine (h₃ u _ 0 le_rfl (fun i j => ⟨i, j, ?_⟩) fun v i j => ⟨i, j, ?_⟩).trans (by rw [← e]; gcongr)
    · rw [entry]
      by_cases zero : mat u i j = 0
      · simp [zero]
      have : lengths (-t) i + lengths t j ≤ 0 := by
        obtain ⟨z, b, hb, rfl⟩ := UnitaryLift.mem_oddUnitaryParabolicRadical_iff.1 hu
        rw [UnitaryLift.mat_oddUnipotent] at zero
        rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [lengths, Matrix.one_apply] at zero ⊢ <;>
          first | rw [zero] | exact le _ | linarith [le i, le j]
      refine norm_mul₃_le.trans ?_
      rw [norm_expIdele, norm_expIdele, mul_right_comm, ← exp_add, ← add_div]
      gcongr
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    · rw [entry, map_mul, map_mul, finiteComponent_expIdele, finiteComponent_expIdele, one_mul, mul_one]; exact le_max_right ..
  · rw [map_mul, rationalPoint_leviElement, mul_assoc, ← mul_assoc (mG _), ← UnitaryLift.oddLevi_mul, UnitaryLift.oddLevi_mul_vectorUnipotent, ← mul_assoc, e, eq, UnitaryLift.oddLevi_mul,
      lines_neg, UnitaryLift.oddLevi_inv]
    group

theorem exists_gap (hE : UnitaryLift.Unr E) (r : ℕ) : ∃ C : ℕ, ∀ y : G E r, ∀ ρ ≥ 0, (∀ i, slopes y i ≤ -ρ) → ∀ x,
    ∀ γ : GG r E, ¬IsParabolic γ → ∀ u ∈ OddUnitaryBorelRadical r (Adele E), ∀ z k, rationalPointsToAdelic₂ γ * (mG y * uX x) = u * mG z * k →
      degree y + ρ ≤ degree z + C * (logHt k + 1) := by
  obtain ⟨C, hC⟩ := exists_gap_lines E r
  obtain ⟨B, hB⟩ := exists_reduce hE r
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨C * (b + 1), fun y ρ hρ le x γ hγ u hu z k eq => ?_⟩
  obtain ⟨δ, l, hδ, small, e⟩ := hB y (fun i => by linarith [le i]) x
  refine sum_slopes y ▸ (hC _ ρ hρ le (γ * δ⁻¹) (fun h => hγ (by simpa using h.mul hδ)) u hu z (k * l⁻¹) ?_).trans ?_
  · rw [← mul_assoc _ k, ← eq, ← mul_inv_eq_of_eq_mul e, map_mul, map_inv]; group
  · push_cast
    rw [mul_assoc]; gcongr _ + _ * ?_
    nlinarith [logHt_mul_le k l⁻¹, logHt_inv hE l, logHt_nonneg k, b.cast_nonneg (α := ℝ)]

theorem exists_logHt_point_le (hE : UnitaryLift.Unr E) (r : ℕ) :
    ∃ C, ∀ y : G E r, (∀ i, slopes y i ≤ 0) → ∀ x, ∃ δ, logHt (rationalPointsToAdelic₂ δ * (mG y * uX x)) ≤ C - degree y := by
  obtain ⟨B, hB⟩ := exists_reduce hE r
  obtain ⟨C, hC⟩ := exists_logHt_le_of_entries E r
  refine ⟨C + logHt (1 : UnitaryLift.AdelicOddUnitary E r) + B, fun y le x => ?_⟩
  obtain ⟨δ, k, -, small, e⟩ := hB y le x
  have deg : degree y ≤ 0 := sum_slopes y ▸ Finset.sum_nonpos fun i _ => le i
  have len (j) : lengths (slopes y) j / dK E ≤ -degree y := by
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans (div_le_self (by linarith) (one_le_fieldDegree (K := E)))
    rcases j with (j | j) | j
    · rw [← sum_slopes, ← Finset.sum_neg_distrib]
      exact Finset.single_le_sum (f := fun i => -slopes y i) (fun i _ => neg_nonneg.2 (le i)) (Finset.mem_univ j)
    exacts [(le j).trans (by linarith), neg_nonneg.2 deg]
  have entry (i j) : mat (mG (lines E (slopes y))) i j = eA (lengths (slopes y) i / dK E) * mat (1 : UnitaryLift.AdelicOddUnitary E r) i j := by
    rw [mat_leviElement_lines, ← mul_one (diagonal _), diagonal_mul]; rfl
  have := hC 1 (mG (lines E (slopes y))) (-degree y) (by linarith)
    (fun i j => ⟨i, j, by rw [entry]; exact (norm_mul_le ..).trans (by grw [norm_expIdele, len])⟩)
    fun v i j => ⟨i, j, by rw [entry, map_mul, finiteComponent_expIdele, one_mul]; exact le_max_right ..⟩
  exact ⟨δ, by rw [e]; linarith [logHt_mul_le (mG (lines E (slopes y))) k]⟩

end FontaineMazurTheory.Automorphy.Twists
