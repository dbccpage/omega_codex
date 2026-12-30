import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.BrunnMinkowski

noncomputable section

open MeasureTheory Real Set Filter Topology NumberField ComplexEmbedding Module
open scoped ENNReal

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {s : Set ℝ}

namespace Groups

variable (Ω) in
def conjugations : Set Gal(Ω/ℚ) := {c | ∃ e : Ω →+* ℂ, IsConj e c}

theorem exists_isConj (e : Ω →+* ℂ) : ∃ c : Gal(Ω/ℚ), IsConj e c :=
  let ⟨σ, h⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) e (conjugate e) (Subsingleton.elim ..)
  ⟨σ.symm, h.symm⟩

theorem conjugations_eq {e : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (h : IsConj e c) : conjugations Ω = range fun γ => γ⁻¹ * c * γ := by
  refine Subset.antisymm (fun d ⟨f, hd⟩ => ?_) (range_subset_iff.2 fun γ => ⟨_, h.comp γ⟩)
  obtain ⟨σ, rfl⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) e f (Subsingleton.elim ..)
  exact ⟨σ.symm, (h.comp σ.symm).ext hd⟩

theorem isClosed_conjugations : IsClosed (conjugations Ω) := by
  obtain e | ⟨c, e, h⟩ := (conjugations Ω).eq_empty_or_nonempty
  · simp [e]
  · exact conjugations_eq h ▸ (isCompact_range (by fun_prop)).isClosed

variable {c d : Gal(Ω/ℚ)} {i : Ω}

theorem conjugation_apply (h : c ∈ conjugations Ω) (hi : i ^ 2 = -1) : c i = -i := by
  obtain ⟨e, h⟩ := h
  refine e.injective ?_
  obtain k | k := sq_eq_sq_iff_eq_or_eq_neg.1 (show e i ^ 2 = Complex.I ^ 2 by simp [← map_pow, hi]) <;> simp [h.eq, k]

theorem conjugation_moves (h : c ∈ conjugations Ω) (hi : i ^ 2 = -1) : c i ≠ i := by
  rw [conjugation_apply h hi]
  grind

theorem mul_notMem_conjugations [IsAlgClosed Ω] (hc : c ∈ conjugations Ω) (hd : d ∈ conjugations Ω) : c * d ∉ conjugations Ω :=
  let ⟨_, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  fun h => conjugation_moves h hi (by simp [conjugation_apply hc hi, conjugation_apply hd hi])

theorem exists_level_subset {U : Set Gal(Ω/ℚ)} (h : U ∈ 𝓝 1) : ∃ N : Level Ω, ∀ g ∈ N, g ∈ U := by
  obtain ⟨O, sub, isOpen, mem⟩ := mem_nhds_iff.1 h
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen mem
  exact ⟨N, fun _ m => sub (le m)⟩

theorem eventually_apply_eq (i : Ω) : ∀ᶠ g : Gal(Ω/ℚ) in 𝓝 1, g i = i :=
  (stabilizer_isOpen_of_isIntegral i).mem_nhds (one_mem _)

variable (Ω) in
theorem exists_complex_level [IsAlgClosed Ω] : ∃ N : Level Ω, ∀ c ∈ conjugations Ω, c ∉ N :=
  let ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  (exists_level_subset (eventually_apply_eq i)).imp fun _ h c hc m => conjugation_moves hc hi (h c m)

theorem complexShare_eq (N : Level Ω) (H : Subgroup Gal(N.Fixed/ℚ)) (F : Type) [Field F] [NumberField F] [Algebra F N.Fixed]
    [IsGaloisGroup H F N.Fixed] (none : ∀ c ∈ conjugations Ω, N.res c ∉ H) : complexShare F = 2⁻¹ := by
  have : Algebra.IsAlgebraic N.Fixed Ω := .tower_top (K := ℚ) _
  have : IsTotallyComplex F := ⟨fun w => InfinitePlace.isComplex_iff.2 fun real => by
    obtain ⟨c, h⟩ := exists_isConj (lift Ω (lift N.Fixed w.embedding))
    refine none c ⟨_, h⟩ ?_
    rw [← IsGaloisGroup.fixingSubgroup_range_algebraMap Gal(N.Fixed/ℚ) ℚ F N.Fixed H]
    rintro ⟨_, x, rfl⟩
    refine (algebraMap N.Fixed Ω).injective ((AlgEquiv.restrictNormal_commutes ..).trans
      ((lift Ω (lift N.Fixed w.embedding)).injective ?_))
    simpa [h.eq] using RingHom.congr_fun (isReal_iff.1 real) x⟩
  rw [complexShare, div_eq_iff (mod_cast finrank_pos.ne'), IsTotallyComplex.finrank F]
  simp

theorem Ioi_subset_iUnion : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (1 / (n + 1) : ℝ) n := fun x hx => mem_iUnion.2 <|
  ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hx)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop x)).exists

end Groups

open Groups

namespace Tower

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) {A : Set (Pt K)} {S : Set K}

theorem measurableSet_noPrime : MeasurableSet {v | T.prime v = 0} := measurableSet_eq_fun T.measurable_prime measurable_const

theorem archTotal_apply (h : MeasurableSet A) : T.archTotal A = ∫⁻ v in {v | T.prime v = 0}, T.kernel v A :=
  Measure.bind_apply h T.measurable_kernel.aemeasurable

theorem archTotal_ne_top (h : IsAway A) : T.archTotal A ≠ ⊤ := ne_top_of_le_ne_top (T.total_ne_top h) <| by
  rw [T.archTotal_apply h.measurableSet, T.total_apply h.measurableSet]
  exact setLIntegral_le_lintegral ..

theorem ae_ae_of_archTotal {P : Pt K → Prop} (h : ∀ᵐ φ ∂T.archTotal, P φ) : ∀ᵐ v, T.prime v = 0 → ∀ᵐ φ ∂T.kernel v, P φ :=
  (ae_restrict_iff' T.measurableSet_noPrime).1 (Measure.ae_ae_of_ae_bind T.measurable_kernel.aemeasurable h)

theorem ae_mem_support : ∀ᵐ v, T.prime v = 0 → ∀ φ ∈ localSet (T.kernel v), 0 < φ.u → φ ∈ T.archTotal.support :=
  (T.ae_ae_of_archTotal Measure.support_mem_ae).mono fun _ h zero _ mem pos =>
    mem_of_mem_localSet Measure.isClosed_support (h zero) mem (by rintro rfl; simp at pos)

theorem archTotal_eq (hA : MeasurableSet A) (pos : ∀ φ ∈ A, 0 < φ.u) : T.archTotal A = T.total (A \ Pt.u ⁻¹' primePowers) := by
  rw [T.archTotal_apply hA, T.total_apply (hA.diff (TowerGroup.continuous_u.measurable countable_primePowers.measurableSet)),
    ← lintegral_indicator T.measurableSet_noPrime]
  refine lintegral_congr_ae ?_
  filter_upwards [T.ae_prime_eq, ae_all_iff.2 fun q => ae_all_iff.2 (T.ae_isPrimeKernel (q := q))] with v atoms prime
  obtain zero | hp := T.prime_or v
  · rw [indicator_of_mem (by exact zero), measure_diff_null]
    exact measure_eq_zero_iff_ae_notMem.2 (atoms.mono fun φ h ⟨p, j, hp, hj, u⟩ => hp.ne_zero (h p j hp hj u ▸ zero))
  · rw [indicator_of_notMem (by exact hp.ne_zero), eq_comm, measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_mem_localSet _] with φ mem m
    obtain ⟨j, u⟩ := (prime _ hp rfl).exists_degree φ mem
    have hj : 0 < j := Int.cast_pos.1 (pos_of_mul_pos_left (u ▸ pos φ m.1) (log_natCast_nonneg _))
    lift j to ℕ using hj.le
    exact m.2 ⟨_, j, hp, mod_cast hj, u⟩

theorem archTotal_rectangle (hs : MeasurableSet s) (hS : MeasurableSet S) (sub : s ⊆ Ioi 0) :
    T.archTotal (rectangle s S) = T.total (rectangle (s \ primePowers) S) :=
  (T.archTotal_eq (measurableSet_rectangle hs hS) fun _ m => sub m.1).trans (congrArg _ (by ext; simp; tauto))

namespace CarriesInfinity

variable {T} (h : T.CarriesInfinity)
include h

theorem total_base (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) :
    T.total (rectangle s univ) = termMeasure ArithmeticFunction.vonMangoldt 0 s := by
  have terms : HasTerms (fun D => ∫ v, ∫ φ, D φ.u ∂T.kernel v) (T.frequencies univ) := fun D hD nonneg sub => by
    have cont := hD.contDiff.continuous
    have away := isAway_preimage (K := K) hD.hasCompactSupport fun m => lt_irrefl (0 : ℝ) (sub m)
    have le := tsupport_comp_subset_preimage D (TowerGroup.continuous_u (K := K))
    rw [Sites.frequencies, lintegral_map (by fun_prop) TowerGroup.continuous_u.measurable, preimage_univ, Measure.restrict_univ]
    exact T.lintegral_total ⟨fun _ => nonneg _, by fun_prop, away.1.of_isClosed_subset (isClosed_tsupport _) le,
      fun m => away.2 (le m)⟩
  refine (T.total_base_le hs sub).antisymm (T.frequencies_apply _ hs ▸ terms.measure_le (fun D a b c => ?_) sub)
  exact (hasTerms_base D a b c).trans_le (ENNReal.ofReal_le_ofReal (h D a b c))

theorem archTotal_base (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) :
    T.archTotal (rectangle s univ) = ∫⁻ t in s, .ofReal (archDensity 0 t) := by
  rw [T.archTotal_rectangle hs .univ sub, h.total_base (hs.diff countable_primePowers.measurableSet) fun _ m => sub m.1,
    termMeasure_diff fun _ => le_rfl]

theorem archTotal_subgroup (N : Level Ω) (H : Subgroup Gal(N.Fixed/ℚ)) (none : ∀ c ∈ conjugations Ω, N.res c ∉ H)
    (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) :
    T.archTotal (rectangle s (T.sheetsOver N H)) = ∫⁻ t in s, .ofReal (2⁻¹ / (1 - exp (-t))) := by
  obtain ⟨F, _, _, _, _⟩ := exists_fixed H
  rw [← onLine_apply hs, ← withDensity_apply _ hs]
  refine (Measure.restrict_congr_meas (.iUnion fun _ => measurableSet_Icc)).1 (Measure.restrict_iUnion_congr.2 fun n =>
    (Measure.restrict_congr_meas measurableSet_Icc).2 fun s le hs => ?_) s (sub.trans Ioi_subset_iUnion) hs
  have sub : s ⊆ Ioi 0 := fun x m => Nat.one_div_pos_of_nat.trans_le (le m).1
  have hs' := hs.diff countable_primePowers.measurableSet
  rw [onLine_apply hs, withDensity_apply _ hs, T.archTotal_rectangle hs (T.measurableSet_sheetsOver N _) sub,
    T.total_subgroup N H F hs' (fun _ m => sub m.1) (measure_ne_top_of_subset (rectangle_mono (diff_subset.trans le) subset_rfl)
      (T.total_ne_top (isAway_Icc isClosed_univ Nat.one_div_pos_of_nat _))) (h.total_base hs' fun _ m => sub m.1).ge,
    fieldMeasure, termMeasure_diff fun n => (div_le_iff₀' (mod_cast finrank_pos)).2 (NumberField.vonMangoldt_le F n),
    complexShare_eq N H F none]
  exact setLIntegral_congr_fun hs fun t ht => by rw [archDensity_eq (sub ht), sub_self, zero_mul, add_zero, div_eq_mul_inv]

variable {φ : Pt K} (mem : φ ∈ T.archTotal.support) (pos : 0 < φ.u)
include mem pos

theorem exists_conjugation (N : Level Ω) (out : T.gal φ.sheet ∉ N) :
    ∃ c ∈ conjugations Ω, ∃ n : ℕ, (T.gal φ.sheet ^ n)⁻¹ * c ∈ N := by
  by_contra! none
  let H := Subgroup.zpowers (N.res (T.gal φ.sheet))
  have none (c) (hc : c ∈ conjugations Ω) : N.res c ∉ H := fun m =>
    let ⟨n, e⟩ := mem_powers_iff_mem_zpowers.2 m
    none c hc n (N.res_eq_one.1 (by rw [map_mul, map_inv, map_pow, inv_mul_eq_one]; exact e))
  have sub : Icc (φ.u / 2) (φ.u + 1) ⊆ Ioi 0 := fun _ m => (half_pos pos).trans_le m.1
  have away (S) := isAway_Icc (T.isClopen_sheetsOver N S).1 (half_pos pos) (φ.u + 1)
  have same := ae_eq_of_subset_of_measure_ge (rectangle_mono subset_rfl (preimage_mono (SetLike.coe_subset_coe.2 bot_le)))
    ((h.archTotal_subgroup N H none measurableSet_Icc sub).trans (h.archTotal_subgroup N ⊥
      (fun c hc m => none c hc (bot_le (α := Subgroup _) m)) measurableSet_Icc sub).symm).le
    (away _).measurableSet.nullMeasurableSet (T.archTotal_ne_top (away _))
  refine ((Measure.mem_support_iff_forall _).1 mem _ ?_).ne' (ae_eq_set.1 same).2
  filter_upwards [TowerGroup.continuous_u.tendsto φ (Icc_mem_nhds (half_lt_self pos) (lt_add_one _)),
    TowerGroup.continuous_sheet.tendsto φ ((T.isClopen_sheetsOver N (H \ {1})).2.mem_nhds
      ⟨Subgroup.mem_zpowers _, by simpa⟩)] with ψ a b using ⟨⟨a, b.1⟩, fun m => b.2 m.2⟩

theorem gal_eq_one {i : Ω} (hi : i ^ 2 = -1) (fixes : T.gal φ.sheet i = i) : T.gal φ.sheet = 1 := by
  by_contra ne
  obtain ⟨N, hN⟩ := exists_level_subset ((eventually_apply_eq i).and (eventually_ne_nhds (Ne.symm ne)))
  obtain ⟨c, hc, n, near⟩ := h.exists_conjugation mem pos N fun m => (hN _ m).2 rfl
  exact conjugation_moves hc hi (((MulAction.stabilizer Gal(Ω/ℚ) i).mul_mem_cancel_left
    (inv_mem (pow_mem fixes n))).1 (hN _ near).1)

theorem mem_conjugations [IsAlgClosed Ω] (square : φ ^ 2 ∈ T.archTotal.support) (ne : T.gal φ.sheet ≠ 1) :
    T.gal φ.sheet ∈ conjugations Ω := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  have two := h.gal_eq_one square (by simpa) hi (by
    obtain k | k := sq_eq_sq_iff_eq_or_eq_neg.1 (show T.gal φ.sheet i ^ 2 = i ^ 2 by simp [← map_pow, hi]) <;> simp [sq, k])
  rw [Pt.pow_sheet, map_pow] at two
  by_contra out
  obtain ⟨N, hN⟩ := exists_level_subset ((eventually_apply_eq i).and ((eventually_ne_nhds ne.symm).and
    ((continuous_const_mul (T.gal φ.sheet)).tendsto' 1 _ (mul_one _) (isClosed_conjugations.compl_mem_nhds out))))
  obtain ⟨c, hc, n, near⟩ := h.exists_conjugation mem pos N fun m => (hN _ m).2.1 rfl
  rw [pow_eq_pow_mod n two] at near
  obtain e | e := n.mod_two_eq_zero_or_one <;> rw [e] at near
  · exact conjugation_moves hc hi (by simpa using (hN _ near).1)
  · exact (hN _ near).2.2 (by simpa using hc)

omit mem pos in
theorem ae_mem_conjugations [IsAlgClosed Ω] :
    ∀ᵐ v, T.prime v = 0 → ∀ φ ∈ localSet (T.kernel v), 0 < φ.u → T.gal φ.sheet ≠ 1 → T.gal φ.sheet ∈ conjugations Ω :=
  T.ae_mem_support.mono fun v hv zero φ mem pos =>
    h.mem_conjugations (hv zero φ mem pos) pos (hv zero _ ((T.isLocalKernel v).pow_mem mem 2) (by simpa))

end CarriesInfinity

end Tower

end FontaineMazurTheory.Local
