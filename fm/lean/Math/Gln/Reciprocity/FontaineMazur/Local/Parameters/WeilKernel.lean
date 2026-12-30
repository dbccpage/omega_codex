import Gln.Reciprocity.FontaineMazur.Local.Parameters.Character
import Gln.Reciprocity.FontaineMazur.Local.Parameters.CompletionFactors
import Gln.Reciprocity.FontaineMazur.Local.Parameters.ExplicitFormula
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Product
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.ComplexConjugation
import Gln.Reciprocity.FontaineMazur.Local.Towers.Quotient
import Gln.Reciprocity.FontaineMazur.Character.TraceIsCharacter

open MeasureTheory Set Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Zeros
open ProbabilityTheory (IsMarkovKernel)

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔} {A : Set ℝ} {D : ℝ → ℂ}

namespace Parameters

variable {K' : Type} [Group K'] [SheetGroup K'] {law : Cover.FrobeniusLaw K'} {ψ : K' → ℂ} {Q : Cover.Form K'}
  {κ : ProbabilityTheory.Kernel ℝ K'} [IsMarkovKernel κ] {N : ℕ}

theorem Parameter.Shows.apply_one (h : P.Shows law ψ) (a : P.IsBounded (1 / 2)) : ψ 1 = P.rank := by
  obtain ⟨p, eq, unr, good⟩ := (h.eq.and (a.unramified.and
    (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually law.bad.eventually_cofinite_notMem))).exists
  have : IsProbabilityMeasure (law.measure p) := ⟨by simp [law.measure_univ, p.2, good]⟩
  simpa [unr.powerSum_eq hasDegree_one, a.trace_one] using eq 0

theorem Parameter.Shows.agree (h : P.Shows law ψ) {primes : PrimeDepths Λ} {V : Cover.Places primes law} (curve : G.HasCurve V Q)
    (dis : Disintegrates Q κ) : ∀ᶠ p : Nat.Primes in cofinite, ∀ j, ∫ k, ψ k ∂κ (point p j) = P.powerSum p (j + 1) := by
  filter_upwards [h.eq, Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually law.bad.eventually_cofinite_notMem] with p eq good j
  exact (dis.good curve.choose_spec.seesPrimes ⟨p.2, good⟩ (Pairing.exists_isCompletion curve dis h.1).1 j).trans (eq _)

theorem Parameter.Shows.isTerms (h : P.Shows law ψ) (a : P.IsBounded (1 / 2)) (eq : P.HasEquation N) {primes : PrimeDepths Λ}
    {V : Cover.Places primes law} (curve : G.HasCurve V Q) (dis : Disintegrates Q κ) : Phase.IsTerms P fun u => ∫ k, ψ k ∂κ u :=
  have ⟨_, _, _, c, _⟩ := Pairing.exists_isCompletion curve dis h.1
  (Phase.isTerms_of_isCompletion a eq c (h.agree curve dis)).1

namespace Pairing

theorem restrict_weilMeasure (hA : MeasurableSet A) (sub : A ⊆ Ioi 0) : weilMeasure.restrict A = placeMeasure.restrict A := by
  rw [weilMeasure, Measure.restrict_add, Measure.restrict_zero_set (μ := Measure.map _ _), add_zero]
  rw [Measure.map_apply measurable_neg hA]
  exact withDensity_absolutelyContinuous _ _ (measure_mono_null (fun u h => (neg_pos.1 (sub h)).not_gt) (ae_iff.1 ae_pos))

variable {T : Sites K Λ} {π : K →* K'} {V : Cover.Places T.primes law} (cover : T.IsCover G π V Q) (dis : Disintegrates Q κ) {e : K' → ℝ}
include cover dis

theorem map_le (he : IsSmoothInEntries e) (e0 : 0 ≤ e) (sub : A ⊆ Ioi 0) :
    (T.total.withDensity fun x => .ofReal (e (π x.sheet))).map Pt.u A ≤ weilMeasure.withDensity (fun u => .ofReal (∫ k, e k ∂κ u)) A := by
  have me : Measurable fun u => ∫ k, e k ∂κ u := he.continuous.stronglyMeasurable.integral_kernel.measurable
  have me' : Measurable fun x : Pt K => e (π x.sheet) := (he.continuous.comp (cover.continuous.comp TowerGroup.continuous_sheet)).measurable
  refine Groups.HasTerms.measure_le (f := atOne Q e) (fun D hD D0 sub => ?_) (fun D hD D0 sub => ?_) sub
  · have zero : D 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (sub h)
    rw [dis D e hD he zero, ofReal_integral_eq_lintegral_ofReal (integrable_mul_kernel κ (integrable_test hD zero) he.continuous)
      (.of_forall fun u => mul_nonneg (D0 u) (integral_nonneg e0)),
      lintegral_withDensity_eq_lintegral_mul _ me.ennreal_ofReal hD.continuous.measurable.ennreal_ofReal]
    exact lintegral_congr fun u => (mul_comm ..).trans (ENNReal.ofReal_mul (D0 u)).symm
  have test : Cover.IsTestDivisor (outer D e) := ⟨isTest_outer hD he, fun _ => mul_nonneg (D0 _) (e0 _)⟩
  have off := LieCover.off_mk test.nonneg test.continuous test.hasCompactSupport <| ((Pt.continuous_u.tendsto (1 : Pt K')).eventually
    (notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl (0 : ℝ) (sub h))).mono fun x h => mul_eq_zero_of_left h _
  refine le_trans (le_of_eq (.trans ?_ (T.lintegral_total (LieCover.isOff ⟨K', law, π, cover.continuous, cover.surjective, V, Q, cover.hasCurve⟩ off))))
    (ENNReal.ofReal_le_ofReal (cover.total_le test off.one_notMem))
  rw [lintegral_map hD.continuous.measurable.ennreal_ofReal TowerGroup.continuous_u.measurable]
  exact (lintegral_withDensity_eq_lintegral_mul _ me'.ennreal_ofReal (hD.continuous.comp TowerGroup.continuous_u).measurable.ennreal_ofReal).trans
    (lintegral_congr fun x => (mul_comm ..).trans (ENNReal.ofReal_mul (D0 x.u)).symm)

variable (hA : MeasurableSet A) (sub : A ⊆ Ioi 0) (full : T.total (Pt.u ⁻¹' A) = placeMeasure A) (fin : placeMeasure A ≠ ⊤)
include hA sub full fin

theorem integral_real (he : IsSmoothInEntries e) (e0 : 0 ≤ e) (e1 : e ≤ 1) (hD : Continuous D) :
    ∫ x in Pt.u ⁻¹' A, D x.u * e (π x.sheet) ∂T.total = ∫ u in A, D u * ∫ k, (e k : ℂ) ∂κ u ∂placeMeasure := by
  have me : Measurable fun u => ∫ k, e k ∂κ u := he.continuous.stronglyMeasurable.integral_kernel.measurable
  have me' : Measurable fun x : Pt K => e (π x.sheet) := (he.continuous.comp (cover.continuous.comp TowerGroup.continuous_sheet)).measurable
  have mu := (TowerGroup.continuous_u (K := K)).measurable
  let ν (e : K' → ℝ) := (T.total.withDensity fun x => .ofReal (e (π x.sheet))).map Pt.u
  let μ (e : K' → ℝ) := weilMeasure.withDensity fun u => .ofReal (∫ k, e k ∂κ u)
  have c0 : 0 ≤ 1 - e := sub_nonneg.2 e1
  have a : ν e A + ν (1 - e) A = placeMeasure A := by
    simp only [ν, Measure.map_apply mu hA, withDensity_apply _ (mu hA), ← lintegral_add_left me'.ennreal_ofReal, ← ENNReal.ofReal_add (e0 _) (c0 _)]
    simpa
  have b : μ e A + μ (1 - e) A = placeMeasure A := by
    simp only [μ, withDensity_apply _ hA, ← lintegral_add_left me.ennreal_ofReal, ← ENNReal.ofReal_add (integral_nonneg e0) (integral_nonneg c0)]
    simp [integral_sub (integrable_const 1) (integrable_of_sheet he.continuous _), restrict_weilMeasure hA sub]
  obtain ⟨f, f'⟩ := ENNReal.add_ne_top.1 (a.trans_ne fin)
  have := isFiniteMeasure_restrict.2 f
  have eq : (ν e).restrict A = (μ e).restrict A := by
    refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun s hs => ?_) ?_
    · simpa only [Measure.restrict_apply hs] using map_le cover dis he e0 ((inter_subset_right (s := s)).trans sub)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact (map_le cover dis he e0 sub).antisymm (ENNReal.le_of_add_le_add_right f'
        ((add_le_add le_rfl (map_le cover dis (IsSmoothInEntries.one.sub he) c0 sub)).trans (b.trans a.symm).le))
  have := congrArg (integral · D) eq
  simp only [ν, μ] at this
  rw [setIntegral_map hA hD.aestronglyMeasurable mu.aemeasurable, restrict_withDensity hA, restrict_withDensity (mu hA),
    integral_withDensity_eq_integral_toReal_smul me.ennreal_ofReal (by simp),
    integral_withDensity_eq_integral_toReal_smul me'.ennreal_ofReal (by simp), restrict_weilMeasure hA sub] at this
  simpa only [ENNReal.toReal_ofReal (e0 _), ENNReal.toReal_ofReal (integral_nonneg e0), Complex.real_smul, mul_comm, integral_complex_ofReal] using this

theorem integral_eq (he : IsSmoothInEntries ψ) (hD : Continuous D) {B : ℝ} (le : ∀ u, ‖D u‖ ≤ B) :
    ∫ x in Pt.u ⁻¹' A, D x.u * ψ (π x.sheet) ∂T.total = ∫ u in A, D u * ∫ k, ψ k ∂κ u ∂placeMeasure := by
  have := isFiniteMeasure_restrict.2 fin
  have := isFiniteMeasure_restrict.2 (full.trans_ne fin)
  have i₁ {f : K' → ℂ} (hf : Continuous f) : Integrable (fun x : Pt K => D x.u * f (π x.sheet)) (T.total.restrict (Pt.u ⁻¹' A)) :=
    .of_bound ((hD.comp TowerGroup.continuous_u).mul (hf.comp (cover.continuous.comp TowerGroup.continuous_sheet))).aestronglyMeasurable _
      (.of_forall fun _ => norm_mul_le_of_le (le _) ((exists_norm_le_sheet hf).choose_spec _))
  have i₂ {f : K' → ℂ} (hf : Continuous f) :=
    integrable_mul_kernel (μ := placeMeasure.restrict A) κ (.of_bound hD.aestronglyMeasurable B (.of_forall le)) hf
  let S : Submodule ℂ (K' → ℂ) :=
    { carrier := {f | Continuous f ∧ ∫ x in Pt.u ⁻¹' A, D x.u * f (π x.sheet) ∂T.total = ∫ u in A, D u * ∫ k, f k ∂κ u ∂placeMeasure}
      zero_mem' := ⟨continuous_const, by simp⟩
      add_mem' := fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f.add g, by
        simp only [Pi.add_apply, integral_add (integrable_of_sheet f (κ _)) (integrable_of_sheet g _), mul_add]
        rw [integral_add (i₁ f) (i₁ g), integral_add (i₂ f) (i₂ g), a, b]⟩
      smul_mem' := fun c _ ⟨f, a⟩ => ⟨f.const_smul c, by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, a]⟩ }
  have unit {e : K' → ℝ} (he : IsSmoothInEntries e) (e0 : 0 ≤ e) (e1 : e ≤ 1) : (fun k => (e k : ℂ)) ∈ S :=
    ⟨Complex.continuous_ofReal.comp he.continuous, integral_real cover dis hA sub full fin he e0 e1 hD⟩
  have real {e : K' → ℝ} (he : IsSmoothInEntries e) : (fun k => (e k : ℂ)) ∈ S := by
    obtain ⟨C, pos, le⟩ := (isCompact_range he.continuous).isBounded.exists_pos_norm_le
    have le k := abs_le.1 (le _ (mem_range_self k))
    convert S.sub_mem (S.smul_mem (2 * C : ℂ) (unit (e := fun k => (C + e k) / (2 * C))
      (he.comp (show ContDiff ℝ _ fun x => (C + x) / (2 * C) by fun_prop))
      (fun k => div_nonneg (by linarith [le k]) (by positivity)) fun k => div_le_one_of_le₀ (by linarith [le k]) (by positivity)))
      (S.smul_mem (C : ℂ) (unit .one zero_le_one le_rfl)) using 1
    ext k; simp [mul_div_cancel₀, pos.ne']
  suffices ψ ∈ S from this.2
  convert S.add_mem (real (he.comp Complex.reCLM.contDiff)) (S.smul_mem Complex.I (real (he.comp Complex.imCLM.contDiff)))
  ext k; simp [mul_comm Complex.I]

end Pairing

end Parameters

variable [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {T : Tower K Ω G} {σ : PadicAlgCl ℓ →+* ℂ} {w j : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {χ : K → ℂ} {bad : Finset ℕ}

theorem Parameters.IsSystem.exists_bounded_terms (sys : IsSystem 𝒮) (ar : IsArithmetic bad ⊤ w τ) (b : Belongs σ 𝒮 w τ P) :
    ∃ B C, Phase.IsTerms P B ∧ ∀ u, ‖B u‖ ≤ C := by
  obtain ⟨Q, K, _, _, _, _, q, S, _, R, f, -, top, real, tr, -⟩ := ar.exists_character σ
  obtain rfl : ⊤ = S := Subgroup.comap_injective R.onto' top
  have shows : P.Shows R.law f := Realised.shows sys b ar ⟨real.continuous, tr⟩ <| .of_forall fun p _ j c same =>
    (R.ae_over p).mono fun k ⟨φ, ov⟩ => (real.eq ov j).trans (same φ (R.good ov).3)
  obtain ⟨_, _, _, _, _, curve⟩ := R.hasCurve
  obtain ⟨κ, _, dis⟩ := exists_kernel curve.choose_spec.seesPrimes
  exact ⟨_, _, shows.isTerms (sys.isBounded b.mem) (sys.exists_equation b.mem).choose_spec curve dis,
    norm_integral_kernel_le κ (exists_norm_le_sheet real.continuous).choose_spec⟩

theorem Parameters.IsSystem.norm_root_le (sys : IsSystem 𝒮) (ar : IsArithmetic bad ⊤ w τ) (b : Belongs σ 𝒮 w τ P) (p) :
    ∀ α ∈ P.roots p, ‖α‖ ≤ 1 :=
  have ⟨_, _, h, le⟩ := sys.exists_bounded_terms ar b
  h.norm_root_le le p

theorem Parameters.IsSystem.re_gamma_nonneg (sys : IsSystem 𝒮) (ar : IsArithmetic bad ⊤ w τ) (b : Belongs σ 𝒮 w τ P) :
    ∀ μ ∈ P.gamma, 0 ≤ μ.re :=
  have ⟨_, _, h, le⟩ := sys.exists_bounded_terms ar b
  h.re_nonneg le

namespace Tower.HasCharacter

variable (h : T.HasCharacter σ w τ χ) (sys : IsSystem 𝒮) (b : Belongs σ 𝒮 w τ P)
include h sys b

theorem exists_integral_eq (hA : MeasurableSet A) (sub : A ⊆ Ioi 0) (full : T.total (Pt.u ⁻¹' A) = placeMeasure A)
    (fin : placeMeasure A ≠ ⊤) (hD : Continuous D) {C : ℝ} (le : ∀ u, ‖D u‖ ≤ C) :
    ∃ B, Phase.IsTerms P B ∧ ∫ x in Pt.u ⁻¹' A, D x.u * χ x.sheet ∂T.total = ∫ u in A, D u * B u ∂placeMeasure := by
  obtain ⟨N, level⟩ := h.exists_level
  obtain ⟨K', _, _, law, π, V, Q, cover, -, ker⟩ := T.jointCover N
  obtain ⟨ψ, shows, eq⟩ := h.exists_shows sys b cover fun k e => ((ker k).1 e).elim (level k)
  obtain ⟨κ, _, dis⟩ := exists_kernel cover.hasCurve.choose_spec.seesPrimes
  exact ⟨_, shows.isTerms (sys.isBounded b.mem) (sys.exists_equation b.mem).choose_spec cover.hasCurve dis, by
    simpa only [eq] using Pairing.integral_eq cover dis hA sub full fin (Pairing.exists_isCompletion cover.hasCurve dis shows.1).1 hD le⟩

theorem integral_ofDegree (p : Nat.Primes) (pos : 0 < j) :
    ∫ x in ofDegree p j, χ x.sheet ∂T.total = Real.log (p : ℕ) * P.powerSum p j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have pt : point p j = (j + 1 : ℕ) * Real.log (p : ℕ) := by simp [point_eq]
  have set : Pt.u ⁻¹' {point p j} = (ofDegree p (j + 1) : Set (Pt K)) := by rw [pt]; rfl
  obtain ⟨B, terms, eq⟩ := h.exists_integral_eq sys b (.singleton (point p j))
    (singleton_subset_iff.2 (Real.log_pos (Nat.one_lt_cast.2 (Nat.one_lt_pow j.succ_ne_zero p.2.one_lt))))
    (by rw [set, T.total_ofDegree p.2 pos, Phase.placeMeasure_point]) (by simp [Phase.placeMeasure_point]) (continuous_const (y := 1)) fun _ => le_rfl
  simpa only [set, one_mul, integral_singleton, Measure.real, Phase.placeMeasure_point, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _),
    terms.finite, Complex.real_smul] using eq

theorem integral_archTotal (hT : T.CarriesInfinity) {D : ℝ → ℂ} (cont : Continuous D) (supp : HasCompactSupport D)
    (sub : tsupport D ⊆ Ioi 0) :
    ∫ x, D x.u * χ x.sheet ∂T.archTotal = ∫ u, D u * P.realTerm u ∂Automorphy.Completion.archMeasure := by
  have mD := (isClosed_tsupport D).measurableSet
  have mu := (TowerGroup.continuous_u (K := K)).measurable
  have rect : Pt.u ⁻¹' tsupport D = rectangle (tsupport D) (univ : Set K) := by ext; simp
  have left : T.total.restrict (Pt.u ⁻¹' (tsupport D \ Groups.primePowers)) = T.archTotal.restrict (Pt.u ⁻¹' tsupport D) := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, T.archTotal_eq (hs.inter (mu mD)) fun _ m => sub m.2, inter_diff_assoc]; rfl
  have right : placeMeasure.restrict (tsupport D \ Groups.primePowers) = archMeasure.restrict (tsupport D) := by
    rw [placeMeasure, Measure.restrict_add, Measure.restrict_zero_set (μ := primeMeasure), zero_add]
    · exact Measure.restrict_congr_set (diff_null_ae_eq_self (measure_eq_zero_iff_ae_notMem.2 (Phase.arch_countable Groups.countable_primePowers)))
    · exact measure_eq_zero_iff_ae_notMem.2 (Phase.ae_prime fun p j m => m.2 ⟨p, j + 1, p.2, j.succ_pos, by simp [point_eq]⟩)
  have full : T.total (Pt.u ⁻¹' (tsupport D \ Groups.primePowers)) = placeMeasure (tsupport D \ Groups.primePowers) := by
    rw [← Measure.restrict_apply_univ, ← placeMeasure.restrict_apply_univ, left, right, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      rect, hT.archTotal_base mD sub, archMeasure, withDensity_apply _ mD, Measure.restrict_restrict_of_subset sub]
    simp [Groups.archDensity, Automorphy.Completion.archDensity]
  obtain ⟨B, terms, eq⟩ := h.exists_integral_eq sys b (mD.diff Groups.countable_primePowers.measurableSet) (diff_subset.trans sub) full
    (full ▸ ne_top_of_le_ne_top (T.total_ne_top (isAway_rectangle supp isClosed_univ fun m => (lt_irrefl (0 : ℝ) (sub m)).elim))
      (measure_mono fun _ m => ⟨m.1, trivial⟩)) cont (cont.bounded_above_of_compact_support supp).choose_spec
  rw [left, right, setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero] at eq
  · exact eq.trans (integral_congr_ae (terms.real.mono fun u e => congrArg (D u * ·) e))
  all_goals exact fun _ m => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (f := D) m) _

end Tower.HasCharacter

end FontaineMazurTheory.Local
