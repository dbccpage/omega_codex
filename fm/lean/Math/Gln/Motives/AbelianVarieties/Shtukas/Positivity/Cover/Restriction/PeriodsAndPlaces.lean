import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.MarkingSections
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Restrict
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step tail prim Slot Indep gap_le_sum)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} (S : Stage X k p N) {r r' ξ : ℝ}

theorem logPrime_eq (q : Nat.Primes) : logPrime q = Real.log q.val := rfl

theorem half_le (q : Nat.Primes) : 1 / 2 ≤ logPrime q :=
  le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast q.2.two_le))

theorem kappa_prod {G : QGroup} (J : Set ℝ) (V : Set G) : kappa G {z | z.t ∈ J ∧ z.g ∈ V} = volume J * G.haar V := by
  rw [← Measure.prod_prod]
  exact (AbelianMotives.kappa_toProd (G := G)).measure_preimage_emb Z.equivProd.toHomeomorph.measurableEmbedding (J ×ˢ V)

theorem kappa_period (ξ : ℝ) : kappa S.L.G (S.L.period p ξ) = .ofReal (logPrime p) := by
  simpa [CompositumGroupData.period] using kappa_prod (G := S.L.G) (.Ico ξ (ξ + logPrime p)) .univ

theorem real_period (ξ : ℝ) : (kappa S.L.G).real (S.L.period p ξ) = logPrime p := by
  rw [Measure.real, kappa_period, ENNReal.toReal_ofReal (by linarith [half_le p])]

theorem over_period (ξ : ℝ) : S.L.Over ξ (ξ + logPrime p) (S.L.period p ξ) :=
  ⟨Z.measurable_t measurableSet_Ico, fun _ h => Set.Ico_subset_Icc_self h⟩

theorem isOpen_colour (P : GalQ ⧸ N.toSubgroup → Prop) : IsOpen {g | P (S.L.κ g)} :=
  isOpen_iff_forall_mem_open.2 fun g h => ⟨(g⁻¹ * ·) ⁻¹' S.L.κ.ker, fun g' e => by
    have : S.L.κ g = S.L.κ g' := by simpa [inv_mul_eq_one] using e
    exact (congrArg P this).mp h, S.L.isOpen_ker.preimage (by fun_prop), by simp⟩

theorem mem_thick {z y : Z S.L.G} : y ∈ S.L.thick r {z} ↔ S.L.Near r y z := by simp [CompositumGroupData.thick]

theorem over_thick (z : Z S.L.G) (le : r ≤ r') : S.L.Over (z.t - r') (z.t - r' + 2 * r') (S.L.thick r {z}) := by
  refine ⟨IsOpen.measurableSet ?_, fun y h => ?_⟩
  · have := S.L.continuous
    rw [show S.L.thick r {z} = {y | S.L.Near r y z} from Set.ext fun _ => mem_thick S]
    exact .and (isOpen_lt (by fun_prop) continuous_const) (.and (isOpen_lt (by fun_prop) continuous_const)
      ((isOpen_colour S (· = _)).preimage Z.continuous_g))
  · have := abs_lt.1 ((mem_thick S).1 h).1
    constructor <;> linarith

theorem thick_mono (le : r ≤ r') (U) : S.L.thick r U ⊆ S.L.thick r' U :=
  fun _ ⟨y, h, a, b, c⟩ => ⟨y, h, a.trans_le le, b.trans_le le, c⟩

theorem thick_mul (z θ : Z S.L.G) : (· * θ⁻¹) ⁻¹' S.L.thick r {z} = S.L.thick r {z * θ} := by
  ext y
  obtain ⟨y, rfl⟩ := mul_right_surjective θ y
  simp [mem_thick, CompositumGroupData.Near, dist_mul_right]

theorem mk_pow {G : QGroup} (t : ℝ) (g : G) (j : ℕ) : (⟨t, g⟩ : Z G) ^ j = ⟨j * t, g ^ j⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih => rw [pow_succ, ih]; ext <;> simp [pow_succ, add_mul]

theorem exists_share {U : Set X.Γ} (hU : U ∈ 𝓝 1) : ∃ v > (0 : ℝ), ∀ {N} (S : Stage X k p N), ∃ V : Set S.L.G,
    MeasurableSet V ∧ v ≤ S.L.G.haar.real V ∧ ∀ g ∈ V, ∃ γ ∈ U, S.Lifts g γ := by
  obtain ⟨U₁, h₁, U₂, h₂, sub⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.1 h₁
  have : (fun x : X.Γ × X.Γ => x.1⁻¹ * x.2) ⁻¹' Metric.ball 1 r ×ˢ U₂ ∈ 𝓝ˢ (Set.diagonal X.Γ) :=
    mem_nhdsSet_iff_forall.2 fun x (e : x.1 = x.2) => Continuous.tendsto' (f := fun x : X.Γ × X.Γ => x.1⁻¹ * x.2)
      (by fun_prop) x 1 (inv_mul_eq_one.2 e)
      (prod_mem_nhds (Metric.ball_mem_nhds _ hr) h₂)
  choose O op mem small using fun γ : X.Γ => exists_nhds_square (mem_nhdsSet_iff_forall.1 this (γ, γ) rfl)
  obtain ⟨t, cov⟩ := isCompact_univ.elim_finite_subcover O op fun γ _ => Set.mem_iUnion.2 ⟨γ, mem γ⟩
  refine ⟨1 / (#t + 1), by positivity, fun {N} S => ?_⟩
  set V := {g : S.L.G | dist (S.L.φ g) 1 < r ∧ ∃ σ ∈ U₂, S.L.κ g = (σ : GalQ)}
  have := S.L.continuous
  refine ⟨V, (IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
    (isOpen_colour S fun x => ∃ σ ∈ U₂, x = (σ : GalQ))).measurableSet, ?_,
    fun g ⟨a, σ, b, c⟩ => ⟨(S.L.φ g, σ), sub ⟨ball a, b⟩, rfl, c⟩⟩
  let l (g : S.L.G) : X.Γ := (S.L.φ g, (S.L.κ g).out)
  have le (γ) : S.L.G.haar.real (l ⁻¹' O γ) ≤ S.L.G.haar.real V := by
    obtain e | ⟨g, hg⟩ := (l ⁻¹' O γ).eq_empty_or_nonempty
    · simp [e]
    refine (measureReal_mono (s₂ := (g⁻¹ * ·) ⁻¹' V) fun g' h' => ?_).trans_eq (by simp [Measure.real])
    obtain ⟨a, b⟩ := small γ (Set.mk_mem_prod hg h')
    exact ⟨by simpa [l] using a, _, b, by simp [l]⟩
  have one : 1 ≤ ∑ γ ∈ t, S.L.G.haar.real (l ⁻¹' O γ) := by
    refine le_trans ?_ (measureReal_biUnion_finset_le ..)
    rw [← Set.preimage_iUnion₂, Set.univ_subset_iff.1 cov]
    simp
  have := one.trans (sum_le_card_nsmul _ _ _ fun γ _ => le γ)
  rw [nsmul_eq_mul] at this
  rw [div_le_iff₀ (by positivity)]
  linarith [measureReal_nonneg (μ := S.L.G.haar) (s := V)]

theorem char_stagePlace {q : Nat.Primes} (x : S.Pl q) : 𝒲.char (S.pl x) = q := S.charPlace x

theorem law_preimage_pl (q : Nat.Primes) {A : Set 𝒲.Place} (hA : MeasurableSet A) : S.law q (S.pl ⁻¹' A) = 𝒲.above q A :=
  (S.measurePreservingPlace q).measure_preimage hA.nullMeasurableSet

theorem windowLaw_eq (x : ℝ) {A : Set 𝒲.Place} (hA : MeasurableSet A) :
    windowLaw 𝒲 x A = ∑ q ∈ Galois.window ∅ x, .ofReal (Real.log q / q) * 𝒲.above q A := by
  have e (ω) : (if 𝒲.char ω ∈ Galois.window ∅ x then ENNReal.ofReal (Real.log (𝒲.char ω) / 𝒲.char ω) else 0) =
      ∑ q ∈ Galois.window ∅ x, {ω | 𝒲.char ω = q}.indicator (fun _ => ENNReal.ofReal (Real.log q / q)) ω := by
    simp [Set.indicator_apply]
  rw [windowLaw, withDensity_apply _ hA]
  simp only [e]
  rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator (𝒲.measurableSet_char (· = q))]
  refine sum_congr rfl fun q _ => ?_
  rw [lintegral_indicator_const (𝒲.measurableSet_char (· = q)), Measure.restrict_apply' hA, 𝒲.above_apply, Set.inter_comm]

end ShtukaTheory.Positive.Cover.Restrict
