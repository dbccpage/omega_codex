import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.SheetMean
import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.InvariantKernel

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C τ M ε : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {D D' Ψ Ψ' : Pt K → ℝ} {c : ℝ → ℝ}

def intersection (G : Ground Λ) (V : Places P law) (Ψ D : Pt K → ℝ) : ℝ := Classical.epsilon fun b =>
  ∀ᶠ d in atTop, ∀ (E : Bundle Λ) (S : (Pt K → ℝ) → E.Sub), IsWeakCurveIn G V d S → crossTerm d S Ψ D = b

theorem crossTerm_comm (Ψ D : Pt K → ℝ) : crossTerm d S Ψ D = crossTerm d S D Ψ := by
  rw [crossTerm, crossTerm, add_comm, sub_right_comm]

theorem Quadratic.exists_filter {α : Type*} {l : Filter α} {p : ℝ → α → Prop} (mono : Monotone p)
    (h : ∀ ε > 0, ∃ᶠ a in l, p ε a) : ∃ l' ≤ l, l'.NeBot ∧ ∀ ε > 0, ∀ᶠ a in l', p ε a :=
  ⟨⨅ ε : Ioi (0 : ℝ), l ⊓ 𝓟 {a | p ε a}, iInf_le_of_le ⟨1, mem_Ioi.2 one_pos⟩ inf_le_left,
    iInf_neBot_of_directed' (Monotone.directed_ge fun _ _ le => inf_le_inf_left _ (principal_mono.2 (mono le)))
      fun ε => frequently_iff_neBot.1 (h ε ε.2),
    fun ε hε => mem_iInf_of_mem ⟨ε, hε⟩ (mem_inf_of_right (mem_principal_self _))⟩

namespace HasBoundedSlopes

variable (bounded : HasBoundedSlopes G V) (weak : HasWeakCurve G V)
include bounded weak

theorem exists_tendsto_crossTerm (R : ℝ) : ∃ C > 0, ∀ {u τ} {D : Pt K → ℝ}, 0 < τ → IsSmall u R τ D →
    ∃ l : Filter (Pt K → ℝ), l.NeBot ∧
      (∀ᶠ m in l, ContinuousOn m {x | |x.u - u| ≤ R} ∧ ∀ x : Pt K, |x.u - u| ≤ R → |m x| ≤ C * τ * exp u) ∧
      ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → C * τ < d → ∀ {Ψ}, IsSmall u R τ Ψ →
        Tendsto (fun m => ∫ x, m x * Ψ x) l (𝓝 (crossTerm d S Ψ D)) := by
  obtain ⟨A, hA, C₁, pos₁, steps⟩ := bounded.exists_crossTerm_le R
  obtain ⟨C₂, pos₂, cross⟩ := bounded.crossTerm_base (R + 1)
  obtain ⟨C₃, pos₃, sharp⟩ := bounded.frequently_integral_le_pairing (R + 1)
  obtain ⟨C, ctl, hC⟩ := ((bounded.eventually_controls (R + 1 + 1)).and (eventually_ge_atTop (C₁ ⊔ C₂ * A ⊔ C₃ ⊔ 1))).exists
  simp only [sup_le_iff, and_assoc] at hC
  obtain ⟨le₁, le₂, le₃, one⟩ := hC
  refine ⟨4 * C * C, by positivity, fun {u τ D} hτ hD => ?_⟩
  have pos : 0 < C * τ := by positivity
  obtain ⟨S', hS'⟩ := weak.exists_degree (mul_pos two_pos pos)
  obtain ⟨c, hc, steps⟩ := steps u τ hτ
  have up : ∀ {D : Pt K → ℝ}, IsSmall u R τ D → IsSmall u (R + 1) τ D := fun h => h.mono (by linarith) le_rfl
  obtain ⟨l, le, _, sharp⟩ := Quadratic.exists_filter (h := sharp hS' hτ (up hD) hc (by nlinarith))
    fun _ _ le _ h => ⟨h.1, by linarith [h.2]⟩
  have cont := le (ctl.eventually_abs_probe_le hS' (up hD) (by linarith))
  refine ⟨l.map (probe (2 * (C * τ)) S' D), inferInstance, eventually_map.2 ?_,
    fun {E d S} hS lt Ψ hΨ => tendsto_map'_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)⟩
  · filter_upwards [cont, sharp 1 one_pos] with Δ cont test
    exact ⟨(cont test.1).1.mono fun x (hx : |x.u - u| ≤ R) => hx.trans (by linarith),
      fun x hx => ((cont test.1).2 x (by linarith)).trans_eq (by ring)⟩
  have big : 4 * (C * τ) < d := by nlinarith
  have whole := cross hS (by positivity) ((up hD).mono le_rfl (le_mul_of_one_le_left hτ.le hA)) hc (by nlinarith)
  rw [crossTerm_comm] at whole
  filter_upwards [cont, sharp (ε / 3) (by positivity),
    le ((steps hΨ).2 hS hS' (by nlinarith) (by linarith) hD (ε / 3) (by positivity))] with Δ cont ⟨test, h₁⟩ h₂
  have split := integral_sub (hc.livesNear.integrable_mul_of_continuousOn hc.continuous (cont test).1)
    ((up hΨ).livesNear.integrable_mul_of_continuousOn hΨ.continuous (cont test).1)
  simp only [base_apply, ← mul_sub] at split h₁
  replace h₂ := h₂ test
  rw [Function.comp_apply]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem crossTerm_eq (R : ℝ) : ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S →
    ∀ {u τ Ψ D}, 0 < τ → IsSmall u R τ Ψ → IsSmall u R τ D → C * τ < d → crossTerm d S Ψ D = intersection G V Ψ D := by
  obtain ⟨C, pos, h⟩ := bounded.exists_tendsto_crossTerm weak R
  refine ⟨C, pos, fun {E d S} hS u τ Ψ D hτ hΨ hD lt => ?_⟩
  obtain ⟨l, _, -, lim⟩ := h hτ hD
  let p := fun b => ∀ᶠ d in atTop, ∀ (E : Bundle Λ) (S : (Pt K → ℝ) → E.Sub), IsWeakCurveIn G V d S → crossTerm d S Ψ D = b
  have h₁ : p (crossTerm d S Ψ D) :=
    (eventually_gt_atTop (C * τ)).mono fun _ lt' _ _ hS' => tendsto_nhds_unique (lim hS' lt' hΨ) (lim hS lt hΨ)
  obtain ⟨d', pos, e₁, e₂⟩ := ((eventually_gt_atTop 0).and (h₁.and (Classical.epsilon_spec (p := p) ⟨_, h₁⟩))).exists
  obtain ⟨S', hS'⟩ := weak.exists_degree pos
  exact (e₁ _ _ hS').symm.trans (e₂ _ _ hS')

theorem eventually_crossTerm_eq (hΨ : IsTestDivisor Ψ) (hD : IsTestDivisor D) : ∀ᶠ d in atTop,
    ∀ {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → crossTerm d S Ψ D = intersection G V Ψ D := by
  obtain ⟨R, hR, sΨ, sD⟩ := ((eventually_gt_atTop 0).and (hΨ.eventually_isSmall_atTop.and hD.eventually_isSmall_atTop)).exists
  obtain ⟨C, -, h⟩ := bounded.crossTerm_eq weak R
  exact (eventually_gt_atTop (C * R)).mono fun _ lt _ _ hS => h hS hR sΨ sD lt

theorem exists_tendsto_intersection (R : ℝ) : ∃ C > 0, ∀ {u τ} {D : Pt K → ℝ}, 0 < τ → IsSmall u R τ D →
    ∃ l : Filter (Pt K → ℝ), l.NeBot ∧
      (∀ᶠ m in l, ContinuousOn m {x | |x.u - u| ≤ R} ∧ ∀ x : Pt K, |x.u - u| ≤ R → |m x| ≤ C * τ * exp u) ∧
      ∀ {Ψ}, IsSmall u R τ Ψ → Tendsto (fun m => ∫ x, m x * Ψ x) l (𝓝 (intersection G V Ψ D)) := by
  obtain ⟨C, pos, h⟩ := bounded.exists_tendsto_crossTerm weak R
  refine ⟨C, pos, fun {u τ D} hτ hD => ?_⟩
  obtain ⟨l, ne, cont, lim⟩ := h hτ hD
  refine ⟨l, ne, cont, fun hΨ => ?_⟩
  obtain ⟨d, lt, eq⟩ := ((eventually_gt_atTop (C * τ)).and
    (bounded.eventually_crossTerm_eq weak hΨ.toIsTestDivisor hD.toIsTestDivisor)).exists
  obtain ⟨S, hS⟩ := weak.exists_degree ((mul_pos pos hτ).trans lt)
  exact eq hS ▸ lim hS lt hΨ

theorem intersection_smul {t : ℝ} (hΨ : IsTestDivisor Ψ) (hD : IsTestDivisor D) (ht : 0 ≤ t) :
    intersection G V (t • Ψ) D = t * intersection G V Ψ D := by
  obtain ⟨R, hR, sD, s₁, s₂⟩ := ((eventually_gt_atTop 0).and (hD.eventually_isSmall_atTop.and
    (hΨ.eventually_isSmall_atTop.and (hΨ.smul ht).eventually_isSmall_atTop))).exists
  obtain ⟨C, -, h⟩ := bounded.exists_tendsto_intersection weak R
  obtain ⟨l, _, -, lim⟩ := h hR sD
  exact tendsto_nhds_unique (lim s₂) (((lim s₁).const_mul t).congr fun m => by simp [mul_left_comm _ t, integral_const_mul])

theorem isPolar : IsPolar (intersection G V) where
  comm Ψ D := by simp only [intersection, crossTerm_comm Ψ D]
  smul_left := bounded.intersection_smul weak
  add_left hΨ hΨ' hD := by
    obtain ⟨R, hR, sD, s₁, s₂, s₃⟩ := ((eventually_gt_atTop 0).and (hD.eventually_isSmall_atTop.and
      (hΨ.eventually_isSmall_atTop.and (hΨ'.eventually_isSmall_atTop.and (hΨ.add hΨ').eventually_isSmall_atTop)))).exists
    obtain ⟨C, -, h⟩ := bounded.exists_tendsto_intersection weak R
    obtain ⟨l, _, cont, lim⟩ := h hR sD
    refine tendsto_nhds_unique_of_eventuallyEq (lim s₃) ((lim s₁).add (lim s₂)) (cont.mono fun m hm => ?_)
    simp only [Pi.add_apply, mul_add]
    exact integral_add (s₁.livesNear.integrable_mul_of_continuousOn hΨ.continuous hm.1)
      (s₂.livesNear.integrable_mul_of_continuousOn hΨ'.continuous hm.1)
  bound u R := by
    obtain ⟨C, pos, h⟩ := bounded.exists_tendsto_intersection weak R
    refine ⟨C * exp u, by positivity, fun {τ Ψ D} hτ hΨ near hD => ?_⟩
    obtain ⟨l, _, cont, lim⟩ := h hτ hD
    obtain ⟨t, (ht : 0 < t), norm⟩ := (eventually_mem_nhdsWithin.and (hΨ.eventually_normLE_smul hτ)).exists
    have s : IsSmall u R τ (t • Ψ) := ⟨hΨ.smul ht.le, near.smul t, norm⟩
    have : |intersection G V (t • Ψ) D| ≤ C * τ * exp u * deg (t • Ψ) := le_of_tendsto (lim s).abs (cont.mono fun m hm => by
      have int := s.livesNear.integrable_mul_of_continuousOn s.continuous hm.1
      rw [abs_le, ← neg_mul]
      exact ⟨s.isDivisor.le_integral_mul int fun x hx => (abs_le.1 (hm.2 x (s.livesNear x hx.ne'))).1,
        s.isDivisor.integral_mul_le int fun x hx => (abs_le.1 (hm.2 x (s.livesNear x hx.ne'))).2⟩)
    rw [bounded.intersection_smul weak hΨ hD.toIsTestDivisor ht.le, abs_mul, abs_of_pos ht, deg_smul] at this
    exact le_of_mul_le_mul_left (by linarith) ht
  map_base hΨ hc := by
    obtain ⟨R, hR, sΨ, sc⟩ := ((eventually_gt_atTop 0).and (hΨ.eventually_isSmall_atTop.and hc.eventually_isSmall_atTop)).exists
    obtain ⟨C, pos, h⟩ := bounded.crossTerm_base R
    obtain ⟨d, lt, eq⟩ := ((eventually_gt_atTop (C * R)).and (bounded.eventually_crossTerm_eq weak hΨ hc)).exists
    obtain ⟨S, hS⟩ := weak.exists_degree ((mul_pos pos hR).trans lt)
    exact (eq hS).symm.trans (h hS hR sΨ sc lt)
  map_right hΨ hD k := by
    obtain ⟨d, pos, e₁, e₂⟩ := ((eventually_gt_atTop 0).and ((bounded.eventually_crossTerm_eq weak hΨ hD).and
      ((tendsto_id.const_mul_atTop k.frequency_pos₂).eventually
        (bounded.eventually_crossTerm_eq weak (hΨ.right k) (hD.right k))))).exists
    obtain ⟨S, hS⟩ := weak.exists_degree pos
    rw [← e₁ hS, ← e₂ (hS.rightTranslate k)]
    simp only [crossTerm, halfSquare, ← right_add, right_right, inv_mul_cancel, right_one, wt_right, id]
    ring

end HasBoundedSlopes

end FontaineMazurTheory.Cover
