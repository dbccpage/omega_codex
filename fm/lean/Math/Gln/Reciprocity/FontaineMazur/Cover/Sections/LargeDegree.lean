import Gln.Reciprocity.FontaineMazur.Cover.Sections.LowFrequencyConditions
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Limit

noncomputable section

open Filter MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Cover.Sections

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

theorem eventually_exists_sections [IsSpace W] (t : Tensor E W T) {Y : (X.farBundle W).Sub} {fibre : Pt K → W.Sub}
    (rational : X.IsRational V Y fibre) {e : ℝ} (pos : 0 < e) :
    ∀ᶠ d in atTop, ∀ S, IsWeakCurve V d S → ∃ Γ, X.farRank d S t Γ Y ≤ e ∧ val Y - e ≤ val Γ := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (mul_pos pos pos) (8 * (1 + e))
  obtain ⟨Y', fin, near⟩ := (X.farBundle W).dense_finDeg.exists_dist_lt Y hη
  filter_upwards [eventually_ge_atTop (-4 * Y'.deg / (e * e))] with d large S hS
  rw [div_le_iff₀ (mul_pos pos pos)] at large
  have hd := hS.pos
  have ed := mul_pos pos hd
  obtain ⟨ψ, hdeg, thin, eq, step⟩ := (thin_deg_pos.and ((thin_deg_lt (half_pos ed)).and
    ((eventually_val_kernel t Y hS).and (eventually_exists_condition t hS rational hη)))).exists
  have one : T.dim = 1 := by rw [t.dim_eq, hS.dim_eq, IsSpace.dim_eq, mul_one]
  have many (n : ℕ) : ∃ Γ D, CutOut V X d S t Y fibre η Γ D ∧ deg D = n * deg ψ ∧ 1 - val Γ ≤ deg D / d * (1 - val Y) := by
    induction n with
    | zero => exact ⟨⊤, 0, cutOut_top hS, by simp, by simp [one]⟩
    | succ n ih =>
      obtain ⟨Γ, D, cut, e₁, c₁⟩ := ih
      obtain ⟨Γ', _, D', cut', e₂, c₂⟩ := step _ _ cut
      have := c₂.trans (relVal_mono le_top le_rfl)
      rw [relVal_of_ge le_top, Bundle.val_top, X.dim_farBundle, one, eq] at this
      exact ⟨Γ', D', cut', by push_cast; linarith, by rw [e₂, add_div]; linarith⟩
  obtain ⟨Γ, D, cut, total, cost⟩ := many ⌈(d + e * d / 2) / deg ψ⌉₊
  have lo : d + e * d / 2 ≤ deg D := total ▸ (div_le_iff₀ hdeg).1 (Nat.le_ceil _)
  have hi : deg D ≤ (1 + e) * d := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := (d + e * d / 2) / deg ψ) (by positivity)) hdeg
    rw [add_mul, div_mul_cancel₀ _ hdeg.ne'] at this
    linarith
  have hD := cut.isBump.isDivisor
  refine ⟨Γ, le_of_mul_le_mul_left ?_ ed, ?_⟩
  · have rank := cut.vanishes.farRank_le hS hD (h := -Y'.deg) ⟨fin, by simp⟩ (by linarith)
    rw [dist_comm] at near
    linarith [mul_le_mul_of_nonneg_right lo (hS.farRank_nonneg t Γ Y), mul_le_mul_of_nonneg_left near.le hD.deg_nonneg,
      mul_le_mul_of_nonneg_left hi hη.le, mul_lt_mul_of_pos_left small hd]
  · have : 0 ≤ 1 - val Y := by simpa [IsSpace.dim_eq] using val_mono (le_top (a := Y))
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).2 hi) this, mul_nonneg pos.le (val_nonneg Y)]

variable (X) in
theorem val_le_mul_relVal_far (hS : IsWeakCurve V d S) {D : Pt K → ℝ} (hD : IsBump D) {n : ℕ} (le : d ≤ n * deg D)
    (U : E.Sub) : val U ≤ n * relVal (X.old U) (X.farSections S D) := by
  have div (n : ℕ) := hD.isDivisor.smul n.cast_nonneg
  have many (n : ℕ) : val U - val (U ⊓ S ((n : ℝ) • D)) ≤ n * relVal (X.old U) (X.farSections S D) := by
    induction n with
    | zero => simp [hS.map_zero]
    | succ n ih =>
      have := hS.relVal_le_far X hD (div n) 1 U
      rw [left_one, relVal, inf_assoc, inf_eq_right.2 (hS.add_le_left (div n) hD.isDivisor)] at this
      rw [Nat.cast_succ, add_smul, one_smul]
      linarith
  have zero : val (S ((n : ℝ) • D)) = 0 := by simpa [le, hS.pos.ne'] using hS.val_eq (div n)
  linarith [many n, val_mono (inf_le_right (a := U) (b := S ((n : ℝ) • D)))]

theorem exists_neutral_sections {G : Ground Λ} {Λ' : DepthSpace} {Δ : X.DepthLimit (fun _ => Λ) Λ'} {G' : Ground Λ'}
    (L : X.GroundLimit Δ (fun _ => G) G') {d' e : ℝ} {S' : (Pt K → ℝ) → G.Sub} (hS' : IsWeakCurve V d' S')
    {F D : Pt K → ℝ} (hF : IsBump F) (hD : IsBump D) (hdeg : 0 < deg D) (pos : 0 < e) :
    ∃ d > deg D, ∃ (S : (Pt K → ℝ) → G'.Sub) (Γ : G'.Sub), IsWeakCurve (V.map Δ.hom) d S ∧ Γ.DegGE 0 ∧
      X.farRank d S G'.tensor Γ (X.farSections (limitSections L.toBundleLimit fun _ => S') F) ≤ e ∧
      ∀ x, deg D * (val (X.farSections (limitSections L.toBundleLimit fun _ => S') F) - e) ≤
        d * relVal Γ (G'.tensor.left (S (left x D))) := by
  have rational := hS'.isRational X hF
  obtain ⟨n, lt, sections⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const hdeg).eventually
    ((eventually_gt_atTop (deg D)).and (eventually_exists_sections G.tensor rational pos))).exists
  obtain ⟨S, hS⟩ := hS'.exists_degree (hdeg.trans lt)
  obtain ⟨Γ, rank, large⟩ := sections S hS
  have new := hS.limit L.toBundleLimit
  have new' := hS'.limit L.toBundleLimit
  refine ⟨_, lt, _, L.old Γ, new, L.degGE_zero_copy Γ, ?_, fun x => ?_⟩
  · refine new.farRank_le_of_subLim _ (new'.subLim_farSections X hF.isDivisor) fun ε hε => ?_
    filter_upwards [(hS.farRank_le_iff _).1 rank ε hε, thin_isBump] with ψ le hψ
    refine .of_forall fun m => le_of_tendsto' ((L.subLim_constLimit Γ).tendsto_relVal
      (L.sup (L.tensor.left (hS.subLim_limit _ (hψ.left _).isDivisor))
        (L.tensor.right (hS'.subLim_limit _ (hF.left _).isDivisor)))) fun i => le_trans ?_ le
    simpa [hS.map_zero] using
      hS.relVal_le_far_of_specialises X G.tensor hψ .zero (rational.specialises (X.point i * X.point m)) Γ
  · have hx := (hD.left x).isDivisor
    have share := val_le_mul_relVal_far X (hS.tensorLeft G.tensor) (hD.left x) (n := n) (by simp) Γ
    rw [tendsto_nhds_unique (((X.farLimit _).subLim_constLimit Γ).tendsto_relVal
      ((hS.tensorLeft G.tensor).subLim_farSections X hx))
      ((L.subLim_constLimit Γ).tendsto_relVal (L.tensor.left (hS.subLim_limit _ hx)))] at share
    rw [mul_left_cancel₀ hS'.pos.ne' ((new'.val_farSections X hF.isDivisor).trans (hS'.val_farSections X hF.isDivisor).symm)]
    linarith [mul_le_mul_of_nonneg_left (large.trans share) hdeg.le]

end FontaineMazurTheory.Cover.Sections
