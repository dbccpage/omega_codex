import Gln.Reciprocity.FontaineMazur.Cover.Sections.LowFrequencyConditions

noncomputable section

open Filter MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Cover

open Sections

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

theorem Sections.exists_batches (hS : IsWeakCurve V d S) [IsSpace W] (t : Tensor E W T) {Y : (X.farBundle W).Sub}
    {fibre : Pt K → W.Sub} {e η : ℝ} (rational : X.IsRational V Y fibre) (pos : 0 < e) (hη : 0 < η) (n : ℕ) :
    ∃ Γ D, CutOut V X d S t Y fibre e Γ D ∧ deg D ∈ Set.Icc (n * η) (2 * n * η) ∧ ∀ᶠ ψ in thin K,
      ∀ N : (X.farBundle T).Sub, N.FinDeg → dist N (kernel X S t Y ψ) ≤ e * (deg ψ / d) →
        deg ψ / d * (d * (1 - val Γ)) ≤ -(X.old Γ ⊔ N).deg + (deg D - 2 * η) * relVal (X.old Γ) N +
          deg ψ / d * (2 * η * (1 - val Y) + e * (2 * η + n * (1 + 4 * η * n))) := by
  have one : T.dim = 1 := by rw [t.dim_eq, hS.dim_eq, IsSpace.dim_eq, mul_one]
  induction n with
  | zero =>
    refine ⟨⊤, 0, cutOut_top hS, by simp, ?_⟩
    filter_upwards [eventually_val_kernel t Y hS] with ψ eq N _ near
    have : 1 - val N ≤ deg ψ / d * (1 - val Y) + e * (deg ψ / d) := by
      linarith [(abs_le.1 ((abs_val_sub_val_le ..).trans near)).1]
    simp only [TopHomClass.map_top, top_sup_eq, Bundle.IsNeutral.deg_top, relVal_of_ge le_top, Bundle.val_top,
      X.dim_farBundle, one, deg_zero, Nat.cast_zero]
    linarith [mul_le_mul_of_nonneg_left this hη.le]
  | succ n ih =>
    obtain ⟨Γ, D, cut, ⟨lo, hi⟩, ih⟩ := ih
    obtain ⟨Γ', le, D', cut', ⟨lo', hi'⟩, cost⟩ := cut.exists_batch hS rational pos hη
    push_cast
    refine ⟨Γ', D', cut', ⟨by linarith, by linarith⟩, ?_⟩
    filter_upwards [ih, cost, cut.vanishes.le_deg cut.isBump.isDivisor (lt_add_of_pos_right _ pos)]
      with ψ ih cost lower N fin near
    specialize ih N fin near
    specialize lower (X.old Γ' ⊔ N) (.sup (by simp) fin)
    generalize kernel X S t Y ψ = M, deg ψ / d = z at *
    have le : X.old Γ' ≤ X.old Γ := OrderHomClass.mono X.old le
    have ez := dist_nonneg.trans near
    rw [dist_eq_relVal_add_relVal] at near
    have a : relVal M (X.old Γ' ⊔ N) ≤ e * z := by
      linarith [relVal_mono (le_refl M) (le_sup_right (a := X.old Γ') (b := N)), relVal_nonneg N M]
    have b : relVal (X.old Γ) M ≤ relVal (X.old Γ) N + e * z := by
      linarith [relVal_triangle (X.old Γ) N M, relVal_nonneg M N]
    have c : relVal (X.old Γ) (X.old Γ' ⊔ N) = relVal (X.old Γ) N - relVal (X.old Γ') N := by
      simp only [relVal_eq_val_sup_sub, ← sup_assoc, sup_eq_left.2 le]; ring
    rw [c, ← sup_assoc, sup_eq_left.2 le] at lower
    linarith [mul_le_mul_of_nonneg_left a cut.isBump.isDivisor.deg_nonneg,
      mul_le_mul_of_nonneg_left b (hη.le.trans lo'), mul_le_mul_of_nonneg_left hi ez, mul_le_mul_of_nonneg_left hi' ez,
      mul_le_mul_of_nonneg_left (relVal_mono le (le_refl N)) (sub_nonneg.2 hi'),
      mul_nonneg ez (show 0 ≤ n * η by positivity)]

theorem IsWeakCurve.exists_sections_of_near (hS : IsWeakCurve V d S) [IsSpace W] (t : Tensor E W T) {η : ℝ}
    (hη : 0 < η) : ∃ C > 0, ∀ {Y Y' : (X.farBundle W).Sub} {fibre : Pt K → W.Sub} {h e : ℝ},
      X.IsRational V Y fibre → Y'.DegGE (-h) → 0 < e → dist Y' Y ≤ e → ∃ Γ : T.Sub,
        X.farRank d S t Γ Y ≤ η * h + C * e ∧ d * (1 - val Γ) ≤ (d + η) * (1 - val Y) + h + C * e ∧
        ((∀ᶠ u in atBot, NearNeutral (fibre (.central u)) e) → NearNeutral Γ (C * e)) := by
  have hd := hS.pos
  obtain ⟨n, hn⟩ := exists_nat_ge ((d + η⁻¹) / (η / 2))
  rw [div_le_iff₀ (half_pos hη)] at hn
  obtain ⟨C, hC, c₁, c₂, c₃⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (3 * η * (n * η))).and
    ((eventually_ge_atTop (2 * (1 + d + 2 * (n * η) + η + n * (1 + 2 * η * n)))).and
      (eventually_ge_atTop (6 * (n * η / d)))))).exists
  refine ⟨C, hC, fun {Y Y' fibre h e} rational hY pos near => ?_⟩
  obtain ⟨Γ, D, cut, ⟨lo, hi⟩, state⟩ := exists_batches hS t rational (mul_pos two_pos pos) (half_pos hη) n
  replace hi : deg D ≤ n * η := by linarith
  have hD := cut.isBump.isDivisor
  refine ⟨Γ, ?_, ?_, fun low => (cut.low (low.mono fun _ h => h.mono (by linarith))).mono ?_⟩
  · have rank := cut.vanishes.farRank_le hS hD hY (by linarith [inv_pos.2 hη])
    have : η⁻¹ * X.farRank d S t Γ Y ≤ h + 3 * e * (n * η) := by
      linarith [mul_le_mul_of_nonneg_right (hn.trans lo) (hS.farRank_nonneg t Γ Y),
        mul_le_mul_of_nonneg_left near hD.deg_nonneg, mul_le_mul_of_nonneg_left hi pos.le]
    linarith [(inv_mul_le_iff₀ hη).1 this, mul_le_mul_of_nonneg_right c₁ pos.le]
  · obtain ⟨ψ, state, ⟨N, fin, dist, upper⟩, lower, eq, _, hz, _⟩ := (state.and
      ((eventually_exists_kernel t Y hS hY pos).and ((cut.vanishes.le_deg hD (lt_add_of_pos_right _ pos)).and
        ((eventually_val_kernel t Y hS).and (thin_val X hS))))).exists
    generalize kernel X S t Y ψ = M, deg ψ / d = z at *
    replace dist := dist.trans (mul_le_mul_of_nonneg_right (show _ ≤ 2 * e by linarith) hz.le)
    specialize state N fin dist
    specialize lower N fin
    specialize upper ⊤ le_top .top
    rw [Bundle.IsNeutral.deg_top, Bundle.val_top, X.dim_farBundle, t.dim_eq, hS.dim_eq, IsSpace.dim_eq] at upper
    have a : 1 - val N ≤ z * (1 - val Y) + 2 * e * z := by linarith [(abs_le.1 ((abs_val_sub_val_le ..).trans dist)).1]
    have b : relVal M N ≤ 2 * e * z := by linarith [dist_eq_relVal_add_relVal N M, relVal_nonneg N M]
    refine le_of_mul_le_mul_left ?_ hz
    linarith [mul_le_mul_of_nonneg_left a hd.le, mul_le_mul_of_nonneg_left b hD.deg_nonneg,
      mul_le_mul_of_nonneg_left hi (mul_pos pos hz).le, mul_le_mul_of_nonneg_left c₂ (mul_pos pos hz).le,
      mul_nonneg hη.le (relVal_nonneg (X.old Γ) N)]
  · linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi hd.le) pos.le, mul_le_mul_of_nonneg_left c₃ pos.le]

theorem IsWeakCurve.exists_sections (hS : IsWeakCurve V d S) [IsSpace W] (t : Tensor E W T)
    {Y : (X.farBundle W).Sub} {fibre : Pt K → W.Sub} (rational : X.IsRational V Y fibre) (hY : Y.FinDeg) {ε : ℝ}
    (hε : 0 < ε) : ∃ Γ : T.Sub, X.farRank d S t Γ Y ≤ ε ∧ d * val Y + Y.deg - ε ≤ d * val Γ ∧
      ((∀ e > 0, ∀ᶠ u in atBot, NearNeutral (fibre (.central u)) e) → NearNeutral Γ ε) := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (2 - Y.deg)
  obtain ⟨C, hC, h⟩ := hS.exists_sections_of_near (X := X) t hη
  have pos := div_pos hη hC
  obtain ⟨Γ, rank, dim, low⟩ := h (h := -Y.deg) rational ⟨hY, by simp⟩ pos (by simpa using pos.le)
  rw [mul_div_cancel₀ _ hC.ne'] at rank dim low
  have := mul_nonpos_of_nonneg_of_nonpos hη.le (Bundle.IsNeutral.deg_nonpos hY)
  exact ⟨Γ, by linarith, by linarith [mul_nonneg hη.le (val_nonneg Y)], fun h => (low (h _ pos)).mono (by linarith)⟩

end FontaineMazurTheory.Cover
