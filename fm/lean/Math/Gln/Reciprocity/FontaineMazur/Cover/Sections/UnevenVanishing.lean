import Gln.Reciprocity.FontaineMazur.Cover.Sections.Divisors
import Gln.Reciprocity.FontaineMazur.Cover.Sections.LargeDegree
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic

noncomputable section

open Filter hiding map_sup map_inf
open Real MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Cover.Sections

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

section

variable {r d' e : ℝ} {c : ℝ → ℝ} {F f D : Pt K → ℝ} {S' : (Pt K → ℝ) → W.Sub} {t : Tensor E W T} {Γ : T.Sub} {M : W.Sub}
  (h : Shapes r d' c F f D) (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S')
  (rank : X.farRank d S t Γ (X.farSections S' F) ≤ e) (near : dist M (S' f) ≤ e)
include h hS hS' rank near

theorem Shapes.codim_outside_le (lt : Weil.deg c < d)
    (full : Weil.deg c * (val (X.farSections S' F) - e) ≤ d * relVal Γ (t.left (S (base c)))) :
    d * (1 - val (Γ ⊔ t.right M ⊔ t.left (S (outside r c)))) ≤ 4 * Weil.deg c * e := by
  have := hS'.isSpace
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable
  have ho : IsDivisor (outside r c : Pt K → ℝ) := hc.indicator (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have le : (outside r c : Pt K → ℝ) ≤ base c := Set.indicator_le_self' fun _ _ => hc.nonneg _
  obtain ⟨g, i, lsc, below, dom⟩ := h.outer
  generalize (outside r c : Pt K → ℝ) = O at *
  have jets : HasJets V d S c := ⟨hS, h.nonneg, h.integrable, lt⟩
  have defect := (abs_le.1 ((jets.hasDefect_of_farRank X t Γ (X.farSections S' F)).sup
    (jets.hasDefect_condition X t ho le M)).abs_val_le).2
  rw [sup_assoc, sup_eq_right.2 (le_sup_of_le_left (t.left_mono (hS.anti ho hc le))), sup_comm (t.left _), ← sup_assoc]
    at defect
  have nonneg := X.farDepth_nonneg V ho
  have span : (X.old (S' D) ⊔ X.old M).red (X.farDepth V O) ≤
      (X.farSections S' F).red (X.farDepth V (base c)) ⊔ (X.old M).red (X.farDepth V O) := by
    rw [(X.farLimit W).red_eq_red_const_sup _ _ nonneg]
    refine sup_le ((Bundle.Sub.red_le_of_depth_le (hS'.red_eq_red_const_le_far X h.isDivisor_outer h.isBump.isDivisor h.admissible
      i lsc dom) (X.farDepth_mono V ho.integrable i below)).trans ?_) le_sup_right
    rw [← Bundle.Sub.red_sup_vadd (X.farDepth_mono V ho.integrable hc.integrable le)]
    exact sup_le_sup_left (Bundle.Sub.le_red ..) _
  replace span := val_mono span
  rw [Bundle.Sub.val_red nonneg, X.size_farDepth V ho.integrable, ← map_sup, Scales.BundleLimit.val_constLimit, IsSpace.dim_eq] at span
  have top := (abs_le.1 ((abs_val_sub_val_le ..).trans (dist_sup_sup_le_add (S' D) (S' D) M (S' f)))).1
  rw [← hS'.map_inf_of_admissible h.isDivisor_outer h.isDivisor_inner h.admissible_sup, h.disjoint, hS'.map_zero,
    Bundle.val_top, hS'.dim_eq, dist_self] at top
  have less := (ho.deg_mono hc le).trans (deg_base c).le
  linarith [mul_le_mul_of_nonneg_left top ho.deg_nonneg, mul_le_mul less near dist_nonneg (ho.deg_nonneg.trans less),
    mul_le_mul_of_nonneg_left rank (ho.deg_nonneg.trans less)]

theorem Shapes.eventually_lengthMod_le (pos : 0 < e) : ∀ᶠ ψ in thin K,
    lengthMod (X.farDepth V (base c)) (X.old (Γ ⊔ t.right M)) (X.farSections (fun D => t.left (S D)) ψ) ≤
      (Weil.deg c - deg f * (deg f / d' - 3 * e)) * (deg ψ / d) := by
  have := hS.isSpace
  have := hS'.isSpace
  have hf := h.isDivisor_inner
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable
  have nonneg := X.farDepth_nonneg V hf
  have dim : val (S' f) = 1 - deg f / d' := by
    rw [one_sub_div hS'.pos.ne', eq_div_iff hS'.pos.ne', mul_comm, hS'.val_of_admissible hf (h.admissible_sup.mono le_sup_right)]
  have fermat := lengthMod_eq_zero_iff.2 (hS'.red_farSections_le_image X hf h.isBump.isDivisor hf.integrable h.semicontinuous h.inner)
  filter_upwards [(hS.farRank_le_iff t).1 rank e pos, thin_val X hS] with ψ rank ⟨hψ, hz, eq, _⟩
  have fibre := (hS.tensorLeft t).relVal_farSections_le X hψ.isDivisor (X.old (Γ ⊔ t.right M))
  refine (lengthMod_le_of_depth_le nonneg (X.farDepth_mono V hf.integrable hc.integrable h.le) ..).trans ?_
  have sz := X.size_farDepth V hf.integrable
  rw [sz, X.size_farDepth V hc.integrable, deg_base]
  suffices lengthMod (X.farDepth V f) (X.old (Γ ⊔ t.right M)) (X.farSections (fun D => t.left (S D)) ψ) ≤
      deg f * (1 - deg f / d' + 3 * e) * (deg ψ / d) by
    linarith [mul_le_mul_of_nonneg_left fibre (sub_nonneg.2 ((hf.deg_mono hc h.le).trans (deg_base c).le))]
  rw [hS.farSections_left X t hψ.isDivisor, map_sup]
  generalize X.farSections S ψ = Φ, X.farSections S' F = Y, deg ψ / d = z, X.farDepth V f = δ at *
  have a := lengthMod_triangle δ (X.old Γ) ((X.farTensor t).left Φ ⊔ (X.farTensor t).right Y)
    ((X.farTensor t).left Φ ⊔ (X.farTensor t).right (X.old (S' f)))
  rw [Tensor.lengthMod_sup_sup _ nonneg, fermat, mul_zero, add_zero] at a
  replace a := a.trans (lengthMod_le nonneg ..)
  refine (lengthMod_triangle δ _ ((X.farTensor t).left Φ ⊔ (X.farTensor t).right (X.old (S' f))) _).trans
    ((add_le_add (lengthMod_sup_le nonneg ..) (lengthMod_of_ge nonneg le_sup_left).le).trans ?_)
  rw [(X.farLimit T).contact_constLimit _ _ nonneg, X.farSubspace_right, Tensor.lengthMod_right_sup _ nonneg,
    (X.farLimit W).lengthMod_constLimit _ _ nonneg, Tensor.val_sup]
  simp only [Tensor.val_left, IsSpace.dim_eq, Scales.BundleLimit.val_constLimit, dim, sz] at a ⊢
  have b : relVal M (S' f) ≤ e := by linarith [dist_eq_relVal_add_relVal M (S' f), relVal_nonneg (S' f) M]
  subst eq
  linarith [mul_le_mul_of_nonneg_left rank hf.deg_nonneg, mul_le_mul_of_nonneg_left b (mul_nonneg hz.le hf.deg_nonneg)]

end

theorem hasUnevenSubspaces {G : Ground Λ} (weak : HasWeakCurve G V) {Λ' : DepthSpace} {Δ : X.DepthLimit (fun _ => Λ) Λ'}
    {G' : Ground Λ'} (L : X.GroundLimit Δ (fun _ => G) G') : HasUnevenSubspaces G' (V.map Δ.hom) X := by
  intro r hr ε hε
  obtain ⟨c, F, f, D, h, test, lives, hf⟩ := exists_shapes K hr
  obtain ⟨S', hS', -⟩ := weak.exists_degree (d := 29) (by norm_num)
  have bump := (isTestDivisor_base (K := K) test h.nonneg).isBump
  have hc := hf.trans_le (h.isDivisor_inner.deg_mono bump.isDivisor h.le)
  have a : ∀ᶠ e in nhds (0 : ℝ), 0 < deg f * (deg f / 29 - 3 * e) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [hf])
  have b : ∀ᶠ e in nhds (0 : ℝ), 4 * Weil.deg c * e < ε * (deg f * (deg f / 29 - 3 * e)) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [hf, hε])
  obtain ⟨e, pos, hκ, small⟩ := (a.and b).exists_gt
  obtain ⟨d, lt, S, Γ, hS, neutral, rank, full⟩ := exists_neutral_sections L hS' h.isBump bump hc pos
  obtain ⟨C, hC, approx⟩ := hS'.approx_limit L.toBundleLimit h.isDivisor_inner (half_pos pos)
  replace hS' := hS'.limit L.toBundleLimit
  rw [deg_base] at lt full
  refine ⟨c, _, 2 * C / e, d, _, test, h.nonneg, lives, hκ, lt, hS.tensorLeft G'.tensor, fun u => ?_⟩
  obtain ⟨Y, near, height⟩ := approx (.central u)
  have hs : 0 < 2 * C / e * exp u := by positivity
  obtain ⟨M, le, slopes, _, codim⟩ := height.exists_slopesGE hs.le
  have close : dist M Y ≤ e / 2 := le_of_mul_le_mul_left (by
    rw [dist_of_le le]; exact codim.trans_eq (by rw [Pt.frequency_central]; field_simp)) hs
  replace near := (dist_triangle ..).trans ((add_le_add close near).trans (add_halves e).le)
  have same : Weil.deg (translate u c) = Weil.deg c := MeasureTheory.integral_sub_right_eq_self c u
  refine ⟨Γ ⊔ G'.tensor.right M, .sup ((neutral.slopesGE .bot bot_le).mono (by linarith))
    (by simpa using G'.tensor.slopesGE_right slopes), ?_, ?_⟩
  · refine ((h.translate u).codim_outside_le hS hS' rank near (same ▸ lt) ?_).trans (same ▸ small.le)
    simpa only [same, left_base, Pt.central_u] using full (.central u)
  · simpa only [same, deg_left] using (h.translate u).eventually_lengthMod_le hS hS' rank near pos

end FontaineMazurTheory.Cover.Sections
