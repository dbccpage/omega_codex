import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.PathSlopes
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Limit
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Lowering

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ Λ' : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {Q : Form K} {d a ε : ℝ} {L D : Pt K → ℝ}

theorem deg_left_base {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} (h : IsPrecurve V d S) (Q : Form K) {c : ℝ → ℝ}
    (hc : Weil.IsTest c) (h0 : 0 ≤ c) (lt : Weil.deg c < d) (x : Pt K) :
    d * (S (left x (base c))).deg = exactDegree Q d (base c) * x.freq := by
  have e : Q.prod (base c) (base c) = Weil.form c c := by
    simp only [Form.prod, Q.map_base hc]
    exact deg_base (K := K) fun u => Weil.pairing c u * c u
  rw [left_base, h.deg_base (hc.translate _).isSmooth (fun v => h0 (v - x.u)) (by simpa), exactDegree, e,
    Weil.form_eq hc.regular hc.regular]
  simp [BaseCurve.exactHeight, Weil.Q_translate, Weil.polar_self, Pt.freq]
  ring

theorem slopesGE_of_isCurve {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} (h : IsCurve V Q d S) (hL : IsTestDivisor L)
    (hD : IsTestDivisor D) (adm : Admissible d (L + D))
    (low : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → a ≤ fibreSlope Q d L D t x) : SlopesGE Sub.deg (S (L + D)) (S L) a := by
  obtain ⟨C, hC⟩ := (exists_abs_fibreSlope_le Q d hL.1 hD.1).exists
  have fin := h.slopesLE hL hD adm fun t ht x hx => le_of_abs_le (hC t ht x hx)
  have upper : HasUpperSlopes Q d (pure ()) 1 fun _ => S := fun hL hD adm le lt => by
    simpa using (h.slopesLE hL hD adm le).mono lt.le
  refine ⟨fin.1, fin.2, fin.3, fun {X} hX ge le => le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε pos => ?_) h.pos⟩
  have := eventually_pure.1 (upper.eventually_deg_le h.pos (fun _ => one_pos)
    (fun _ _ hD => h.val_of_admissible hD.isDivisor) hL hD adm low pos) X hX le
  rw [← h.relVal_add_of_admissible hL.isDivisor hD.isDivisor adm, relVal_of_ge ge, relVal_of_ge fin.1,
    inf_of_le_right ge, exactDegree, exactDegree, ← h.deg_eq hL (adm.of_add_left hD.2), ← h.deg_eq (hL.add hD) adm,
    Pi.one_apply] at this
  linarith

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {Δ : c.DepthLimit Λs Λ'} {E : ∀ i, Bundle (Λs i)}
  {E' : Bundle Λ'} {φ : ∀ i, DepthHom Λ (Λs i)} {ψ : DepthHom Λ Λ'} {S : ∀ i, (Pt K → ℝ) → (E i).Sub}

variable (c S) in
def rescaled (i : ι) (D : Pt K → ℝ) : (E i).Sub := S i (left (.central (log (c.factor i))) D)

theorem hasUpperSlopes_of_isCurve (h : ∀ i, IsCurve (V.map (φ i)) Q d (S i)) :
    HasUpperSlopes Q d c.filter c.factor (rescaled c S) := fun hL hD adm le lt => .of_forall fun i =>
  (h i).slopesLE (hL.left _) (hD.left _) (adm.left _) fun t ht x hx => (fibreSlope_left Q d hL.1 hD.1 t _ x).trans_le (by
    rw [Pt.frequency_central, exp_log (c.factor_pos i)]
    exact mul_le_mul_of_nonneg_right ((le t ht _ hx).trans lt.le) (c.factor_pos i).le)

variable (h : ∀ i, IsPrecurve (V.map (φ i)) d (S i))
include h

theorem val_rescaled (i : ι) (D) (hD : IsTestDivisor D) (adm : Admissible d D) :
    d * val (rescaled c S i D) = d - deg D := by
  simpa [rescaled] using (h i).val_of_admissible (hD.isDivisor.left _) (adm.left _)

theorem rescaled_zero (i : ι) : rescaled c S i 0 = ⊤ := (h i).map_zero

variable (upper : HasUpperSlopes Q d c.filter c.factor (rescaled c S)) (d0 : 0 < d)
include upper

theorem eventually_slopesLE_top (hD : IsTestDivisor D) (adm : Admissible d D) :
    ∀ᶠ C in atTop, ∀ᶠ i in c.filter, SlopesLE Sub.deg (rescaled c S i D) ⊤ (C * c.factor i) := by
  obtain ⟨C, hC⟩ := (exists_abs_fibreSlope_le Q d .zero hD.1).exists
  filter_upwards [eventually_gt_atTop C] with b lt
  simpa only [zero_add, rescaled_zero h] using upper .zero hD (by simpa) (fun t ht x hx => le_of_abs_le (hC t ht x hx)) lt

include d0

theorem eventually_degGE (hD : IsTestDivisor D) (adm : Admissible d D) (lt : a < exactDegree Q d D / d) :
    ∀ᶠ i in c.filter, (rescaled c S i D).DegGE (a * c.factor i) := by
  obtain ⟨C, hC, top⟩ := ((exists_abs_fibreSlope_le Q d .zero hD.1).and (eventually_slopesLE_top h upper hD adm)).exists
  filter_upwards [top, upper.eventually_deg_le d0 c.factor_pos (val_rescaled h) .zero hD (by simpa)
    (fun t ht x hx => neg_le_of_abs_le (hC t ht x hx)) (sub_pos.2 ((lt_div_iff₀ d0).1 lt))] with i top le
  have := le ⊤ .top (rescaled_zero h i).ge
  simp only [zero_add, relVal, top_inf_eq, (h i).isNeutral.deg_top, exactDegree_zero, val_top, (h i).dim_eq] at this
  exact ⟨top.2, le_of_mul_le_mul_left (by linear_combination this + C * c.factor i * val_rescaled (c := c) h i D hD adm) d0⟩

theorem exists_deg_le (hD : IsTestDivisor D) (adm : Admissible d D) (lt : exactDegree Q d D / d < a) :
    ∃ C, ∀ᶠ i in c.filter, ∀ X : (E i).Sub, X.FinDeg → X.deg ≤ (a + C * dist X (rescaled c S i D)) * c.factor i := by
  obtain ⟨b, hb, b0, le, blt⟩ := hD.isBump.exists_test_base adm
  have hB := isTestDivisor_base (K := K) hb b0
  have admB := admissible_base (K := K) hb.regular.integrable blt
  obtain ⟨C₀, -, least⟩ := exists_slopes_base (K := K) hb b0 blt
  obtain ⟨C, hC, top, large⟩ := ((exists_abs_fibreSlope_le Q d hD.1 (hB.sub hD le).1).and
    ((eventually_slopesLE_top h upper hD adm).and (eventually_ge_atTop C₀))).exists
  use C
  filter_upwards [top, upper.eventually_deg_le d0 c.factor_pos (val_rescaled h) hD (hB.sub hD le) (by simpa)
    (fun t ht x hx => neg_le_of_abs_le (hC t ht x hx)) (sub_pos.2 ((div_lt_iff₀ d0).1 lt))] with i top mid X fin
  have f0 := c.factor_pos i
  have least : SlopesGE Sub.deg ⊥ (rescaled c S i (base b)) (-(C * c.factor i)) := by
    rw [rescaled, left_base]
    exact (least (h i) _).1.mono (by rw [Pt.central_u, exp_log f0]; gcongr)
  have exact : d * (rescaled c S i (base b)).deg = exactDegree Q d (base b) * c.factor i := by
    rw [rescaled, deg_left_base (h i) Q hb b0 blt, Pt.frequency_central, exp_log f0]
  have h₁ := top.deg_inf fin le_top
  have h₂ := mid _ (fin.inf top.2) inf_le_right
  have h₃ := least.bound ((fin.inf top.2).inf least.3) bot_le inf_le_right
  rw [add_sub_cancel, hB.1.deg_sub hD.1] at h₂
  rw [dist_eq_val_add_sub]
  unfold relVal at h₁ h₂
  refine le_of_mul_le_mul_left ?_ d0
  linear_combination d * h₁ + h₂ + d * h₃ + exact +
    C * c.factor i * (val_rescaled (c := c) h i _ hB admB - val_rescaled (c := c) h i D hD adm)

theorem isCurve_limit (A : c.BundleLimit Δ E E') (hψ : ∀ δ, Δ.Lim (fun i => c.factor i • φ i δ) (ψ δ)) :
    IsCurve (V.map ψ) Q d (limitSections A S) := by
  have lim : ∀ D, IsTestDivisor D → Admissible d D → A.HasLim fun i => rescaled c S i D := fun D hD adm =>
    (A.exists_of_degGE (eventually_degGE h upper d0 hD adm (sub_one_lt _))).imp fun _ => And.left
  have best : ∀ {D}, IsTestDivisor D → Admissible d D → A.Best (fun i => rescaled c S i D) (limitSections A S D) := by
    refine fun {D} hD adm => Scales.BundleLimit.SubLim.best_of_forall_le (subLim_limitSections A h lim hD.isDivisor)
      ((eventually_degGE h upper d0 hD adm (sub_one_lt _)).mono fun _ h => h.1) fun ε pos => ?_
    obtain ⟨C, le⟩ := exists_deg_le h upper d0 hD adm (lt_add_of_pos_right _ (half_pos pos))
    use C
    filter_upwards [le, eventually_degGE h upper d0 hD adm (sub_lt_self _ (half_pos pos))] with i le ge X fin
    have := le X fin
    have := ge.2
    unfold rescaled at *
    linarith
  refine ⟨isPrecurve_limitSections A h lim hψ, fun {D} hD adm => ?_, fun {L D a} hL hD adm le => .of_forall_gt fun b lt =>
    (best hL (adm.of_add_left hD.2)).slopesLE (best (hL.add hD) adm).1 (upper hL hD adm le lt)⟩
  rw [mul_comm, ← eq_div_iff d0.ne']
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a lt => c.le_of_tendsto_div (best hD adm).4 ?_)
    (le_of_forall_lt_imp_le_of_dense fun a lt => c.ge_of_tendsto_div (best hD adm).4
      ((eventually_degGE h upper d0 hD adm lt).mono fun _ h => h.2))
  obtain ⟨C, le⟩ := exists_deg_le h upper d0 hD adm lt
  filter_upwards [le, (best hD adm).3] with i le fin
  simpa using le _ fin

end FontaineMazurTheory.Cover.Lowering
