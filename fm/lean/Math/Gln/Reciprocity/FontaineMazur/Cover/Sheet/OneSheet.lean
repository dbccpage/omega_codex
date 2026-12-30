import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Primes.Main
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation
import Gln.Reciprocity.FontaineMazur.BaseCurve.ExactHeights
import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

def OneSheet : Type := Unit

instance : Group OneSheet := inferInstanceAs (Group Unit)

instance : Unique OneSheet := inferInstanceAs (Unique Unit)

instance : SheetGroup OneSheet := .ofFinite _

private def onLine (D : Pt OneSheet → ℝ) (u : ℝ) : ℝ := D ⟨u, 1⟩

private theorem base_onLine (D : Pt OneSheet → ℝ) : base (onLine D) = D :=
  funext fun _ => congrArg D (Pt.ext rfl (Subsingleton.elim _ _))

private theorem deg_onLine (D : Pt OneSheet → ℝ) : Weil.deg (onLine D) = deg D := by
  rw [← deg_base (K := OneSheet), base_onLine]

private theorem isDivisor_onLine {D : Pt OneSheet → ℝ} (h : IsDivisor D) : BaseCurve.IsDivisor (onLine D) :=
  ⟨fun _ => h.nonneg _, (Pt.integrable_iff.1 h.integrable).prod_left_ae.exists.choose_spec⟩

def lineMeasure (p : ℕ) : Measure OneSheet := if p.Prime then volume else 0

theorem tendsto_frobeniusSum_line {D : Pt OneSheet → ℝ} (cont : Continuous D) (cpt : HasCompactSupport D) :
    Tendsto (fun u => frobeniusSum lineMeasure D (.central u)) atTop (𝓝 (deg D)) := by
  have := Primes.hasDensity_one.tendsto_primeSum (D := onLine D) (cont.comp Pt.continuous_central)
    (.intro (cpt.isCompact.image Pt.continuous_u) fun u h => not_not.1 fun ne => h ⟨⟨u, 1⟩, subset_tsupport D ne, rfl⟩)
  rw [one_mul, deg_onLine] at this
  refine this.congr fun u => tsum_congr fun p => ?_
  conv_rhs => rw [← base_onLine D]
  by_cases h : p.Prime <;> simp [lineMeasure, h, neg_add_eq_sub]

def lineLaw : FrobeniusLaw OneSheet where
  bad := ∅
  measure := lineMeasure
  measure_univ p := by by_cases h : p.Prime <;> simp [lineMeasure, h]
  equidistributed := ⟨Nat.cast, tendsto_natCast_atTop_atTop, fun _ a b =>
    (tendsto_frobeniusSum_line a b).comp tendsto_natCast_atTop_atTop⟩

instance (X : Scales ℕ) [h : X.IsFar] : lineLaw.Along X :=
  ⟨fun _ a b => (tendsto_frobeniusSum_line a b).comp (tendsto_log_atTop.comp h.tendsto)⟩

variable {Λ : DepthSpace} {P : PrimeDepths Λ}

theorem nonempty_places_line (P : PrimeDepths Λ) : Nonempty (Places P lineLaw) := by
  refine ⟨fun p => ⟨fun f => f 1 • P p, fun _ _ => add_smul .., fun _ _ _ => mul_smul ..,
    fun _ _ => Depth.min_smul (P.nonneg p) .., fun {f} _ => ?_⟩, fun _ => one_smul ..⟩
  obtain ⟨a, rfl⟩ : ∃ a, f = fun _ => a := ⟨f 1, rfl⟩
  rw [FrobeniusLaw.integral_weighted]
  by_cases h : p.Prime
  · simp [lineLaw, lineMeasure, h, P.size_eq h, mul_comm]
  · simp [lineLaw, lineMeasure, h, P.eq_zero h]

def _root_.FontaineMazurTheory.PrimeDepths.line (P : PrimeDepths Λ) : Places P lineLaw := (nonempty_places_line P).some

theorem farDepth_line {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} (V : Places P law) (X : Scales ℕ)
    [X.IsFar] [law.Along X] {c : ℝ → ℝ} (hc : Integrable c) : X.farDepth P.line (base c) = X.farDepth V (base c) := by
  have same {c : ℝ → ℝ} (cont : Continuous c) (cpt : HasCompactSupport c) :
      X.farDepth P.line (base c) = X.farDepth V (base c) := by
    refine ((X.lim_farDepth P.line (continuous_base cont) (hasCompactSupport_base cpt)).congr ?_).unique
      (X.lim_farDepth V (continuous_base cont) (hasCompactSupport_base cpt))
    obtain ⟨R, hR⟩ := cpt.isCompact.bddAbove
    filter_upwards [law.bad.eventually_all.2 fun p _ => X.tendsto_log_factor.eventually_gt_atTop (R + log p)] with n far
    refine finsum_congr fun p => ?_
    simp only [Pt.freq, base_apply, Pt.mul_u, Pt.inv_u, Pt.frob_u, Pt.central_u]
    by_cases prime : p.Prime
    · rw [P.line.chart_const ⟨prime, Finset.notMem_empty p⟩]
      by_cases bad : p ∈ law.bad
      · rw [V.chart_of_not_good fun h => h.2 bad, image_eq_zero_of_notMem_tsupport (f := c)
          fun h => by linarith [hR h, far p bad], mul_zero, zero_smul]
      · rw [V.chart_const ⟨prime, bad⟩]
    · rw [V.chart_of_not_good fun h => prime h.1, P.line.chart_of_not_good fun h => prime h.1]
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨g, cpt, near, cont, hg⟩ := hc.exists_hasCompactSupport_integral_sub_le (half_pos pos)
  have h₁ := ((X.norm_farDepth_sub P.line (integrable_base hc) (integrable_base hg)).trans
    (deg_base (K := OneSheet) |c - g|)).trans_le near
  have h₂ := ((X.norm_farDepth_sub V (integrable_base hc) (integrable_base hg)).trans
    (deg_base (K := K) |c - g|)).trans_le near
  rw [← dist_eq_norm] at h₁ h₂
  rw [same cont cpt] at h₁
  exact (dist_triangle_right ..).trans ((add_le_add h₁ h₂).trans (add_halves ε).le)

section

open MetricLattice

variable {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub}

private theorem isPrecurve_onLine (h : IsBaseCurve P S) (one : E.dim = 1) : IsPrecurve P.line 1 fun D => S (onLine D) where
  pos := one_pos
  dim_eq := one
  isBaseCurve := by simp only [log_one, Pt.central_zero, right_one]; exact h
  map_sup a b := h.map_sup (isDivisor_onLine a) (isDivisor_onLine b)
  val_sub_le a b le := by
    have := a.deg_mono b le
    rw [h.val_eq (isDivisor_onLine a), h.val_eq (isDivisor_onLine b), deg_onLine, deg_onLine]
    grind
  fermat {p j δ A L D D'} good hj pos hA hL hD hD' _ dom := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · have : P.line.above p ∅ = 0 := by simpa [Places.above] using P.line.chart_const good 0
      simp [this]
    refine Bundle.Sub.red_le_of_depth_le (h.fermat good.1 (isDivisor_onLine hL) (isDivisor_onLine hD)
      (isDivisor_onLine hD') hj pos fun u hu => ?_) (smul_le_smul_of_nonneg_left (P.line.above_le p hA) pos.le)
    have := dom g hg ⟨u, 1⟩ hu
    rwa [show Pt.frob p g ^ j * ⟨u, 1⟩ = ⟨u + j * log p, 1⟩ from Pt.ext (by simp [add_comm]) (Subsingleton.elim _ _)] at this

private theorem isWeakCurve_onLine (h : IsBaseCurve P S) (one : E.dim = 1) : IsWeakCurve P.line 1 fun D => S (onLine D) := by
  have pre := isPrecurve_onLine h one
  have height {c : ℝ → ℝ} (reg : Weil.Regular c) (h0 : 0 ≤ c) : (S c).DegGE (-(Weil.wt c + Weil.Q c)) := by
    rcases le_total (Weil.deg c) E.dim with le | ge
    · refine (h.degGE reg h0 le).mono ?_
      rw [BaseCurve.exactHeight, one]
      linarith [mul_nonneg (Weil.deg_nonneg h0) (Weil.wt_nonneg h0)]
    · rw [h.eq_bot (.of_regular reg h0) ge]
      exact Bundle.Sub.DegGE.bot.mono (by linarith [Weil.wt_nonneg h0, Weil.Q_nonneg c])
  have key {χ : Pt OneSheet → ℝ} (hχ : IsBump χ) {ε : ℝ} (pos : 0 < ε) : ∃ C, ∀ t > (0 : ℝ), ∀ u, ∃ Y : E.Sub,
      dist Y (S (onLine (left (.central u) (t • χ)))) ≤ t * ε ∧ Y.DegGE (-(t * exp u * (wt χ + t * C))) := by
    obtain ⟨D, hD, le, -, near, -⟩ := hχ.exists_test_below pos
    have bump : IsBump D := hD.isBump
    have weight : Weil.wt (onLine D) ≤ wt χ := by
      rw [← wt_base (K := OneSheet), base_onLine]
      exact integral_mono bump.integrable_wt hχ.integrable_wt fun x => mul_le_mul_of_nonneg_left (le x) x.frequency_pos₂.le
    refine ⟨Weil.Q (onLine D), fun t ht u => ⟨S (onLine (left (.central u) (t • D))), ?_, ?_⟩⟩
    · have := pre.dist_le_of_le ((bump.smul ht.le).left (.central u)).isDivisor ((hχ.smul ht.le).left _).isDivisor
        (left_mono _ (smul_le_smul_of_nonneg_left le ht.le))
      simp only [deg_left, deg_smul] at this
      nlinarith
    · have eq : onLine (left (.central u) (t • D)) = translate u (t • onLine D) := by
        rw [← base_onLine D, ← base_smul, left_base]; rfl
      have reg : Weil.Regular (onLine D) := (hD.toIsTest.sheet 1).regular
      rw [eq]
      refine (height ((reg.smul t).translate u) fun _ => mul_nonneg ht.le (hD.nonneg _)).mono ?_
      rw [Weil.wt_translate, Weil.wt_smul, Weil.Q_translate, Weil.Q_smul]
      linarith [mul_le_mul_of_nonneg_left weight (show 0 ≤ t * exp u by positivity)]
  refine ⟨pre, fun {χ} hχ ε pos => ?_, fun {χ} hχ ε pos => ?_⟩ <;> obtain ⟨C, hC⟩ := key hχ pos
  · exact ⟨wt χ + C, .of_forall fun u => by simpa only [one_smul, one_mul, mul_comm (exp u)] using hC 1 one_pos u⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).eventually_le_const pos)] with t (ht : 0 < t) (small : t * C ≤ ε)
  refine .of_forall fun u => (hC t ht u).imp fun Y hY => ⟨hY.1, hY.2.mono ?_⟩
  linarith [mul_le_mul_of_nonneg_left small (show 0 ≤ t * exp u by positivity), mul_pos ht pos]

end

theorem _root_.FontaineMazurTheory.Ground.HasBaseCurve.exists_line {G : Ground Λ} (h : G.HasBaseCurve P) {d : ℝ} (pos : 0 < d) :
    ∃ S : (Pt OneSheet → ℝ) → G.Sub, IsWeakCurve P.line d S :=
  let ⟨_, h⟩ := h
  (isWeakCurve_onLine h G.dim_eq).exists_degree pos

end FontaineMazurTheory.Cover
