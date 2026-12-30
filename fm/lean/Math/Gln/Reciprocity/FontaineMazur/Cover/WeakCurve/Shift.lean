import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {E' : Bundle Λ} {G : Ground Λ}
  {S' : (Pt K → ℝ) → E'.Sub} {a : ℝ → ℝ} {D D' : Pt K → ℝ} {s : ℝ}

theorem IsPrecurve.tendsto_dist_inf_base (h : IsPrecurve V d S) (ha : Weil.IsNullDivisor a) (hD : IsDivisor D) :
    Tendsto (fun u => dist (S (base a) ⊓ S (left (.central u) D)) (S (base a + left (.central u) D))) (atBot ⊔ atTop) (𝓝 0) := by
  have div : IsDivisor (base a : Pt K → ℝ) := isDivisor_base ha.nonneg ha.integrable
  have lim : Tendsto (fun u => deg (left (.central u)⁻¹ (base a) ⊓ D)) (atBot ⊔ atTop) (𝓝 (deg (0 ⊓ D))) := by
    refine tendsto_integral_filter_of_dominated_convergence D (.of_forall fun u => ((div.left _).inf hD).2.1)
      (.of_forall fun u => .of_forall fun x => (norm_of_nonneg (((div.left _).inf hD).1 x)).trans_le inf_le_right) hD.2
      (.of_forall fun x => .min ?_ tendsto_const_nhds)
    simp only [left_apply, inv_inv]
    obtain ⟨C, hC⟩ := ha.regular
    have bot : Tendsto a atBot (𝓝 0) := squeeze_zero_norm (hC.abs_le_exp (σ := 1 / 2) (by norm_num))
      (mul_zero C ▸ (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot one_half_pos)).const_mul C)
    have top : Tendsto a atTop (𝓝 0) := squeeze_zero_norm (hC.abs_le_exp (σ := -1) (by norm_num))
      (mul_zero C ▸ (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg neg_one_lt_zero)).const_mul C)
    exact (bot.comp (tendsto_atBot_add_const_right _ x.u tendsto_id)).sup
      (top.comp (tendsto_atTop_add_const_right _ x.u tendsto_id))
  rw [inf_eq_left.2 hD.1, deg_zero] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) (zero_div d ▸ lim.div_const d)
  have hD := hD.left (.central u)
  grw [le_div_iff₀' h.pos, ← deg_left (.central u), left_inf, left_left, mul_inv_cancel, left_one, ← h.map_sup div hD,
    h.dist_le_of_le (div.sup hD) (div.add hD) (sup_le (le_add_of_nonneg_right hD.1) (le_add_of_nonneg_left div.1))]
  linarith [deg_sup_add_deg_inf div.2 hD.2, div.deg_add hD]

structure IsShift (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (a : ℝ → ℝ) (e : Subquotient E' E)
    (S' : (Pt K → ℝ) → E'.Sub) : Prop where
  source : IsPrecurve V d S
  null : Weil.IsNullDivisor a
  sub_bot : e.sub ⊥ = ⊥
  sub_top : e.sub ⊤ = S (base a)
  ratio : d * e.ratio = d - Weil.deg a
  shift : e.shift = -Weil.wt a
  sub_eq : ∀ {D}, IsDivisor D → e.sub (S' D) = S (base a + D)

namespace IsShift

variable {e : Subquotient E' E} (h : IsShift V d S a e S')
include h

theorem isDivisor : IsDivisor (base a : Pt K → ℝ) := isDivisor_base h.null.nonneg h.null.integrable

theorem pos : 0 < d - Weil.deg a := h.ratio ▸ mul_pos h.source.pos e.ratio_pos

theorem val_sub (X : E'.Sub) : val (e.sub X) = e.ratio * val X := by rw [e.val_sub, h.sub_bot]; simp

theorem deg_sub {X : E'.Sub} (fin : X.FinDeg) : (e.sub X).deg = e.ratio * (X.deg - Weil.wt a * val X) := by
  rw [e.deg_sub fin, h.sub_bot, h.shift]; simp [sub_eq_add_neg]

theorem val_eq (hD : IsDivisor D) : d * val (S (base a + D)) = (d - Weil.deg a) * val (S' D) := by rw [← h.sub_eq hD, h.val_sub, ← h.ratio, mul_assoc]

theorem finDeg_iff (hD : IsDivisor D) : (S' D).FinDeg ↔ (S (base a + D)).FinDeg := by rw [← h.sub_eq hD, e.finDeg_sub]

theorem deg_eq (hD : IsDivisor D) (fin : (S' D).FinDeg) :
    d * (S (base a + D)).deg = (d - Weil.deg a) * ((S' D).deg - Weil.wt a * val (S' D)) := by rw [← h.sub_eq hD, h.deg_sub fin, ← h.ratio, mul_assoc]

theorem slopesGE_bot_iff (hD : IsDivisor D) :
    SlopesGE Bundle.Sub.deg ⊥ (S' D) s ↔ SlopesGE Bundle.Sub.deg ⊥ (S (base a + D)) (s - Weil.wt a) := by rw [e.slopesGE_iff, h.sub_bot, h.sub_eq hD, h.shift, sub_eq_add_neg]

theorem slopesLE_top_iff (hD : IsDivisor D) :
    SlopesLE Bundle.Sub.deg (S' D) ⊤ s ↔ SlopesLE Bundle.Sub.deg (S (base a + D)) (S (base a)) (s - Weil.wt a) := by rw [e.slopesLE_iff, h.sub_top, h.sub_eq hD, h.shift, sub_eq_add_neg]

theorem slopesGE_iff (hD : IsDivisor D) (hD' : IsDivisor D') : SlopesGE Bundle.Sub.deg (S' D') (S' D) s ↔
    SlopesGE Bundle.Sub.deg (S (base a + D')) (S (base a + D)) (s - Weil.wt a) := by rw [e.slopesGE_iff, h.sub_eq hD', h.sub_eq hD, h.shift, sub_eq_add_neg]

theorem slopesLE_iff (hD : IsDivisor D) (hD' : IsDivisor D') : SlopesLE Bundle.Sub.deg (S' D') (S' D) s ↔
    SlopesLE Bundle.Sub.deg (S (base a + D')) (S (base a + D)) (s - Weil.wt a) := by rw [e.slopesLE_iff, h.sub_eq hD', h.sub_eq hD, h.shift, sub_eq_add_neg]

theorem isPrecurve : IsPrecurve V (d - Weil.deg a) S' := by
  have ha : BaseCurve.IsDivisor a := ⟨h.null.nonneg, h.null.integrable⟩
  have div := h.isDivisor
  have one : E'.dim = 1 := by
    have := h.source.val_base ha.2 ha.1
    rw [← h.sub_top, h.val_sub, ← mul_assoc, h.ratio, max_eq_left h.pos.le] at this
    exact (mul_eq_left₀ h.pos.ne').1 this
  have sup {D D' : Pt K → ℝ} (hD : IsDivisor D) (hD' : IsDivisor D') : S' (D ⊔ D') = S' D ⊓ S' D' := e.sub_injective <| by
    rw [InfHomClass.map_inf, h.sub_eq hD, h.sub_eq hD', h.sub_eq (hD.sup hD'), add_sup, h.source.map_sup (div.add hD) (div.add hD')]
  have dim {D} (hD : BaseCurve.IsDivisor D) : (d - Weil.deg a) * val (S' (base D)) = max (d - Weil.deg a - Weil.deg D) 0 := by
    rw [← h.val_eq hD.base, ← base_add, h.source.isBaseCurveOf.val_eq (ha.add hD), ha.deg_add hD, sub_sub]
  have sub {L D} (hL : BaseCurve.IsDivisor L) (hD : BaseCurve.IsDivisor D) : e.sub (S' (base (L + D))) = S (base (a + L + D)) := by
    rw [h.sub_eq (hL.add hD).base, add_assoc, ← base_add]
  refine ⟨h.pos, one, (isBaseCurve_right_iff h.pos one).2 ⟨?_, dim, fun hD hD' => sup hD.base hD'.base,
    fun hp hL hD hD' hj hδ dom => ?_, fun hp hL hD hD' hδ apart => ?_, fun {D} hD h0 lt => ?_⟩, sup, fun hD hD' le => ?_,
    fun hp hj hδ hA hL hD hD' adm dom => ?_⟩
  · apply e.isNeutral <;> rw [h.sub_bot, h.sub_top, h.shift]
    exacts [h.source.slopesLE_bot_base h.null.regular ha.1, (h.source.slopesGE_null h.null).le_deg]
  · rw [← e.red_le_red (smul_nonneg hδ.le (P.nonneg _)), sub hL hD, sub hL hD']
    exact h.source.fermat_base hp (ha.add hL) hD hD' hj hδ dom
  · have := h.source.unramified_base hp (ha.add hL) hD hD' hδ apart
    rwa [← sub hL hD, ← sub hL hD', e.contact_sub (smul_nonneg hδ.le (P.nonneg _)), mul_eq_zero_iff_left e.ratio_pos.ne'] at this
  · have b := BaseCurve.IsDivisor.of_isTest hD h0
    have fin := (h.finDeg_iff b.base).2 (h.source.finDeg_base (h.null.regular.add hD.regular) (ha.add b).1)
    have := h.source.deg_base (h.null.smooth.add hD.isSmooth) (ha.add b).1 (by linarith [ha.deg_add b])
    rw [base_add, h.deg_eq b.base fin, BaseCurve.exactHeight, ha.deg_add b, Weil.wt_add h.null.regular hD.regular,
      h.null.isNull.Q_add_left hD.regular] at this
    refine ⟨fin, ?_⟩
    rw [← neg_div, div_le_iff₀ h.pos, BaseCurve.exactHeight]
    linear_combination -this - Weil.wt a * (dim b).trans (max_eq_left (sub_nonneg.2 lt.le))
  · linarith [h.val_eq hD, h.val_eq hD', div.deg_add hD, div.deg_add hD',
      h.source.val_sub_le (div.add hD) (div.add hD') (add_le_add le_rfl le)]
  · rw [← e.red_le_red (smul_nonneg hδ.le (V.above_nonneg _ hA)), h.sub_eq (hL.add hD), h.sub_eq (hL.add hD'),
      ← add_assoc, ← add_assoc]
    exact h.source.fermat hp hj hδ hA (div.add hL) hD hD' (by simpa [add_assoc] using adm.base_add ha.2) dom

theorem exists_near (hD : IsDivisor D) {Y : E.Sub} {η : ℝ} {δ : Λ} (near : dist Y (S D) ≤ η)
    (apart : dist (S (base a) ⊓ S D) (S (base a + D)) ≤ η) (hY : Y.DegGE s) (hδ : 0 ≤ δ)
    (red : (S (base a)).red δ ≤ (S D).red δ) : ∃ Y' : E'.Sub, e.ratio * dist Y' (S' D) ≤ 2 * η ∧ Y'.FinDeg ∧
      s + size δ * (relVal (S (base a)) (S (base a + D)) - 3 * η) -
        Weil.wt a * (relVal (S (base a)) (S (base a + D)) + 2 * η) ≤ e.ratio * Y'.deg := by
  have := h.source.isNeutral
  have fin := h.source.finDeg_base h.null.regular h.null.nonneg
  have eq : e.sub (e.res Y) = S (base a) ⊓ Y := by rw [e.sub_res, h.sub_bot, h.sub_top, sup_bot_eq, inf_comm]
  have close : dist (S (base a) ⊓ Y) (S (base a + D)) ≤ 2 * η := by
    grw [dist_triangle _ (S (base a) ⊓ S D), dist_inf_inf_le_add, dist_self]; linarith
  refine ⟨e.res Y, by rwa [← e.dist_sub, eq, h.sub_eq hD], e.finDeg_res hY.1, ?_⟩
  have hsize := size_nonneg hδ
  have hwt := Weil.wt_nonneg h.null.nonneg
  have len : lengthMod δ (S (base a)) Y ≤ size δ * η := by
    grw [lengthMod_triangle δ _ (S D), lengthMod_eq_zero_iff.2 red, zero_add, lengthMod_le hδ, ← near,
      dist_eq_relVal_add_relVal, ← relVal_nonneg Y, zero_add]
  have key := liouville fin hY.1 hδ
  have dg := h.deg_sub (e.finDeg_res hY.1)
  have vl := h.val_sub (e.res Y)
  rw [eq] at dg vl
  rw [contact, relVal, h.source.deg_null h.null] at key
  obtain ⟨l, r⟩ := abs_le.1 ((abs_val_sub_val_le ..).trans close)
  rw [relVal_of_ge (h.source.add_le_left h.isDivisor hD)]
  linear_combination key + len + hY.2 + Bundle.IsNeutral.deg_nonpos (fin.sup hY.1) + dg + Weil.wt a * vl +
    size δ * r + Weil.wt a * l

theorem isWeakCurve (weak : IsWeakCurve V d S) : IsWeakCurve V (d - Weil.deg a) S' := by
  have rpos := e.ratio_pos
  have dpos := weak.pos
  have ha := h.null
  have hwt := Weil.wt_nonneg ha.nonneg
  refine ⟨h.isPrecurve, fun {D} hD ε pos => ?_, fun hχ ε pos => h.isPrecurve.approx_thin_of_narrow (fun ε pos => ?_) hχ pos⟩
  · have η := half_pos (mul_pos rpos pos)
    obtain ⟨C, ev⟩ := weak.approx hD _ η
    refine ⟨(C + 1) / e.ratio, ?_⟩
    filter_upwards [ev, ((weak.tendsto_dist_inf_base ha hD.isDivisor).mono_left le_sup_right).eventually_le_const η,
      tendsto_exp_atTop.eventually_ge_atTop (Weil.wt a * (deg D / d + e.ratio * ε))] with u ⟨Y, near, hY⟩ apart large
    have div := hD.isDivisor.left (.central u)
    obtain ⟨Y', close, fin, le⟩ := h.exists_near div near apart hY le_rfl (by simp)
    refine ⟨Y', le_of_mul_le_mul_left (by linarith) rpos, fin, le_of_mul_le_mul_left (le_trans ?_ le) rpos⟩
    grw [size_zero, zero_mul, (le_div_iff₀' dpos).2 (weak.relVal_add_le h.isDivisor div), deg_left, mul_neg, ← mul_assoc,
      mul_div_cancel₀ _ rpos.ne']
    linarith
  have ratio : e.ratio = 1 - Weil.deg a * d⁻¹ := by field_simp; linarith [h.ratio]
  obtain ⟨η, hη, h₁, h₂, h₃, h₄⟩ : ∃ η > 0, 2 * η < e.ratio * ε ∧ 0 < d⁻¹ - 3 * η ∧
      exp η + η - (Weil.deg a - 2 * η) * (d⁻¹ - 3 * η) < e.ratio * (1 + ε) ∧
      η + Weil.wt a * (d⁻¹ + 2 * η) - (Weil.wt a - 2 * η) * (d⁻¹ - 3 * η) < e.ratio * ε := by
    refine Eventually.exists_gt (.and ?_ (.and ?_ (.and ?_ ?_))) <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [← ratio, rpos, pos, dpos])
  obtain ⟨θ₁, pos₁, low⟩ := exists_touches_atBot V ha.continuous ha.integrable ha.nonneg (sub_lt_self _ hη)
  obtain ⟨θ₂, pos₂, high⟩ := exists_touches_atTop V ha.continuous ha.integrable ha.nonneg (sub_lt_self _ hη)
  obtain ⟨r, hr, r₀, r₁, r₂⟩ := ((eventually_le_nhds hη).and ((eventually_le_nhds pos₁).and (eventually_le_nhds pos₂))).exists_gt
  have touch : ∀ᶠ u in atBot ⊔ atTop, ∃ θ ≥ r, ∃ δ,
      (Weil.deg a - 2 * η) * exp u + (Weil.wt a - 2 * η) ≤ size δ ∧ Touches V a u θ 0 δ := by
    refine eventually_sup.2 ⟨?_, ?_⟩
    · filter_upwards [low 0, (tendsto_exp_atBot.const_mul (Weil.deg a - 2 * η)).eventually_le_const (u := η) (by simpa)]
        with u ⟨δ, le, t⟩ small using ⟨θ₁, r₁, δ, by linarith, t⟩
    · filter_upwards [high 0, (tendsto_exp_atTop.const_mul_atTop hη).eventually_ge_atTop (Weil.wt a)]
        with u ⟨δ, le, t⟩ large using ⟨θ₂, r₂, δ, by linarith, t⟩
  refine ⟨r, hr, fun χ hχ χpos lives => ?_⟩
  obtain ⟨C, -, bound⟩ := hχ.exists_le
  have small : ∀ᶠ t : ℝ in 𝓝 0, t * C < r ∧ 2 * r * (t * C) < d - Weil.deg a := by
    refine .and ?_ ?_ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith [h.pos])
  filter_upwards [weak.approx_thin hχ _ (mul_pos χpos hη), nhdsWithin_le_nhds small, self_mem_nhdsWithin]
    with t ev ⟨t₁, t₂⟩ (ht : 0 < t)
  filter_upwards [ev, touch, (weak.tendsto_dist_inf_base ha (hχ.isDivisor.smul ht.le)).eventually_le_const
    (mul_pos ht (mul_pos χpos hη))] with u ⟨Y, near, hY⟩ ⟨θ, rθ, δ, large, touch⟩ apart
  have div := (hχ.isDivisor.smul ht.le).left (.central u)
  have top (x) : left (.central u) (t • χ) x ≤ t * C := mul_le_mul_of_nonneg_left (bound _) ht.le
  have lives' : LivesNear u r (left (.central u) (t • χ)) := by simpa using (lives.smul t).left (.central u)
  have adm : Admissible d (base a + left (.central u) (t • χ)) := by
    simpa using (lives'.admissible hr.le top t₂).base_add ha.integrable
  obtain ⟨Y', close, fin, le⟩ := h.exists_near div near apart hY touch.nonneg (by
    simpa using touch.red_le h.source .zero div (fun x => by linarith [top x]) (lives'.mono rθ)
      (adm.mono (add_le_add h.isDivisor.1 le_rfl)))
  rw [(eq_inv_mul_iff_mul_eq₀ dpos.ne').2 (weak.relVal_add_of_admissible h.isDivisor div adm), deg_left, deg_smul] at le
  have wt := hχ.isDivisor.wt_le (lives.mono r₀)
  rw [zero_add] at wt
  refine ⟨Y', le_of_mul_le_mul_left ?_ rpos, fin, le_of_mul_le_mul_left ?_ rpos⟩
  · linear_combination close + t * deg χ * h₁
  · linear_combination le + t * exp u * wt + t * deg χ * (exp u * h₃ + h₄ + mul_le_mul_of_nonneg_right large h₂.le)

end IsShift

theorem IsPrecurve.exists_isShift (h : IsPrecurve V d S) (ha : Weil.IsNullDivisor a) (lt : Weil.deg a < d) :
    ∃ (E' : Bundle Λ) (e : Subquotient E' E) (S' : (Pt K → ℝ) → E'.Sub), IsShift V d S a e S' := by
  obtain ⟨E', e, bot, top, ratio, shift⟩ := exists_subquotient bot_le .bot (h.finDeg_base ha.regular ha.nonneg)
    (div_pos (sub_pos.2 lt) h.pos) (-Weil.wt a)
  exact ⟨E', e, fun D => e.res (S (base a + D)), h, ha, bot, top, by rw [ratio, mul_div_cancel₀ _ h.pos.ne'], shift,
    fun hD => e.sub_res_of_mem (bot ▸ bot_le) (top ▸ h.add_le_left (isDivisor_base ha.nonneg ha.integrable) hD)⟩

theorem IsWeakCurveIn.exists_shift (h : IsWeakCurveIn G V d S) (ha : Weil.IsNullDivisor a) (lt : Weil.deg a < d) :
    ∃ (E' : Bundle Λ) (e : Subquotient E' E) (S' : (Pt K → ℝ) → E'.Sub),
      IsShift V d S a e S' ∧ IsWeakCurveIn G V (d - Weil.deg a) S' :=
  let ⟨E', e, S', s⟩ := h.exists_isShift ha lt
  ⟨E', e, S', s, s.isWeakCurve h.1, h.2.map e.trans⟩

end FontaineMazurTheory.Cover
