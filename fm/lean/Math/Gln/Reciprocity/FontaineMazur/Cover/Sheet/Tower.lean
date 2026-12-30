import Gln.Reciprocity.FontaineMazur.Cover.Sheet.MarkSystem
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Height
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Fermat

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {X : Scales ℕ} [X.IsFar] [law.Along X] {G : Ground Λ} {d : ℕ → ℝ} {S : ℕ → (Pt OneSheet → ℝ) → G.Sub}
  {A : ℕ → MarkSystem K X G.toBundle} {Z : ℕ → (Pt K → ℝ) → G.Sub} {L D D' : Pt K → ℝ} {ε : ℝ}

variable (V d S A) in
abbrev RepresentsAt (n : ℕ) := Represents V (d n) (A n).net G.tensor (S n) fun κ => (X.farTensor G.tensor).left ((A n).far κ)

variable (V d S A Z) in
structure Levels : Prop where
  marks : G.HasMarks V univ
  curve : ∀ n, IsWeakCurve P.line (d n) (S n)
  tendsto : Tendsto d atTop atTop
  within : ∀ ε > 0, ∀ p, ∀ᶠ n in atTop, (A n).Within V ε p
  negligible : ∀ n, IsNegligible (d n)⁻¹ (d n) (A n).net fun κ => (X.farTensor G.tensor).left ((A n).far κ)
  best : ∀ n D U η, RepresentsAt V d S A n (d n / 4) U D η → RepresentsAt V d S A n (d n / 4) (Z n D) D (η + (d n)⁻¹)

theorem eventually_oscillation (hD : IsBump D) (pos : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u x y, dist x y ≤ r →
    |left (.central u) D x - left (.central u) D y| ≤ ε := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1 hD.uniformContinuous ε pos
  filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' u x y le
  exact (h (by rw [dist_mul_left]; exact le.trans_lt hr'.2)).le

theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] 0, p r) : ∃ r > 0, p r :=
  (eventually_mem_nhdsWithin.and h).exists

namespace Levels

variable (h : Levels V d S A Z)
include h

theorem eventually_large (b : ℝ) (pos : 0 < ε) : ∀ᶠ n in atTop, b ≤ d n / 4 ∧ 0 < d n ∧ 0 ≤ (d n)⁻¹ ∧ (d n)⁻¹ ≤ ε / 20 := by
  filter_upwards [h.tendsto.eventually_ge_atTop (4 * b),
    h.tendsto.inv_tendsto_atTop.eventually_le_const (show 0 < ε / 20 by positivity)] with n h₁ h₂
  exact ⟨by linarith, (h.curve n).pos, inv_nonneg.2 (h.curve n).pos.le, h₂⟩

theorem eventually_dist_le (hD : IsDivisor D) (b : ℝ) (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ u U,
    RepresentsAt V d S A n b U (left (.central u) D) ε → d n * dist U (Z n (left (.central u) D)) ≤ 13 * ε := by
  filter_upwards [h.eventually_large b pos, h.tendsto.eventually_ge_atTop (deg D)] with n ⟨hb, hd, h0, small⟩ le u U rep
  exact (rep.dist_le (h.negligible n) (hD.left _) (by simpa) (h.best _ _ _ _ (rep.mono hb le_rfl)) h0 (by linarith)).trans
    (by linarith)

theorem exists_represents_smul (hD : IsBump D) (pos : 0 < ε) : ∃ C > 0, ∀ τ > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ Q, Weil.IsTest Q → 0 ≤ Q → C * τ ≤ d n - Weil.deg Q → ∀ᶠ u in atTop, ∃ U,
      RepresentsAt V d S A n (C * τ) U (left (.central u) (τ • D)) (ε * τ) ∧
      (U ⊓ G.tensor.left (S n (base Q))).DegGE (-(C * (d n - Weil.deg Q) * τ * exp u / d n)) := by
  obtain ⟨w, -, -, -, holds⟩ := Window.exists_holds hD one_pos
  have ho := w.order_pos
  have hw := w.width_pos
  set η := ε / (9 * (w.order * w.width)) with eqη
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, osc⟩ := exists_pos_of_eventually (eventually_oscillation hD (mul_pos hη ho))
  obtain ⟨C, jordan⟩ := exists_jordanNet (K := K) hr
  obtain ⟨rb, hrb, H⟩ := exists_pos_of_eventually (eventually_patches V X G.tensor G.tensor hr hη hw jordan 0)
  obtain ⟨Nb, marks⟩ := h.marks rb hrb
  obtain ⟨ε', hε', H⟩ := exists_pos_of_eventually (H Nb)
  obtain ⟨k, M, hM⟩ := marks ε' hε' 0
  obtain ⟨C₀, hC₀, H⟩ := H k M hM
  obtain ⟨q, hq, H⟩ := ((eventually_gt_atTop 0).and H).exists
  obtain ⟨C₁, hC₁, height⟩ := exists_degGE_sup_inf_marked P G.tensor w hq Nb.points C.points (k * w.order)
  obtain ⟨B, h₀, h₁, h₂⟩ := ((eventually_ge_atTop (C₀ * w.order)).and
    ((eventually_ge_atTop C₁).and (eventually_ge_atTop (w.order * w.width)))).exists
  refine ⟨B, hC₁.trans_le h₁, fun τ hτ => ?_⟩
  obtain ⟨εa, hεa, H⟩ := H (w.scale hτ) (τ * w.order) rfl le_rfl
  filter_upwards [h.within εa hεa 0] with n fine Q hQ hQ0 le
  obtain ⟨Γ, hΓ, patch, -⟩ := H _ fine (h.curve n) hQ hQ0 (le_trans (by nlinarith) le)
  have holds' : (w.scale hτ).Holds (τ • D) := ⟨hD.smul hτ.le, fun x => mul_le_mul_of_nonneg_left (holds.le x) hτ.le,
    fun x hx => holds.mem x (right_ne_zero_of_mul hx)⟩
  filter_upwards [patch, height τ hτ (h.curve n) hQ hQ0 (le_trans (by gcongr) le)
    (fun v β => G.tensor.right (M (v + log (τ * w.order)) β)) Γ (fun u β hβ => by
      have := (G.tensor.rightEmbedding G.dim_eq).degGE_sub (hM.degGE (u + log (τ * w.order)) trivial β hβ)
      rw [exp_add, exp_log (by positivity)] at this
      exact ⟨this.1, le_of_eq_of_le (by ring) this.2⟩) hΓ] with u patch height
  have low := height (fun γ => right ⟨0, γ⁻¹⟩ (left (.central u) (τ • D))) fun γ => ((holds'.move u).right _).mem_Icc
  refine ⟨_, (patch.represents (holds'.move u) hη.le fun x y le => ?_).mono ?_ ?_, low.1, le_trans ?_ low.2⟩
  · rw [left_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul, abs_mul, abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left (osc u x y le) hτ.le).trans (mul_left_comm ..).le
  · change τ * w.order * w.width ≤ _; nlinarith
  · change _ * (τ * w.order * w.width) ≤ _
    rw [eqη]; apply le_of_eq; field_simp; ring
  · have := (h.curve n).pos
    have : 0 ≤ d n - Weil.deg Q := le_trans (by nlinarith) le
    gcongr

theorem eventually_represents (hD : IsBump D) (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ u in atTop,
    RepresentsAt V d S A n (d n / 4) (Z n (left (.central u) D)) (left (.central u) D) ε := by
  obtain ⟨C, hC, H⟩ := h.exists_represents_smul hD (half_pos pos)
  filter_upwards [H 1 one_pos, h.eventually_large C pos] with n H ⟨hb, hd, h0, small⟩
  filter_upwards [H 0 .zero le_rfl (by simp; linarith)] with u ⟨U, rep, _⟩
  rw [one_smul, mul_one] at rep
  exact (h.best _ _ _ _ (rep.mono hb le_rfl)).mono le_rfl (by linarith)

theorem fermat {p : ℕ} {j : ℤ} {δ : ℝ} {g : K} (good : law.Good p) (hj : j ≠ 0) (hδ : 0 < δ) (hL : IsBump L) (hD : IsBump D)
    (hD' : IsBump D') (dom : Dominates (Pt.frob p g ^ j) δ D D') (pos : 0 < ε) :
    ∃ ρ > 0, ∀ B, MeasurableSet B → B ⊆ Metric.ball g ρ → ∀ᶠ n in atTop, ∀ᶠ u in atTop,
      d n * lengthMod ((δ * exp u) • V.above p B) (Z n (left (.central u) (L + D))) (Z n (left (.central u) (L + D'))) ≤
        ε * size ((δ * exp u) • V.above p B) := by
  have logp : 0 < log p := log_pos (Nat.one_lt_cast.2 good.1.one_lt)
  obtain ⟨w, k, hk, width, holds⟩ := Window.exists_holds ((hL.add hD).add hD') logp
  have holds₁ := holds.of_le (hL.add hD) (le_add_of_nonneg_right hD'.nonneg)
  have holds₂ := holds.of_le (hL.add hD') (add_le_add_left (le_add_of_nonneg_right hD.nonneg) _)
  have hn := mul_pos w.order_pos w.width_pos
  obtain ⟨ω, hω, eqω⟩ : ∃ ω > 0, ω * (w.order * w.width) = ε / 1000 := ⟨_, by positivity, div_mul_cancel₀ _ hn.ne'⟩
  obtain ⟨r, hr, osc₁, osc₂⟩ := exists_pos_of_eventually ((eventually_oscillation (hL.add hD) (mul_pos hω w.order_pos)).and
    (eventually_oscillation (hL.add hD') (mul_pos hω w.order_pos)))
  obtain ⟨C, jordan⟩ := exists_jordanNet (K := K) hr
  have card : (1 : ℝ) ≤ C.points.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, C.round_mem 1⟩)
  obtain ⟨e, he, eqe⟩ : ∃ e > 0, e * C.points.card = ε / 1000 := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨ρ, hρ, F⟩ := exists_pos_of_eventually (C.points.eventually_all.2 fun γ _ =>
    fermat_marked V G.tensor (g := g) good hj hδ width (hL.right ⟨0, γ⁻¹⟩) (hD.right ⟨0, γ⁻¹⟩) (hD'.right ⟨0, γ⁻¹⟩)
      (by simpa only [right_add] using holds.right γ⁻¹)
      (fun x hx => by simpa [mul_assoc] using dom (x * ⟨0, γ⁻¹⟩) (by simpa using hx)) he)
  refine ⟨ρ, hρ, fun B hB sub => ?_⟩
  have nonneg : ∀ u, 0 ≤ (δ * exp u) • V.above p B := fun u => smul_nonneg (by positivity) (V.above_nonneg p hB)
  have := law.isProbabilityMeasure good
  obtain zero | hm := (measureReal_nonneg (μ := law.measure p) (s := B)).eq_or_lt
  · refine .of_forall fun n => .of_forall fun u =>
      (mul_le_mul_of_nonneg_left (lengthMod_le (nonneg u) _ _) (h.curve n).pos.le).trans ?_
    simp [V.size_above p hB, ← zero]
  obtain ⟨η, hη, eqη⟩ : ∃ η > 0, η * (w.order * w.width) = e * (law.measure p).real B :=
    ⟨_, by positivity, div_mul_cancel₀ _ hn.ne'⟩
  have ηe : η * (w.order * w.width) ≤ e := eqη.trans_le (mul_le_of_le_one_right he.le measureReal_le_one)
  obtain ⟨rb, hrb, H, F⟩ := exists_pos_of_eventually ((eventually_patches V X G.tensor G.tensor hr hη w.width_pos jordan p).and
    (C.points.eventually_all.2 fun γ hγ => F γ hγ B hB sub))
  obtain ⟨Nb, marks⟩ := h.marks rb hrb
  obtain ⟨ε', hε', H, F⟩ := exists_pos_of_eventually ((H Nb).and (C.points.eventually_all.2 fun γ hγ => F γ hγ Nb))
  obtain ⟨s, M, hM⟩ := marks ε' hε' p
  obtain ⟨C₀, -, H⟩ := H s M hM
  obtain ⟨q, hq, H⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop' hk).eventually H)).exists
  obtain ⟨θ, deep, F⟩ := ((eventually_ge_atTop w.order).and (C.points.eventually_all.2 fun γ hγ =>
    F γ hγ s _ (hM.map_sub (G.tensor.rightEmbedding G.dim_eq)) q hq)).exists
  obtain ⟨εa, hεa, H⟩ := H w θ rfl deep
  have err : 0 < (η + 8 * ω) * (w.order * w.width) := by positivity
  filter_upwards [h.within εa hεa p, h.tendsto.eventually_ge_atTop (C₀ * θ), h.tendsto.eventually_gt_atTop (w.order * w.width),
    h.eventually_dist_le (hL.add hD).isDivisor (w.order * w.width) err,
    h.eventually_dist_le (hL.add hD').isDivisor (w.order * w.width) err] with n fine large lt near₁ near₂
  have hd := (h.curve n).pos
  obtain ⟨Γ, -, patch, span⟩ := H _ fine (h.curve n) .zero le_rfl (by simpa)
  filter_upwards [patch, span rfl good δ hδ] with u patch span
  have h₁ := near₁ u _ (patch.represents (holds₁.move u) hω.le (osc₁ u))
  have h₂ := near₂ u _ (patch.represents (holds₂.move u) hω.le (osc₂ u))
  set R := G.tensor.left (S n (base (w.move u).cap))
  let Y (D : Pt K → ℝ) (γ : K) := (w.move u).marked (k * q) (S n) G.tensor Nb.points
    (fun v β => G.tensor.right (M (v + log θ) β)) (right ⟨0, γ⁻¹⟩ (left (.central u) D))
  have main := lengthMod_sup_inf_le (R := R) (B := Y (L + D)) (B' := Y (L + D')) (η := e / d n) (nonneg u) (by positivity)
    (fun _ _ => le_sup_right) (fun _ _ => le_sup_left) (fun _ _ => le_sup_left)
    ((span.of_depth_le (nonneg u) (smul_le_smul_of_nonneg_left (V.above_le p hB) (by positivity))).mono
      (by rw [eqη, size_smul, V.size_above p hB]; apply le_of_eq; ring))
    (le_of_mul_le_mul_left (patch.dims.trans (by
      rw [mul_add, mul_div_cancel₀ _ hd.ne', G.dim_eq]; exact add_le_add le_rfl ηe)) hd)
    (fun γ _ => (le_div_iff₀' hd).2 ((patch.split ((holds₂.move u).right _)).trans ηe))
    fun γ hγ => by
      rw [div_mul_eq_mul_div, le_div_iff₀' hd]
      simpa only [Y, right_left, right_add, Tensor.rightEmbedding_sub] using F γ hγ _ _ (h.curve n) lt u
  have key : ∀ {U U' Z Z' : G.Sub} {a : ℝ}, d n * dist U Z ≤ a → d n * dist U' Z' ≤ a →
      d n * lengthMod ((δ * exp u) • V.above p B) Z Z' ≤
        d n * lengthMod ((δ * exp u) • V.above p B) U U' + 2 * a * size ((δ * exp u) • V.above p B) := by
    intro U U' Z Z' a h₁ h₂
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 (abs_lengthMod_sub_le (nonneg u) U U' Z Z')).1 hd.le,
      mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (size_nonneg (nonneg u))]
  refine (key h₁ h₂).trans ((add_le_add_left (mul_le_mul_of_nonneg_left main hd.le) _).trans ?_)
  rw [← mul_assoc, mul_left_comm, mul_div_cancel₀ _ hd.ne', ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [le_mul_of_one_le_right he.le card]) (size_nonneg (nonneg u))

theorem isTower (one : ∀ n, 1 ≤ d n) : IsTower V d (fun n D => G.tensor.left (S n D)) Z where
  isWeakCurve n := (h.curve n).tensorLeft G.tensor
  one_le := one
  tendsto := h.tendsto
  map_sup {D D'} hD hD' ε pos := by
    have hε : 0 < ε / 20 := by positivity
    filter_upwards [h.eventually_represents hD hε, h.eventually_represents hD' hε, h.eventually_represents (hD.sup hD') hε,
      h.eventually_large (deg D) hε, h.tendsto.eventually_ge_atTop (deg (D ⊔ D'))] with n h₁ h₂ h₃ ⟨hb, hd, h0, small⟩ le
    filter_upwards [h₁, h₂, h₃] with u h₁ h₂ h₃
    exact (h₃.dist_le (h.negligible n) ((hD.sup hD').left _).isDivisor (by simpa) (h₁.inf h₂ (h.negligible n)
      (hD.left _).isDivisor (by simp; linarith) (hD'.left _).isDivisor h0 (by linarith)) h0 (by linarith)).trans (by linarith)
  val_eq {D} hD ε pos := by
    filter_upwards [h.eventually_represents hD (half_pos (half_pos pos)), h.eventually_large (deg D) pos]
      with n rep ⟨hb, hd, h0, small⟩
    filter_upwards [rep] with u rep
    have := rep.abs_val_le (h.negligible n) (hD.left _).isDivisor (by simp; linarith) h0
    rw [deg_left] at this
    linarith
  map_base {c} hc ε pos := by
    have hε : 0 < ε / 13 := by positivity
    have int : Integrable c := (Pt.measurePreserving_u.integrable_comp
      (hc.continuous.comp Pt.continuous_central).aestronglyMeasurable).1 hc.integrable
    filter_upwards [h.eventually_dist_le hc.isDivisor (Weil.deg c) hε, h.tendsto.eventually_gt_atTop (Weil.deg c)] with n near lt
    refine .of_forall fun u => ?_
    rw [dist_comm]
    refine (near u _ ?_).trans (by linarith)
    rw [left_base]
    exact (represents_base (c := translate u c) ⟨h.curve n, fun v => hc.nonneg (.central (v - u)), int.comp_sub_right u,
      by simpa⟩).mono (by simp) hε.le
  fermat good hj hδ hL hD hD' dom _ pos := h.fermat good hj hδ hL hD hD' dom pos
  height {χ} hχ ε pos := by
    have hε : 0 < ε / 13 := by positivity
    obtain ⟨C, hC, H⟩ := h.exists_represents_smul hχ hε
    refine ⟨C, hC, fun τ hτ e le => ?_⟩
    filter_upwards [H τ hτ, h.eventually_dist_le (hχ.smul hτ.le).isDivisor (C * τ) (mul_pos hε hτ)] with n H near Q hQ hQ0 eq
    filter_upwards [H Q hQ hQ0 (by linarith)] with u ⟨U, rep, low⟩
    rw [eq, sub_sub_cancel] at low
    refine ⟨_, inf_le_right, (mul_le_mul_of_nonneg_left (dist_inf_inf_le_add ..) (h.curve n).pos.le).trans ?_, low⟩
    rw [dist_self, add_zero]
    linarith [near u U rep]

end Levels

theorem exists_tower (base : G.HasBaseCurve P) (marks : G.HasMarks V univ) :
    ∃ (d : ℕ → ℝ) (S : ℕ → (Pt OneSheet → ℝ) → G.Sub) (Z : ℕ → (Pt K → ℝ) → G.Sub), IsTower V d S Z := by
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨d, one, top⟩ : ∃ d : ℕ → ℝ, (∀ n, 1 ≤ d n) ∧ Tendsto d atTop atTop :=
    ⟨fun n => n + 1, by simp, tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop⟩
  have pos := fun n => one_pos.trans_le (one n)
  choose S hS using fun n => base.exists_line (pos n)
  choose A hA using fun n => exists_markSystem X marks (ε := (d n)⁻¹ / (2 * d n + 1)) (by have := pos n; positivity) n
  choose Z hZ using fun n => exists_best V (d n) (d n / 4) (A n).net G.tensor (S n)
    (fun κ => (X.farTensor G.tensor).left ((A n).far κ)) (inv_pos.2 (pos n))
  refine ⟨d, _, Z, Levels.isTower (A := A) ⟨marks, hS, top, fun ε hε p => ?_, fun n => (hA n).isNegligible _ ?_, hZ⟩ one⟩
  · filter_upwards [top.inv_tendsto_atTop.eventually_le_const hε, eventually_ge_atTop p] with n small le
    exact (hA n).mono ((div_le_self (inv_pos.2 (pos n)).le (by linarith [pos n])).trans small) le
  · have := pos n
    apply le_of_eq; field_simp

end FontaineMazurTheory.Cover.Sheet
