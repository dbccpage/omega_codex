import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Basic
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Product
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {W T : Bundle Λ} {G : Ground Λ}
  {D χ : Pt K → ℝ} {d' ε : ℝ}

theorem IsPrecurve.rightTranslate (h : IsPrecurve V d S) (k : Pt K) :
    IsPrecurve V (k.freq * d) fun D => S (right k⁻¹ D) := by
  have pos := h.pos
  refine ⟨by positivity, h.dim_eq, ?_, fun hD hD' => ?_, fun hD hD' le => ?_, fun hp hj hδ hA hL hD hD' adm dom => ?_⟩
  · convert h.isBaseCurve using 3
    ext x
    simp [Pt.freq, log_mul (exp_ne_zero _) pos.ne']
    rw [← mul_assoc, ← exp_add, neg_add_cancel_left]
  · rw [right_sup, h.map_sup (hD.right _) (hD'.right _)]
  · rw [mul_assoc, ← le_inv_mul_iff₀ k.frequency_pos₂]
    simpa [mul_sub] using h.val_sub_le (hD.right k⁻¹) (hD'.right k⁻¹) (right_mono _ le)
  · rw [right_add, right_add]
    exact h.fermat hp hj hδ hA (hL.right _) (hD.right _) (hD'.right _)
      (by simpa [right_add, k.frequency_pos₂.ne'] using adm.right k⁻¹) fun g hg => (dom g hg).right _

theorem IsPrecurve.map (h : IsPrecurve V d S) (e : Embedding E T) : IsPrecurve V d fun D => e.sub (S D) := by
  have := h.isNeutral
  have one := e.dim_eq.trans h.dim_eq
  have b := h.isBaseCurveOf
  have red {δ} {X Y : E.Sub} (le : X.red δ ≤ Y.red δ) : (e.sub X).red δ ≤ (e.sub Y).red δ := by
    simpa only [e.red_sub] using OrderHomClass.mono e.lat le
  have neutral : T.IsNeutral := ⟨by simpa using e.deg_sub .top, fun hX => by
    simpa using ((e.slopesLE_iff Bundle.Sub.deg).2 (.of_neutral .top)).bound hX (by simp) (by simp)⟩
  exact ⟨h.pos, one, (isBaseCurve_right_iff (S := fun D => e.sub (S D)) h.pos one).2
    ⟨neutral, by simpa using @b.val_eq, fun hD hD' => by rw [b.map_sup hD hD', InfHomClass.map_inf],
      fun hp hL hD hD' hj hδ dom => red (b.fermat hp hL hD hD' hj hδ dom), by simpa using @b.unramified,
      fun hD h0 lt => e.degGE_sub (b.degGE hD h0 lt)⟩,
    fun hD hD' => by rw [h.map_sup hD hD', InfHomClass.map_inf], by simpa using @h.val_sub_le,
    fun hp hj hδ hA hL hD hD' adm dom => red (h.fermat hp hj hδ hA hL hD hD' adm dom)⟩

theorem IsBump.exists_cut (hχ : IsBump χ) (b : ℝ) (pos : 0 < ε) : ∃ χ₁ χ₂, IsBump χ₁ ∧ IsBump χ₂ ∧ χ₁ + χ₂ ≤ χ ∧
    (∀ x, χ₁ x ≠ 0 → χ x ≠ 0 ∧ x.u < b) ∧ (∀ x, χ₂ x ≠ 0 → χ x ≠ 0 ∧ b < x.u) ∧ ∫ x, |(χ₁ ⊔ χ₂) x - χ x| ≤ ε := by
  obtain ⟨C, hC, le⟩ := hχ.exists_le
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt pos (2 * C)
  have h0 := hχ.apply_nonneg
  have bump {f : Pt K → ℝ} (hf : Continuous f) : IsBump fun x => min (χ x) (max (f x) 0) :=
    hχ.of_le (hχ.continuous.min (by fun_prop)) (fun x => le_min (h0 x) (le_max_right _ _)) fun _ => min_le_left _ _
  obtain ⟨f, hf, spec⟩ : ∃ f : Pt K → ℝ, Continuous f ∧ ∀ x, r * f x = C * (x.u - b) :=
    ⟨fun x => C * (x.u - b) / r, by fun_prop, fun x => by field_simp⟩
  refine ⟨_, _, bump hf.fun_neg, bump hf, fun x => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := h0 x
    simp only [Pi.add_apply]; grind
  · obtain ⟨ne, lt⟩ : χ x ≠ 0 ∧ f x < 0 := by have := h0 x; grind
    exact ⟨ne, by nlinarith [spec x]⟩
  · obtain ⟨ne, lt⟩ : χ x ≠ 0 ∧ 0 < f x := by have := h0 x; grind
    exact ⟨ne, by nlinarith [spec x]⟩
  refine ((LivesNear.admissible (u := b) (fun x hx => ?_) hr.le (a := C) (fun x => ?_) (by linarith)).deg_lt
    (((bump hf.fun_neg).sup (bump hf)).integrable.sub hχ.integrable).abs).le
  all_goals have := h0 x; have := le x
  · obtain ⟨_, _⟩ : -C ≤ f x ∧ f x ≤ C := by simp only [Pi.sub_apply, Pi.sup_apply] at hx; grind
    exact abs_le.2 ⟨by nlinarith [spec x], by nlinarith [spec x]⟩
  · simp only [Pi.sub_apply, Pi.sup_apply]; grind

theorem exists_sheets_near (hD : IsDivisor D) (pos : 0 < ε) :
    ∃ s : Finset K, ∀ κ, ∃ κ' ∈ s, ∫ x, |left ⟨0, κ'⟩ D x - left ⟨0, κ⟩ D x| ≤ ε := by
  obtain ⟨r, hr, near⟩ := exists_integral_left_le hD.2 pos
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover _ fun κ : K => Metric.closedBall_mem_nhds κ hr
  refine ⟨s, fun κ => ?_⟩
  obtain ⟨κ', mem, le⟩ := mem_iUnion₂.1 (hs.ge (mem_univ κ))
  exact ⟨κ', mem, near _ _ (by simpa [Pt.dist_eq, dist_comm] using le)⟩

theorem IsPrecurve.approx_thin_of_narrow (h : IsPrecurve V d S)
    (narrow : ∀ ε > 0, ∃ r > 0, ∀ χ, IsBump χ → 0 < deg χ → LivesNear 0 r χ → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u in atBot ⊔ atTop,
      ∃ Y : E.Sub, dist Y (S (left (.central u) (t • χ))) ≤ t * deg χ * ε ∧
        Y.DegGE (-(t * deg χ * (exp u * (1 + ε) + ε)))) (hχ : IsBump χ) (pos : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u in atBot ⊔ atTop, ∃ Y : E.Sub, dist Y (S (left (.central u) (t • χ))) ≤ t * ε ∧
      Y.DegGE (-(t * (exp u * (wt χ + ε) + ε))) := by
  have := h.isNeutral
  obtain ⟨e, he, h₁, h₂⟩ : ∃ e > 0, deg χ * e + e < ε ∧ exp e * wt χ * (1 + e) < wt χ + ε :=
    Eventually.exists_gt <| .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  obtain ⟨r₀, hr₀, narrow⟩ := narrow e he
  obtain ⟨r, hr, r₁, r₂⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ e := ⟨_, lt_min hr₀ he, min_le_left _ _, min_le_right _ _⟩
  let Good (χ : Pt K → ℝ) (η : ℝ) := ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u in atBot ⊔ atTop, ∃ Y : E.Sub,
    dist Y (S (left (.central u) (t • χ))) ≤ t * (deg χ * e + η) ∧
      Y.DegGE (-(t * (exp u * (exp e * wt χ * (1 + e)) + deg χ * e)))
  have one {χ : Pt K → ℝ} (hχ : IsBump χ) (b) (near : LivesNear b r χ) {η} (hη : 0 ≤ η) : Good χ η := by
    obtain rfl | ne := eq_or_ne χ 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact .of_forall fun u => ⟨⊤, by simpa [h.map_zero, ht], by simpa using .top⟩
    have shift : Tendsto (· + b) (atBot ⊔ atTop) (atBot ⊔ atTop) :=
      (tendsto_atBot_add_const_right _ b tendsto_id).sup_sup (tendsto_atTop_add_const_right _ b tendsto_id)
    filter_upwards [narrow _ (hχ.left (.central (-b))) (by simpa using hχ.deg_pos (Function.ne_iff.1 ne).choose_spec)
      (by simpa using (near.mono r₁).left (.central (-b))), self_mem_nhdsWithin] with t ev (ht : 0 < t)
    filter_upwards [shift.eventually ev] with u ⟨Y, close, hY⟩
    rw [← left_smul, left_left, ← Pt.central_add, add_neg_cancel_right, deg_left] at close
    refine ⟨Y, by nlinarith, hY.mono ?_⟩
    grw [← hχ.isDivisor.le_wt (near.mono r₂), deg_left, exp_add, exp_sub]
    exact le_of_eq (by field_simp)
  have all (a : ℝ) (n : ℕ) : ∀ χ, IsBump χ → (∀ x, χ x ≠ 0 → x.u ∈ Icc a (a + n * r)) → ∀ η > 0, Good χ η := by
    induction n with
    | zero => exact fun χ hχ mem η hη => one hχ a (fun x hx => by have := mem x hx; grind) hη.le
    | succ n ih =>
      intro χ hχ mem η hη
      obtain ⟨χ₁, χ₂, b₁, b₂, le, m₁, m₂, near⟩ := hχ.exists_cut (a + n * r) (mul_pos h.pos (half_pos hη))
      have degs := (b₁.deg_add b₂).ge.trans ((b₁.add b₂).isDivisor.deg_mono hχ.isDivisor le)
      have wts : wt χ₁ + wt χ₂ ≤ wt χ := (b₁.wt_add b₂).ge.trans <|
        integral_mono (b₁.add b₂).integrable_wt hχ.integrable_wt fun x => mul_le_mul_of_nonneg_left (le x) x.frequency_pos₂.le
      have lives : LivesNear (a + n * r) r χ₂ := fun x hx => by
        have lt := (m₂ x hx).2
        have le := (mem x (m₂ x hx).1).2
        push_cast at le
        exact abs_le.2 ⟨by linarith only [lt, hr], by linarith only [le]⟩
      filter_upwards [ih χ₁ b₁ (fun x hx => ⟨(mem x (m₁ x hx).1).1, (m₁ x hx).2.le⟩) _ (half_pos hη),
        one b₂ (a + n * r) lives le_rfl,
        self_mem_nhdsWithin] with t e₁ e₂ (ht : 0 < t)
      filter_upwards [e₁, e₂] with u ⟨Y₁, d₁, g₁⟩ ⟨Y₂, d₂, g₂⟩
      refine ⟨Y₁ ⊓ Y₂, ?_, (g₁.inf g₂).mono (by grw [← degs, ← wts]; linarith)⟩
      have near := h.dist_left_smul_le (b₁.sup b₂).isDivisor hχ.isDivisor near ht.le (.central u)
      rw [show t • (χ₁ ⊔ χ₂) = t • χ₁ ⊔ t • χ₂ from funext fun _ => mul_max_of_nonneg _ _ ht.le, left_sup,
        h.map_sup ((b₁.isDivisor.smul ht.le).left _) ((b₂.isDivisor.smul ht.le).left _)] at near
      refine ((dist_triangle ..).trans (add_le_add (dist_inf_inf_le_add ..) near)).trans ?_
      grw [← degs]; linarith
  obtain ⟨R, -, near⟩ := hχ.exists_livesNear
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R / r)
  rw [div_le_iff₀ hr] at hn
  filter_upwards [all (-R) n χ hχ (fun x hx => by have := near x hx; grind) e he, self_mem_nhdsWithin]
    with t ev (ht : 0 < t)
  filter_upwards [ev] with u ⟨Y, close, hY⟩
  exact ⟨Y, by grw [close, h₁], hY.mono (by gcongr; linarith)⟩

namespace IsWeakCurve

variable (h : IsWeakCurve V d S)
include h

theorem approx_left (hD : IsDivisor D) (pos : 0 < ε) : ∃ C > 0, ∀ᶠ u in atTop, ∀ κ,
    ∃ Y : E.Sub, dist Y (S (left ⟨u, κ⟩ D)) ≤ ε ∧ Y.DegGE (-(C * exp u)) := by
  have move {D D' : Pt K → ℝ} {ε} (hD : IsDivisor D) (hD' : IsDivisor D') (near : ∫ x, |D x - D' x| ≤ d * (ε / 2)) {x Y}
      (le : dist Y (S (left x D)) ≤ ε / 2) : dist Y (S (left x D')) ≤ ε :=
    (dist_triangle ..).trans ((add_le_add le (h.dist_left_le hD hD' near x)).trans_eq (add_halves ε))
  have one (κ : K) : ∀ᶠ C in atTop, ∀ᶠ u in atTop,
      ∃ Y : E.Sub, dist Y (S (left (.central u) (left ⟨0, κ⟩ D))) ≤ ε / 2 ∧ Y.DegGE (-(C * exp u)) := by
    obtain ⟨D', hD', near⟩ := (hD.left ⟨0, κ⟩).exists_test_near (mul_pos h.pos (half_pos (half_pos pos)))
    obtain ⟨C, ev⟩ := h.approx hD'.isBump _ (half_pos (half_pos pos))
    filter_upwards [eventually_ge_atTop C] with C' le
    filter_upwards [ev] with u ⟨Y, close, hY⟩
    exact ⟨Y, move hD'.isDivisor (hD.left _) (by simpa only [abs_sub_comm] using near) close, hY.mono (by gcongr)⟩
  obtain ⟨s, net⟩ := exists_sheets_near hD (mul_pos h.pos (half_pos pos))
  obtain ⟨C, hC, ev⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun κ _ => one κ)).exists
  refine ⟨C, hC, (s.eventually_all.2 ev).mono fun u all κ => ?_⟩
  obtain ⟨κ', mem, near⟩ := net κ
  rw [← Pt.central_mul_sheet ⟨u, κ⟩, ← left_left]
  exact (all κ' mem).imp fun Y => .imp_left (move (hD.left _) (hD.left _) near)

theorem approx_thin_left (hχ : IsBump χ) (pos : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u in atBot ⊔ atTop, ∀ κ,
    ∃ Y : E.Sub, dist Y (S (left ⟨u, κ⟩ (t • χ))) ≤ t * ε ∧ Y.DegGE (-(t * (exp u * (wt χ + ε) + ε))) := by
  obtain ⟨s, net⟩ := exists_sheets_near hχ.isDivisor (mul_pos h.pos (half_pos pos))
  filter_upwards [s.eventually_all.2 fun κ _ => h.approx_thin (hχ.left ⟨0, κ⟩) _ (half_pos pos), self_mem_nhdsWithin]
    with t ev (ht : 0 < t)
  filter_upwards [s.eventually_all.2 ev] with u all κ
  obtain ⟨κ', mem, near⟩ := net κ
  obtain ⟨Y, close, hY⟩ := all κ' mem
  rw [← Pt.central_mul_sheet ⟨u, κ⟩, ← left_left, left_smul]
  have near := h.dist_left_smul_le (hχ.isDivisor.left _) (hχ.isDivisor.left _) near ht.le (.central u)
  exact ⟨Y, (dist_triangle ..).trans ((add_le_add close near).trans_eq (by ring)), hY.mono (by gcongr <;> simp [pos.le])⟩

theorem eventually_approx (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ᶠ u in atBot ⊔ atTop, ∀ κ,
    ∃ Y : E.Sub, dist Y (S (left ⟨u, κ⟩ ψ)) ≤ deg ψ * ε ∧ Y.DegGE (-(deg ψ * (exp u * (1 + ε) + ε))) := by
  obtain ⟨r, hr, ev⟩ := eventually_thin.1 (thin_abs_wt_sub_le (K := K) (half_pos pos))
  refine eventually_thin.2 ⟨r, hr, fun χ hχ dpos near => ?_⟩
  filter_upwards [ev χ hχ dpos near, h.approx_thin_left hχ (half_pos (mul_pos dpos pos)), self_mem_nhdsWithin]
    with t le ev (ht : 0 < t)
  filter_upwards [ev] with u all κ
  obtain ⟨Y, close, hY⟩ := all κ
  simp only [deg_smul, wt_smul] at le ⊢
  have : 0 ≤ t * deg χ * ε := by positivity
  exact ⟨Y, by linarith, hY.mono (by linear_combination exp u * le_of_abs_le le + this / 2)⟩

theorem rightTranslate (k : Pt K) : IsWeakCurve V (k.freq * d) fun D => S (right k⁻¹ D) := ⟨h.1.rightTranslate k, fun hD => by simpa only [right_left] using h.approx (hD.right k⁻¹),
    fun hχ => by simpa only [right_left, right_smul, wt_right] using h.approx_thin (hχ.right k⁻¹)⟩

theorem map (e : Embedding E T) : IsWeakCurve V d fun D => e.sub (S D) := by
  have key {X : E.Sub} {a b : ℝ} : (∃ Y : E.Sub, dist Y X ≤ a ∧ Y.DegGE b) → ∃ Y : T.Sub, dist Y (e.sub X) ≤ a ∧ Y.DegGE b :=
    fun ⟨Y, le, hY⟩ => ⟨e.sub Y, by simpa only [dist_eq_relVal_add_relVal, e.relVal_sub] using le, e.degGE_sub hY⟩
  exact ⟨h.1.map e, fun hD ε pos => (h.approx hD ε pos).imp fun _ ev => ev.mono fun _ => key,
    fun hχ ε pos => (h.approx_thin hχ ε pos).mono fun _ ev => ev.mono fun _ => key⟩

theorem tensorLeft (t : Tensor E W T) [IsSpace W] : IsWeakCurve V d fun D => t.left (S D) := h.map (t.leftEmbedding IsSpace.dim_eq)

theorem tensorRight (t : Tensor W E T) [IsSpace W] : IsWeakCurve V d fun D => t.right (S D) := h.map (t.rightEmbedding IsSpace.dim_eq)

theorem exists_degree (pos : 0 < d') : ∃ S' : (Pt K → ℝ) → E.Sub, IsWeakCurve V d' S' := by
  have := h.rightTranslate (.central (log (d' / d)))
  rw [Pt.frequency_central, exp_log (div_pos pos h.pos), div_mul_cancel₀ _ h.pos.ne'] at this
  exact ⟨_, this⟩

end IsWeakCurve

theorem IsWeakCurve.isWeakCurveIn {S : (Pt K → ℝ) → G.Sub} (h : IsWeakCurve V d S) : IsWeakCurveIn G V d S :=
  ⟨h, ⟨.refl _⟩⟩

theorem HasWeakCurve.exists_degree (h : HasWeakCurve G V) (pos : 0 < d) :
    ∃ S : (Pt K → ℝ) → G.Sub, IsWeakCurveIn G V d S :=
  (h.choose_spec.exists_degree pos).imp fun _ h => h.isWeakCurveIn

namespace IsWeakCurveIn

variable (h : IsWeakCurveIn G V d S)
include h

theorem rightTranslate (k : Pt K) : IsWeakCurveIn G V (k.freq * d) fun D => S (right k⁻¹ D) :=
  ⟨h.1.rightTranslate k, h.2⟩

theorem exists_degree (pos : 0 < d') : ∃ S' : (Pt K → ℝ) → E.Sub, IsWeakCurveIn G V d' S' :=
  (h.1.exists_degree pos).imp fun _ h' => ⟨h', h.2⟩

theorem exists_tensor {S' : (Pt K → ℝ) → W.Sub} (h' : IsWeakCurveIn G V d' S') :
    ∃ T : Bundle Λ, IsSpace T ∧ Nonempty (Tensor E W T) := by
  obtain ⟨T, -, t, -⟩ := Subquotient.exists_product G.tensor h.2.some h'.2.some
  have := h'.isSpace
  exact ⟨T, (h.tensorLeft t).isSpace, ⟨t⟩⟩

end IsWeakCurveIn

end FontaineMazurTheory.Cover
