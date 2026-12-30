import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {Y : E.Sub} {c : ℝ}

theorem exists_slopeExcess_red_le (h : Y.FinDeg → Y.deg < c) :
    ∃ δ : Λ, 0 ≤ δ ∧ slopeExcess (Y.red δ).deg ⊥ ⊤ (-(size δ / 2)) ≤ c + size δ / 2 * val Y := by
  obtain ⟨r, pos, near⟩ := IsDegree.exists_lt_of_dist_le Sub.deg h
  obtain ⟨Z, hZ, close⟩ := E.dense_finDeg.exists_dist_lt Y (ε := r / 4) (by positivity)
  obtain ⟨C, hC⟩ := E.exists_deg_le
  obtain ⟨δ, hδ, sz⟩ := exists_size_eq Λ (a := 4 * |2 * C - Z.deg - c| / r) (by positivity)
  refine ⟨δ, hδ, slopeExcess_le .bot_top fun X hX _ _ => ?_⟩
  rw [Lat.deg_bot, Bundle.val_bot, Lat.deg, Sub.red_vol hδ]
  obtain le | ge := le_total (dist X Y) r
  · linarith [near X hX le, lengthMod_nonneg δ X Y, le_lengthMod hδ X Y]
  · have h₁ := (abs_le.1 (abs_contact_sub_le hδ X Y X Z)).2
    rw [dist_self] at h₁
    rw [eq_div_iff pos.ne'] at sz
    rw [dist_eq_val_add_sub] at ge
    rw [lengthMod_eq, relVal]
    linarith [liouville hX hZ hδ, hC _ (hX.sup hZ), hC _ (hX.inf hZ), le_abs_self (2 * C - Z.deg - c),
      mul_le_mul_of_nonneg_left ge (size_nonneg hδ), mul_le_mul_of_nonneg_left close.le (size_nonneg hδ)]

theorem degGE_of_forall_bound (h : ∀ b, (Y.FinDeg → Y.deg < b) → ∃ M ≥ 0, ∀ ε > 0, c - ε ≤ b + M * ε) : Y.DegGE c := by
  have key (b) (hb : Y.FinDeg → Y.deg < b) : c ≤ b := by
    obtain ⟨M, hM, le⟩ := h b hb
    refine le_of_forall_pos_le_add fun ε pos => ?_
    linarith [le (ε / (M + 1)) (by positivity), mul_div_cancel₀ ε (show M + 1 ≠ 0 by positivity)]
  exact ⟨by_contra fun ne => by linarith [key (c - 1) fun fin => (ne fin).elim],
    le_of_forall_gt_imp_ge_of_dense fun b lt => key b fun _ => lt⟩

theorem slopesGE_of_forall_degGE (h : ∀ X ≤ Y, X.FinDeg → Y.DegGE (X.deg + c * (val Y - val X))) :
    SlopesGE Sub.deg ⊥ Y c :=
  ⟨bot_le, .bot, (h ⊥ bot_le .bot).finDeg, fun hX _ le => by linarith [(h _ le hX).le]⟩

theorem SlopesGE.degGE_sup_of_dist_le {U V W : E.Sub} {r : ℝ} (h : SlopesGE Sub.deg ⊥ V c) (hU : U.FinDeg) (le : U ≤ W)
    (near : dist V W ≤ r) : dist (V ⊔ U) W ≤ r ∧ (V ⊔ U).DegGE (U.deg + c * (val W - val U) - |c| * r) := by
  have d : dist (V ⊔ U) W ≤ r := le_trans (by simpa [le] using dist_sup_sup_le_add V W U U) near
  have h₁ := h.deg_sup hU bot_le
  have h₂ := mul_le_mul_of_nonneg_left ((abs_val_sub_val_le _ _).trans d) (abs_nonneg c)
  rw [relVal_eq_val_sup_sub] at h₁
  rw [← abs_mul, abs_le] at h₂
  exact ⟨d, by fin_deg, by linarith [h₂.1]⟩

theorem exists_small_for_slopes (c d : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ η > 0, η ≤ ε ∧ η * (|c - η| + d) ≤ ε := by
  have lim : Tendsto (fun η : ℝ => η * (|c - η| + d)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact ((eventually_le_nhds pos).and (lim.eventually_le_const pos)).exists_gt

theorem exists_deg_le_tensor (h : Y.FinDeg → Y.deg < c) :
    ∃ M ≥ 0, ∀ {F P : Bundle Λ} (t : Tensor E F P) {T' T : F.Sub} {a : ℝ}, SlopesLE Sub.deg T' T a →
      ∀ {V : P.Sub}, V.FinDeg → t.right T' ≤ V → V ≤ t.right T →
        V.deg - (t.right T').deg ≤ a * (val V - val (t.right T')) + c * (val T - val T') +
          M * dist V (t.right T' ⊔ t.left Y ⊓ t.right T) := by
  obtain ⟨δ, hδ, bound⟩ := exists_slopeExcess_red_le h
  have d := size_nonneg hδ
  refine ⟨size δ / 2, by positivity, fun {F P} t T' T a hT V hV ge le => ?_⟩
  have h₁ := t.slopeExcess_le (Y.red δ).deg Sub.deg .bot_top hT.finLE (-(size δ / 2)) a
  have h₂ := le_slopeExcess (t.lat (Y.red δ) F.o).deg (-(size δ / 2) + a) hV ge le
  have h₃ := t.degree_inf (Y.red δ).deg Sub.deg .top hT.finDeg_left
  have h₄ := t.deg_inf .top hT.finDeg_left
  simp only [BotHomClass.map_bot, TopHomClass.map_top, bot_inf_eq, top_inf_eq, bot_sup_eq, hT.slopeExcess_eq, Lat.deg_top,
    Sub.val_red hδ] at h₁ h₃ h₄
  have h₅ : (t.lat (Y.red δ) F.o).deg V = V.deg + -lengthMod δ V (t.left Y) := by
    rw [← Sub.red_vol hδ, Sub.red, ← t.cut_left, t.vadd_lat, t.lat_o]; rfl
  have h₆ : val (t.right T' ⊔ t.left Y ⊓ t.right T) = val (t.right T') + val Y * (val T - val T') := by
    have := t.val_inf_sup_inf ⊤ Y T' T
    simp only [TopHomClass.map_top, top_inf_eq, inf_of_le_left hT.le, Bundle.val_top] at this
    rw [this, t.val_right]; ring
  have h₇ := relVal_triangle V (t.right T' ⊔ t.left Y ⊓ t.right T) (t.left Y)
  rw [relVal_sup_eq_of_le inf_le_left] at h₇
  have h₈ := (lengthMod_le hδ V (t.left Y)).trans (mul_le_mul_of_nonneg_left h₇ d)
  simp only [relVal, t.val_right_inf_left] at h₈
  rw [dist_eq_val_add_sub, h₆]
  rw [t.val_right] at h₂ h₈ ⊢
  linarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.2 (val_mono hT.le))]

theorem degGE_of_tensor (h : ∀ ε > (0 : ℝ), ∃ (F P : Bundle Λ) (_ : F.IsNeutral) (t : Tensor E F P) (Z : F.Sub)
    (V : P.Sub), Z.FinDeg ∧ 0 < val Z ∧ V ≤ t.right Z ∧ dist V (t.left Y ⊓ t.right Z) ≤ ε * val Z ∧
      V.DegGE ((c - ε) * val Z)) : Y.DegGE c := by
  refine degGE_of_forall_bound fun b hb => ?_
  obtain ⟨M, hM, bound⟩ := exists_deg_le_tensor hb
  refine ⟨M, hM, fun ε pos => ?_⟩
  obtain ⟨F, P, _, t, Z, V, hZ, z, le, near, hV⟩ := h ε pos
  have := bound t (.of_neutral hZ) hV.finDeg (by simp) le
  simp only [BotHomClass.map_bot, bot_sup_eq, Sub.deg_bot, Bundle.val_bot] at this
  exact le_of_mul_le_mul_right (by linarith [hV.le, mul_le_mul_of_nonneg_left near hM]) z

theorem slopesGE_of_tensor (h : ∀ ε > (0 : ℝ), ∃ (F P : Bundle Λ) (_ : F.IsNeutral) (t : Tensor E F P) (Z : F.Sub)
    (V : P.Sub), Z.DegGE (-(ε * val Z)) ∧ 0 < val Z ∧ V ≤ t.right Z ∧
      dist V (t.left Y ⊓ t.right Z) ≤ ε * val Z ∧ SlopesGE Sub.deg ⊥ V (c - ε)) : SlopesGE Sub.deg ⊥ Y c := by
  refine slopesGE_of_forall_degGE fun X hXY hX => degGE_of_tensor fun ε pos => ?_
  obtain ⟨η, pos', small, small'⟩ := exists_small_for_slopes c (val Y) pos
  obtain ⟨F, P, neutral, t, Z, V, hZ, z, le, near, hV⟩ := h η pos'
  obtain ⟨d, fin, ge⟩ := hV.degGE_sup_of_dist_le (U := t.left X ⊓ t.right Z) (by fin_deg)
    (inf_le_inf_right _ (t.left_mono hXY)) near
  refine ⟨F, P, neutral, t, Z, _, hZ.finDeg, z, sup_le le inf_le_right, d.trans (by gcongr), fin, le_trans ?_ ge⟩
  rw [t.deg_inf hX hZ.finDeg, t.val_inf, t.val_inf]
  linarith [mul_le_mul_of_nonneg_left small' z.le, mul_le_mul_of_nonneg_left hZ.le (CompleteMetricLattice.val_nonneg X)]

theorem exists_deg_le_embedding (h : Y.FinDeg → Y.deg < c) :
    ∃ M ≥ 0, ∀ {F : Bundle Λ} (e : Embedding E F) {V : F.Sub}, V.FinDeg → V.deg ≤ c + M * dist V (e.sub Y) := by
  obtain ⟨δ, hδ, bound⟩ := exists_slopeExcess_red_le h
  have d := size_nonneg hδ
  refine ⟨size δ / 2, by positivity, fun {F} e V hV => ?_⟩
  rw [← e.slopeExcess_sub (Y.red δ).deg .bot_top, BotHomClass.map_bot, TopHomClass.map_top, ← e.red_sub] at bound
  have h₁ := (le_slopeExcess _ _ hV bot_le le_top).trans bound
  have h₂ := lengthMod_le hδ V (e.sub Y)
  rw [Lat.deg_bot, Bundle.val_bot, Lat.deg, Sub.red_vol hδ] at h₁
  rw [relVal] at h₂
  rw [dist_eq_val_add_sub, e.val_sub]
  linarith

theorem degGE_of_embedding (h : ∀ ε > (0 : ℝ), ∃ (F : Bundle Λ) (e : Embedding E F) (V : F.Sub),
    dist V (e.sub Y) ≤ ε ∧ V.DegGE (c - ε)) : Y.DegGE c := by
  refine degGE_of_forall_bound fun b hb => ?_
  obtain ⟨M, hM, bound⟩ := exists_deg_le_embedding hb
  refine ⟨M, hM, fun ε pos => ?_⟩
  obtain ⟨F, e, V, near, hV⟩ := h ε pos
  linarith [bound e hV.finDeg, hV.le, mul_le_mul_of_nonneg_left near hM]

theorem slopesGE_of_embedding (h : ∀ ε > (0 : ℝ), ∃ (F : Bundle Λ) (e : Embedding E F) (V : F.Sub),
    dist V (e.sub Y) ≤ ε ∧ SlopesGE Sub.deg ⊥ V (c - ε)) : SlopesGE Sub.deg ⊥ Y c := by
  refine slopesGE_of_forall_degGE fun X hXY hX => degGE_of_embedding fun ε pos => ?_
  obtain ⟨η, pos', small, small'⟩ := exists_small_for_slopes c (val Y - val X) pos
  obtain ⟨F, e, V, near, hV⟩ := h η pos'
  obtain ⟨d, fin, ge⟩ := hV.degGE_sup_of_dist_le (e.finDeg_sub hX) (e.sub_le_sub.2 hXY) near
  rw [e.deg_sub hX, e.val_sub, e.val_sub] at ge
  exact ⟨F, e, _, d.trans small, fin, by linarith⟩

namespace Embedding

variable {F : Bundle Λ} (e : Embedding E F) {S' S : E.Sub} {f : E.Sub → ℝ} {g : F.Sub → ℝ}

@[simp] theorem degGE_sub_iff : (e.sub S).DegGE c ↔ S.DegGE c :=
  ⟨fun h => degGE_of_embedding fun ε pos => ⟨F, e, _, (dist_self _).trans_le pos.le, h.finDeg, by linarith [h.le]⟩,
    e.degGE_sub⟩

@[simp] theorem finDeg_sub_iff : (e.sub S).FinDeg ↔ S.FinDeg :=
  ⟨fun h => (e.degGE_sub_iff.1 ⟨h, le_rfl⟩).finDeg, e.finDeg_sub⟩

theorem finLE_iff : FinLE (e.sub S') (e.sub S) ↔ FinLE S' S :=
  ⟨fun h => ⟨e.sub_le_sub.1 h.1, e.finDeg_sub_iff.1 h.2, e.finDeg_sub_iff.1 h.3⟩, e.finLE⟩

variable (f) [e.Degrees f g]

theorem slopesLE_iff : SlopesLE g (e.sub S') (e.sub S) c ↔ SlopesLE f S' S c := by
  refine ⟨fun h => ?_, e.slopesLE⟩
  have := (e.isDegree f).1
  have fin := e.finLE_iff.1 h.finLE
  exact slopesLE_of_slopeExcess_nonpos fin (by rw [← e.slopeExcess_sub f fin, h.slopeExcess_eq])

theorem slopesGE_iff : SlopesGE g (e.sub S') (e.sub S) c ↔ SlopesGE f S' S c := by
  refine ⟨fun h => ?_, e.slopesGE⟩
  have := (e.isDegree f).1
  have fin := e.finLE_iff.1 h.finLE
  exact slopesGE_of_slopeDeficit_nonpos fin (by rw [← e.slopeDeficit_sub f fin, h.slopeDeficit_eq])

end Embedding

end FontaineMazurTheory
