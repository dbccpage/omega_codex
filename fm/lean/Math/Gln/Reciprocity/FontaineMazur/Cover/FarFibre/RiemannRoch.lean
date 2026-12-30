import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Fibre
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Vanishing
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Specialisation

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

theorem deg_sup_step [E.IsNeutral] {A B Y : E.Sub} {δ δ' : Λ} (hA : A.DegGE 0) (hB : B.FinDeg) (le : B ≤ A) (hY : Y.FinDeg)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (Z : E.Sub) :
    (B ⊔ Y).deg + (contact δ A Z - contact δ B Z) + size δ' * (relVal A Z - relVal B Z) ≤
      (A ⊔ Y).deg + lengthMod δ' A Z + size (δ ⊓ δ') * relVal A Z + (size δ + size δ') * dist Y Z := by
  have sup : 0 ≤ δ ⊔ δ' := le_sup_of_le_left hδ
  have inf := size_nonneg (le_inf hδ hδ')
  have sizes := size_sup_add_size_inf δ δ'
  have a := liouville hA.1 (hB.sup hY) sup
  rw [← sup_assoc, sup_eq_left.2 le] at a
  have move := (abs_le.1 ((abs_contact_sub_le sup A (B ⊔ Y) A (B ⊔ Z)).trans (mul_le_mul (b := size δ + size δ') (d := dist Y Z)
    (by linarith) (by simpa using dist_sup_sup_le_add B B Y Z) (by positivity) (by linarith [size_nonneg sup])))).1
  have rel : relVal A Z - relVal B Z = relVal A (B ⊔ Z) := by
    simp only [relVal_eq_val_sup_sub, ← sup_assoc, sup_eq_left.2 le]; ring
  have modular := lengthMod_modular δ δ' A (B ⊔ Z)
  rw [lengthMod_eq δ, lengthMod_eq (δ ⊔ δ')] at modular
  rw [rel]
  linarith [hA.2, Bundle.IsNeutral.deg_nonpos (hA.1.inf (hB.sup hY)), contact_le_add_sup hδ le Z,
    lengthMod_nonneg (δ ⊓ δ') A (B ⊔ Z), lengthMod_mono (le_refl δ') (le_refl A) (le_sup_right : Z ≤ B ⊔ Z),
    congrArg (· * relVal A (B ⊔ Z)) sizes, mul_le_mul_of_nonneg_left (relVal_mono (le_refl A) (le_sup_right : Z ≤ B ⊔ Z)) inf]

variable (V) in
theorem exists_base_apart (X : Scales ℕ) [law.Along X] {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (hd : 0 ≤ d) (pos : 0 < ε) :
    ∃ c : ℝ → ℝ, 0 ≤ c ∧ Integrable c ∧ Weil.deg c = d ∧ size (δ ⊓ X.farDepth V (base c)) ≤ ε := by
  let c (k : ℕ) : ℝ → ℝ := (Ico (k : ℝ) (k + 1)).indicator fun _ => d
  have nonneg (k) : 0 ≤ c k := indicator_nonneg fun _ _ => hd
  have int (k) : Integrable (c k) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  have ge (k) := le_inf hδ (X.farDepth_nonneg V (isDivisor_base (nonneg k) (int k)))
  have : Summable fun k => size (δ ⊓ X.farDepth V (base (c k))) := by
    refine summable_of_sum_le (c := size δ) (fun k => size_nonneg (ge k)) fun s => ?_
    rw [← size_sum]
    refine size_mono ((((X.farChart V).apart (F := fun k => base (c k)) (fun k _ => integrable_base (int k))
      (fun k _ => base_nonneg (nonneg k)) fun i _ j _ ne x => ?_).of_le (fun k _ => ge k) fun _ _ => inf_le_right).sum_le hδ
      fun _ _ => inf_le_left)
    simp only [base_apply, c]
    by_contra! both
    exact ne ((Nat.floor_eq_on_Ico i _ (mem_of_indicator_ne_zero both.1)).symm.trans
      (Nat.floor_eq_on_Ico j _ (mem_of_indicator_ne_zero both.2)))
  obtain ⟨k, hk⟩ := (this.tendsto_atTop_zero.eventually_le_const pos).exists
  exact ⟨c k, nonneg k, int k, by simp [c, Weil.deg], hk⟩

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] [law.Along X]
include h

theorem exists_le_deg_sup {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (pos : 0 < ε) : ∃ C ≥ 0, ∀ᶠ ψ in thin K,
    ∀ (U : E.Sub) (Y : (X.farBundle E).Sub), Y.FinDeg →
      (d * val U - ε) * (deg ψ / d) + contact δ (X.old U) (X.farSections S ψ) ≤
        (X.old U ⊔ Y).deg - Y.deg + C * dist Y (X.farSections S ψ) := by
  have hd := h.pos
  obtain ⟨n, fine, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat d).eventually_le_const (half_pos pos)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt (half_pos pos) (3 * n : ℝ)
  obtain ⟨c, c0, ic, degc, apart⟩ := exists_base_apart V X hδ hd.le hκ
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base c0 ic
  let D (j : ℕ) : Pt K → ℝ := (j / n : ℝ) • base c
  have hD (j) : IsDivisor (D j) := hc.smul (by positivity)
  have degD (j) : deg (D j) = j * (d / n) := by simp only [D, deg_smul, deg_base, degc]; ring
  have succ (j) : D (j + 1) = D j + D 1 := by simp only [D, Nat.cast_add, add_div, add_smul]
  refine ⟨n * (size δ + d), by have := size_nonneg hδ; positivity, ?_⟩
  filter_upwards [thin_isBump, thin_deg_pos, h.eventually_relVal_le_mul_far X (hD 1) (div_pos hκ hd),
    (eventually_all_finset (.range n)).2 fun j _ => h.eventually_lengthMod_le X (hD j) hκ] with ψ hψ posψ lead len U Y hY
  have hz : 0 < deg ψ / d := by positivity
  have rank := h.relVal_farSections_le X hψ.isDivisor
  generalize X.farSections S ψ = Z at *
  let Φ (j : ℕ) := (X.old (U ⊓ S (D j)) ⊔ Y).deg - contact δ (X.old (U ⊓ S (D j))) Z - deg ψ * val (U ⊓ S (D j)) -
    (j - 1) * (d / n) * relVal (X.old (U ⊓ S (D j))) Z
  have step : ∀ j ∈ Finset.range n, Φ (j + 1) - Φ j ≤ 3 * κ * (deg ψ / d) + (size δ + d) * dist Y Z := fun j hj => by
    have le : S (D (j + 1)) ≤ S (D j) := succ j ▸ h.add_le_left (hD j) (hD 1)
    have below : D j ≤ base c := fun x => mul_le_of_le_one_left (hc.1 x)
      (div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_range.1 hj).le) n.cast_nonneg)
    have a := deg_sup_step ((X.farLimit E).degGE_zero_copy (U ⊓ S (D j))) ((X.farLimit E).finDeg_constLimit (U ⊓ S (D (j + 1))))
      (OrderHomClass.mono _ (inf_le_inf_left U le)) hY hδ (X.farDepth_nonneg V (hD j)) Z
    rw [X.size_farDepth V (hD j).2, degD] at a
    have b := mul_le_mul_of_nonneg_left (lead _ (hD j) (U ⊓ S (D j))) posψ.le
    rw [inf_right_idem, ← succ, relVal, inf_assoc, inf_eq_right.2 le, mul_add, ← mul_assoc, mul_div_cancel₀ _ posψ.ne', degD] at b
    have e := (lengthMod_mono le_rfl (OrderHomClass.mono X.old (inf_le_right (a := U))) le_rfl).trans (len j hj)
    have f := mul_le_mul ((size_mono (inf_le_inf_left δ (X.farDepth_mono V (hD j).2 hc.2 below))).trans apart)
      (rank (X.old (U ⊓ S (D j)))) (relVal_nonneg ..) hκ.le
    have g := mul_le_mul_of_nonneg_right ((hD j).deg_mono hc below) (dist_nonneg (x := Y) (y := Z))
    rw [degD, deg_base, degc] at g
    simp only [Φ]
    push_cast at b ⊢
    linear_combination a + b + e + f + g
  have total := Finset.sum_le_sum step
  have first : S (D 0) = ⊤ := by simp [D, h.map_zero]
  have last : S (D n) = ⊥ := by simp [D, hn.ne', h.base_eq_bot ic c0 degc.ge]
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at total
  simp only [Φ, first, last, inf_top_eq, inf_bot_eq, BotHomClass.map_bot, bot_sup_eq, contact_of_le bot_le,
    relVal_eq_zero_iff.2 (bot_le (a := Z)), Bundle.val_bot, Nat.cast_zero] at total
  have eq : d * val U * (deg ψ / d) = deg ψ * val U := by field_simp
  linarith [mul_le_mul fine (rank (X.old U)) (relVal_nonneg ..) (half_pos pos).le, mul_lt_mul_of_pos_right small hz]

theorem eventually_contact_add_le {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ U : E.Sub,
    (d * val U - ε) * (deg ψ / d) + contact δ (X.old U) (X.farSections S ψ) ≤
      d * relVal (X.old U) (X.farSections S ψ) := by
  obtain ⟨C, hC, main⟩ := h.exists_le_deg_sup X hδ (half_pos pos)
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt (lt_min (half_pos pos) one_pos) (C + d + 2)
  rw [lt_min_iff] at small
  have hd := h.pos
  have one : κ ≤ 1 := by nlinarith
  filter_upwards [main, thin_isBump, thin_deg_pos, h.eventually_exists_isFibre X hκ] with ψ main hψ posψ ⟨Y, hY⟩ U
  have hz : 0 < deg ψ / d := by positivity
  have fin := hY.slopesLE.finDeg_left
  have a := hY.slopesLE.bound (((X.farLimit E).finDeg_constLimit U).sup fin) le_sup_right le_top
  rw [← relVal_eq_val_sup_sub] at a
  have b : relVal (X.old U) Y ≤ relVal (X.old U) (X.farSections S ψ) + κ * (deg ψ / d) := by
    linarith [relVal_triangle (X.old U) (X.farSections S ψ) Y, dist_eq_relVal_add_relVal Y (X.farSections S ψ),
      relVal_nonneg Y (X.farSections S ψ), hY.dist_le]
  linarith [main U Y fin, mul_le_mul_of_nonneg_left b (add_pos hd hκ).le, mul_le_mul_of_nonneg_left hY.dist_le hC,
    mul_le_mul_of_nonneg_left (h.relVal_farSections_le X hψ.isDivisor (X.old U)) hκ.le,
    mul_le_mul_of_nonneg_left one (mul_pos hκ hz).le, mul_lt_mul_of_pos_right small.1 hz]

theorem val_eq (hD : IsDivisor D) : d * val (S D) = max (d - deg D) 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_)
    (max_le (h.le_val hD) (mul_nonneg h.pos.le (CompleteMetricLattice.val_nonneg _)))
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨ψ, hψ, posψ, main, len⟩ := (thin_isBump.and <| thin_deg_pos.and <|
    (h.eventually_contact_add_le X (X.farDepth_nonneg V hD) (half_pos pos)).and
      (h.eventually_lengthMod_le X hD (half_pos pos))).exists
  rw [lengthMod_eq, X.size_farDepth V hD.2] at len
  refine le_of_mul_le_mul_right ?_ (div_pos posψ h.pos)
  linarith [main (S D), mul_le_mul (le_max_left (d - deg D) 0) (h.relVal_farSections_le X hψ.isDivisor (X.old (S D)))
    (relVal_nonneg ..) (le_max_right ..)]

omit [law.Along X] in
theorem val_inf_farSections_eq_max (hL : IsDivisor L) (hF : IsDivisor F) :
    d * val (X.old (S L) ⊓ X.farSections S F) = max (d - (deg L + deg F)) 0 :=
  tendsto_nhds_unique ((h.subLim_add_far X hL hF).tendsto_val.const_mul d) <| tendsto_const_nhds.congr fun n => by
    rw [h.val_eq (hL.add (hF.left _)), hL.deg_add (hF.left _), deg_left]

omit [law.Along X] in
theorem val_farSections (hF : IsDivisor F) : d * val (X.farSections S F) = max (d - deg F) 0 := by
  simpa [h.map_zero] using h.val_inf_farSections_eq_max X .zero hF

omit [law.Along X] in
theorem sup_farSections_eq_top (hL : IsDivisor L) (hF : IsDivisor F) (le : deg L + deg F ≤ d) :
    X.old (S L) ⊔ X.farSections S F = ⊤ := by
  refine eq_of_le_of_val_le le_top (le_of_mul_le_mul_left ?_ h.pos)
  have a := h.val_inf_farSections_eq_max X hL hF
  have b := congrArg (d * ·) (val_sup_add_val_inf (X.old (S L)) (X.farSections S F))
  rw [max_eq_left (sub_nonneg.2 le)] at a
  rw [Scales.BundleLimit.val_constLimit] at b
  rw [Bundle.val_top, X.dim_farBundle, h.dim_eq]
  linarith [h.le_val hL, h.val_farSections X hF, le_max_left (d - deg F) 0]

theorem eventually_dist_red_le (hF : IsBump F) (pos : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ L, IsDivisor L → ∀ y δ, 0 ≤ δ → δ ≤ X.ballDepth V y θ →
      dist ((X.old (S L) ⊓ X.farSections S F).red δ) ((X.old (S (L + Cover.left y F))).red δ) ≤ ε * size δ := by
  filter_upwards [h.eventually_lengthMod_inf_farSections_le X hF (half_pos pos)] with θ len L hL y δ hδ le
  have eq : val (X.old (S L) ⊓ X.farSections S F) = val (X.old (S (L + Cover.left y F))) := mul_left_cancel₀ h.pos.ne' <| by
    rw [h.val_inf_farSections_eq_max X hL hF.isDivisor, Scales.BundleLimit.val_constLimit, h.val_eq (hL.add (hF.isDivisor.left y)),
      hL.deg_add (hF.isDivisor.left y), deg_left]
  have := lengthMod_sub_lengthMod hδ (X.old (S L) ⊓ X.farSections S F) (X.old (S (L + Cover.left y F)))
  rw [eq] at this
  rw [dist_red]
  linarith [len L hL y δ hδ le]

theorem isRational_inf_farSections (hL : IsDivisor L) (hF : IsBump F) :
    X.IsRational V (X.old (S L) ⊓ X.farSections S F) fun y => S (L + Cover.left y F) := fun _ pos =>
  let ⟨θ, near, hθ⟩ := ((h.eventually_dist_red_le X hF pos).and self_mem_nhdsWithin).exists
  ⟨θ, hθ, near L hL⟩

theorem isRational (hF : IsBump F) : X.IsRational V (X.farSections S F) fun y => S (Cover.left y F) := by
  simpa [h.map_zero] using h.isRational_inf_farSections X .zero hF

theorem eventually_le_lengthMod_of_ge (hD : IsDivisor D) (lt : deg D < d) {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (pos : 0 < ε) :
    ∀ᶠ ψ in thin K, ∀ U, S D ≤ U →
      (size δ - d * (1 - val U) - ε) * (deg ψ / d) ≤ lengthMod δ (X.old U) (X.farSections S ψ) := by
  filter_upwards [h.eventually_contact_add_le X hδ pos, thin_isBump, thin_deg_lt (sub_pos.2 lt),
    h.eventually_val_farSections X] with ψ main hψ room codim U le
  have top : X.old U ⊔ X.farSections S ψ = ⊤ :=
    eq_top_mono (sup_le_sup_right (OrderHomClass.mono _ le) _) (h.sup_farSections_eq_top X hD hψ.isDivisor (by linarith))
  have := main U
  rw [lengthMod_eq]
  rw [relVal_eq_val_sup_sub, top, codim, Bundle.val_top, X.dim_farBundle, h.dim_eq] at this ⊢
  linarith

theorem eventually_colength_le (hD : IsDivisor D) (lt : deg D < d) {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (pos : 0 < ε) :
    ∀ᶠ ψ in thin K, ∀ U, S D ≤ U →
      -val ((X.old U).red δ ⊔ (X.farSections S ψ).red δ) ≤ (d * (1 - val U) + ε) * (deg ψ / d) := by
  filter_upwards [h.eventually_le_lengthMod_of_ge X hD lt hδ pos, h.eventually_val_farSections X] with ψ main codim U le
  have := main U le
  rw [lengthMod, relVal_eq_val_sup_sub, Bundle.Sub.val_red hδ, codim, X.dim_farBundle, h.dim_eq] at this
  linarith

theorem eventually_le_lengthMod (hD : IsDivisor D) (lt : deg D < d) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ U : E.Sub,
    (d * relVal U (S D) - ε) * (deg ψ / d) ≤ lengthMod (X.farDepth V D) (X.old U) (X.farSections S ψ) := by
  have hδ := X.farDepth_nonneg V hD
  filter_upwards [h.eventually_le_lengthMod_of_ge X hD lt hδ (half_pos pos), h.eventually_lengthMod_le X hD (half_pos pos)]
    with ψ main len U
  have a := main (U ⊔ S D) le_sup_right
  rw [SupHomClass.map_sup, X.size_farDepth V hD.2] at a
  rw [relVal_eq_val_sup_sub, mul_sub, h.val_eq hD, max_eq_left (sub_pos.2 lt).le]
  linarith [lengthMod_sup_le hδ (X.old U) (X.old (S D)) (X.farSections S ψ), (X.farLimit E).contact_constLimit U (S D) hδ]

theorem eventually_dist_generated_le (hD : IsDivisor D) (lt : deg D < d) {δ : X.farDepths Λ} (le : X.farDepth V D ≤ δ)
    (pos : 0 < ε) : ∀ᶠ ψ in thin K,
    dist ((X.old (S D)).red δ ⊔ (X.farSections S ψ).red δ) ((X.farSections S ψ).red (X.farDepth V D)) ≤
      ε * (deg ψ / d) := by
  have hδ := X.farDepth_nonneg V hD
  have third : 0 < ε / 3 := by positivity
  filter_upwards [h.eventually_colength_le X hD lt (hδ.trans le) third, h.eventually_lengthMod_le X hD third,
    h.eventually_val_farSections X] with ψ main len codim
  have a := main _ le_rfl
  rw [mul_sub, h.val_eq hD, max_eq_left (sub_pos.2 lt).le] at a
  have b := (relVal_mono (Bundle.Sub.red_anti le (X.old (S D))) le_rfl).trans len
  rw [← relVal_sup_eq_of_le (Bundle.Sub.red_anti le (X.farSections S ψ)), relVal] at b
  rw [dist_eq_val_add_sub, Bundle.Sub.val_red hδ, codim, X.dim_farBundle, h.dim_eq, X.size_farDepth V hD.2]
  linarith

end IsWeakCurve

end FontaineMazurTheory.Cover
