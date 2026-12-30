import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.MinimiserFlag
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section

namespace SteinbergRankThree.Core
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Lin.Sub Maass Maass.Hulls Filter Topology MeasureTheory Set

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {R U : Set Site} {J J' N K X Y D : Ω.Sub Unit} {σ τ c : ℝ}

def subspaceShadowFlag (k : SubField Ω) (R : Set Site) (J : Ω.Sub Unit) : GaussianFoundations.Flag (Ω.Sub Unit) := shadowOf (fun X => k X ∧ On R X) (ind J).meanOn

def lay (k : SubField Ω) (R : Set Site) (J : Ω.Sub Unit) (τ : ℝ) : Ω.Sub Unit := subspaceShadowFlag k R J (1 - τ)

theorem isShadow_subspaceShadowFlag (k : SubField Ω) (R J) : IsShadow (fun X => k X ∧ On R X) (ind J).meanOn (subspaceShadowFlag k R J) := by
  obtain ⟨E, h, -⟩ := Shadow.exists_over (T := R) k (Shadow.lawSupportedIn_ind J) fun _ => on_univ _
  rw [compl_univ, union_empty] at h
  rwa [subspaceShadowFlag, h.shadowOf_eq]

theorem shadowLayer_mem : k (lay k R J τ) := ((isShadow_subspaceShadowFlag ..).1 _).1

theorem on_shadowLayer : On R (lay k R J τ) := ((isShadow_subspaceShadowFlag ..).1 _).2

theorem monotone_shadowLayer : Monotone (lay k R J) := fun _ _ l => Flag.antitone _ (sub_le_sub_left l 1)

theorem shadowLayer_top_eq_shadow : lay ⊤ R J τ = shadow R (ind J) (1 - τ) := by simp [lay, subspaceShadowFlag, shadow]

theorem shadowLayer_top_mem (j : k J) : k (lay ⊤ R J τ) := by
  obtain ⟨I, rfl⟩ := k.exists_incl j
  have h := shadow_img (Shadow.lawSupportedIn_ind I) k.incl R
  rw [img, map_ind] at h
  rw [shadowLayer_top_eq_shadow]; exact (congr($h (1 - τ))).symm ▸ k.incl_mem _

theorem on_shadowLayer_top (o : On U J) : On (R ∩ U) (lay ⊤ R J τ) :=
  shadowLayer_top_eq_shadow (J := J) ▸ shadow_on_inter (Shadow.lawSupportedIn_ind J) (fun t => by rw [ind_apply]; split_ifs <;> in_class) R _

theorem shadowLayer_maximises (y : k Y) (o : On R Y) (J τ) : τ * rk Y - exc Y J ≤ τ * rk (lay k R J τ) - exc (lay k R J τ) J := by
  have h := (isShadow_subspaceShadowFlag k R J).max (Z := Y) (1 - τ) ⟨y, o⟩
  have e (Y) : (ind J).meanOn Y = rk Y - exc Y J := by simp [excess_eq_rank_sub_rank_inf₂, inf_comm]
  rw [e, e] at h; rw [lay]; linarith

theorem excess_sup_self₉ (X Y : Ω.Sub Unit) : exc (X ⊔ Y) Y = exc X Y := by simp [exc]

theorem le_shadowLayer_of_maximises (y : k Y) (o : On R Y) (h : τ * rk (lay k R J τ) - exc (lay k R J τ) J ≤ τ * rk Y - exc Y J) : Y ≤ lay k R J τ := by
  refine ge_of_tendsto ((subspaceShadowFlag k R J).tendsto_lt _) (eventually_nhdsWithin_of_forall fun t (l : t < _) => ?_)
  obtain ⟨σ, rfl⟩ : ∃ σ, 1 - σ = t := ⟨1 - t, by ring⟩
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 l)) (exc_nonneg Y (lay k R J σ)))
  have s := excess_submodular₄ Y J (lay k R J σ) J
  have i := shadowLayer_maximises (k.inf y (shadowLayer_mem (R := R) (J := J) (τ := σ))) (Class.inf _ o on_shadowLayer) J τ
  rw [sup_idem, inf_idem] at s
  rw [eq_sub_of_add_eq' (rk_sup_add_inf ..)] at i
  rw [exc, ← lay]; linarith [shadowLayer_maximises (k := k) (Class.sup _ y (shadowLayer_mem (R := R) (J := J) (τ := σ))) (Class.sup _ o on_shadowLayer) J σ]

theorem layer_mono₂ (l : J ≤ J') (τ) : lay k R J τ ≤ lay k R J' τ := by
  refine (le_sup_left (b := lay k R J' τ)).trans (le_shadowLayer_of_maximises (Class.sup _ shadowLayer_mem shadowLayer_mem) (Class.sup _ on_shadowLayer on_shadowLayer) ?_)
  have s := excess_submodular₄ (lay k R J τ) J (lay k R J' τ) J'
  have i := shadowLayer_maximises (Y := lay k R J τ ⊓ lay k R J' τ) (k.inf shadowLayer_mem shadowLayer_mem) (Class.inf _ on_shadowLayer on_shadowLayer) J τ
  rw [sup_eq_right.2 l, inf_eq_left.2 l] at s
  rw [eq_sub_of_add_eq' (rk_sup_add_inf ..)] at i
  linarith

theorem le_shadowLayer_of_le_sup (y : k Y) (o : On R Y) (t : 0 ≤ τ) (l : Y ≤ lay k R J τ ⊔ J) : Y ≤ lay k R J τ :=
  (le_sup_left (b := lay k R J τ)).trans <| le_shadowLayer_of_maximises (Class.sup _ y shadowLayer_mem) (Class.sup _ o on_shadowLayer) <| by
    simp only [exc, sup_assoc, sup_eq_right.2 l]
    linarith [mul_le_mul_of_nonneg_left (rk_mono (le_sup_right (a := Y) (b := lay k R J τ))) t]

theorem shadowLayer_le (n : k N) (o : On R N) (l : J ≤ N) (t : τ < 1) : lay k R J τ ≤ N := by
  have s := excess_submodular₄ (lay k R J τ) J N N
  simp only [sup_eq_right.2 l, inf_eq_left.2 l, excess_sup_self₉, excess_self₃] at s
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 t)) (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂] at s ⊢; linarith [shadowLayer_maximises (Y := lay k R J τ ⊓ N) (k.inf shadowLayer_mem n) (Class.inf _ on_shadowLayer o) J τ]

theorem integral_rk_inf_shadowLayer (k : SubField Ω) (R J Y) : ∫ τ in 0..1, rk (lay k R J τ ⊓ Y) = (subspaceShadowFlag k R J).meanOn Y := by
  have h := Flag.lawSupportedIn_Icc_iff.1 ((isShadow_subspaceShadowFlag k R J).lawSupportedIn_of_supermodular (isLat_class (k.toClass ⊓ On R)) (supermodular_meanOn (Shadow.lawSupportedIn_ind J)))
  unfold lay
  generalize subspaceShadowFlag k R J = y at *
  rw [intervalIntegral.integral_comp_sub_left (fun t => rk (y t ⊓ Y)), sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    ((y.integrates_meanOn Y).on measurableSet_Ioc fun t => ?_).2]
  by_cases l : t ≤ 0
  · simp [l, l.not_gt, top_unique (h.1 ▸ y.antitone l : ⊤ ≤ y t)]
  obtain r | r := le_or_gt t 1
  exacts [by simp [l, not_le.1 l, r], by simp [l, r.not_ge, h.2 t r]]

theorem integral_rk_shadowLayer : ∫ τ in 0..1, rk (lay k R J τ) = rk J := by simpa [(isShadow_subspaceShadowFlag k R J).mean] using integral_rk_inf_shadowLayer k R J ⊤

theorem integral_excess_shadowLayer_le (y : k Y) (o : On R Y) (J) : ∫ τ in 0..1, exc Y (lay k R J τ) ≤ exc Y J := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_comm Y]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (Flags.integrable_rk (X := (lay k R J · ⊓ Y)) (monotone_shadowLayer.inf monotone_const) 0 1), integral_rk_inf_shadowLayer]
  simpa [-tsub_le_iff_right] using sub_le_sub_left ((isShadow_subspaceShadowFlag k R J).le ⟨y, o⟩) (rk Y)

def gap (X Y : ℝ → Ω.Sub Unit) : ℝ := ∫ τ in 0..1, exc (X τ) (Y τ)

variable {X Y Z X' Y' : ℝ → Ω.Sub Unit}

theorem gap_nonneg (X Y : ℝ → Ω.Sub Unit) : 0 ≤ gap X Y := intervalIntegral.integral_nonneg zero_le_one fun _ _ => exc_nonneg ..

theorem gap_le {g : ℝ → ℝ} (i : IntervalIntegrable g volume 0 1) (h : ∀ τ ∈ Ioo 0 1, exc (X τ) (Y τ) ≤ g τ) : gap X Y ≤ ∫ τ in 0..1, g τ := by
  simp only [gap, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_mono_of_nonneg (.of_forall fun _ => exc_nonneg ..) (i.1.mono_set Ioo_subset_Ioc_self) (ae_restrict_of_forall_mem measurableSet_Ioo h)

theorem gap_mono (x : Monotone X') (y : Monotone Y') (l : ∀ τ ∈ Ioo 0 1, X τ ≤ X' τ) (m : ∀ τ ∈ Ioo 0 1, Y' τ ≤ Y τ) : gap X Y ≤ gap X' Y' :=
  gap_le (Flags.integrable x y 0 1) fun τ t => excess_mono₃ (l τ t) (m τ t)

theorem gap_triangle (x : Monotone X) (y : Monotone Y) (z : Monotone Z) : gap X Z ≤ gap X Y + gap Y Z :=
  have i := Flags.integrable x y 0 1; have j := Flags.integrable y z 0 1
  (gap_le (i.add j) fun _ _ => excess_triangle₄ ..).trans (intervalIntegral.integral_add i j).le

theorem _root_.Monotone.monotone_comp_mul_const_price (x : Monotone X) (p : 0 ≤ c) : Monotone fun τ => X (τ * c) := x.comp (monotone_mul_right_of_nonneg p)

theorem price_gap_comp_mul_le_div (x : Monotone X) (y : Monotone Y) (p : 0 < c) (l : c ≤ 1) : gap (fun τ => X (τ * c)) (fun τ => Y (τ * c)) ≤ gap X Y / c := by
  rw [gap, intervalIntegral.integral_comp_mul_right (fun τ => exc (X τ) (Y τ)) p.ne', zero_mul, one_mul, smul_eq_mul, inv_mul_eq_div]
  gcongr
  exact intervalIntegral.integral_mono_interval le_rfl p.le l (.of_forall fun _ => exc_nonneg ..) (Flags.integrable x y 0 1)

theorem gap_shadowLayer_le_excess (J' J : Ω.Sub Unit) : gap (lay k R J') (lay k R J) ≤ exc J' J := by
  have i (J) := Flags.integrable_rk (monotone_shadowLayer (k := k) (R := R) (J := J)) 0 1
  refine (gap_le ((i (J' ⊔ J)).sub (i J)) fun τ _ => ?_).trans ?_
  · exact sub_le_sub_right (rk_mono (sup_le (layer_mono₂ le_sup_left τ) (layer_mono₂ le_sup_right τ))) _
  · rw [intervalIntegral.integral_sub (i _) (i _), integral_rk_shadowLayer, integral_rk_shadowLayer, exc]

theorem exists_descent [IsRich Ω] (x : Monotone X) (y : Monotone Y) {g : ℝ → ℝ} (i : ∀ a b, IntervalIntegrable g volume a b)
    (h : ∀ τ ∈ Ioc 0 1, exc (X (2 * τ)) (Y τ ⊔ X (τ / 2) ⊔ J) ≤ τ * g τ) (n : ℕ) :
    ∃ E : Ω.Sub Unit, rk E ≤ 2 * (∫ τ in (1 / 2) ^ n..1, g τ) ∧ ∀ τ ≤ 1, X τ ≤ Y (2 * τ) ⊔ (X ((1 / 2) ^ n) ⊔ E ⊔ J) := by
  induction n with
  | zero => exact ⟨⊥, by simp, fun τ t => by have := x t; rw [pow_zero]; order⟩
  | succ n ih =>
    have p : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have l : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ, mul_one_div]
    generalize (1 / 2 : ℝ) ^ n = t at *
    obtain ⟨E, r, e⟩ := ih
    obtain ⟨C, -, -, -, c, s⟩ := (rich_top (Ω := Ω)).exists_compl_in (X := Y t ⊔ X (t / 2) ⊔ J) (N := X t) auxiliaryOperator_top trivial
    replace c : X t ≤ Y t ⊔ X (t / 2) ⊔ J ⊔ C := c.ge.trans (sup_le_sup_right inf_le_left _)
    refine ⟨E ⊔ C, ?_, fun τ m => ?_⟩
    · have b := intervalIntegral.integral_mono_on (half_le_self p.le) (intervalIntegrable_const (c := rk C / t)) (i _ _) fun τ m => by
        have q : 0 < τ := by linarith [m.1]
        have := (excess_mono₃ (x (by linarith [m.1] : t ≤ 2 * τ))
          (sup_le_sup_right (sup_le_sup (y m.2) (x (by linarith [m.2] : τ / 2 ≤ t / 2))) J)).trans (h τ ⟨q, m.2.trans l⟩)
        exact (div_le_div_of_nonneg_left (rk_nonneg C) q m.2).trans ((div_le_iff₀' q).2 (s ▸ this))
      rw [intervalIntegral.integral_const, smul_eq_mul, show (t - t / 2) * (rk C / t) = rk C / 2 by field_simp; ring] at b
      linarith [rk_sup_le E C, intervalIntegral.integral_add_adjacent_intervals (i (t / 2) t) (i t 1)]
    obtain a | a := le_total τ (t / 2)
    · have := x a; order
    · have := e τ m; have := y (by linarith : t ≤ 2 * τ); order

theorem gap_le_of_descent [IsRich Ω] (x : Monotone X) (o : ∀ τ, On R (X τ)) (p : 0 < c) (l : c ≤ 1) {g : ℝ → ℝ}
    (i : ∀ a b, IntervalIntegrable g volume a b) (z : ∀ ε > 0, ∃ τ > 0, exc (X τ) J ≤ ε)
    (h : ∀ τ ∈ Ioc 0 1, exc (X (2 * τ)) (lay ⊤ R D (τ * c) ⊔ X (τ / 2) ⊔ J) ≤ τ * g τ) :
    gap (fun τ => X (τ / 2)) (fun τ => lay ⊤ R J (τ * c)) * c ≤ exc D J + 2 * ∫ τ in 0..1, g τ := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨t, q, z⟩ := z ε e
  obtain ⟨n, s⟩ := exists_pow_lt_of_lt_one q one_half_lt_one
  obtain ⟨E, r, b⟩ := exists_descent x (monotone_shadowLayer.monotone_comp_mul_const_price p.le) i h n
  have m : ∫ τ in (1 / 2) ^ n..1, g τ ≤ ∫ τ in 0..1, g τ :=
    intervalIntegral.integral_mono_interval (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ t => nonneg_of_mul_nonneg_right ((exc_nonneg ..).trans (h τ t)) t.1) (i 0 1)
  grw [gap_mono (X' := fun τ => lay ⊤ R (D ⊔ X t ⊔ E ⊔ J) (τ * c)) (monotone_shadowLayer.monotone_comp_mul_const_price p.le) (monotone_shadowLayer.monotone_comp_mul_const_price p.le) ?_ fun _ _ => le_rfl,
    price_gap_comp_mul_le_div monotone_shadowLayer monotone_shadowLayer p l, gap_shadowLayer_le_excess, div_mul_cancel₀ _ p.ne', excess_sup_self₉, excess_sup_le₂, excess_sup_le₂]
  · linarith [excess_le_rk₂ E J]
  refine fun τ u => le_shadowLayer_of_le_sup trivial (o _) (mul_pos u.1 p).le ((b _ (by linarith [u.2])).trans (sup_le_sup ?_ ?_))
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact layer_mono₂ (by order) _
  · have := x s.le; order

theorem gap_match {n q : ℝ} (m : k N) (d : k D) (o : On R N) (oK : On R K) (lK : K ≤ J) (lD : D ≤ J) (l : J ≤ N) (p : 0 < n) (g : 1 < q)
    (h : ∀ Y, k Y → n * exc N (Y ⊔ K) ≤ exc N Y) :
    gap (lay ⊤ R D) (fun τ => lay k R J (τ * (q / n))) ≤ (exc N D - n * exc N J) / (q - 1) := by
  have i (J : Ω.Sub Unit) := (intervalIntegrable_const (c := rk N)).sub (Flags.integrable_rk (monotone_shadowLayer (k := ⊤) (R := R) (J := J)) 0 1)
  have e {J} (l : J ≤ N) : ∫ τ in 0..1, rk N - rk (lay ⊤ R J τ) = exc N J := by
    simp [intervalIntegral.integral_sub intervalIntegrable_const (Flags.integrable_rk (monotone_shadowLayer (k := ⊤) (R := R) (J := J)) 0 1), integral_rk_shadowLayer, exc, l]
  refine (gap_le (((i D).sub ((i J).const_mul n)).div_const (q - 1)) fun τ t => ?_).trans ?_; swap
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (i D) ((i J).const_mul n), intervalIntegral.integral_const_mul, e l, e (lD.trans l)]
  have x : k (lay ⊤ R D τ) := shadowLayer_top_mem d
  have a := excess_mono₃ (layer_mono₂ (k := ⊤) (R := R) lD τ) (le_refl J)
  have u : lay ⊤ R D τ ≤ N := shadowLayer_le trivial o (lD.trans l) t.2
  have ox : On R (lay ⊤ R D τ) := on_shadowLayer
  generalize lay ⊤ R D τ = X at *
  have b := shadowLayer_maximises (k := k) (Y := X ⊔ lay k R J (τ * (q / n))) (Class.sup _ x shadowLayer_mem) (Class.sup _ ox on_shadowLayer) J (τ * (q / n))
  have z : k (lay k R J (τ * (q / n))) ∧ On R (lay k R J (τ * (q / n))) := ⟨shadowLayer_mem, on_shadowLayer⟩
  generalize lay k R J (τ * (q / n)) = Z at *
  have c := shadowLayer_maximises (k := ⊤) (Y := X ⊓ Z ⊔ K) trivial (Class.sup _ (Class.inf _ ox z.2) oK) J τ
  have s := excess_submodular₄ X J Z J
  have f := h _ (k.inf x z.1)
  rw [sup_idem, inf_idem] at s
  rw [exc, exc, sup_eq_left.2 (by order), sup_eq_left.2 (inf_le_left.trans u)] at f
  rw [show exc (X ⊓ Z ⊔ K) J = exc (X ⊓ Z) J by simp only [exc, sup_assoc, sup_eq_right.2 lK]] at c
  have v : q / n * exc X Z ≤ rk (lay ⊤ R J τ) - rk (X ⊓ Z ⊔ K) := le_of_mul_le_mul_left (by rw [exc]; linarith) t.1
  rw [div_mul_eq_mul_div, div_le_iff₀ p] at v
  rw [le_div_iff₀ (sub_pos.2 g)]
  linarith [rk_sup_add_inf X Z, show exc X Z = rk (X ⊔ Z) - rk Z from rfl]

end SteinbergRankThree.Core
