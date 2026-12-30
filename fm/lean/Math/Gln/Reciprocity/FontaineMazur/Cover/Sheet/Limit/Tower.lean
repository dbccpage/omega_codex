import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit.DegreeOneShifts
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Separation
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

theorem dist_inf_same_le (U U' R : E.Sub) : dist (U ⊓ R) (U' ⊓ R) ≤ dist U U' := by
  simpa using dist_inf_inf_le_add U U' R R

theorem nearHeight_of_small_shift [E.IsNeutral] {R R' C Z U : E.Sub} {δ : Λ} {d a b s x ε h : ℝ} (pos : 0 < d)
    (le : R' ≤ R) (hU : U ≤ R') (span : R' ⊔ C = ⊤) (hδ : 0 ≤ δ) (touch : R'.red δ ≤ (R ⊓ C).red δ) (hs : 0 ≤ s)
    (deep : s ≤ size δ) (degU : U.DegGE (-(a / d))) (degC : (R ⊓ C).DegGE (-(b / d)))
    (near : d * dist U (Z ⊓ R') + 2 * (d * relVal C Z) ≤ ε) (hx : x ≤ d * val Z - d * val C - ε)
    (sum : a + b - s * x ≤ h) : NearHeight d (Z ⊓ R) ε h := by
  have eq : (Z ⊔ C) ⊓ R' ⊔ R ⊓ C = (Z ⊔ C) ⊓ R := by
    rw [inf_sup_assoc_of_le _ (inf_le_right.trans le_sup_right), inf_comm R, ← sup_inf_assoc_of_le _ le, span, top_inf_eq]
  have gap : dist Z (Z ⊔ C) = relVal C Z := by rw [dist_of_le le_sup_left, relVal_eq_val_sup_sub, sup_comm]
  have close : dist (U ⊔ R ⊓ C) (Z ⊓ R) ≤ dist U (Z ⊓ R') + 2 * relVal C Z := by
    have := dist_sup_sup_le_add U ((Z ⊔ C) ⊓ R') (R ⊓ C) (R ⊓ C)
    rw [eq, dist_self] at this
    linarith [dist_inf_same_le Z (Z ⊔ C) R, dist_inf_same_le Z (Z ⊔ C) R', dist_triangle U (Z ⊓ R') ((Z ⊔ C) ⊓ R'),
      dist_triangle_right (U ⊔ R ⊓ C) (Z ⊓ R) ((Z ⊔ C) ⊓ R)]
  replace close : d * dist (U ⊔ R ⊓ C) (Z ⊓ R) ≤ ε := by linarith [mul_le_mul_of_nonneg_left close pos.le]
  have rel : val Z - val C - dist (U ⊔ R ⊓ C) (Z ⊓ R) ≤ relVal U (R ⊓ C) := by
    rw [relVal_eq_val_sup_sub]
    linarith [neg_le_of_abs_le (abs_val_sub_val_le (U ⊔ R ⊓ C) (Z ⊓ R)), val_sup_add_val_inf Z R, val_sup_add_val_inf R C,
      val_mono ((le_top (a := Z ⊔ R)).trans (span.ge.trans (sup_le_sup_right le C)))]
  replace rel : x / d ≤ relVal U (R ⊓ C) := (div_le_iff₀' pos).2 (by linarith [mul_le_mul_of_nonneg_left rel pos.le])
  have gain := liouville degU.1 degC.1 hδ
  rw [contact_of_red_le ((Bundle.Sub.red_mono hU δ).trans touch)] at gain
  replace sum := div_le_div_of_nonneg_right sum pos.le
  rw [sub_div, add_div, mul_div_assoc] at sum
  refine ⟨_, close, degU.1.sup degC.1, ?_⟩
  linarith [Bundle.IsNeutral.deg_nonpos (degU.1.inf degC.1), degU.2, degC.2, mul_le_mul_of_nonneg_left rel hs,
    mul_le_mul_of_nonneg_right deep (relVal_nonneg U (R ⊓ C))]

namespace IsTower

variable {d : ℕ → ℝ} {S : ℕ → (Pt OneSheet → ℝ) → E.Sub} {Z : ℕ → (Pt K → ℝ) → E.Sub} {L D D' : Pt K → ℝ} {c : ℝ → ℝ}
  {ε η : ℝ}

def cut (_ : IsTower V d S Z) (n : ℕ) (u : ℝ) (D : Pt K → ℝ) : E.Sub := Z n (left (.central u) D) ⊓ shiftSub (d n) (S n) 1

variable (h : IsTower V d S Z)
include h

theorem isPrecurve (n : ℕ) : IsPrecurve P.line (d n) (S n) := (h.isWeakCurve n).toIsPrecurve

theorem scale (n : ℕ) {a b : ℝ} (le : a ≤ b) : d n * a ≤ d n * b := mul_le_mul_of_nonneg_left le (h.isPrecurve n).pos.le

theorem relVal_base_le (hc : Weil.IsTest c) (h0 : 0 ≤ c) (hD : IsBump D) (le : D ≤ base c) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop, d n * relVal (S n (base (translate u c))) (Z n (left (.central u) D)) ≤ ε := by
  have bump := isBump_base (K := K) h0 hc.continuous hc.hasCompactSupport
  filter_upwards [h.map_sup hD bump _ (half_pos pos), h.map_base bump _ (half_pos pos)] with n a b
  filter_upwards [a, b] with u a b
  rw [sup_of_le_right le] at a
  have key (C U W : E.Sub) : relVal C U ≤ dist W (U ⊓ W) + dist W C := by
    linarith [relVal_mono (le_refl C) (inf_le_left : U ⊓ W ≤ U), dist_eq_relVal_add_relVal C (U ⊓ W),
      relVal_nonneg (U ⊓ W) C, dist_triangle_left C (U ⊓ W) W]
  exact (h.scale n (key _ _ (Z n (left (.central u) (base c))))).trans (by linarith)

theorem dist_cut_le (hD : IsBump D) (hD' : IsBump D') (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop, d n * dist (h.cut n u D) (h.cut n u D') ≤ (∫ x, |D x - D' x|) + ε := by
  have pos : 0 < ε / 6 := by positivity
  filter_upwards [h.map_sup hD hD' _ pos, h.val_eq hD _ pos, h.val_eq hD' _ pos, h.val_eq (hD.sup hD') _ pos] with n a b c e
  filter_upwards [a, b, c, e] with u a b c e
  refine (h.scale n (dist_inf_same_le ..)).trans ?_
  rw [dist_eq_val_add_sub]
  linarith [(h.scale n (le_of_abs_le (abs_val_sub_val_le _ _))).trans a, neg_le_of_abs_le b, neg_le_of_abs_le c,
    le_of_abs_le e, deg_sup_add_deg_inf hD.integrable hD'.integrable, deg_sup_sub_deg_inf hD.integrable hD'.integrable]

theorem cut_sup (hD : IsBump D) (hD' : IsBump D') (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop, d n * dist (h.cut n u (D ⊔ D')) (h.cut n u D ⊓ h.cut n u D') ≤ ε :=
  (h.map_sup hD hD' _ pos).mono fun n a => a.mono fun u a => by
    simp only [cut, ← inf_inf_distrib_right]
    exact (h.scale n (dist_inf_same_le ..)).trans a

theorem cut_base (hc : Weil.IsTest c) (h0 : 0 ≤ c) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop, d n * dist (h.cut n u (base c)) (behind (d n) (S n) 1 u c) ≤ ε := by
  filter_upwards [h.map_base (isBump_base h0 hc.continuous hc.hasCompactSupport) _ pos] with n a
  filter_upwards [a, eventually_behind_eq (h.isPrecurve n) (h.one_le n) hc h0] with u a eq
  rw [eq, inf_comm]
  exact (h.scale n (dist_inf_same_le ..)).trans a

theorem contact_le {δ : ℝ} (hD : IsBump D) (adm : Admissible 1 D) (p : ℕ) (hδ : 0 ≤ δ) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop,
      d n * contact ((δ * exp u) • P p) (Z n (left (.central u) D)) (shiftSub (d n) (S n) 1) ≤ ε * exp u := by
  obtain ⟨c, hc, h0, le, lt⟩ := hD.exists_test_base adm
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (1 + δ * size (P p))
  filter_upwards [h.relVal_base_le hc h0 hD le hη] with n a
  have hd := (h.isPrecurve n).pos
  filter_upwards [a, eventually_relVal_red_sup_le (h.isWeakCurve n) (isDivisor_unitTest (h.one_le n)) (.of_isTest hc h0)
    (by rw [Weil.deg_smul, deg_unitTest]; linarith) p hδ (div_pos hη hd)] with u a b
  have nn : 0 ≤ (δ * exp u) • P p := smul_nonneg (by positivity) (P.nonneg p)
  have key {δ : Λ} (nn : 0 ≤ δ) (U R C : E.Sub) :
      contact δ U R ≤ relVal E.o (R.red δ ⊔ C.red δ) + size δ * relVal C U := by
    rw [← relVal_red_sup nn, sup_comm (R.red δ)]
    exact (relVal_triangle _ (C.red δ ⊔ R.red δ) _).trans (add_le_add (relVal_mono (Bundle.Sub.red_le_o nn _) le_rfl)
      ((relVal_sup_sup_le ..).trans (lengthMod_le nn C U)))
  refine (h.scale n (key nn _ (S n (base ((d n - 1) • unitTest))) (S n (base (translate u c))))).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hd] at b
  replace a := mul_le_mul_of_nonneg_left a (size_nonneg nn)
  rw [size_smul] at a ⊢
  linarith [mul_le_mul_of_nonneg_right small.le (exp_pos u).le]

theorem cut_fermat {p : ℕ} {j : ℤ} {δ : ℝ} {g : K} (good : law.Good p) (hj : j ≠ 0) (hδ : 0 < δ) (hL : IsBump L)
    (hD : IsBump D) (hD' : IsBump D') (adm : Admissible 1 (L + D')) (dom : Dominates (Pt.frob p g ^ j) δ D D')
    (pos : 0 < ε) : ∃ ρ > 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball g ρ → ∀ η > 0, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
      d n * lengthMod (exp u • δ • V.above p A) (h.cut n u (L + D)) (h.cut n u (L + D')) / exp u ≤
        ε * size (δ • V.above p A) + η := by
  obtain ⟨ρ, hρ, k⟩ := h.fermat good hj hδ hL hD hD' dom ε pos
  refine ⟨ρ, hρ, fun A hA sub η hη => ?_⟩
  filter_upwards [k A hA sub, h.contact_le (hL.add hD') adm p hδ.le hη] with n a b
  filter_upwards [a, b] with u a b
  have key {δ δ' : Λ} (nn : 0 ≤ δ) (le : δ ≤ δ') (U U' R : E.Sub) :
      lengthMod δ (U ⊓ R) (U' ⊓ R) ≤ lengthMod δ U U' + contact δ' U' R := by
    linarith [lengthMod_inf_le nn (U ⊓ R) U' R, lengthMod_of_le (inf_le_right : U ⊓ R ≤ R) δ, contact_mono nn le U' R,
      lengthMod_mono (le_refl δ) (inf_le_left : U ⊓ R ≤ U) (le_refl U')]
  have nn : 0 ≤ δ * exp u := by positivity
  rw [div_le_iff₀ (exp_pos u), smul_smul, mul_comm _ δ]
  refine (h.scale n (key (smul_nonneg nn (V.above_nonneg p hA)) (smul_le_smul_of_nonneg_left (V.above_le p hA) nn) ..)).trans ?_
  rw [size_smul] at a ⊢
  linarith

theorem height_shift (hD : IsBump D) (pos : 0 < ε) : ∃ C > 0, ∀ t > (0 : ℝ), ∀ e ≥ C * t, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
    ∃ U ≤ shiftSub (d n) (S n) e, d n * dist U (Z n (left (.central u) (t • D)) ⊓ shiftSub (d n) (S n) e) ≤ ε * t ∧
      U.DegGE (-(C * e * t * exp u / d n)) := by
  obtain ⟨C, hC, k⟩ := h.height hD ε pos
  refine ⟨C, hC, fun t ht e he => ?_⟩
  filter_upwards [k t ht e he, h.tendsto.eventually_ge_atTop e] with n k le
  exact k _ (isTest_unitTest.smul _) (isDivisor_unitTest le).1 (by rw [Weil.deg_smul, deg_unitTest, mul_one])

theorem cut_approx (hD : IsBump D) (pos : 0 < ε) :
    ∃ a, ∀ᶠ n in atTop, ∀ᶠ u in atTop, NearHeight (d n) (h.cut n u D) ε (a * exp u) := by
  obtain ⟨C, hC, k⟩ := h.height_shift hD pos
  refine ⟨C * (C + 1) + 1, ?_⟩
  filter_upwards [k 1 one_pos (C + 1) (by linarith), h.tendsto.eventually_ge_atTop (C + 1)] with n k le
  have hS := h.isPrecurve n
  have := hS.isNeutral
  have fin : (shiftSub (d n) (S n) 1).FinDeg :=
    hS.finDeg_base (isTest_unitTest.smul _).regular (isDivisor_unitTest (h.one_le n)).1
  filter_upwards [k, eventually_const_le_mul_exp (-(shiftSub (d n) (S n) 1).deg) (inv_pos.2 hS.pos)] with u ⟨U, _, near, deg⟩ far
  replace near := (h.scale n (dist_inf_same_le _ _ (shiftSub (d n) (S n) 1))).trans near
  rw [inf_assoc, inf_of_le_right (shiftSub_mono hS le (by linarith)), one_smul, mul_one] at near
  exact ⟨_, near, (deg.inf ⟨fin, le_rfl⟩).mono (by simp only [div_eq_mul_inv]; linarith)⟩

theorem cut_thin (hη : 0 < η) : ∃ θ > 0, ∀ c, Weil.IsTest c → 0 ≤ c → (∀ v, c v ≠ 0 → |v| ≤ θ) →
    ∀ χ, IsBump χ → χ ≤ base c → ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ᶠ u in atTop,
      NearHeight (d n) (h.cut n u (t • χ)) (t * ε) (t * (deg χ + η * Weil.deg c + ε) * exp u) := by
  have small (a : ℝ) {b : ℝ} (pos : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, a * t < b :=
    nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually (gt_mem_nhds pos))
  obtain ⟨κ, (hκ : 0 < κ), κη, κ1⟩ := (eventually_mem_nhdsWithin.and ((small 3 hη).and (small 2 one_pos))).exists
  have rest := isDivisor_unitTest (show κ ≤ 1 by linarith)
  obtain ⟨θ, hθ, touches⟩ := exists_touches_atTop P.line (a := 1 - 2 * κ) (isTest_unitTest.smul (1 - κ)).continuous rest.2
    rest.1 (by rw [Weil.deg_smul, deg_unitTest]; linarith)
  refine ⟨min θ (log (1 + κ)), lt_min hθ (log_pos (by linarith)), fun c hc h0 lives χ hχ below ε pos => ?_⟩
  have div := BaseCurve.IsDivisor.of_isTest hc h0
  have weight := (div.base (K := K)).wt_le (u := 0) (R := log (1 + κ)) fun x hx => by
    simpa using (le_min_iff.1 (lives x.u hx)).2
  rw [wt_base, deg_base, zero_add, exp_log (by linarith)] at weight
  obtain ⟨τ, top⟩ := hc.continuous.bddAbove_range_of_hasCompactSupport hc.hasCompactSupport
  have pos' : 0 < ε / 8 := by positivity
  obtain ⟨C, hC, k⟩ := h.height_shift hχ pos'
  obtain ⟨e, (he : 0 < e), eκ, eC⟩ := (eventually_mem_nhdsWithin.and ((small 1 hκ).and (small C pos'))).exists
  filter_upwards [self_mem_nhdsWithin, small C he, small (Weil.deg c) he, small τ hθ, small (2 * Weil.Q c) pos']
    with t (ht : 0 < t) tC tdeg tτ tQ
  have div' := div.smul ht.le
  have room : Weil.deg (t • c) < e := by rw [Weil.deg_smul]; linarith
  filter_upwards [k t ht e tC.le, h.val_eq (hχ.smul ht.le) _ (mul_pos pos' ht), h.relVal_base_le (hc.smul t) div'.1
    (hχ.smul ht.le) (smul_le_smul_of_nonneg_left below ht.le) (mul_pos pos' ht)] with n k codim contains
  have hS := h.isPrecurve n
  have := hS.isNeutral
  have one := h.one_le n
  filter_upwards [k, codim, contains, touches 0, eventually_behind_eq hS one (hc.smul t) div'.1,
    eventually_shiftSub_sup hS (show e ≤ _ by linarith) (hc.smul t) div'.1 room.le,
    eventually_degGE_behind hS one (hc.smul t) div'.1 (by linarith) (mul_pos pos' ht)]
    with u ⟨U, hU, near, degU⟩ codim contains ⟨δ, deep, touches⟩ eq span degC
  have touch : (shiftSub (d n) (S n) κ).red δ ≤ (behind (d n) (S n) 1 u (t • c)).red δ := by
    rw [shiftSub, ← sub_add_sub_cancel (d n) 1 κ, add_smul]
    exact touches.red_le hS (isDivisor_unitTest one).base (div'.translate u).base
      (fun x => (mul_le_mul_of_nonneg_left (top (mem_range_self _)) ht.le).trans (by linarith))
      (fun x hx => (le_min_iff.1 (lives _ (right_ne_zero_of_mul hx))).1)
      (admissible_base ((isDivisor_unitTest one).add (div'.translate u)).2 (by rw [deg_unitTest_add one div']; linarith))
  rw [eq] at touch degC
  have dim := hS.val_base (div'.translate u).2 (div'.translate u).1
  rw [Weil.deg_translate, max_eq_left (by linarith), Weil.deg_smul] at dim
  rw [deg_smul] at codim
  refine (nearHeight_of_small_shift (Z := Z n (left (.central u) (t • χ))) (ε := 3 * (ε / 8 * t))
    (x := t * (Weil.deg c - deg χ - ε / 2)) hS.pos (shiftSub_mono hS one (by linarith)) hU span touches.nonneg
    ((Bundle.Sub.red_mono (shiftSub_mono hS (by linarith) (by linarith)) δ).trans touch)
    (mul_nonneg (by linarith) (exp_pos u).le) deep degU degC (by linarith) (by linarith [le_of_abs_le codim]) ?_).imp
    fun Y h => ⟨h.1.trans (by linarith [mul_pos ht pos]), h.2⟩
  have : C * e + ((1 - t * Weil.deg c) * Weil.wt c + 2 * Weil.Q c * t + ε / 8) -
      (1 - 2 * κ) * (Weil.deg c - deg χ - ε / 2) ≤ deg χ + η * Weil.deg c + ε := by
    linarith [mul_nonneg (mul_nonneg ht.le div.deg_nonneg) (Weil.wt_nonneg h0), mul_nonneg hκ.le hχ.isDivisor.deg_nonneg,
      mul_pos hκ pos, mul_le_mul_of_nonneg_right κη.le div.deg_nonneg]
  rw [Weil.deg_smul, Weil.wt_smul, Weil.Q_smul]
  linarith [mul_le_mul_of_nonneg_left this (mul_pos ht (exp_pos u)).le]

end IsTower

end FontaineMazurTheory.Cover.Sheet
