import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.GlobalMinimisers
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.ExactInclusions

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls SteinbergRankThree.Core Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {ψ β E : Profile G} {R U : Set Site} {B C D J K M N Q Z : Ω.Sub Unit} {κ n q u a b : ℝ}

theorem _root_.SteinbergRankThree.Core.excess_sup_inf_source (l : D ≤ N) (n : Indep K N) (m : Indep K M) : exc D (K ⊔ M) = exc D (K ⊔ N ⊓ M) := by
  refine (excess_mono₃ le_rfl (sup_le_sup_left inf_le_right _)).antisymm ?_
  rw [← excess_inf_right_of_le₂ (le_sup_of_le_right (a := K) l) (K ⊔ M), show (K ⊔ N) ⊓ (K ⊔ M) = K ⊔ N ⊓ M by simpa [sup_comm] using (inf_sup_pow n.symm m.symm).symm]

theorem Sees.exists_flag (h : v.Sees ψ κ R M J) (cN : v.const N) (cD : v.const D) (oN : On R N) (oK : On R K) (l : K ≤ N) (z : v.acts ψ K M = 0)
    (stable : ∀ Y, v.const Y → n * exc N (Y ⊔ K) ≤ exc N Y) (n0 : 0 < n) (q1 : 1 < q) (u0 : 0 < u) (u1 : u ≤ 1) (c1 : n * u / q ≤ 1)
    (near : exc D J ≤ κ * a) (size : exc N D ≤ κ * b) :
    ∃ X, Monotone X ∧ (∀ τ, v.const (X τ) ∧ On R (X τ) ∧ X τ ≤ N ∧ X τ ≤ v.floor (τ * u) M) ∧ gap X (v.shade ψ · M) ≤ a ∧
      gap (fun _ => N) X ≤ (b + (b - n * (exc N M - a)) / (q - 1)) / (n * u / q) + a / u := by
  have p := h.pos; have q0 : 0 < q := by linarith
  have q' := sub_pos.2 q1
  have c0 : 0 < n * u / q * κ := by positivity
  have cκ := mul_le_of_le_one_left p.le c1
  have x := (monotone_shadowLayer (k := ⊤) (R := R) (J := N ⊓ D)).monotone_comp_mul_const_price c0.le
  have f := (v.monotone_floor M).monotone_comp_mul_const_price u0.le
  have y (J) := (monotone_shadowLayer (k := v.const) (R := R) (J := J)).monotone_comp_mul_const_price (mul_pos u0 p).le
  refine ⟨fun τ => N ⊓ (lay ⊤ R (N ⊓ D) (τ * (n * u / q * κ)) ⊓ v.floor (τ * u) M), monotone_const.inf (x.inf f), fun τ =>
    ⟨v.const.inf cN (v.const.inf (shadowLayer_top_mem (v.const.inf cN cD)) (v.const_floor ..)), Class.inf _ oN (Class.inf _ on_shadowLayer (v.on_floor h.on _)),
      inf_le_left, inf_le_right.trans inf_le_right⟩, ?_, ?_⟩
  · refine (gap_mono ((monotone_shadowLayer (k := ⊤) (R := R) (J := D)).monotone_comp_mul_const_price p.le) (monotone_shadowLayer.monotone_comp_mul_const_price p.le) (fun τ t => ?_) fun τ _ => h.layer_le_shade τ).trans ?_
    · exact inf_le_right.trans (inf_le_left.trans ((layer_mono₂ inf_le_right _).trans (monotone_shadowLayer (mul_le_mul_of_nonneg_left cκ t.1.le))))
    grw [price_gap_comp_mul_le_div monotone_shadowLayer monotone_shadowLayer p h.le_one, gap_shadowLayer_le_excess, near, mul_div_cancel_left₀ _ p.ne']
  have one := (price_gap_comp_mul_le_div (monotone_const (c := N)) monotone_shadowLayer c0 (cκ.trans h.le_one)).trans
    (div_le_div_of_nonneg_right (integral_excess_shadowLayer_le (k := ⊤) trivial oN (N ⊓ D)) c0.le)
  have two := (price_gap_comp_mul_le_div monotone_shadowLayer (monotone_shadowLayer.monotone_comp_mul_const_price (div_pos q0 n0).le) c0 (cκ.trans h.le_one)).trans (div_le_div_of_nonneg_right
    (gap_match (J := N ⊓ (D ⊔ J)) cN (v.const.inf cN cD) oN oK (le_inf l (le_sup_of_le_right (excess_eq_zero₂.1 (by rw [h.excessEqMulActs₂ oK, z, mul_zero]))))
      (inf_le_inf_left _ le_sup_left) inf_le_left n0 q1 stable) c0.le)
  have three := (gap_mono (Y := fun τ => v.floor (τ * u) M) (y (N ⊓ (D ⊔ J))) (y J) (fun _ _ => le_rfl) fun τ _ => mul_assoc τ u κ ▸ h.layer_le_floor _).trans
    (price_gap_comp_mul_le_div monotone_shadowLayer monotone_shadowLayer (mul_pos u0 p) ((mul_le_of_le_one_left p.le u1).trans h.le_one))
  grw [gap_shadowLayer_le_excess _ J, excess_mono₃ inf_le_right le_rfl, Core.excess_sup_self₉, near] at three
  have low := excess_triangle₄ N (D ⊔ J) J
  rw [Core.excess_sup_self₉, h.excess_const_eq_mul cN oN] at low
  simp only [excess_self_inf₃, show ∀ τ, τ * (n * u / q * κ) * (q / n) = τ * (u * κ) from fun _ => by field_simp] at one two
  refine (gap_triangle monotone_const x ((monotone_const (c := N)).inf (x.inf f))).trans ?_
  grw [one, gap_le (Flags.integrable x f 0 1), ← gap, gap_triangle x (y (N ⊓ (D ⊔ J))) f,
    two, three, size, ← show κ * (exc N M - a) ≤ exc N (D ⊔ J) by linarith]
  · apply le_of_eq; field_simp; ring
  exact fun τ t => ((excess_inf_right_of_le₂ (shadowLayer_le trivial oN inf_le_left ((mul_le_of_le_one_right t.1.le (cκ.trans h.le_one)).trans_lt t.2)) _).trans
    (excess_self_inf₃ ..)).le

variable (v) (m : T ∈ v.frames) (f : S.Fits T E)
include m f

theorem excess_le_of_jets (e : v.floor n⁻¹ (T.K v.pt E) = N) (n1 : 1 < n) (d : Disjoint T.sites U) (cD : v.const D) (l : D ≤ N)
    (oD : On (T.sites ∪ U) D) (z : v.field Z) (oZ : On U Z) (oQ : On (T.sites ∪ U)ᶜ Q) (oB : On Uᶜ B) :
    exc (N ⊓ Q) (D ⊔ B) ≤ (exc (N ⊓ Q) B - n * exc N (T.K v.pt E) * rk Q) * exc ⊤ Z + rk Q * (exc N D + n * exc D (v.jets T E Z)) := by
  obtain ⟨V, sV, cV, oV⟩ := On.exists_countable oQ
  obtain ⟨W, sW, cW, oW⟩ := On.exists_countable oB
  obtain ⟨C, c, o, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const z) ((T.countable.union cV).union cW) (On.mono oZ (by sites [d, sV, sW]))
  have oN : On T.sites N := e ▸ v.on_floor (T.on_K ..) _
  have oC : On T.sitesᶜ C := On.mono o (by grind)
  have rC : rk C = exc ⊤ Z := by have := rk_add_of_isCompl i; simp [exc] at this ⊢; linarith
  have z' : v.dom T Z := ⟨z, On.compl oZ d⟩
  have stable := v.excess_floor_le_mul (v.const.inf cD c) n⁻¹ (T.K v.pt E ⊓ C)
  rw [v.floor_inf c (On.indep_compl (T.on_K ..) oC) (inv_lt_one_of_one_lt₀ n1), e, inf_comm D, excess_inf_right_of_le₂ inf_le_right, le_inv_mul_iff₀ (by linarith)] at stable
  have meet : exc (C ⊓ D) (T.K v.pt E) ≤ exc D (v.jets T E Z) := by
    have j := v.jets_inf m f z' ⟨v.const_le c, oC⟩
    rw [i.inf_eq_bot, v.jets_bot m f, pow_unit, v.jets_const m f c oC] at j
    have t : N ≤ T.space := e ▸ v.floor_le_const (v.const_space m) (T.K_le ..) (inv_lt_one_of_one_lt₀ n1)
    grw [j, ← excess_inf_right_le D _ (T.mark v.pt E C)]
    exact excess_mono₃ (by rw [Frame.mark, pow_unit, pow_unit]; order) le_rfl
  have fill : exc N (T.K v.pt E) * rk C ≤ exc (N ⊓ C) (C ⊓ D ⊔ T.K v.pt E ⊓ C) + exc D (v.jets T E Z) := by
    grw [← excess_inf_eq_mul_rk₂ oN (T.on_K ..) oC, excess_triangle₄ _ (C ⊓ D ⊔ T.K v.pt E ⊓ C), excess_sup_le₂, meet, excess_eq_zero₂.2 inf_le_left, add_zero]
  have a : On Vᶜ N := On.mono oN (by sites [sV]); have b : On Vᶜ D := On.mono oD (by sites [sV])
  have g : On Vᶜ (N ⊓ C) := Class.inf _ a (On.mono o (by grind))
  have q : On Vᶜᶜ Q := by rwa [compl_compl]
  have main : exc (N ⊓ Q) (D ⊔ B) ≤ (exc N D - exc (N ⊓ C) D) * rk Q + exc (N ⊓ Q) B * rk C := by
    grw [excess_triangle₄ _ (Q ⊓ (D ⊔ N ⊓ C)), excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ a (Class.sup _ b g) q, exc_sup_eq_sub_of_le inf_le_left,
      (On.indep_compl oV b).inf_sup (On.indep_compl oV g), excess_sup_sup, excess_eq_zero₂.2 inf_le_right, zero_add, ← inf_assoc, inf_comm Q,
      excess_inf_eq_mul_rk₂ (Class.inf _ (On.mono oN (by grind)) (On.mono oV (by grind))) (On.mono oW (by grind)) o]
  rw [← rC]
  nlinarith [mul_le_mul_of_nonneg_right stable (rk_nonneg Q), mul_le_mul_of_nonneg_right fill (mul_nonneg (by linarith : 0 ≤ n) (rk_nonneg Q))]

omit m f in
theorem integral_excess_shade_mul (e : S.IsCell β) (c : v.field C) (l : 1 ≤ q) : ∫ τ in 0..1, exc ⊤ (v.shade β (τ * q) C) = exc ⊤ C / q := by
  have i := v.integrable_excess_shade e c ⊤
  rw [intervalIntegral.integral_comp_mul_right (fun τ => exc ⊤ (v.shade β τ C)) (by positivity), zero_mul, one_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 1) (i 1 q), v.integral_excess_shade_source e c (Class.top _) le_top,
    intervalIntegral.integral_congr (g := 0) fun τ t => by simp [v.shade_of_one_le e c (Set.uIcc_of_le l ▸ t).1]]
  simp [inv_mul_eq_div]

theorem gap_jets_le (g : S.Fits T β) (s : S.IsCell β.star) (k : S.IsCell ψ) (i : Margin β ψ E) (l : β.area ≤ ψ.area) (c : v.dom T C) {X}
    (x : Monotone X) (t : ∀ τ, X τ ≤ T.space) : gap X (fun τ => v.jets T E (v.shade β.star (τ * (ψ.area / β.area)) C)) ≤
      gap X (v.shade ψ · (T.space ⊓ (T.K v.pt β ⊔ C))) + (E.area / ψ.area - 1) * (T.unit * β.area * exc ⊤ C) := by
  have p := k.pos; have q := β.area_star ▸ s.pos
  have a : v.field (T.space ⊓ (T.K v.pt β ⊔ C)) := v.field.inf (v.const_le (v.const_space m)) (Class.sup _ (v.field_K m β) c.1)
  have i₁ := Flags.integrable x (v.monotone_shade k a) 0 1
  have i₂ := (Flags.integrable (monotone_const (c := ⊤)) ((v.monotone_shade s c.1).monotone_comp_mul_const_price (div_pos p q).le) 0 1).const_mul (T.unit * E.area)
  have i₃ := v.integrable_excess_shade k a T.space 0 1
  refine (gap_le (i₁.add (i₂.sub i₃)) fun τ u => ?_).trans (le_of_eq ?_)
  · have j := v.jets_shade_le (τ := τ) (σ := min (τ * (ψ.area / β.area)) 1) m f g s k i c (Class.top _) (Class.top _) le_top
      ⟨le_min (mul_pos u.1 (div_pos p q)).le zero_le_one, min_le_right ..⟩ (by grw [min_le_left]; apply le_of_eq; field_simp)
    generalize τ * (ψ.area / β.area) = σ at *
    rw [(v.monotone_shade s c.1).map_inf, v.shade_of_one_le s c.1 le_rfl, inf_top_eq, top_inf_eq, top_inf_eq, pow_unit, pow_unit, sup_comm C] at j
    have e := v.excess_jets_jets m f (A := ⊤) (Class.top _) ⟨v.field_shade s c.1 σ, v.on_shade s c.1 c.2 σ⟩
    rw [v.jets_top m f, pow_unit] at e
    have h := excess_submodular₄ T.space (v.jets T E (v.shade β.star σ C)) (X τ) (v.shade ψ τ (T.space ⊓ (T.K v.pt β ⊔ C)))
    rw [sup_eq_left.2 (t τ), inf_eq_right.2 (t τ), sup_eq_right.2 j, inf_eq_left.2 j] at h
    linarith
  rw [intervalIntegral.integral_add i₁ (i₂.sub i₃), intervalIntegral.integral_sub i₂ i₃, intervalIntegral.integral_const_mul,
    v.integral_excess_shade_mul s c.1 ((one_le_div q).2 l), v.integral_excess_shade_source k a (v.const_space m) inf_le_left, excess_self_inf₃,
    excess_sup_eq_mul T.on_space (T.on_K ..) c.2, S.exc_K g, gap]
  field_simp

theorem integral_le_of_jets (g : S.Fits T β) (s : S.IsCell β.star) (k : S.IsCell ψ) (i : Margin β ψ E) (l : β.area ≤ ψ.area)
    (e : v.floor n⁻¹ (T.K v.pt E) = N) (n1 : 1 < n) (d : Disjoint T.sites U) (c : v.field C) (oC : On U C) {X} (x : Monotone X)
    (h : ∀ τ, v.const (X τ) ∧ On (T.sites ∪ U) (X τ) ∧ X τ ≤ N) (oQ : On (T.sites ∪ U)ᶜ Q) (oB : On Uᶜ B) :
    gap (fun _ => N ⊓ Q) (X · ⊔ B) ≤ (exc (N ⊓ Q) B - n * exc N (T.K v.pt E) * rk Q) * (exc ⊤ C / (ψ.area / β.area)) + rk Q * (gap (fun _ => N) X +
      n * (gap X (v.shade ψ · (T.space ⊓ (T.K v.pt β ⊔ C))) + (E.area / ψ.area - 1) * (T.unit * β.area * exc ⊤ C))) := by
  have ν := β.area_star ▸ s.pos
  have ms := (v.monotone_shade s c).monotone_comp_mul_const_price (div_pos k.pos ν).le
  have ds (τ) : v.dom T (v.shade β.star τ C) := ⟨v.field_shade s c τ, v.on_shade s c (On.compl oC d) τ⟩
  have i₁ := (Flags.integrable (monotone_const (c := ⊤)) ms 0 1).const_mul (exc (N ⊓ Q) B - n * exc N (T.K v.pt E) * rk Q)
  have i₂ := Flags.integrable (monotone_const (c := N)) x 0 1
  have i₃ := (Flags.integrable x (fun _ _ l => v.jets_mono m f (ds _) (ds _) (ms l)) 0 1).const_mul n
  have t : N ≤ T.space := e ▸ v.floor_le_const (v.const_space m) (T.K_le ..) (inv_lt_one_of_one_lt₀ n1)
  have q := rk_nonneg Q
  refine (gap_le (i₁.add ((i₂.add i₃).const_mul (rk Q))) fun τ _ =>
    v.excess_le_of_jets m f e n1 d (h τ).1 (h τ).2.2 (h τ).2.1 (ds _).1 (v.on_shade s c oC _) oQ oB).trans ?_
  grw [intervalIntegral.integral_add i₁ ((i₂.add i₃).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add i₂ i₃, intervalIntegral.integral_const_mul, v.integral_excess_shade_mul s c ((one_le_div ν).2 l),
    ← v.gap_jets_le m f g s k i l ⟨c, On.compl oC d⟩ x fun τ => (h τ).2.2.trans t, gap, gap]

omit f in
theorem exists_sees_narrow {T₀ : Frame Ω G P} {η : ℝ} (fβ : S.Fits T β) (zβ : β ≠ 0) (m₀ : T₀ ∈ v.frames) (f₀ : S.Fits T₀ ψ) (z : ψ ≠ 0)
    (a₀ : ψ.area ≤ T₀.width ^ 2) (cU : U.Countable) (d : Disjoint T.sites U) (d₀ : Disjoint T₀.sites (T.sites ∪ U)) (c : v.field C) (oC : On U C)
    (r : 0 < exc ⊤ C) (η0 : 0 < η) (radius : ∀ᶠ α : Profile G in thin G,
      α.area * (v.pad T₀ α * (v.pad T β * sys ⊤ C)).hull v.const (4 * T.width ^ 2 / α.area) ≤ (1 + η) * T.width ^ 2 ∧
        (1 - η) * T.width ^ 2 ≤ α.area * (v.pad T₀ α * (v.pad T β * sys ⊤ C)).hull v.const (T.width ^ 2 / α.area)) :
    ∃ κ J D, v.Sees ψ κ (T.sites ∪ U) (T.space ⊓ (T.K v.pt β ⊔ C)) J ∧ v.const D ∧
      exc D J ≤ κ * (η * (T.unit * β.area * exc ⊤ C) + η * (T.unit * β.area * exc ⊤ C)) ∧
        exc T.space D ≤ κ * ((1 + η) * T.width ^ 2 * (T.unit * β.area * exc ⊤ C) / ψ.area) := by
  have w := T.width_pos; have u := T.unit_pos; have μ := (f₀.isCell z).pos; have ν := (fβ.isCell zβ).pos
  have oT {X : Ω.Sub Unit} (o : On T.sites X) : On (T.sites ∪ U) X := On.mono o Set.subset_union_left
  have oM := Class.sup _ (oT (T.on_K v.pt β)) (On.mono oC Set.subset_union_right)
  have fM := Class.sup _ (v.field_K m β) c
  have rank : exc T.space (T.K v.pt β ⊔ C) = T.unit * β.area * exc ⊤ C := by rw [excess_sup_eq_mul T.on_space (T.on_K ..) (On.compl oC d), S.exc_K fβ]
  obtain ⟨α, sees, ⟨up, down⟩, fα, kα, thin⟩ := ((v.thin_sees m₀ f₀ z a₀ (v.field.inf (v.const_le (v.const_space m)) fM) (T.countable.union cU)
    (Class.inf _ (oT T.on_space) oM) d₀ (by positivity : 0 < η * (T.unit * β.area * exc ⊤ C))).and <| radius.and <|
      (S.thin_fits (v.subset m₀)).and <| S.thin_isCell.and (thin_area_lt (by positivity : 0 < 4 * T.width ^ 2))).exists
  obtain ⟨Y, y, l, oY, a, a0, b, -, ha, hb, cost, least⟩ :=
    v.exists_pad_relations m₀ fα kα.ne_zero (v.const_space m) (by rw [rank]; positivity) d₀ (oT T.on_space) oM thin
  rw [show sys T.space (T.K v.pt β ⊔ C) = v.pad T β * sys ⊤ C by rw [pad, sys_mul T.on_space (T.on_K ..) (Class.top _) (On.compl oC d), inf_top_eq]] at cost least
  have aw := mul_nonneg (sq_nonneg T.width) a0
  have a1 : a ≤ η := le_of_mul_le_mul_left (by linarith [least _ (sq_nonneg T.width)]) (pow_pos w 2)
  have b1 : b ≤ (1 + η) * T.width ^ 2 := by linarith
  obtain ⟨κ, J, D, h, cD, -, near, size⟩ := sees y (l.trans inf_le_left) le_rfl oY
  have κ0 := h.pos
  grw [← excess_sup_inf_source (l.trans inf_le_right) (On.indep (T₀.on_K ..) (oT T.on_space) d₀) (On.indep (T₀.on_K ..) oM d₀),
    ha, rank, a1] at near
  exact ⟨κ, J, D, h, cD, near, by grw [size _ (oT T.on_space), hb, rank, b1]⟩

end SteinbergRankThree.Surface.Var
