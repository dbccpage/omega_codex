import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Minimisers.ProductRelations

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Hulls SteinbergRankThree.Core Filter Topology MeasureTheory Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {ψ : Cell G} {R U : Set Site} {A B J M N Y Z : Ω.Sub Unit} {ε κ : ℝ}

theorem Sees.excess_sup_eq_mul_acts_sub (h : v.Sees ψ κ R M J) (y : On R Y) (z : On R Z) : exc Y (Z ⊔ J) = κ * (v.acts ψ (Y ⊔ Z) M - v.acts ψ Z M) := by
  rw [excess_sup_eq_sub₃, h.excessEqMulActs z, h.excessEqMulActs (Class.sup _ y z), mul_sub]

variable (v)

theorem integral_excess_shade_source (e : S.IsCell ψ) (a : v.field A) (n : v.const N) (l : A ≤ N) : ∫ τ in 0..1, exc N (v.shade ψ τ A) = exc N A := by
  have i := SteinbergRankThree.Flags.integrable_rk (v.monotone_shade e a) 0 1
  refine ((v.integral_excess_shade_le e a N).trans (v.acts_const_left e a n).le).antisymm ?_
  grw [← intervalIntegral.integral_mono_on zero_le_one ((intervalIntegrable_const (c := rk N)).sub i) (v.integrable_excess_shade e a N 0 1)
    fun τ _ => sub_le_sub_right (rk_mono le_sup_left) _]
  simp [intervalIntegral.integral_sub intervalIntegrable_const i, v.integral_rk_shade e a, excess_of_ge₂ l]


theorem eventually_gap_le {ρ K c : ℝ} (e : 0 < ε) (K1 : 1 ≤ K) (big : 12 * (1 + ρ) ^ (2 * G.m) ≤ ε * K) (c0 : 0 < c) (c1 : c ≤ 1 / (2 * K))
    (k : S.IsCell ψ) : ∀ᶠ w : Width in atTop,
    ∀ {A B : Ω.Sub Unit} {U R : Set Site} {X : ℝ → Ω.Sub Unit} {g : ℝ → ℝ}, v.field A → 0 < exc ⊤ A → R.Countable → U ⊆ R → On U B → On Uᶜ A →
      On R A → v.Spread (ε / 12) ρ w (sys ⊤ B) → Monotone X → (∀ τ, On R (X τ)) → (∀ a b, IntervalIntegrable g volume a b) →
        (∃ C, ∀ τ > 0, v.acts ψ (X τ) (A ⊔ B) ≤ C * τ) →
          (∀ τ > 0, v.acts ψ (X (2 * τ) ⊔ (v.floor (τ * c * (ψ.area / G.vol w)) B ⊔ X (τ / 2))) (A ⊔ B) -
            v.acts ψ (v.floor (τ * c * (ψ.area / G.vol w)) B ⊔ X (τ / 2)) (A ⊔ B) ≤ τ * g τ) →
              gap (fun τ => X (τ / 2)) (v.shade ψ · (A ⊔ B)) ≤ ε * exc ⊤ (A ⊔ B) + 2 * ∫ τ in 0..1, g τ := by
  have K0 : 0 < K := by linarith
  have μ := k.pos
  obtain ⟨w₀, p₀, frame⟩ := v.exists_spectator_width k
  filter_upwards [G.tendsto_vol.eventually_gt_atTop 1, eventually_ge_atTop w₀] with w w1 wide A B U R X g a pA r s oB oA oR deg x oX i ⟨C, small⟩ layer
  obtain ⟨T, m, rfl, f, area, d⟩ := frame r
  have w0 : 0 < G.vol w := by linarith
  have ⟨_, b, pB⟩ := Sys.over_sys.1 deg.over
  have rank : exc ⊤ (A ⊔ B) = exc ⊤ B * exc ⊤ A := by rw [sup_comm, excess_sup_eq_mul (Class.top _) oB oA]
  have Kw := one_le_mul_of_one_le_of_one_le K1 w1.le
  obtain ⟨α, sees, hull, fα, kα, tiny⟩ := ((v.thin_sees m f k.ne_zero area (Class.sup _ a b) r (Class.sup _ oR (On.mono oB s)) d
    (by positivity : 0 < ε / 3 * (exc ⊤ B * exc ⊤ A))).and <| (deg.hull_le (c := 1) .one m (by simpa) (by positivity : 0 < ε / 12)).and <| (S.thin_fits (v.subset m)).and <|
      S.thin_isCell.and (tendsto_area_thin.eventually_lt_const (by positivity : 0 < (K * G.vol w)))).exists
  obtain ⟨Y, y, l, oY, p, p0, q, q0, share, corank, cost, -⟩ :=
    v.exists_pad_relations m fα kα.ne_zero (Class.top _) pB (d.mono_right s) (Class.top _) oB tiny
  replace cost : q + (K * G.vol w) * p ≤ ε / 3 * (K * G.vol w) := by
    rw [one_mul] at hull
    linear_combination cost + hull _ (zero_le_one.trans Kw) + G.vol w / 12 * big + ε / 12 * Kw
  have hp : p ≤ ε / 3 := le_of_mul_le_mul_left (by linarith) (by positivity : 0 < (K * G.vol w))
  have hq : q ≤ ε / 3 * (K * G.vol w) := (le_add_of_nonneg_right (by positivity)).trans cost
  obtain ⟨κ, J, D, h, cD, oD, near, size⟩ := sees y (l.trans inf_le_left) s oY
  have κ0 := h.pos
  rw [sup_comm A, ← sup_assoc, excess_sup_eq_mul oY (Class.sup _ (On.mono (T.on_K ..) Set.subset_union_left) (On.mono oB Set.subset_union_right))
    (On.mono (On.inter oA oR) (by sites [d])), mul_div_right_comm, share] at near
  have j := SteinbergRankThree.Flags.integrable (monotone_const (c := ⊤)) ((monotone_shadowLayer (k := ⊤) (R := R) (J := D)).monotone_comp_mul_const_price κ0.le)
  have mean : ∫ τ in 0..1, exc ⊤ (lay ⊤ R D (τ * κ)) ≤ q * exc ⊤ B / ψ.area := (price_gap_comp_mul_le_div monotone_const monotone_shadowLayer κ0 h.le_one).trans <| by
    grw [gap, integral_excess_shadowLayer_le trivial (Class.top _), size _ (Class.top _), corank, mul_div_cancel_left₀ _ κ0.ne']
  have main := gap_le_of_descent (J := J) (D := D) x oX κ0 h.le_one
    (fun a b => ((i a b).add ((j a b).const_mul (c * (ψ.area / G.vol w) * exc ⊤ A))).const_mul κ) (fun η n => ?_) fun τ t => ?_
  · refine (gap_mono (x.comp (monotone_div_right_of_nonneg two_pos.le)) (monotone_shadowLayer.monotone_comp_mul_const_price κ0.le) (fun _ _ => le_rfl)
      fun τ _ => h.layer_le_shade τ).trans (le_of_mul_le_mul_right (main.trans ?_) κ0)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i 0 1) ((j 0 1).const_mul _), intervalIntegral.integral_const_mul]
    grw [near, mean, hp, hq, c1, rank]; apply le_of_eq; field_simp; ring
  · obtain ⟨τ, t, l⟩ := exists_pos_mul_lt n (κ * C)
    exact ⟨τ, t, by grw [h.excessEqMulActs (oX τ), small τ t, ← mul_assoc, l]⟩
  have t := t.1
  have z := v.const_floor (τ * c * (ψ.area / G.vol w)) B
  have oZ := v.on_floor oB (τ * c * (ψ.area / G.vol w))
  have u : v.const (lay ⊤ R D (τ * κ)) := shadowLayer_top_mem cD
  have stable := v.excess_floor_le_mul u (τ * c * (ψ.area / G.vol w)) B
  replace layer := layer τ t
  generalize v.floor _ B = Z at *
  have two : exc Z (lay ⊤ R D (τ * κ) ⊔ J) = κ * (exc Z (lay ⊤ R D (τ * κ) ⊔ B) * exc ⊤ A) := by
    rw [h.excess_sup_eq_mul_acts_sub (On.mono oZ s) on_shadowLayer, v.acts_const_left k h.mem u, v.acts_const_left k h.mem (Class.sup _ z u), ← excess_sup_eq_sub₃, sup_comm A,
      ← sup_assoc, excess_sup_eq_mul oZ (Class.sup _ (oD _) oB) oA]
  grw [excess_triangle₄ _ (Z ⊔ X (τ / 2) ⊔ J), h.excess_sup_eq_mul_acts_sub (oX _) (Class.sup _ (On.mono oZ s) (oX _)), layer, sup_assoc Z, excess_sup_le₂,
    excess_eq_zero₂.2 (show X (τ / 2) ⊔ J ≤ _ ⊔ X (τ / 2) ⊔ J from sup_le_sup_right le_sup_right _), excess_mono₃ (le_refl Z) (sup_le_sup_right le_sup_left J),
    two, stable, excess_mono₃ (le_top (a := Z)) le_rfl]
  apply le_of_eq; ring

theorem eventually_le_integral_floor {ρ K : ℝ} (K1 : 1 ≤ K) (big : 24 * (1 + ρ) ^ (2 * G.m) ≤ K) (k : S.IsCell ψ) : ∀ᶠ w : Width in atTop,
    ∀ {A B : Ω.Sub Unit}, v.field A → v.field B → Indep A B → v.Spread (1 / 2 / 12) ρ w (sys ⊤ B) →
      1 / (2 * K) / 8 * exc ⊤ (A ⊔ B) ≤ ∫ τ in 0..1, exc ⊤ (v.shade ψ τ (A ⊔ B) ⊔ v.floor (τ * (ψ.area / G.vol w)) B) := by
  have p : 0 < 1 / (2 * K) := by positivity
  have l : 1 / (2 * K) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h := v.eventually_gap_le (ρ := ρ) one_half_pos K1 (by linarith) p le_rfl k
  generalize 1 / (2 * K) = c at *
  filter_upwards [h, Width.eventually_pos] with w h w0 A B a b i deg
  obtain rfl | n := eq_or_ne A ⊤
  · simpa using intervalIntegral.integral_nonneg zero_le_one fun _ _ => exc_nonneg ..
  have u := div_pos k.pos (G.vol_pos w0)
  generalize ψ.area / G.vol w = t at *
  obtain ⟨V, U, cV, cU, d, oV, oB⟩ := i.exists_countable
  have m := Class.sup _ a b
  have ms := v.monotone_shade k m
  have mz := (v.monotone_floor B).monotone_comp_mul_const_price u.le
  have h := h (X := fun τ => v.floor (τ * (c / 2) * t) B) (g := 0) a ((exc_nonneg ..).lt_of_ne' (by simpa)) (cU.union cV) Set.subset_union_left oB (On.compl oV d.symm)
    (On.mono oV Set.subset_union_right) deg (mz.monotone_comp_mul_const_price (by positivity)) (fun _ => v.on_floor (On.mono oB Set.subset_union_left) _)
    (fun _ _ => intervalIntegrable_const) ⟨c / 2 * t, fun τ _ => ?_⟩ fun τ _ => by simp [show 2 * τ * (c / 2) = τ * c by ring]
  · have q : 0 < c / 4 := by positivity
    have x := price_gap_comp_mul_le_div (monotone_const (c := ⊤)) (ms.sup mz) q (by linarith)
    have y := gap_triangle (monotone_const (c := ⊤)) ((ms.sup mz).monotone_comp_mul_const_price q.le) ms
    have z := gap_le (X := fun τ => v.shade ψ (τ * (c / 4)) (A ⊔ B) ⊔ v.floor (τ * (c / 4) * t) B) (Y := (v.shade ψ · (A ⊔ B)))
      (SteinbergRankThree.Flags.integrable (mz.monotone_comp_mul_const_price q.le) ms 0 1) fun τ t => by grw [excess_sup_le₂, excess_eq_zero₂.2 (ms (by nlinarith [t.1])), zero_add]
    simp only [gap, Pi.sup_apply, Pi.zero_apply, intervalIntegral.integral_zero, show ∀ τ, τ / 2 * (c / 2) = τ * (c / 4) from fun _ => by ring,
      le_div_iff₀ q, v.integral_excess_shade_source k m (Class.top _) le_top] at x y z h
    nlinarith
  · have := v.excess_floor_le_mul (Class.bot _) (τ * (c / 2) * t) B
    rw [bot_sup_eq, excess_bot₂] at this
    grw [v.acts_const_left k m (v.const_floor ..), excess_mono₃ le_rfl le_sup_right, this, rk_mono le_top]
    apply le_of_eq; simp; ring

end SteinbergForms.Variety.Var
