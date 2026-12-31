import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.TorusFunctions
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory ValuedField Lin.Sub

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {ι : Type} [Finite ι]
  {A : Pt → F.Sub ι} {P : Ultrafilter Pt} {L M : K.Mod ι} {Y : F.Sub ι} {o o' d : ℝ} (O : Origin V)

def expC (V : Place 𝓕 K) (A : Pt → F.Sub ι) (P : Ultrafilter Pt) (M : K.Mod ι) : C(𝕋, ℝ) := .mkD (V.exponent A P M (ball 0)) 0

def ord (A : Pt → F.Sub ι) (Y : F.Sub ι) (o : ℝ) (θ : 𝕋) : ℝ := o * target A - O.short A Y o θ

variable (h : 𝓕.Fn A)
include h

theorem expC_apply (g : (P : Filter Pt) ≤ generic) (θ) (w : M ≋ ball 0 := by within) : expC V A P M θ = V.exponent A P M (ball 0) θ :=
  ContinuousMap.mkD_apply_of_continuous (V.continuous_exponent h g M (ball 0))

theorem exponent_le_add (g : (P : Filter Pt) ≤ generic) (θ) (l : twist d L ≤ M) (w : L ≋ ball 0 := by within) (w' : M ≋ ball 0 := by within) :
    V.exponent A P M (ball 0) θ ≤ V.exponent A P L (ball 0) θ + d * target A :=
  (V.exponent_mono A P l le_rfl θ).trans (V.exponent_twist h g d L (ball 0) θ).le

omit h in
theorem length_eq (L M : K.Mod ι) (θ) (w : L ≲ ball 0 := by within) (w' : M ≋ ball 0 := by within) :
    V.length A P L M θ = V.exponent A P M (ball 0) θ - V.exponent A P (L ⊔ M) (ball 0) θ := by
  rw [← V.exponent_add A P M (L ⊔ M) (ball 0) θ, add_sub_cancel_right, V.exponent_of_le A P le_sup_right]
  unfold Place.length; congr! 2; rw [← len_sup, ← len_sup (L ⊔ M)]; simp [sup_assoc]

theorem exists_compact (V : Place 𝓕 K) (p : 0 < d) : ∃ S : Set C(𝕋, ℝ), IsCompact S ∧ ∀ (P : Ultrafilter Pt) (M : K.Mod ι) (s φ), (P : Filter Pt) ≤ generic → 0 < s →
    twist (d * s) M ≤ ball 0 → twist (d * s) (ball 0) ≤ M → s⁻¹ • rot φ (expC V A P M) ∈ S := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact 𝕋 ℝ
  refine ⟨e ⁻¹' closure {f | ∃ (P : Ultrafilter Pt) (M : K.Mod ι) (s φ : _), (P : Filter Pt) ≤ generic ∧ 0 < s ∧ twist (d * s) M ≤ ball 0 ∧ twist (d * s) (ball 0) ≤ M ∧
    ∀ θ, Tendsto (fun z => V.expAt A M (ball 0) (z + (θ + φ, 0)) / s) P (𝓝 (f θ))}, e.toHomeomorph.isCompact_preimage.2 <|
      BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 (d * Nat.card ι)) _ ?_ fun θ => Metric.equicontinuousAt_iff.2 fun ε q => ?_,
    fun P M s φ g q a b => subset_closure ⟨P, M, s, φ, g, q, a, b, fun θ => ?_⟩⟩
  · rintro f θ ⟨P, M, s, φ, -, q, a, b, l⟩
    refine mem_closedBall_zero_iff.2 (le_of_tendsto' (l θ).norm fun z => ?_)
    grw [Real.norm_eq_abs, abs_div, Place.expAt, abs_vol_le_mul (t := d * s) (by grw [Hom.map_sup, b, twist_sub]) (by grw [Hom.map_sup, a, twist_sub]),
      freeRk_le, abs_of_pos q, rk_le_card]
    apply le_of_eq; field
  · obtain ⟨δ, r, c⟩ := 𝓕.continuous h.choose_spec (ε / 2 / d) (by positivity)
    refine ⟨δ, r, fun ψ n ⟨f, P, M, s, φ, g, q', a, b, l⟩ => (le_of_tendsto ((l θ).dist (l ψ)) ?_).trans_lt (half_lt_self q)⟩
    have : Tendsto (· + ((θ + φ, 0) : Pt)) generic generic := tendsto_comap_iff.2 (by simpa [Function.comp_def] using! tendsto_comap)
    filter_upwards [(this.mono_left g).eventually c] with z c
    specialize c (ψ - θ) (dist_eq_norm ψ θ ▸ n.le)
    rw [show z + (θ + φ, 0) + (ψ - θ, 0) = z + (ψ + φ, 0) by ext <;> simp; abel] at c
    grw [dist_comm, Real.dist_eq, ← sub_div, abs_div, Place.expAt, Place.expAt, abs_vol_sup_sub_le (by positivity) b a, V.emb.dist_eq, c, abs_of_pos q']
    apply le_of_eq; field
  · simpa [e, expC_apply h g _ ⟨⟨_, a⟩, _, b⟩, div_eq_inv_mul] using (V.tendsto_exponent A P M (ball 0) (θ + φ) ⟨⟨_, a⟩, _, b⟩).div_const s

theorem tendsto_ord (p : 0 ≤ o) (θ) :
    Tendsto (fun T : ℕ => V.exponent A (O.point T) (lat (V.emb Y) ⊔ ball (o * T)) (ball 0) θ / T) O.𝒱 (𝓝 (ord O A Y o θ)) := by
  have pos := (eventually_gt_atTop 0).filter_mono O.le
  refine ((tendsto_ultrafilterLimitMean_of_le (C := o * target A) (pos.mono fun T q => ?_)).const_sub _).congr' (pos.mono fun T q => ?_)
  · grw [abs_of_nonneg (div_nonneg (V.length_nonneg A _ (lat _) (ball _) θ) T.cast_nonneg),
      V.length_le_mul (d := o * T) h (O.over T).generic (by positivity) (by simp [twist_lat])]
    apply le_of_eq; field
  · have := V.exponent_twist h (O.over T).generic (o * T) (ball 0) (ball 0) θ
    simp at this; dsimp only; rw [length_eq (lat _) (ball _), this]; field

theorem ord_le (p : 0 ≤ o) (p' : 0 ≤ o') (q : 0 ≤ d) (l : o' ≤ d + o) (θ) : ord O A Y o' θ ≤ ord O A Y o θ + d * target A := by
  refine le_of_tendsto_of_tendsto (tendsto_ord O h p' θ) ((tendsto_ord O h p θ).add_const _) (O.le <| (eventually_gt_atTop 0).mono fun T z => ?_)
  dsimp only
  grw [exponent_le_add (d := d * T) (L := lat (V.emb Y) ⊔ ball (o * T)) (M := lat (V.emb Y) ⊔ ball (o' * T)) h (O.over T).generic θ
    (by grw [Hom.map_sup, twist_ball, twist_le _ (by positivity), ← add_mul, ← l])]
  apply le_of_eq; field

theorem exists_ord (p : 0 ≤ o) (w : L ≋ ball 0) (t : ℝ) : ∃ f : C(𝕋, ℝ), ord O A Y o = f ∧
    Tendsto (fun T : ℕ => (T : ℝ)⁻¹ • expC V A (O.point T) (L ⊓ sub (V.emb Y) ⊔ twist (o * (T - t)) L)) O.𝒱 (𝓝 f) := by
  obtain ⟨c, q, a, b⟩ := w.exists_pos
  let I (T : ℕ) := L ⊓ sub (V.emb Y) ⊔ twist (o * (T - t)) L
  let J (T : ℕ) := lat (V.emb Y) ⊔ ball (o * T)
  have le {L M : K.Mod ι} {r s} (a : twist c L ≤ M) (l : s ≤ r + |o * t|) :
      twist (|o * t| + c) (L ⊓ sub (V.emb Y) ⊔ twist r L) ≤ M ⊓ sub (V.emb Y) ⊔ twist s M := by
    rw [Hom.map_sup, Hom.map_inf, twist_sub]
    exact sup_le_sup (inf_le_inf_right _ ((antitone_twist L (by simp [-abs_mul])).trans a)) (by grw [← a, twist_twist, twist_twist]; exact antitone_twist L (by linarith))
  have ij (T : ℕ) : twist (|o * t| + c) (I T) ≤ J T := (le (s := o * T) a (by linarith [le_abs_self (o * t)])).trans_eq (by simp [J, lat, inf_comm])
  have ji (T : ℕ) : twist (|o * t| + c) (J T) ≤ I T := (le (r := o * T) b (by linarith [neg_abs_le (o * t)])).trans_eq' (by simp [J, lat, inf_comm])
  have wi (T) : I T ≋ ball 0 ∧ J T ≋ ball 0 := by simp only [I, J]; within
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left O.le
  obtain ⟨S, s, m⟩ := exists_compact (d := 1 + o) h V (by positivity)
  obtain ⟨f, -, lim : Tendsto _ (O.𝒱 : Filter ℕ) _⟩ := s.ultrafilter_le_nhds (O.𝒱.map fun T : ℕ => (T : ℝ)⁻¹ • expC V A (O.point T) (I T)) <| tendsto_principal.2 <|
    (big.eventually_gt_atTop (|o * t| + c)).mono fun T l => by
      have z : 0 ≤ o * T := by positivity
      convert m _ (I T) T 0 (O.over T).generic (l.trans' (by positivity)) ?_ ?_ using 2
      · ext; simp
      · exact (antitone_twist _ (by linarith)).trans ((ij T).trans (sup_le (lat_le_ball _) (ball_le_ball z)))
      · grw [← ji, ← show ball _ ≤ J T from le_sup_right, twist_ball, twist_ball]; exact ball_le_ball (by linarith)
  refine ⟨f, funext fun θ => tendsto_nhds_unique ((tendsto_ord O h p θ).congr_dist ?_) (lim.eval_const θ), lim⟩
  refine squeeze_zero (by simp) (fun T => ?_) (big.const_div_atTop ((|o * t| + c) * target A))
  have g := (O.over T).generic
  rw [ContinuousMap.smul_apply, expC_apply h g θ (wi T).1, smul_eq_mul, inv_mul_eq_div, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  gcongr
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (exponent_le_add h g θ (ij T) (wi T).1 (wi T).2), sub_le_iff_le_add'.2 (exponent_le_add h g θ (ji T) (wi T).2 (wi T).1)⟩

theorem continuous_ord {ψ : 𝕋 → ℝ} (c : Continuous ψ) (p : ∀ θ, 0 ≤ ψ θ) : Continuous fun θ => ord O A Y (ψ θ) θ := continuous_iff_continuousAt.2 fun θ => by
  obtain ⟨f, e, -⟩ := exists_ord (Y := Y) O h (p θ) (.refl _) 0
  refine Tendsto.congr_dist (f₁ := ord O A Y (ψ θ)) (by simpa [e] using f.continuous.tendsto θ)
    (squeeze_zero (g := fun φ => |ψ θ - ψ φ| * target A) (by simp) (fun φ => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> exact sub_le_iff_le_add'.2 (ord_le O h (p _) (p _) (abs_nonneg _) (by grind) φ)

end RankTwoForms.Leaf.Green
