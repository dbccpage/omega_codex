import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ChangeOfValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RowGeneratedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.PolytopeRegularisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Tests.Filtration Finset Filter Topology Transport
open Robustness.Compare (Akin IsSmooth IsRough)
open Grand.Limit (Divisors IsConvex majorant)
open Transport.Frame (rowsOf irreg Below)
open FormsAsCovers.Shear (tw)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X pull) {U : P → ℝ} {c : ℝ}

abbrev scaled (pos : 0 < c) (L : Compare.Level X pull U) : Compare.Level X pull (c • U) :=
  ⟨L.H, c • L.Q, c • L.Z, ⟨c • L.z.1, Divisors.smul_mem pos.le L.z.2⟩, L.D, congrArg (c • ·) L.fixed, (congrArg (c • ·) L.base).trans (f.isPull.linear.map_smul ..).symm,
    Divisors.smul_mem pos.le L.nef, L.big, smul_add c L.Q L.Z ▸ L.ample.smul pos⟩

variable {f} {l : Filter ι} {L : ι → Compare.Level X pull U} {Y : ι → X.Over} {M N : ∀ i, Bool → (Y i).Mod (L i).H} {T : ∀ i, Rel (M i)} {w w₀ x η η' : ℝ}

set_option maxHeartbeats 800000 in
theorem akin_scaled {R : ∀ i, Rel (N i)} (akin : Akin f l L w₀ η M T) (m : c ∈ Set.Ioc 0 1) (x0 : 0 ≤ x) (short : c * w + x ≤ w₀) (le : η ≤ η')
    (h : ∀ᶠ i : ι in l, letI g := x • (L i).p; (sites (Y i) (L i).H).Keeps (R i) ∧ (∀ k a, projectionDefect Rk k (R i a) ≤ projectionDefect Rk k (T i (a + g))) ∧
      ∀ c a b σ q, ratio (R i) c a b σ q ≤ ratio (T i) (c + g) (a + g) (b + g) σ q) : Akin f l (scaled f m.1 <| L ·) w η' N R := by
  have low {t} (l : -w ≤ t) : -w₀ ≤ c * t + x := by linarith [mul_le_mul_of_nonneg_left l m.1.le]
  have top {t} (l : t ≤ w) : c * t + x ≤ w₀ := by linarith [mul_le_mul_of_nonneg_left l m.1.le]
  have gap {a e b} (l : a + e < b) : c * a + x + e * c < c * b + x := by linarith [mul_lt_mul_of_pos_left l m.1]
  have lt {a b} (l : a < b) : c * a + x < c * b + x := by linarith [mul_lt_mul_of_pos_left l m.1]
  have move : ∀ᶠ i : ι in l, ∀ {θ δ s} {a b : ℝ × ℝ}, 0 < θ →
      Covers.Respects (N := Covers.total (M i)) (L i).p (T i) θ δ ((L i).row (c * a.1 + x, c * a.2 + x)) ((L i).row (c * b.1 + x, c * b.2 + x)) s →
      Covers.Respects (N := Covers.total (N i)) (scaled f m.1 (L i)).p (R i) θ δ ((scaled f m.1 (L i)).row a) ((scaled f m.1 (L i)).row b) s := h.mono fun i h θ δ s a b pos old => by
    have e (a : ℝ × ℝ) : (L i).row (c * a.1 + x, c * a.2 + x) = (scaled f m.1 (L i)).row a + x • (L i).p := by module
    rw [e, e, respects_iff, add_sub_add_right_eq_sub] at old
    exact (respects_iff (T := R i)).2 fun _ _ _ r => (h.2.2 ..).trans (by rw [← add_sub_right_comm]; exact old ⟨r.1, ((Covers.Cvx.of r.2).add ((Covers.Cvx.of (nef_level (L i))).smul (mul_nonneg pos.le (sub_nonneg.2 m.2)))).congr, r.3, r.4, r.5, r.6⟩)
  refine ⟨?_, h.mono fun i h => (keeps_iff (T := R i)).1 h.1, ?_, fun a b e u v e0 p q δ pos => ?_⟩
  · filter_upwards [h, akin.graph] with i h old t n k
    refine (h.2.1 ..).trans ?_
    rw [show t • (scaled f m.1 (L i)).p + x • (L i).p = (c * t + x) • (L i).p by module]
    exact (old _ ⟨low n.1, top n.2⟩ k).trans (ENNReal.ofReal_le_ofReal le)
  · filter_upwards [move, akin.base] with i move old a b e u v e0 p q δ pos
    rw [show e • (scaled f m.1 (L i)).z.1 = _ from smul_smul ..]
    exact (old (a := (_, _)) (b := (_, _)) ⟨low u.1, low u.2⟩ ⟨top v.1, top v.2⟩ (mul_nonneg e0 m.1.le) (lt p) (gap q) δ pos).imp fun _ h => ⟨h.1, h.2.mono fun _ => move h.1⟩
  rw [smul_smul]
  exact (akin.letters (a := (_, _)) (b := (_, _)) ⟨low u.1, low u.2⟩ ⟨top v.1, top v.2⟩ (mul_nonneg e0 m.1.le) (gap p) (lt q) δ pos).imp fun _ h =>
    ⟨h.1, h.2.mono fun _ k => (k.and move).mono fun _ k => k.2 h.1 k.1⟩

set_option maxHeartbeats 1000000 in
theorem exists_smooth_pair {E : ∀ i, Bool → (Y i).Cx (L i).H} (akin : Akin f l L w₀ η M T) (m : c ∈ Set.Ioc 0 1) (n : x ∈ Set.Icc 0 1) {W} (pos : 0 < W) (wide : c * w ≤ W)
    (short : (7 * d + 11) * W + x ≤ w₀) (le : η ≤ η') (good : ∀ k, ∀ ε > 0, IsRough l L w₀ ε (E · k) ∧ ∀ᶠ i : ι in l, Stands (w₀ • (L i).p) ε (E i k) (M i k)) :
    ∃ (F : ∀ i, Bool → (Y i).Cx (L i).H) (R : ∀ i, Rel (rowsOf <| F i ·)), (∀ k, IsSmooth l (scaled f m.1 <| L ·) w (F · k)) ∧ Akin f l (scaled f m.1 <| L ·) w η' (fun i k => rowsOf (F i k)) R ∧
      ∀ᶠ i : ι in l, ∀ k, (F i k).obj.chi = ((E i k).obj.chi <| · + x • (L i).p) ∧ Below ((Y i).all.rich (L i).H) (L i).p (cost d 1) 1 (F i k) (E i k) := by
  have nef i := (ample_level (L i) (Y i)).nef; have x0 := n.1; have one : W ≤ (7 * d + 11) * W := le_mul_of_one_le_left pos.le (by norm_cast; omega)
  have dom i : Dom ((Y i).all.rich (L i).H) (w₀ • (L i).p) ((7 * d + 11 : ℝ) • W • (L i).p + x • (L i).p) := (Dom.of_abs (nef i) ((abs_of_pos (by positivity)).trans_le short)).congr
  have refl i := Dom.refl (((Y i).all.rich (L i).H).nef.smul_mem x0 (nef i))
  have _a i : Nonempty ((Y i).Cx (L i).H) := ⟨E i true⟩
  obtain ⟨F, same⟩ := Filter.skolem.1 (show ∀ᶠ i : ι in l, ∃ F : Bool → (Y i).Cx (L i).H, ∀ k, Renames ((tw _ _ (x • (L i).p)).obj (E i k)) (F k) ((M i k).twist (x • (L i).p)) from
    (eventually_all.2 fun k => (good k 1 one_pos).2).mono fun i h => Classical.skolem.1 fun k => let ⟨γ, ⟨e⟩⟩ := (h k).same; exists_renames (againTw γ _ _ e))
  obtain ⟨R, rel⟩ := Filter.skolem.1 (show ∀ᶠ i : ι in l, ∃ R : Rel (rowsOf <| F i ·), letI g := x • (L i).p; (sites (Y i) (L i).H).Keeps R ∧
      (∀ k a, projectionDefect Rk k (R a) ≤ projectionDefect Rk k (T i (a + g))) ∧ ∀ c a b σ q, ratio R c a b σ q ≤ ratio (T i) (c + g) (a + g) (b + g) σ q from
    (same.and akin.const).mono fun i h => ((keeps_iff (T := T i)).2 h.2).exists_twist (h.1 · |>.rows))
  have below : ∀ᶠ i : ι in l, ∀ k, Below ((Y i).all.rich (L i).H) (L i).p (cost d 1) 1 (F i k) (E i k) := same.mono fun i h k =>
    have b := Below.twist (nef i) (.of_abs (nef i) ((abs_of_nonneg x0).trans_le n.2)) (E i k)
    ⟨b.1, b.2, by rw [(h k).size]; exact b.3, fun s => by rw [(h k).loss]; exact b.4 s⟩
  refine ⟨F, R, fun k ε ε0 => ?_, akin_scaled (N := fun i k => rowsOf (F i k)) akin m x0 (by linarith) le rel,
    (same.and below).mono fun i h k => ⟨(h.1 k).chi.trans (funext (Frame.chi_shift _ _)), h.2 k⟩⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 ((2 ^ (d + 1) + 1) * (d + 2))
  have rough := (good k ε ε0).1
  have eq i : (scaled f m.1 (L i)).p = c • (L i).p := (smul_add ..).symm
  have inside {i g} (h : Dom ((Y i).all.rich (L i).H) (w • (scaled f m.1 (L i)).p) g) : Dom ((Y i).all.rich (L i).H) (W • (L i).p) g := Dom.of_le (x := c * w) (nef i) h.congr wide
  have thick : ∀ᶠ i : ι in l, IsThick (F i k) := (rough.has.and below).mono fun i h => (isThick_iff (ample_level (L i) (Y i))).2 (h.1.thick_below (nef i) (h.2 k))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y z
    have c₁ := cost_twist_constant_pos d 1
    obtain ⟨y, z, lt⟩ := exists_pos_mul_lt z (cost d 1 * (1 + cost d 1))
    filter_upwards [deeply_of_below (Y := Y) (H := (L · |>.H)) (Q := (F · k)) rough.deep (below.mono fun i h => ⟨nef_level _, h k⟩) y z, Ioc_mem_nhdsGT one_pos] with θ h t
    filter_upwards [h] with i h
    obtain ⟨p, q⟩ := thinAt_down ((ample_level (L i) (Y i)).smul m.1).nef (one_le_inv_iff₀.2 m) t.1.le (le_mul_of_one_le_right t.1.le (one_le_inv_iff₀.2 m)) t.2 (F i k)
    rw [inv_smul_smul₀ m.1.ne'] at p q
    have := t.1; have := size_nonneg (L i).p (F i k)
    grw [eq, ← lt.le, ← h, Hodge.gaugeOf, Hodge.gaugeOf, show Hodge.thinOf (c • (L i).p) θ (F i k) ≤ cost d 1 * ((1 + cost d 1) * Hodge.thinOf (L i).p θ (F i k)) from p, q, ← sub_nonneg]
    ring_nf; positivity
  · filter_upwards [thick, same, rough.has] with i thick same has
    exact ⟨(isThick_iff (ample_level (scaled f m.1 (L i)) (Y i))).1 thick, fun y m => (same k).kill y (sec_twisted (has.kill y m) _), nofun⟩
  · filter_upwards [same, rough.regular] with i same reg g h
    rw [(same k).irreg, irreg_tw]; exact reg _ ((dom i).trans (Dom.add (((inside h).of_le (nef i) one).congr (mul_smul ..) rfl) (refl i)))
  filter_upwards [thick, same, (good k δ δ0).1.regular, (good k δ δ0).2] with i thick same reg stands
  obtain ⟨⟨_, u, field⟩, v, null⟩ := And.intro ((stands.mono (dom i) le_rfl).twist (refl i)).field (same k).rows
  refine (exists_plain (L i).big ((ample_level (L i) (Y i)).smul pos) thick δ0 (u ≫ v) fun g h => ⟨(field g h).1, ENNReal.toReal_le_of_le_ofReal δ0.le ?_, ?_⟩).imp fun _ => .imp fun _ h =>
    ⟨h.1, fun g j => (h.2 g (inside j)).trans (ENNReal.ofReal_le_ofReal small.le)⟩
  · exact (congrArg (Rk ⊤) (LinearMap.range_comp (u.app g).hom (v.app g).hom)).trans_le ((Rk.top_map_le ..).trans
      (add_le_of_nonpos_of_le (le_add_self.trans (null g).le) (le_add_self.trans (field g h).2)))
  · rw [(same k).irreg, irreg_tw]; exact reg _ ((dom i).trans (h.add (refl i)))

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_settles (o : ℕ) (w : ℝ) : ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝 0, ∀ (pos : 0 < c) {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d₀} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull U}
    {f : X₀.Hom X pull} {l : Filter ι} {L : ι → Compare.Level X pull U} {t} {K ε : ℝ}, X.NearlyContainsPolytopes → X.IsBig U → (∃ c > (0 : ℝ), majorant ≤ c • U) → (∀ᶠ i in l, HasVertices f (L i)) →
      0 ≤ K → 0 ≤ ε → Compare.Decides f l (scaled f pos <| L ·) w t K ε → Compare.HasNearQuotientTests f l L t o (C * K) (C * K * ε) := by
  set p := plan d
  have w0 := p.pos; have c₁ := cost_twist_constant_pos d 1; have c₂ := p.cost_errorConstant_nonneg d
  obtain ⟨n, fine⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (d : ℝ)).eventually_le_const (u := p.w / 4) (by simpa)).exists
  obtain ⟨u, deg, v, inv⟩ := Frame.exists_quot d (p := .X ^ (o * (n + 1))) (by simp) 1
  obtain ⟨B, one, l₁, l₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (p.C * 2 : ℝ)).and (eventually_ge_atTop (cost d 1 * cost d 1 * p.cost d)))).exists
  obtain ⟨S, S0, total⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (∑ j ∈ range (d + 1) ×ˢ p.rows, |u.coeff j.1 * p.coef j.2|))).exists
  refine ⟨S * B, by positivity, ?_⟩
  filter_upwards [eventually_le_nhds one_pos, ((continuous_mul_const w).tendsto 0).eventually_le_const (u := p.w / 4 / (7 * d + 11)) (by rw [zero_mul]; positivity)]
    with c c1 wide pos P P₀ ι _ _ d₀ X X₀ pull U f l L τ K ε ins big large base K0 ε0 decides κ 𝓚 _ s lim Y F Q T b η m η0 deep akin even good
  obtain ⟨E, chi, main⟩ := regularises (L := (L <| s ·)) (Y := Y) (F := F) (Q := Q) (T := T) ins big large η0 deep akin even
    ((good.and (lim.eventually base)).mono fun _ h => ⟨h.2, h.1.1, fun k => (h.1.2 k).imp_right (.imp_right (.imp_right And.left))⟩)
  have snd : Tendsto Prod.snd ((𝓝[>] (0 : ℝ)).curry 𝓚) 𝓚 := tendsto_snd.mono_left curry_le_prod
  have each : ∀ r ∈ range (d + 1) ×ˢ p.rows, ∀ᶠ j : ℝ × κ in (𝓝[>] (0 : ℝ)).curry 𝓚,
      letI y k := τ (s j.2) ((E r.2 j k).obj.chi <| · + (r.1 * (1 / (n + 1)) : ℝ) • (L (s j.2)).p); |y true - y false| ≤ K * (B * η + ε * (B * m)) := fun r i => by
    rw [mem_product, mem_range_succ_iff] at i
    obtain ⟨below, N, R, ⟨akin, -⟩, rough⟩ := main r.2 i.2
    have le : (r.1 * (1 / (n + 1)) : ℝ) ≤ p.w / 4 := by grw [i.1, fine]
    obtain ⟨G, R, smooth, akin, same⟩ := exists_smooth_pair (ι := ℝ × κ) (L := (L <| s ·.2)) (Y := (Y ·.2)) (E := E r.2) (M := N) (T := R) akin ⟨pos, c1⟩
      ⟨by positivity, le.trans (by linarith only [p.le])⟩ (by positivity) wide (by rw [mul_div_cancel₀ _ (by positivity)]; linarith only [le]) (mul_le_mul_of_nonneg_right l₁ η0.le) rough
    refine ((@decides (ℝ × κ) _ (s ·.2) (lim.comp snd) (Y ·.2) G _ (B * m) R (mul_pos one η0) smooth akin ?_).and same).mono fun j h => by simpa only [Transport.value, (h.2 _).1] using h.1
    filter_upwards [same, below, snd.eventually good] with j same below good k
    have nef := (ample_level (L (s j.2)) (Y j.2)).nef; have := size_nonneg (L (s j.2)).p (Q j.2 k)
    refine (size_le (K := 1) nef (Dom.of_abs nef ((abs_of_pos pos).trans_le c1)).congr (G j k)).trans ?_
    grw [← one_mul (size ..), (same k).2.size, ← one_mul (size ..), (below k).size, ← (good.2 k).2.2.2.2, ← l₂]; linarith only
  suffices h : ∀ᶠ j : ℝ × κ in (𝓝[>] (0 : ℝ)).curry 𝓚, letI x k := value (τ (s j.2)) ((tw _ _ (-(o • (L (s j.2)).p))).obj (Q j.2 k)); |x true - x false| ≤ S * B * K * η + S * B * K * ε * m from
    let ⟨_, h⟩ := (eventually_curry_iff.1 h).exists; h
  filter_upwards [chi, (Finset.eventually_all _).2 each, snd.eventually good] with j chi each good
  have m0 := (size_nonneg ..).trans (good.2 true).2.2.2.2
  have sum k : ((tw _ _ (-(o • (L (s j.2)).p))).obj (Q j.2 k)).obj.chi =
      ∑ r ∈ range (d + 1) ×ˢ p.rows, (u.coeff r.1 * p.coef r.2) • ((E r.2 j k).obj.chi <| · + (r.1 * (1 / (n + 1)) : ℝ) • (L (s j.2)).p) := funext fun a => by
    rw [Frame.chi_shift, chi_early (ample_level (L (s j.2)) (Y j.2)).nef deg ⟨v, inv⟩, chi k]
    simp only [Finset.sum_apply, sum_product, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]; rfl
  simp only [Transport.value, sum, map_sum, map_smul, ← sum_sub_distrib, smul_eq_mul, ← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r i => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (each r i) (abs_nonneg _))).trans ?_)
  grw [← sum_mul, total]; linarith only

end FormsAsCovers.Summit.Robustness.Exact
