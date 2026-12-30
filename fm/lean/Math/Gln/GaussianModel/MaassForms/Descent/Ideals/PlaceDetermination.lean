import Gln.GaussianModel.MaassForms.Descent.Ideals.Points
import Gln.GaussianModel.MaassForms.Descent.Ideals.OrderComparison

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Set Pointwise

variable {Ω : Lin} [World Ω] [IsRich Ω] [Sheaves Ω] [Places Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (W : v.IsFunctionFieldOf) {ι κ : Type} [Finite ι] [Finite κ] {x : P} {X : Ω.Sub ι} {K U : Set G} {E : Divisor G P}
include W

namespace Ideals

omit W [IsRich Ω] in
theorem share_sub_cork_eq_dist_sub_dist_val {Y : Ω.Sub ι} (a : Bdl X) (b : Bdl Y) (p : Ω.Place) :
    share (sheaf X ⊔ sheaf Y) p - sheafCorank (sheaf X ⊔ sheaf Y) = (dist X Y - dist (val p X) (val p Y)) / 2 := by
  rw [share_sup p a b, sheafCorank, Hom.map_sup, sat_sheaf a, sat_sheaf b, dist_eq_excess_add_excess X, exc, exc, sup_comm Y]; ring

theorem bundle_translate (g : G) (b : Bdl X) : Bdl (v.tr g X) := W.bdl_iff.2 (v.subbundle_translate g (W.bdl_iff.1 b))

theorem corank_translate (g : G) (f : Mat ι κ) (b : Bdl X) : sheafCorank ((sheaf (v.tr g X)).map f) = sheafCorank ((sheaf X).map f) := by
  simp only [sheafCorank, Hom.map_map, sat_sheaf b, sat_sheaf (bundle_translate W g b)]
  rw [← (v.tr g).map_map f (W.field X), (v.tr g).rk_eq (W.field _)]

theorem waste_tr (g : G) (f : Mat ι κ) (b : Bdl X) (d : v.Div E) :
    waste (order (W.div E)) ((sheaf (v.tr g X)).map f) = waste (order (W.div (g • E))) ((sheaf X).map f) := by
  have b' := bundle_translate W g b
  have e : v.tr g X ⊓ ker f = v.tr g (X ⊓ ker f) := by simp [PHom.map_inf, PHom.map_comap, W.field]
  rw [waste, waste, sub_right_inj.1 (corank_translate W g f b), height_map_sheaf f b, height_map_sheaf f b', e, ← lenAt_eq_lenMod f (W.div_nonneg _) b,
    ← lenAt_eq_lenMod f (W.div_nonneg _) b', W.lenAt_tr g d]
  simp only [integral_order (W.div_nonneg _), W.divisorDegree_div d, W.divisorDegree_div (d.translate g), Divisor.mass_translate, W.ht_eq, v.ht_tr g (W.field _)]

theorem lintegral_translates_le (r : v.Rational x) (Z : Ω.Sub ι) (f : Mat ι κ) {θ : ℝ → ℝ} (c : Continuous θ) (n : ∀ t, 0 ≤ θ t) {ψ : Profile G}
    {N : ℝ} (q : 0 < N) (one : ∀ g ∈ U * K, ψ g = N) (mU : MeasurableSet U) {p} (m : p ∈ placesAt v x K) :
    ∫⁻ g in U, .ofReal (θ (rk ((val p (v.tr g Z)).map f))) ≤ .ofReal ((∫ p, order (W.div (ψ.about x)) p * θ (rk ((val p Z).map f))) / N) := by
  obtain ⟨k, m, h⟩ := m
  have := v.continuous_val (W.field Z) x
  let φ : Profile G := .ofFun (fun g => ψ g * θ (rk ((v.val (g • x) Z).map f))) (fun g => mul_nonneg (ψ.nonneg g) (n _)) (by fun_prop)
    ψ.hasCompactSupport.mul_right
  rw [← integral_congr_ae (ae_order_mul W r (φ := φ) (u := fun y => θ (rk ((v.val y Z).map f))) (fun _ => rfl) fun p g h => by rw [h.rk_map W (r.smul g)]),
    integral_order (W.div_nonneg _), W.divisorDegree_div (r.div φ), Divisor.mass_about, ← φ.mass_about k, Divisor.mass_eq_integral, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((φ.about k).integrable.div_const N) (.of_forall fun g => div_nonneg (Divisor.nonneg ..) q.le),
    ← lintegral_mul_right_eq_self (fun g => .ofReal (φ.about k g / N)) (k * k)]
  refine (setLIntegral_congr_fun mU fun g u => ?_).trans_le (setLIntegral_le_lintegral ..)
  simp [φ, ← mul_assoc, one _ (mul_mem_mul u m), h.rk_map W (r.smul k), v.val_tr g _ (W.field Z), mul_smul, q.ne']

theorem ae_order_ne_zero (r : v.Rational x) (c : IsCompact K) (b : Bdl X) (f : Mat ι Unit) {t a : ℝ} (l : sheafCorank ((sheaf X).map f) < t) (q : 0 < a) :
    ∃ E, v.Div E ∧ ∀ᵐ p, p ∈ placesAt v x K → t < tail ((sheaf X).map f) p a → order (W.div E) p ≠ 0 := by
  set F := (sheaf X).map f with hF
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, t = sheafCorank F + 3 * δ := ⟨(t - sheafCorank F) / 3, by linarith, by ring⟩
  obtain ⟨U, nU, near, cU⟩ := local_compact_nhds (v.dist_val_smul (W.field X) pδ)
  obtain ⟨ψ, one, -⟩ := exists_profile (cU.mul c) isOpen_univ (subset_univ _)
  obtain ⟨χ, one', -⟩ := exists_profile (cU.inv.mul ψ.hasCompactSupport) isOpen_univ (subset_univ _)
  refine ⟨χ.about x, r.div χ, ?_⟩
  let s := {p | p ∈ placesAt v x K ∧ sheafCorank F + 3 * δ < tail F p a ∧ order (W.div (χ.about x)) p = 0}
  suffices volume s = 0 from (measure_eq_zero_iff_ae_notMem.1 this).mono fun _ n a b c => n ⟨a, b, c⟩
  have ms : MeasurableSet s := (isClosed_placesAt W c).measurableSet.inter
    ((measurableSet_lt measurable_const (measurable_id.tail measurable_const)).inter (measurableSet_eq_fun (measurable_order _) measurable_const))
  have fs : volume s < ⊤ := (measure_mono fun _ h => h.2.1).trans_lt (measure_tail_lt_top l q)
  suffices h : ∀ η > 0, .ofReal δ * volume s * volume U ≤ .ofReal η * (volume s + volume U) by
    have := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousWithinAt (s := Ioi 0) (x := 0)) (.inr (ENNReal.add_ne_top.2 ⟨fs.ne, cU.measure_ne_top (μ := volume)⟩))
    simpa [pδ.not_ge, (Measure.measure_pos_of_mem_nhds volume nU).ne'] using ge_of_tendsto this (eventually_nhdsWithin_of_forall h)
  intro η pη
  obtain ⟨N, pN, hN⟩ : ∃ N > 0, η * N = 1 + height F := ⟨(1 + height F) / η, by have := height_nonneg F; positivity, by field_simp⟩
  let A := (N • ψ).about x
  have d : v.Div (A + A) := (r.div _).add (r.div _)
  obtain ⟨κ, _, Y, h, b', i, h₁, h₂, h₃⟩ : ∃ (κ : Type) (_ : Finite κ) (Y : Ω.Sub κ) (h : Mat κ Unit), Bdl Y ∧ Indep X Y ∧ sheafCorank ((sheaf Y).map h) < δ ∧
      lenMod (order (W.div (A + A))) ((sheaf Y).map h) < 1 ∧ waste (order (W.div (A + A))) ((sheaf Y).map h) < η * a := by
    obtain ⟨I, u, t⟩ := W.exists_lattices (A + A)
    choose κ _ Y h _ b' e using fun n => images_iff.1 (u n).1
    choose g i using fun n => exists_indep X (Y n)
    have t := t.move g
    simp only [← e, Hom.map_map, move_sheaf] at t
    obtain ⟨n, k⟩ := ((t.cork.eventually_lt_const pδ).and ((t.lenMod.eventually_lt_const one_pos).and (t.waste.eventually_lt_const (mul_pos pη q)))).exists
    exact ⟨_, _, _, h n, Invariant.bdl_perm _ (b' n), i n, k⟩
  let Z := fibreProd X f Y h
  let R (g : G) (p : Ω.Place) := ENNReal.ofReal (max (rk Y - rk ((val p (v.tr g Z)).map .fst) - sheafCorank F) 0)
  have upper (p) (m : p ∈ s) : ∫⁻ g in U, R g p ≤ .ofReal η := by
    refine (lintegral_translates_le W r Z .fst (θ := fun t => max (rk Y - t - sheafCorank F) 0) (by fun_prop) (by simp) (ψ := N • ψ) pN
      (fun g m => by simp [one g m, pN.le]) cU.measurableSet m.1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [map_add, lenMod_congr (K := order (W.div A) + order (W.div A)) (order_add (W.div_nonneg A) (W.div_nonneg A))] at h₂
    rw [div_le_iff₀ pN, hN]
    exact (integral_fibre_rank_le (integrable_order (W.div A)) (.of_forall (order_nonneg _)) ((ae_fibre_rank f h b b' i).mono fun p k => (k _).2)).trans
      (add_le_add_left h₂.le _)
  have lower (g) (m : g ∈ U) : .ofReal δ * volume s ≤ (∫⁻ p in s, R g p) + .ofReal η := by
    have z : ∀ᵐ p ∂volume.restrict s, order (W.div (g⁻¹ • (A + A))) p = 0 := by
      rw [← Divisor.about_add, Divisor.translate_about, ae_restrict_iff' ms]
      filter_upwards [ae_hasValues W r (g⁻¹ • (N • ψ + N • ψ)), ae_proportional W (r.div (g⁻¹ • (N • ψ + N • ψ))) (r.div χ)] with p k e z
      obtain k | ⟨u, o, k⟩ := k
      · exact k
      obtain ⟨w, -, e, e'⟩ := e _ (r.smul u) k
      have := one' u ⟨g⁻¹, by simpa, g * u, subset_tsupport _ fun z => by simp [z] at o, by simp⟩ ▸ χ.le_about u x
      rw [e, (mul_eq_zero.1 (e'.symm.trans z.2.2)).resolve_right (by linarith), zero_mul]
    have w := lintegral_tail_le (I := (sheaf (v.tr g Y)).map h) (integrable_order _) q z
    rw [waste_tr W g h b' (d.translate _), smul_inv_smul, corank_translate W g h b'] at w
    refine le_trans ?_ (add_le_add_right (w.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ q).2 h₃.le))) _)
    rw [← lintegral_add_right _ (by fun_prop), ← setLIntegral_const]
    refine setLIntegral_mono_ae' ms ?_
    filter_upwards [ae_fibre_rank f h (bundle_translate W g b) (bundle_translate W g b') ((v.val _).indep (W.field X) (W.field Y) i)] with p k z
    rw [show fibreProd (v.tr g X) f (v.tr g Y) h = v.tr g Z by simp [Z, fibreProd, PHom.map_inf, PHom.map_comap, W.field]] at k
    have e := (abs_le.1 ((abs_tailOf_sub_le f (v.tr g X) X p a).trans (by simpa only [v.val_pt (W.field X)] using near m v.pt : dist (v.val (g • v.pt) X) X ≤ δ))).1
    rw [tailOf_eq f b, tailOf_eq f (bundle_translate W g b)] at e
    refine (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_le_add_left (le_max_left ..) _))).trans ENNReal.ofReal_add_le
    linarith [(k a).1, z.2.1, (v.tr g).rk_eq (W.field Y)]
  have := PointTopology.metrizableSpace G G
  have mR : Measurable R.uncurry := measurable_uncurry_of_continuous_of_measurable
    (fun p => ENNReal.continuous_ofReal.comp (by have : Continuous fun g : G => v.tr g Z := v.continuous_val (W.field Z) v.pt; fun_prop))
    fun g => (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  calc
    _ ≤ ∫⁻ g in U, (∫⁻ p in s, R g p) + .ofReal η := by rw [← setLIntegral_const U]; exact setLIntegral_mono' cU.measurableSet lower
    _ = (∫⁻ p in s, ∫⁻ g in U, R g p) + .ofReal η * volume U := by
      have := Fact.mk fs
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_lintegral_swap mR.aemeasurable]
    _ ≤ _ := by rw [mul_add, ← setLIntegral_const s]; exact add_le_add_left (setLIntegral_mono' ms upper) _

theorem ae_order_pos_of_dist {A B : Ω.Sub Unit} (r : v.Rational x) (c : IsCompact K) (a : Bdl A) (b : Bdl B) (d : v.Div E) :
    ∀ᵐ p, ∀ g ∈ K, HasValues v p (g • x) → dist (val p A) (val p B) < dist A B → 0 < E (g • x) → 0 < order (W.div E) p := by
  have key (t s : ℚ) : ∀ᵐ p, sheafCorank (sheaf A ⊔ sheaf B) < t → (0 : ℝ) < s → t < tail (sheaf A ⊔ sheaf B) p s →
      ∀ g ∈ K, HasValues v p (g • x) → 0 < E (g • x) → 0 < order (W.div E) p := by
    simp only [eventually_imp_distrib_left]
    rw [Lin.Sub.sup_eq_map, ← sheaf_prod a b]
    intro l q
    obtain ⟨E', d', h⟩ := ae_order_ne_zero W r c (Bdl.prod a b) _ l q
    filter_upwards [h, ae_proportional W d d'] with p h e l g m k o
    obtain ⟨w, n, e, e'⟩ := e _ (r.smul g) k
    exact e ▸ mul_pos (n.lt_of_ne' (left_ne_zero_of_mul (e' ▸ h ⟨g, m, k⟩ l))) o
  filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 (key t), ae_tail_zero (sheaf A ⊔ sheaf B)] with p h z g m k l
  obtain ⟨t, l, u⟩ : ∃ t : ℚ, sheafCorank (sheaf A ⊔ sheaf B) < t ∧ t < tail (sheaf A ⊔ sheaf B) p 0 := exists_rat_btwn (by linarith [share_sub_cork_eq_dist_sub_dist_val a b p])
  obtain ⟨s', q, u⟩ := exists_lt_tail u
  obtain ⟨s, q, o⟩ := exists_rat_btwn q
  exact h t s l q (u.trans_le (antitone_tail _ p o.le)) g m k

omit [Sheaves Ω] [Places Ω] [IsRich Ω] in
theorem exists_le_dist (n : ¬v.const X) : ∃ c > 0, ∀ Y, Neutral Y → c ≤ dist X Y :=
  (Metric.isOpen_iff.1 (v.const.closed ι).isOpen_compl X n).imp fun _ h =>
    ⟨h.1, fun _ k => not_lt.1 fun l => h.2 (Metric.mem_ball'.2 l) (W.neutral_iff.1 k)⟩

end Ideals
open Maass.Descent.Ideals

theorem ae_order_pos (d : v.Div E) : ∀ᵐ p, ∀ y, 0 < E y → HasValues v p y → 0 < order (W.div E) p := by
  obtain ⟨B, b, n⟩ : ∃ B : Ω.Sub Unit, Bdl B ∧ ¬v.const B := by
    by_contra! h
    exact v.not_rational fun T _ ψ => Degrees.dense.induction (P := fun X => v.const X) h (v.const.closed Unit) _
  obtain ⟨c, q, far⟩ := exists_le_dist W n
  obtain ⟨U, nU, near, cU⟩ := local_compact_nhds (v.dist_val_smul (W.field B) (half_pos q))
  obtain ⟨t, s, net⟩ := exists_net (s := {y | E y ≠ 0}) (E.eventually_zero.mono fun _ => not_not.2) nU
  have const (x) (m : x ∈ t) := W.neutral_iff.2 (v.const_val (d x (s m)) (W.field B))
  filter_upwards [(eventually_all_finset t).2 fun x m => ae_order_pos_of_dist W (d x (s m)) cU b (const x m).1 d] with p h y o k
  obtain ⟨x, m, g, u, rfl⟩ := net y o.ne'
  refine h x m g u k ?_ o
  rw [k.dist_eq W (d _ o.ne') B (const x m)]
  linarith [near u x, far _ (const x m)]

theorem exists_near_divisor (d : v.Div E) {I J} (t : TendsTo I J) (s : ∀ᵐ p, J p = 0 ∨ ∃ y, 0 < E y ∧ HasValues v p y) {ε : ℝ} (q : 0 < ε) :
    ∃ A : Divisor G P, Function.support A ⊆ Function.support E ∧ ∫ p, |J p - order (W.div A) p| ≤ ε := by
  obtain ⟨N, a⟩ := exists_multiple t.1 t.2 (integrable_order (W.div E)) (.of_forall (order_nonneg _))
    (by filter_upwards [s, ae_order_pos W d] with p s h using s.imp_right fun ⟨y, a, b⟩ => h y a b) (half_pos q)
  obtain ⟨A, l, b⟩ := W.exists_near_div (d.smul N) t (half_pos q)
  have i := (t.1.sub ((integrable_order (W.div E)).const_mul N)).pos_part
  have j := ((t.1.inf (integrable_order (W.div ((N : ℝ) • E)))).sub (integrable_order (W.div A))).abs
  refine ⟨A, fun y n => right_ne_zero_of_mul ((Divisor.apply_pos.2 n).trans_le (Divisor.le_def.1 l y)).ne',
    (integral_mono_ae (t.1.sub (integrable_order _)).abs (i.add j) ?_).trans ((integral_add' i j).trans_le (add_halves ε ▸ add_le_add a b))⟩
  filter_upwards [order_smul (W.div_nonneg E) N.cast_nonneg] with p e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply, W.div_smul E N.cast_nonneg, ← e]; grind

end Maass.Descent
