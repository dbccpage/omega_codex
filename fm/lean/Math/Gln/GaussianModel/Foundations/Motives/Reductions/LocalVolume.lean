import Gln.GaussianModel.Foundations.Motives.Reductions.Layer

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (placesOver)
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem Local.mem_Icc (t : ι → ℝ) (i) : (∑ᶠ i, |t i|) - t i ∈ Icc 0 (2 * ∑ᶠ i, |t i|) := by
  have := abs_le.1 (single_le_finsum i (f := fun i => |t i|) (toFinite _) fun _ => abs_nonneg _)
  constructor <;> linarith

theorem Local.exists_range (t t' : ι → ℝ) : ∃ N > 0, ∀ i, N - t i ∈ Icc 0 (2 * N) ∧ N - t' i ∈ Icc 0 (2 * N) := by
  obtain ⟨N, h⟩ := Finite.exists_le fun i => max |t i| |t' i|
  exact ⟨max N 1, by simp, fun i => by have := h i; grind⟩

theorem Local.dist_box [Ranked L] [Fintype κ] (Q Q' : κ → L.Sub Unit) : dist (box Q) (box Q') = ∑ i, dist (Q i) (Q' i) := by simp [box_eq_pi]

variable [World L] [Sheaves L] [Places L] [Locals L] {v : L.Place} {a b s N : ℝ} {t t' : ι → ℝ} (X : L.Sub ι)

private def volIn (v : L.Place) (a N : ℝ) (t : ι → ℝ) (X : L.Sub ι) : ℝ :=
  a * rk (redAt v a X ⊓ box fun i => twistAt v a (N - t i)) - (a - N) * rk X

private theorem volIn_layer (h : IsLayer a s b) (m : ∀ i, N - t i ∈ Icc 0 b) : volIn v a (N + s) t X = volIn v b N t X := by
  have k : (twistAt v a (s + b)).pow ι ≤ box fun i => twistAt v a (N + s - t i) := by rw [← box_const]; gcongr with i; linarith [(m i).2]
  have l : (box fun i => twistAt v a (N + s - t i)) ≤ (twistAt v a s).pow ι := by rw [← box_const]; gcongr with i; linarith [(m i).1]
  have := rk_layerAt v h (redAt v a X ⊓ box fun i => twistAt v a (N + s - t i)); have p := h.pos'
  rw [layerAt_inf v h _ k, inf_assoc, inf_assoc, inf_eq_left.2 l, inf_eq_right.2 k, rk_redAt_inf_twistAt, rk_twistAt v (add_nonneg h.1 h.2.le) h.le] at this
  simp only [layerAt_redAt, Lax.map_box, layerAt_twistAt, sub_right_comm _ _ s, add_sub_cancel_right] at this
  rw [volIn, volIn, this]; field_simp; ring

private theorem volIn_eq {M} (p : 0 < a) (q : 0 < b) (m : ∀ i, N - t i ∈ Icc 0 a) (n : ∀ i, M - t i ∈ Icc 0 b) : volIn v a N t X = volIn v b M t X := by
  rw [← volIn_layer X (a := a + b + |N - M|) (s := max N M - N) ⟨by simp, p, by grind⟩ m,
    ← volIn_layer X (a := a + b + |N - M|) (s := max N M - M) ⟨by simp, q, by grind⟩ n]; simp

theorem locVol_eq (p : 0 < a) (m : ∀ i, N - t i ∈ Icc 0 a) :
    locVol v t X = a * rk (redAt v a X ⊓ box fun i => twistAt v a (N - t i)) - (a - N) * rk X := by
  have n := Local.mem_Icc t
  have z : 0 ≤ ∑ᶠ i, |t i| := finsum_nonneg fun _ => abs_nonneg _
  unfold locVol; generalize ∑ᶠ i, |t i| = M at n z
  have e (X : L.Sub ι) {b} (l : 2 * M < b) := volIn_eq (v := v) X p (b := b) (by linarith) m fun i => ⟨(n i).1, (n i).2.trans l.le⟩
  have q : 0 < 2 * M + 1 := by positivity
  change _ = volIn v a N t X; dsimp only; split_ifs with r
  · have c : Continuous (volIn v a N t) := by unfold volIn; fun_prop
    refine extendFrom_eq (Degrees.dense X) (tendsto_nhdsWithin_congr (fun B (x : Bdl B) => ?_) c.continuousWithinAt)
    set F := sheaf B ⊓ ideals fun i => (M - t i) • r.choose
    have e {b} (l : 2 * M < b) : volIn v a N t B = lenTo F v b - (b - M) * rk B := by
      have q : 0 < b := by linarith
      rw [e B l, ← r.rk_imAt q, r.imAt_inf_ideals q (fun i => (r.choose_spec.smul (n i).1).congr (mul_one _)) fun i => (n i).2.trans l.le, imAt_sheaf _ _ x]; rfl
    have k : sheafCorank F = Nat.card ι - rk B := by simp [sheafCorank, F, x]
    rw [e (lt_add_one _), locLen, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 (2 * M + 1)) measurableSet_Ioi Ioc_subset_Ioi_self,
      integral_sub (integrableOn_tail ..) (by simp), lenTo_eq _ _ q.le, k]
    · simp [q.le]; ring
    · intro b m
      have l : 2 * M + 1 < b := by grind
      have := lenTo_sub_le F v q.le l.le
      nlinarith [e (lt_add_one _), e ((lt_add_one _).trans l), corank_le_tail F v b]
  · let g (s : ℝ) := rk (X ⊓ box fun i => if -t i ≤ s then ⊤ else ⊥)
    have mono : Monotone g := fun s s' l => rk_mono (inf_le_inf_left _ (box_mono fun i => by split_ifs <;> first | linarith | simp))
    have k : (2 * M + 1) * rk (redAt v (2 * M + 1) X ⊓ box fun i => twistAt v _ (M - t i)) = ∫ s in (0 : ℝ)..2 * M + 1, g (s - M) :=
      ((Locals.model v).rk_trivial _ X r q).trans (by simp only [g, le_sub_iff_add_le, neg_add_eq_sub])
    have c : ∫ s in M..2 * M + 1 - M, g s = ∫ _ in M..2 * M + 1 - M, rk X := intervalIntegral.integral_congr fun s m => by
      rw [uIcc_of_le (by linarith)] at m
      simp [g, fun i => show -t i ≤ s by linarith [(n i).2, m.1]]
    rw [e X (lt_add_one _), volIn, k, intervalIntegral.integral_comp_sub_right g, zero_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (b := M) (c := 2 * M + 1 - M) mono.intervalIntegrable mono.intervalIntegrable, c]
    simp only [g, intervalIntegral.integral_const, smul_eq_mul]; ring

theorem rk_redAt_inf_box (p : 0 < a) (m : ∀ i, t i ∈ Icc 0 a) :
    a * rk (redAt v a X ⊓ box fun i => twistAt v a (t i)) = a * rk X + locVol v (fun i => -t i) X := by
  rw [locVol_eq X p (N := 0) (by simpa using m)]; simp

theorem redAt_graph (f : Mat ι κ) : redAt v a (X.map (.pair (1 : Mat ι ι) f)) = (redAt v a X).map (.pair (1 : Mat ι ι) f) :=
  Reduction.Keeps.map_eq <| (rk_map_le ..).trans_eq <| by rw [rk_map_eq (fun x _ e => funext fun i => by simpa using congrFun e (.inl i)), Spec.rk_eq]

theorem redAt_graph_inf_box (p : 0 < a) (t : ι → ℝ) (f : Mat ι κ) :
    (redAt v a (X.map (.pair (1 : Mat ι ι) f)) ⊓ box fun i => twistAt v a (Sum.elim t (fun _ => a) i)) =
      ((redAt v a X ⊓ box fun i => twistAt v a (t i)) ⊓ ker f).map (.pair (1 : Mat ι ι) f) := by
  rw [redAt_graph, ← map_inf_comap, inf_assoc]; congr 2; ext; simp [twistAt_eq_bot p le_rfl, funext_iff]

theorem rk_map_redAt_inf_box (p : 0 < a) (m : ∀ i, t i ∈ Icc 0 a) (f : Mat ι κ) : a * rk ((redAt v a X ⊓ box fun i => twistAt v a (t i)).map f) =
    locVol v (fun i => -t i) X - locVol v (fun i => -Sum.elim t (fun _ => a) i) (X.map (.pair (1 : Mat ι ι) f)) := by
  have := rk_redAt_inf_box (v := v) (X.map (.pair (1 : Mat ι ι) f)) (t := Sum.elim t fun _ => a) p (Sum.rec m fun _ => ⟨p.le, le_rfl⟩)
  have i {K : Lin} [Ranked K] (Z : K.Sub ι) : rk (Z.map (.pair (1 : Mat ι ι) f)) = rk Z :=
    rk_map_eq fun x _ e => funext fun i => by simpa using congrFun e (.inl i)
  rw [redAt_graph_inf_box X p, i, i] at this
  linear_combination a * rk_exact f (redAt v a X ⊓ box fun i => twistAt v a (t i)) + rk_redAt_inf_box (v := v) X p m - this

variable (v t t')

@[simp] theorem locVol_const (c : ℝ) : locVol v (fun _ => c) X = c * rk X := by
  rw [locVol_eq X one_pos (N := c) (by simp)]; simp [twistAt_eq_top]; ring

theorem locVol_add (c : ℝ) : locVol v (fun i => t i + c) X = locVol v t X + c * rk X := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  rw [locVol_eq X (by positivity) fun i => (m i).1, locVol_eq X (a := 2 * N) (N := N + c) (by positivity) fun i => by simpa using (m i).1]; simp; ring

@[simp] theorem locVol_bot : locVol v t (⊥ : L.Sub ι) = 0 := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  rw [locVol_eq _ (by positivity) fun i => (m i).1]; simp

@[simp] theorem locVol_perm (g) : locVol v t (perm g X) = locVol v t X := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  simp only [locVol_eq _ (by positivity) fun i => (m i).1]
  rw [← (perm g).rk_eq (redAt v _ X ⊓ _), Hom.map_inf]; simp

theorem locVol_prod (u : κ → ℝ) (Y : L.Sub κ) : locVol v (Sum.elim t u) (X.prod Y) = locVol v t X + locVol v u Y := by
  obtain ⟨N, p, m⟩ := Local.exists_range (Sum.elim t u) 0
  have q : 0 < 2 * N := by positivity
  rw [locVol_eq _ q fun i => (m i).1, locVol_eq (t := t) _ q fun i => (m (.inl i)).1, locVol_eq (t := u) _ q fun i => (m (.inr i)).1,
    show (redAt v (2 * N) (X.prod Y) ⊓ box fun i => twistAt v _ (N - Sum.elim t u i)) =
      (redAt v _ X ⊓ box fun i => twistAt v _ (N - t i)).prod (redAt v _ Y ⊓ box fun i => twistAt v _ (N - u i)) by ext; simp; tauto, rk_prod, rk_prod]
  ring

theorem monotone_locVol : Monotone (locVol v · X) := fun t t' l => by
  obtain ⟨N, p, m⟩ := Local.exists_range t t'
  have q : 0 < 2 * N := by positivity
  dsimp only; rw [locVol_eq _ q fun i => (m i).1, locVol_eq _ q fun i => (m i).2]; gcongr with i; exact l i

theorem dist_locVol_le [Fintype κ] (t t' : κ → ℝ) (X : L.Sub κ) : dist (locVol v t X) (locVol v t' X) ≤ ∑ i, |t i - t' i| := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t'
  have q : 0 < 2 * N := by positivity
  rw [locVol_eq _ q fun i => (m i).1, locVol_eq _ q fun i => (m i).2, dist_sub_right, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos q, ← le_div_iff₀' q,
    Finset.sum_div]
  refine (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans ?_)
  rw [dist_self, zero_add, Local.dist_box]; gcongr with i
  exact (dist_twistAt_le q ..).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])

theorem abs_locVol_le [Fintype κ] (t : κ → ℝ) (X : L.Sub κ) : |locVol v t X| ≤ ∑ i, |t i| := by simpa using dist_locVol_le v t (fun _ => 0) X

theorem dist_locVol_le_dist {t : ι → ℝ} (z : 0 ≤ N) (m : ∀ i, |t i| ≤ N) (Y : L.Sub ι) : dist (locVol v t X) (locVol v t Y) ≤ 3 * N * dist X Y := by
  obtain rfl | p := z.eq_or_lt
  · simp [show t = fun _ => 0 by simpa [funext_iff] using m]
  simp only [locVol_eq (t := t) (N := N) _ (show 0 < 2 * N by positivity) fun i => by have := m i; grind]
  generalize (box fun i => twistAt v (2 * N) (N - t i)) = B
  have := abs_le.1 <| (abs_rk_sub_le ..).trans <| (dist_inf_inf (redAt v _ X) B (redAt v _ Y) B).trans <| by simpa using (redAt v _).dist_le X Y
  have k := abs_le.1 (abs_rk_sub_le X Y)
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

@[fun_prop] theorem continuous_locVol : Continuous (locVol v t) :=
  (LipschitzWith.of_dist_le' fun X => dist_locVol_le_dist v X (finsum_nonneg fun _ => abs_nonneg _)
    fun i => single_le_finsum i (f := fun i => |t i|) (toFinite _) fun _ => abs_nonneg _).continuous

theorem tendsto_locVol_of {α : Type*} {l : Filter α} {v : α → L.Place} {t u : α → ι → ℝ} {t₀ c} (ht : Tendsto t l (𝓝 t₀)) (hu : Tendsto u l (𝓝 t₀))
    (h : Tendsto (fun x => locVol (v x) (t x) X) l (𝓝 c)) : Tendsto (fun x => locVol (v x) (u x) X) l (𝓝 c) :=
  have := Fintype.ofFinite ι
  h.congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_locVol_le ..) <| by
    simpa using tendsto_finsetSum Finset.univ fun i _ => ((ht.apply_nhds i).sub (hu.apply_nhds i)).abs

theorem continuous_locVol_twist : Continuous (locVol v · X) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_locVol_of X tendsto_const_nhds tendsto_id tendsto_const_nhds

variable {v t}

theorem RegularPlace.locVol_eq (r : RegularPlace v) (p : 0 < a) {V : ι → L.Div} (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ a) {X : L.Sub ι}
    (x : Bdl X) : locVol v (fun i => -t i) X = lenTo (sheaf X ⊓ ideals V) v a - a * rk X := by
  rw [← r.rk_imAt p, r.imAt_inf_ideals p o l, imAt_sheaf _ _ x, rk_redAt_inf_box X p fun i => ⟨(o i).2, l i⟩, add_sub_cancel_left]

theorem RegularPlace.continuousAt_locVol (r : RegularPlace v) (t : ι → ℝ) (X : L.Sub ι) : ContinuousAt (locVol · t X) v := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u h => ?_
  obtain ⟨ε, q, h⟩ := Metric.mem_uniformity_dist.1 h
  obtain ⟨B, x, d⟩ := Degrees.dense.exists_dist_lt X (ε := ε / (3 * N)) (by positivity)
  refine ⟨univ, univ_mem, (locVol · t B), ?_, fun w _ => h <|
    (dist_locVol_le_dist w X p.le (fun i => by have := m i; grind) B).trans_lt ((lt_div_iff₀' (by positivity)).1 d)⟩
  obtain ⟨U, o⟩ := r
  let g (y : L.Place × ℝ) := lenTo (sheaf B ⊓ ideals fun i => (N - t i) • U) y.1 (2 * N * y.2) - N * y.2 * rk B
  have e {w c} (o : HasOrder w U c) (q : 0 < c) : locVol w (c • t) B = g (w, c) := by
    have := locVol_add w (fun i => -((N - t i) * c)) B (N * c)
    rw [(o.regular q).locVol_eq (a := 2 * N * c) (by positivity) (fun i => o.smul (m i).1.1) (fun i => by gcongr; exact (m i).1.2) x] at this
    convert this using 1
    · congr 1; ext; simp; ring
    · simp only [g]; ring
  refine tendsto_locVol_of B (v := id) (t := fun w => (ordAt U w).toReal • t) (by simpa using o.tendsto.smul_const t) tendsto_const_nhds ?_
  have c : Continuous g := by unfold g; fun_prop
  have := (c.tendsto (v, 1)).comp (tendsto_id.prodMk_nhds o.tendsto)
  rw [← e o one_pos, one_smul] at this
  exact this.congr' ((o.eventually.and (o.tendsto.eventually_const_lt one_pos)).mono fun w k => (e k.1 k.2).symm)

@[fun_prop] theorem measurable_locVol {α : Type*} [MeasurableSpace α] {v : α → L.Place} {t : α → ι → ℝ} (hv : Measurable v) (ht : Measurable t) :
    Measurable fun x => locVol (v x) (t x) X := by
  classical
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun t v => locVol v t X) (fun v => continuous_locVol_twist v X) fun t => ?_).comp (ht.prodMk hv)
  rw [← piecewise_same {v | RegularPlace v} fun v => locVol v t X]
  exact ContinuousOn.measurable_piecewise (fun v r => (RegularPlace.continuousAt_locVol r t X).continuousWithinAt)
    (continuousOn_const.congr fun v (r : ¬RegularPlace v) => dite_eq_right r) isOpen_regularPlace.measurableSet

theorem integrable_locVol {μ : Measure L.Place} {t : ι → L.Place → ℝ} (m : ∀ i, Measurable (t i)) (h : ∀ i, Integrable (t i) μ) :
    Integrable (fun v => locVol v (t · v) X) μ :=
  have := Fintype.ofFinite ι
  (integrable_finsetSum Finset.univ fun i _ => (h i).abs).mono' (measurable_locVol X measurable_id (measurable_pi_iff.2 m)).aestronglyMeasurable
    (.of_forall fun v => abs_locVol_le v _ X)

theorem integrable_locVol_order (V : ι → L.Div) : Integrable fun v => locVol v (fun i => -order (V i) v) X :=
  integrable_locVol X (t := fun i v => -order (V i) v) (fun i => (measurable_order (V i)).neg) fun i => (integrable_order (V i)).fun_neg

theorem integral_locVol {V : ι → L.Div} (h : ∀ i, 0 ≤ V i) : ∫ v, locVol v (fun i => -order (V i) v) X = vol (fun i => -V i) X := by
  have := Fintype.ofFinite ι
  obtain ⟨U, u, l⟩ : ∃ U : L.Div, 0 ≤ U ∧ ∀ i, V i ≤ U := ⟨∑ i, V i, Finset.sum_nonneg fun i _ => h i, fun i => Finset.single_le_sum (fun i _ => h i) (by simp)⟩
  have o := (ae_hasOrder u).and (ae_all_iff.2 fun i => ae_hasOrder (h i))
  revert X; refine isBundle_induction (isClosed_eq ?_ (continuous_vol _)) fun X x => ?_
  · exact continuous_of_dominated (F := fun X v => locVol v (fun i => -order (V i) v) X) (fun X => (integrable_locVol_order X V).1)
      (fun X => .of_forall fun v => (Real.norm_eq_abs _).trans_le (abs_locVol_le v _ X))
      (integrable_finsetSum _ fun i _ => (integrable_order (V i)).fun_neg.abs) (.of_forall fun v => continuous_locVol v _)
  have k : (ideal U).pow ι ≤ ideals V := by rw [← ideals_const]; exact ideals_anti l
  rw [integral_congr_ae (g := fun v => lenTo (sheaf X ⊓ ideals V) v (order U v) - order U v * rk X),
    integral_sub (integrable_lenTo _ (integrable_order U)) ((integrable_order U).mul_const _), ← lenMod, lenMod_order u, integral_mul_const, integral_order u,
    len_eq, inf_assoc, inf_eq_right.2 k, height_inf_ideal u x, height_inf_ideals h x, deg]
  · ring
  filter_upwards [o] with v ⟨o, o'⟩
  obtain e | p := o.2.eq_or_lt
  · simp [← e, fun i => le_antisymm (e ▸ (o' i).le o (l i)) (o' i).2]
  · exact (o.regular p).locVol_eq p o' (fun i => (o' i).le o (l i)) x

theorem integral_locVol_placesOver (D : PrimeDivisors L Nat.Primes) (p) (Δ : ι → ℝ) :
    ∫ v, locVol v (fun i => Δ i * D.ord p v) X / D.ord p v ∂placesOver D p = vol (fun i => Δ i • D.div p) X := by
  obtain ⟨N, _, m⟩ := Local.exists_range Δ Δ
  have := Degrees.vol_add (fun i => -((N - Δ i) • D.div p)) (N • D.div p) X
  rw [← integral_locVol X fun i => smul_div_nonneg (m i).1.1 (D.div_nonneg p), ← ddeg, map_smul, ← integral_order (D.div_nonneg p), ← integral_smul,
    ← integral_const_mul, ← integral_add (integrable_locVol_order X _)
      (by exact ((integrable_order _).smul N).const_mul _)] at this
  rw [Integers.integral_placesOver]
  refine .trans (integral_congr_ae ?_) (this.symm.trans (congrArg (vol · X) (funext fun i => by module)))
  filter_upwards [ae_all_iff.2 fun i => order_smul (D.div_nonneg p) (m i).1.1] with v e
  rw [mul_comm (rk X), ← locVol_add]; simp only [e]
  by_cases z : order (D.div p) v = 0 <;> simp [PrimeDivisors.ord, z, sub_mul, mul_div_cancel₀]

end GaussianFoundations.Motives
