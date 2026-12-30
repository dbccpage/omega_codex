import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Steps
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.ModelOverPrimes.Size
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws MeasureTheory Set Filter Topology
open GaussianFoundations.Integers (PrimePlace placesOver)

theorem le_sqrt_of_forall {x b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (h : ∀ η > 0, x ≤ 2 * η * b + 2 * e / η) :
    x ≤ 4 * √(b * e) := by
  rcases le_total x 0 with neg | pos
  · exact neg.trans (by positivity)
  have := discrim_le_zero (a := 2 * b) (b := -x) (c := 2 * e) fun η => by
    rcases le_or_gt η 0 with le | lt
    · nlinarith [mul_nonneg hb (mul_self_nonneg η)]
    · have := mul_le_mul_of_nonneg_right (h η lt) lt.le
      rw [add_mul, div_mul_cancel₀ _ lt.ne'] at this
      linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [discrim] at this
  linarith

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem excess_le_integral_of_chains {a b : ℝ → α} (ha : Antitone a) (hb : Monotone b) {l u ε : ℝ} (bot : b l = ⊥) (top : b u = ⊤)
    {U A : α} {G : ℝ → ℝ} (i : Integrable G) (le : ∀ t, exc (a t ⊓ b t) U ≤ G t) (e : 0 < ε)
    (h : ∀ s, A ≤ a (s + 2 * ε) ⊔ b s) : ε * exc A U ≤ ∫ t, G t := by
  have := RankLattice.isModular (α := α)
  have pos t : 0 ≤ G t := (exc_nonneg ..).trans (le t)
  have key (m : ℕ) : ∀ A, (∀ s ≤ l + (m - 1) * ε, A ≤ a (s + 2 * ε) ⊔ b s) →
      ε * exc (A ⊓ b (l + m * ε)) U ≤ ∫ t in l..l + (m + 1) * ε, G t := by
    induction m with
    | zero =>
      intro A _
      simp only [Nat.cast_zero, zero_mul, add_zero, bot, inf_bot_eq, excess_eq_zero₂.2 bot_le, mul_zero]
      exact intervalIntegral.integral_nonneg (by linarith) fun t _ => pos t
    | succ m ih =>
      intro A h
      push_cast at h ⊢
      obtain ⟨c, hc⟩ : ∃ c, c = a (l + m * ε + 2 * ε) ⊓ b (l + (m + 1) * ε) := ⟨_, rfl⟩
      have r := ih (c ⊔ A) fun s k => sup_le (hc.trans_le (le_sup_of_le_left (inf_le_of_left_le (ha (by linarith))))) (h s (by linarith))
      have d : A ⊓ b (l + (m + 1) * ε) ≤ c ⊔ (c ⊔ A) ⊓ b (l + m * ε) := by
        rw [inf_comm (c ⊔ A), ← sup_inf_assoc_of_le _ le_sup_left]
        refine le_inf ?_ (inf_le_left.trans le_sup_right)
        rw [sup_comm, hc, ← sup_inf_assoc_of_le _ (hb (by linarith)), sup_comm]
        exact inf_le_inf_right _ (h _ (by linarith))
      have s := intervalIntegral.integral_mono_on (μ := volume) (a := l + (m + 1) * ε) (b := l + (m + 1 + 1) * ε) (by linarith)
        (intervalIntegrable_const (c := exc c U)) i.intervalIntegrable fun t k =>
          (excess_mono₃ (hc.trans_le (inf_le_inf (ha (by linarith [k.2])) (hb k.1))) le_rfl).trans (le t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at s
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := l + (m + 1) * ε) i.intervalIntegrable i.intervalIntegrable]
      have := mul_le_mul_of_nonneg_left ((excess_mono₃ d (le_refl U)).trans (excess_sup_le₂ ..)) e.le
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((u - l) / ε)
  rw [div_lt_iff₀ e] at hm
  have := key m A fun s _ => h s
  rw [top_unique (top.ge.trans (hb (by linarith : u ≤ l + m * ε))), inf_top_eq,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))] at this
  exact this.trans (setIntegral_le_integral i (.of_forall pos))

theorem rk_sub_le {A U X Y Z : α} (lo : Y ≤ X) (hi : X ≤ Z) :
    rk (A ⊓ Z) - rk (A ⊓ X) ≤ rk (U ⊓ Z) - rk (U ⊓ X) + exc A (U ⊔ Y) := by
  have := RankLattice.isModular (α := α)
  have a := excess_triangle₄ (A ⊓ Z) (X ⊔ U ⊓ Z) X
  have b := excess_sup_le₂ X (U ⊓ Z) X
  have c := (excess_inf_right_le A (X ⊔ U) Z).trans (excess_mono₃ le_rfl ((sup_comm U Y).trans_le (sup_le_sup_right lo U)))
  rw [sup_inf_assoc_of_le _ hi] at c
  rw [excess_eq_rank_sub_rank_inf₂ (A ⊓ Z) X, inf_assoc, inf_of_le_right hi] at a
  rw [excess_eq_rank_sub_rank_inf₂ (U ⊓ Z) X, inf_assoc, inf_of_le_right hi, excess_self₃] at b
  linarith

variable {n : ℕ} {P C : ℕ → α}

theorem rk_sub_le_sum (mono : Monotone C) (bot : C 0 = ⊥) (top : C n = ⊤) (X Y : α) :
    rk X - rk Y ≤ ∑ k ∈ .range n, dist (X ⊓ C (k + 1) ⊔ C k) (Y ⊓ C (k + 1) ⊔ C k) := by
  have := Finset.sum_range_sub (fun k => rk (X ⊓ C k) - rk (Y ⊓ C k)) n
  simp only [top, bot, inf_top_eq, inf_bot_eq, sub_self, sub_zero] at this
  refine this.ge.trans (Finset.sum_le_sum fun k _ => ?_)
  have e X := rk_sup_add_inf (X ⊓ C (k + 1)) (C k)
  simp only [inf_assoc, inf_of_le_right (mono (Nat.le_add_right k 1))] at e
  linarith [e X, e Y, le_of_abs_le (abs_rk_sub_le (X ⊓ C (k + 1) ⊔ C k) (Y ⊓ C (k + 1) ⊔ C k))]

theorem inf_piece (bot : C 0 = ⊥) (succ : ∀ k, C (k + 1) = P k ⊔ C k) (sum : ∑ k ∈ .range n, rk (P k) = rk (C n)) {k} (kn : k < n) :
    P k ⊓ C k = ⊥ := by
  have a := Finset.sum_range_sub (fun k => rk (C k)) n
  have b k : rk (C (k + 1)) - rk (C k) = rk (P k) - rk (P k ⊓ C k) := by rw [succ]; linarith [rk_sup_add_inf (P k) (C k)]
  simp only [b, Finset.sum_sub_distrib, sum, bot, rk_bot, sub_right_inj] at a
  exact rk_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => rk_nonneg _).1 a k (Finset.mem_range.2 kn))

omit [RankLattice α] in
theorem exists_graded {R : α → Prop} (lat : IsLat R) {f g : α → ℝ} {e : ℕ → ℝ}
    (hf : ∀ X Y, R X → R Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)) (hg : ∀ X Y, R X → R Y → g X + g Y ≤ g (X ⊔ Y) + g (X ⊓ Y))
    (g0 : g ⊥ = 0) (bot : C 0 = ⊥) (succ : ∀ k, C (k + 1) = P k ⊔ C k) (rp : ∀ k < n, R (P k)) (rc : ∀ k < n, R (C k))
    (dis : ∀ k < n, P k ⊓ C k = ⊥)
    (le : ∀ k < n, ∀ Z, C k ≤ Z → Z ≤ C (k + 1) → g (C (k + 1)) - g Z ≤ f (C (k + 1)) - f Z + e k) {X : α} (x : R X) :
    ∃ Y ≤ C n, R Y ∧ f (X ⊓ C n) - f (C n) ≤ g Y - ∑ k ∈ .range n, g (P k) + ∑ k ∈ .range n, e k := by
  induction n with
  | zero => exact ⟨⊥, bot_le, lat.bot, by simp [bot, g0]⟩
  | succ n ih =>
    obtain ⟨Y, yc, hy, ih⟩ := ih (fun k h => rp k (by omega)) (fun k h => rc k (by omega)) (fun k h => dis k (by omega))
      fun k h => le k (by omega)
    have p := rp n n.lt_succ_self
    have c := rc n n.lt_succ_self
    have c' : R (C (n + 1)) := succ n ▸ lat.sup p c
    have cc : C n ≤ C (n + 1) := succ n ▸ le_sup_right
    have hz := lat.sup (lat.inf x c') c
    have f1 := hf _ _ (lat.inf x c') c
    rw [inf_assoc, inf_of_le_right cc] at f1
    have zl : C n ≤ X ⊓ C (n + 1) ⊔ C n := le_sup_right
    have zu : X ⊓ C (n + 1) ⊔ C n ≤ C (n + 1) := sup_le inf_le_right cc
    generalize X ⊓ C (n + 1) ⊔ C n = Z at *
    have f2 := hg _ _ p hz
    rw [le_antisymm (sup_le (succ n ▸ le_sup_left) zu) ((succ n).trans_le (sup_le_sup_left zl _))] at f2
    have f3 := hg _ _ (lat.inf p hz) hy
    rw [bot_unique ((inf_le_inf inf_le_left yc).trans (dis n n.lt_succ_self).le), g0] at f3
    refine ⟨P n ⊓ Z ⊔ Y, sup_le (inf_le_of_right_le zu) (yc.trans cc), lat.sup (lat.inf p hz) hy, ?_⟩
    simp only [Finset.sum_range_succ]
    linarith [le n n.lt_succ_self Z zl zu]

theorem norm_sq_le {y z : GaussianFoundations.Flag α} {B ε : ℝ} (p : 0 ≤ B) (e : 0 ≤ ε) (c : z.LawSupportedIn (Icc (-B) B))
    (h : ∀ s, excess z 0 s + excess 0 z s ≤ excess y 0 s + excess 0 y s + ε) : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * B * ε := by
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 c
  obtain ⟨i, a⟩ := d2_sq_eq_excess z 0
  obtain ⟨j, b⟩ := d2_sq_eq_excess y 0
  have k : Integrable ((Ioc 0 B).indicator fun _ => ε) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp) enorm_ne_top)
  have l := setIntegral_mono_on i (j.add k.integrableOn) measurableSet_Ioi fun s (o : 0 < s) => by
    by_cases q : s ≤ B
    · simpa [o, q] using h s
    have u : excess z 0 s = 0 := (integrates_excess z 0 s).unique .zero fun t => by
      rw [excess_eq_zero₂, Flag.zero_apply]; split_ifs
      exacts [le_top, (bot _ (by linarith)).le]
    have d : excess 0 z s = 0 := (integrates_excess 0 z s).unique .zero fun t => by
      rw [excess_eq_zero₂, Flag.zero_apply]; split_ifs
      exacts [top.ge.trans (z.step_le (by linarith)), bot_le]
    simpa [u, d, q] using add_nonneg (excess_nonneg y 0 s) (excess_nonneg 0 y s)
  have m := setIntegral_le_integral (s := Ioi 0) k (.of_forall fun _ => indicator_nonneg (fun _ _ => e) _)
  rw [integral_add' j k.integrableOn] at l
  rw [show ∫ s, (Ioc 0 B).indicator (fun _ => ε) s = B * ε by simp [p]] at m
  rw [d2_zero] at a b
  linarith

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {N a B ε : ℝ} {x y : L.SubspaceFlag} {X Y Z : L.Sub Unit}

theorem excess_twist_le₂ (p : 0 < N) (s : ℝ) (X Y Z : L.Sub Unit) :
    exc (redAt v N Z ⊓ twistAt v N s) (redAt v N X ⊓ twistAt v N s ⊔ redAt v N Y) ≤ exc (redAt v N Z) (redAt v N X ⊔ redAt v N Y) := by
  obtain l | l := le_total s 0
  · simp [twistAt_eq_top p l]
  obtain u | u := le_or_gt N s
  · simp [twistAt_eq_bot p u, excess_eq_zero₂.2 bot_le]
  have h : IsLayer N s (N - s) := ⟨l, sub_pos.2 u, by simp⟩
  have k : IsLayer N 0 (N - s) := .lower h.pos (by simpa)
  have a := mul_excess_layerAt_eq v h (redAt v N Z) (redAt v N X ⊓ (twistAt v N s).pow Unit ⊔ redAt v N Y)
  have b := mul_excess_layerAt_le v k (redAt v N Z) (redAt v N X ⊔ redAt v N Y)
  rw [layerAt_sup v h inf_le_right, layerAt_inf_top] at a
  rw [lower_sup] at b
  simp only [layerAt_redAt, Lin.Sub.pow_unit, add_sub_cancel, twistAt_eq_bot p le_rfl, sup_bot_eq] at a b
  exact le_of_mul_le_mul_left (a.ge.trans b) p

variable (v N Y Z) in
def piece (X X' : L.Sub Unit) : ℝ :=
  if 0 < N then dist (redAt v N X ⊓ redAt v N Z ⊔ redAt v N Y) (redAt v N X' ⊓ redAt v N Z ⊔ redAt v N Y) else 0

theorem piece_nonneg (X X') : 0 ≤ piece v N Y Z X X' := by rw [piece]; split_ifs <;> simp

theorem piece_le (X X') : piece v N Y Z X X' ≤ dist X X' := by
  rw [piece]; split_ifs
  · exact (dist_sup_sup ..).trans (by simpa using (dist_inf_inf ..).trans (by simpa using (redAt v N).dist_le X X'))
  · simp

theorem measurable_piece {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {N : Ω → ℝ} {X X' : Ω → L.Sub Unit} (hv : Measurable v)
    (hN : Measurable N) (m : StronglyMeasurable X) (m' : StronglyMeasurable X') :
    Measurable fun ω => piece (v ω) (N ω) Y Z (X ω) (X' ω) := by
  have q {X : Ω → L.Sub Unit} (m : StronglyMeasurable X) :=
    (Meas v N).sup ((Meas v N).inf (Meas.redAt_of m) (Meas.redAt Z)) (Meas.redAt Y)
  convert (Meas.measurable_rk_ite ((Meas v N).sup (q m) (q m')) hv hN).sub (Meas.measurable_rk_ite ((Meas v N).inf (q m) (q m')) hv hN)
    using 2 with ω
  by_cases c : 0 < N ω <;> simp [piece, c, dist_eq_rk]

omit [Sheaves L] [Places L] in
theorem measurable_step (x : L.SubspaceFlag) : StronglyMeasurable fun t => x t := FiniteCoverTheory.Flags.measurable_cut (L := L.Sub Unit) (x)

variable (v N Y Z) in
def err (x y : L.SubspaceFlag) : ℝ := ∫ t, piece v N Y Z (x t) (y t)

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
theorem integrates_err : Integrates (fun t => piece v N Y Z (x t) (y t)) (err v N Y Z x y) :=
  ⟨(integrates_dist x y).integrable.mono'
    (measurable_piece measurable_const measurable_const (measurable_step x) (measurable_step y)).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (piece_nonneg ..)).trans_le (piece_le ..)), rfl⟩

theorem err_nonneg : 0 ≤ err v N Y Z x y := integral_nonneg fun _ => piece_nonneg ..
attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
theorem err_le : err v N Y Z x y ≤ dist x y := integrates_err.le (integrates_dist x y) fun _ => piece_le ..
attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
theorem err_self : err v N Y Z x x = 0 := (err_le.trans_eq (dist_self x)).antisymm err_nonneg

theorem measurable_err {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {N : Ω → ℝ} (hv : Measurable v) (hN : Measurable N) :
    Measurable fun ω => err (v ω) (N ω) Y Z x y :=
  (measurable_piece (Ω := Ω × ℝ) (hv.comp measurable_fst) (hN.comp measurable_fst) ((measurable_step x).comp_measurable measurable_snd)
    ((measurable_step y).comp_measurable measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem response_sub_le_response_sub (h : x ≤ y) (l : X ≤ Z) :
    response v a x (ind Z) - response v a x (ind X) ≤ response v a y (ind Z) - response v a y (ind X) :=
  le_of_limits ((tendsto_meanOn_ramp_response_ind v a x Z).sub (tendsto_meanOn_ramp_response_ind v a x X))
    ((tendsto_meanOn_ramp_response_ind v a y Z).sub (tendsto_meanOn_ramp_response_ind v a y X)) fun N _ => meanOn_sub_mono (ramp_le_ramp_of_le h) ((redAt v N).mono l)

theorem indicator_value_mono (h : x ≤ y) : response v a x (ind X) ≤ response v a y (ind X) :=
  le_of_limits (tendsto_meanOn_ramp_response_ind v a x X) (tendsto_meanOn_ramp_response_ind v a y X) fun N _ => by
    simpa using meanOn_sub_mono (ramp_le_ramp_of_le (v := v) (N := N) (a := unit a) h) (bot_le (a := redAt v N X))

theorem response_sub_le_local (q : 0 < a) (p : 0 < B) (cx : x.LawSupportedIn (Icc (-B) B)) (cy : y.LawSupportedIn (Icc (-B) B)) (ny : y.In (Neutral ·))
    (nz : Neutral Z) (lo : Y ≤ X) (hi : X ≤ Z) (e : 0 < ε) : response v a y (ind Z) - response v a y (ind X) ≤
      response v a x (ind Z) - response v a x (ind X) + 2 * ε * (rk Z - rk X) + 2 * B * (err v (2 * a * B) Y Z x y / ε) := by
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 cy
  have n : 0 < 2 * a * B := by positivity
  have wide : 0 < 2 * B := by positivity
  obtain ⟨w, sw⟩ : ∃ w : L.SubspaceFlag, ∀ t, w t = if t ≤ -B then ⊤ else y (t + 2 * ε) :=
    ⟨y.shift (-(2 * ε)) ⊔ const (-B), fun t => by rw [Flag.sup_apply, const_apply]; split_ifs <;> simp⟩
  obtain ⟨z, sz⟩ : ∃ z : L.SubspaceFlag, ∀ t, z t = if t ≤ -B then ⊤ else y (t + 2 * ε) ⊓ Z :=
    ⟨w ⊓ ((2 * B) • ind Z).shift (-B), fun t => by
      rw [Flag.inf_apply, sw, shift_apply, Flag.smul_apply _ wide, ind_apply]
      simp only [div_le_iff₀ wide, zero_mul, sub_nonpos]
      split_ifs with a b
      · simp
      · rfl
      · rw [bot _ (by linarith)]; simp⟩
  have f1 := response_sub_le_response_sub (v := v) (a := a) (x := y) (y := w.shift (2 * ε)) (Flag.le_def.2 fun t => by
    rw [shift_apply, sw]; split_ifs <;> simp) hi
  have f2 := rampPairing_neutral v a (y := w) (z := ind Z) (fun t => by rw [sw]; split_ifs; exacts [Neutral.top, ny _])
    fun t => by rw [ind_apply]; split_ifs; exacts [Neutral.top, nz, Neutral.bot]
  have f3 := pair_le_rampPairing v a z (ind Z)
  have f4 : w.meanOn Z = z.meanOn Z := (integrates_meanOn w Z).unique (integrates_meanOn z Z) fun t => by
    rw [sw, sz]; by_cases c : t ≤ -B <;> simp [c]
  have f5 := indicator_value_mono (v := v) (a := a) (X := X) (x := z) (y := w) (Flag.le_def.2 fun t => by rw [sw, sz]; split_ifs <;> simp)
  have cz : z.LawSupportedIn (Icc (-B) B) := lawSupportedIn_Icc_iff.2 ⟨by simp [sz], fun t l => by
    rw [sz, ite_eq_right (by linarith), bot _ (by linarith), bot_inf_eq]⟩
  have half : 2 * a * B / (2 * a) = B := by field_simp
  have zero : base v (2 * a * B) a (- -B) = ⊥ := base_eq_bot n q (by simp [half])
  have anti : Antitone fun t => redAt v (2 * a * B) (y t ⊓ Z) := fun _ _ l => (redAt v _).mono (inf_le_inf_right _ (y.step_le l))
  have f6 := excess_le_integral_of_chains (a := fun t => redAt v (2 * a * B) (y t ⊓ Z)) (b := fun t => base v (2 * a * B) a (-t))
    (A := rampFlag v (2 * a * B) a z 0) (U := rampFlag v (2 * a * B) a x 0 ⊔ redAt v (2 * a * B) Y) (l := -B) (u := B) anti
    (fun _ _ l => Flag.step_le _ (neg_le_neg l)) zero (base_eq_top n q (by simp [half]))
    (integrates_err (v := v) (N := 2 * a * B) (Y := Y) (Z := Z) (x := x) (y := y)).integrable (fun t => ?_) e fun s => ?_
  · have f7 := rk_sub_le (A := rampFlag v (2 * a * B) a z 0) (U := rampFlag v (2 * a * B) a x 0) ((redAt v _).mono lo) ((redAt v _).mono hi)
    replace f7 := mul_le_mul_of_nonneg_left (f7.trans (add_le_add le_rfl ((le_div_iff₀' e).2 f6))) wide.le
    simp only [rampPairing_shift_left, mean_ind] at f1
    simp only [pair_ind] at f2 f3
    simp only [response_ind_eq_lenIn_ramp v q p cx, response_ind_eq_lenIn_ramp v q p cz, lenIn, err] at f3 f5 ⊢
    linarith
  · refine (excess_mono₃ le_rfl (sup_le_sup_right (zero_sub t ▸ redAt_inf_base_le_ramp v 0 t) _)).trans ?_
    rw [base_apply n q, piece, ite_eq_left n, dist_comm]
    exact (excess_twist_le₂ n ..).trans ((excess_mono₃ (le_sup_of_le_left (Lax.inf_le ..)) (sup_le_sup_right inf_le_left _)).trans (excess_le_dist₂ ..))
  · have k r (l : -B < r) : rampFlag v (2 * a * B) a z 0 ≤ redAt v (2 * a * B) (y (r + 2 * ε) ⊓ Z) ⊔ base v (2 * a * B) a (-r) := by
      simpa [sz, l.not_ge] using (le_ramp_iff_forall_le_sup v (y := z) (N := 2 * a * B) (a := a) (t := 0)).1 le_rfl r
    obtain l | l := lt_or_ge (-B) s
    · exact k s l
    have c : Continuous fun r => redAt v (2 * a * B) (y (s + 2 * ε) ⊓ Z) ⊔ base v (2 * a * B) a (-r) := by
      simp only [base_apply n q]
      exact continuous_const.sup ((continuous_twistAt n).comp (by fun_prop))
    refine (ge_of_tendsto (x := 𝓝[>] (-B)) (tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto _))
      (eventually_nhdsWithin_of_forall fun r (o : -B < r) => (k r o).trans (sup_le_sup_right (anti (by linarith)) _))).trans ?_
    rw [zero]; exact sup_le_sup_left bot_le _

omit [Sheaves L] [Places L] in
theorem nonneg_of_lawSupportedIn (cx : x.LawSupportedIn (Icc (-B) B)) : 0 ≤ B := by
  have := cx.mean_mem.1.trans cx.mean_mem.2
  simp at this; linarith

omit [Sheaves L] [Places L] in
theorem eq_of_lawSupportedIn (cx : x.LawSupportedIn (Icc (-B) B)) (cy : y.LawSupportedIn (Icc (-B) B)) (p : B ≤ 0) : x = y := by
  obtain rfl := p.antisymm (nonneg_of_lawSupportedIn cx)
  rw [neg_zero, lawSupportedIn_Icc_iff₄] at cx cy
  exact (cx.2.trans cy.1).antisymm (cy.2.trans cx.1)

theorem response_sub_le_add_error (q : 0 < a) (cx : x.LawSupportedIn (Icc (-B) B)) (cy : y.LawSupportedIn (Icc (-B) B)) (ny : y.In (Neutral ·))
    (nz : Neutral Z) (lo : Y ≤ X) (hi : X ≤ Z) (e : 0 < ε) : response v a y (ind Z) - response v a y (ind X) ≤
      response v a x (ind Z) - response v a x (ind X) + (2 * ε * (rk Z - rk Y) * B + 2 / ε * err v (2 * B * a) Y Z x y) := by
  obtain rfl | p := (nonneg_of_lawSupportedIn cx).eq_or_lt
  · simp [eq_of_lawSupportedIn cx cy le_rfl, err_self]
  have := response_sub_le_local (v := v) q p cx cy ny nz lo hi (mul_pos e p)
  rw [show 2 * B * (err v (2 * a * B) Y Z x y / (ε * B)) = 2 / ε * err v (2 * a * B) Y Z x y by field_simp] at this
  rw [mul_right_comm 2 B a]
  linarith [mul_le_mul_of_nonneg_left (rk_mono lo) (mul_pos e p).le]

theorem mean_sub_le {n : ℕ} {C : ℕ → L.Sub Unit} (mono : Monotone C) (bot : C 0 = ⊥) (top : C n = ⊤) (q : 0 < a)
    (cx : x.LawSupportedIn (Icc (-B) B)) (cy : y.LawSupportedIn (Icc (-B) B)) :
    x.mean - y.mean ≤ ∑ k ∈ .range n, err v (2 * B * a) (C k) (C (k + 1)) x y := by
  obtain rfl | p := (nonneg_of_lawSupportedIn cx).eq_or_lt
  · simp [eq_of_lawSupportedIn cx cy le_rfl, err_self]
  refine (integrates_rk_sub x y).le (.sum _ fun _ => integrates_err) fun t => ?_
  simpa only [piece, ite_eq_left (show 0 < 2 * B * a by positivity), Spec.rk_eq] using
    rk_sub_le_sum (n := n) (C := fun k => redAt v (2 * B * a) (C k)) (fun _ _ l => (redAt v _).mono (mono l)) (by simp [bot]) (by simp [top])
      (redAt v _ (x t)) (redAt v _ (y t))

variable {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {b : PrimePlace L → ℝ}

attribute [-instance] FiniteCoverTheory.Flags.meanSquare in
theorem integrable_err (h : IsMarks D m) (h' : IsMarks D m') (k : IsMarks D b) :
    Integrable (fun ω : PrimePlace L => err ω.2 (2 * b ω * D.ord ω.1 ω.2) Y Z (m ω) (m' ω)) (loads D w) :=
  have o : Measurable fun ω : PrimePlace L => D.ord ω.1 ω.2 :=
    measurable_from_prod_countable_right fun p => Places.measurable_order (D.div p)
  (k.prod (h.prod h')).integrable_of_le (fun c ω => err ω.2 (2 * c.1 * D.ord ω.1 ω.2) Y Z c.2.1 c.2.2)
    (fun _ => measurable_err measurable_snd (o.const_mul _)) _ fun _ _ => (abs_of_nonneg err_nonneg).trans_le err_le

open Averages in
theorem gain_average_sub_eq_excess (h : Avg D w 1 m) (t : ℝ) : gain D w 1 m (ind (average D w 1 m t)) - ht (average D w 1 m t) / 1 -
    t * rk (average D w 1 m t) - gain D w 1 m (ind ⊤) + t = excess 0 (average D w 1 m) (-t) := by
  have a := (isGain h).meanOn_step t
  have c := (isGain h).mean_flag
  have d := excess_swap (average D w 1 m) 0 t
  rw [← average_eq h] at a c
  rw [meanOn_apply_eq_mul_rk_add_excess] at a
  simp at d
  linarith

open Averages in
theorem norm_average_le {n : ℕ} {P : ℕ → L.Sub Unit} (h : Avg D w 1 m) (h' : Avg D w 1 m') (k : IsMarks D b) (u : ∀ p, 0 < w p → w p = 1)
    (cap : ∀ ω, (m ω).LawSupportedIn (Icc (-b ω) (b ω))) (cap' : ∀ ω, (m' ω).LawSupportedIn (Icc (-b ω) (b ω)))
    (z : ∀ k < n, Neutral (P k)) (top : (Finset.range n).sup P = ⊤) (one : ∑ k ∈ .range n, rk (P k) = 1)
    (neu : ∀ ω, (m' ω).In (Neutral ·)) (split : ∀ ω t, ∑ k ∈ .range n, rk (m' ω t ⊓ P k) = rk (m' ω t))
    {B E : ℝ} (hB : B = ∫ ω, b ω ∂loads D w) (hE : E = ∫ ω, ∑ k ∈ .range n,
      err ω.2 (2 * b ω * D.ord ω.1 ω.2) ((Finset.range k).sup P) ((Finset.range (k + 1)).sup P) (m ω) (m' ω) ∂loads D w)
    (c : (average D w 1 m).LawSupportedIn (Icc (-B) B)) (c' : (average D w 1 m').LawSupportedIn (Icc (-B) B)) :
    ‖average D w 1 m‖ ^ 2 ≤ ‖average D w 1 m'‖ ^ 2 + 1000 * B * √(B * E) := by
  have nc k (kn : k ≤ n) : Neutral ((Finset.range k).sup P) := Neutral.finsetSup fun j o => z j ((Finset.mem_range.1 o).trans_le kn)
  have succ k : (Finset.range (k + 1)).sup P = P k ⊔ (Finset.range k).sup P := by rw [Finset.range_add_one, Finset.sup_insert]
  obtain ⟨C, hC⟩ : ∃ C : ℕ → L.Sub Unit, ∀ k, (Finset.range k).sup P = C k := ⟨_, fun _ => rfl⟩
  have bot : C 0 = ⊥ := (hC 0).symm
  simp only [hC] at nc succ top hE
  have mono : Monotone C := monotone_nat_of_le_succ fun k => succ k ▸ le_sup_right
  have ie j := integrable_err (w := w) (Y := C j) (Z := C (j + 1)) h.marks h'.marks k
  have ord : ∀ᵐ ω ∂loads D w, 0 < D.ord ω.1 ω.2 ∧ markOrder D w 1 ω = D.ord ω.1 ω.2 :=
    ae_loads.2 fun p o => (ae_ord_pos D p).mono fun _ r => ⟨r, by simp [markOrder, u p o]⟩
  have pos := nonneg_of_lawSupportedIn c
  have nn : 0 ≤ E := hE ▸ integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => err_nonneg
  have mean : (average D w 1 m).mean - (average D w 1 m').mean ≤ E := by
    have i := h.marks.integrable (w := w) Flag.mean
    have i' := h'.marks.integrable (w := w) Flag.mean
    rw [Motives.mean_average h, Motives.mean_average h', ← integral_sub i i', hE]
    exact integral_mono_ae (i.sub i') (integrable_finsetSum _ fun j _ => ie j)
      (ord.mono fun ω o => mean_sub_le mono bot top o.1 (cap ω) (cap' ω))
  have whole : gain D w 1 m' (ind ⊤) ≤ ∑ k ∈ .range n, gain D w 1 m' (ind (P k)) := by
    refine (integral_mono (integrable_gain h' _) (integrable_finsetSum (.range n) fun j _ => integrable_gain h' (ind (P j))) fun ω => ?_).trans_eq
      (integral_finsetSum _ fun j _ => integrable_gain h' _)
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => pair_le_rampPairing _ _ _ _)
    simp only [RampLaws.rampPairing_top, pair_ind]
    refine ((integrates_mean _).unique (.sum _ fun j => integrates_meanOn (m' ω) (P j)) fun t => ?_).le
    rw [Finset.sum_sub_distrib, split]; split_ifs <;> simp [one]
  have put s : excess 0 (average D w 1 m) s - excess 0 (average D w 1 m') s ≤ 4 * √(B * E) := le_sqrt_of_forall pos nn fun η e => by
    have sm {m} (h : Avg D w 1 m) (X Y : L.Sub Unit) (x : Bdl X) (y : Bdl Y) :
        gain D w 1 m (ind X) - ht X / 1 - -s * rk X + (gain D w 1 m (ind Y) - ht Y / 1 - -s * rk Y) ≤
          gain D w 1 m (ind (X ⊔ Y)) - ht (X ⊔ Y) / 1 - -s * rk (X ⊔ Y) + (gain D w 1 m (ind (X ⊓ Y)) - ht (X ⊓ Y) / 1 - -s * rk (X ⊓ Y)) := by
      linarith [(isGain h).supermodular x y, congrArg (s * ·) (rk_sup_add_inf X Y)]
    obtain ⟨Y, -, hy, l⟩ := exists_graded (n := n) (P := P) (C := C) (isLat_class Bdl)
      (f := fun X => gain D w 1 m (ind X) - ht X / 1 - -s * rk X) (g := fun X => gain D w 1 m' (ind X) - ht X / 1 - -s * rk X)
      (e := fun j => 2 * η * (rk (C (j + 1)) - rk (C j)) * B +
        2 / η * ∫ ω, err ω.2 (2 * b ω * D.ord ω.1 ω.2) (C j) (C (j + 1)) (m ω) (m' ω) ∂loads D w)
      (sm h) (sm h') (by simpa using (isGain h').bot) bot succ (fun j o => Neutral.bdl (z j o)) (fun j o => Neutral.bdl (nc j o.le))
      (fun j o => inf_piece bot succ (by simp [one, top]) o) (fun j o Z lo hi => by
        have i (X) := integrable_gain h (ind X)
        have i' (X) := integrable_gain h' (ind X)
        have ib := (k.integrable (w := w) id).const_mul (2 * η * (rk (C (j + 1)) - rk (C j)))
        have := integral_mono_ae ((i' (C (j + 1))).sub (i' Z)) (((i (C (j + 1))).sub (i Z)).add (ib.add ((ie j).const_mul (2 / η))))
          (ord.mono fun ω r => by
            simpa only [Pi.add_apply, Pi.sub_apply, r.2, id] using response_sub_le_add_error r.1 (cap ω) (cap' ω) (neu ω) (nc _ o) lo hi e)
        rw [integral_add' ((i _).sub (i _)) (ib.add ((ie j).const_mul _)), integral_add' ib ((ie j).const_mul _), integral_sub' (i _) (i _),
          integral_sub' (i' _) (i' _), integral_const_mul, integral_const_mul] at this
        simp only [gain, hB]
        simp only [id] at this
        linarith) (isSteps_average h (-s)).1
    have a := gain_average_sub_eq_excess h (-s)
    have a' := gain_average_sub_eq_excess h' (-s)
    have o := (isSteps_average h' (-s)).2 Y hy
    have r : ∑ j ∈ .range n, ht (P j) / 1 = 0 := Finset.sum_eq_zero fun j o => by rw [Neutral.ht_eq (z j (Finset.mem_range.1 o)), zero_div]
    rw [integral_finsetSum _ fun j _ => ie j] at hE
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_range_sub fun j => rk (C j), r, one, ← hE, top, bot, inf_top_eq, ht_top, rk_bot,
      show rk (⊤ : L.Sub Unit) = 1 by simp] at l
    rw [neg_neg] at a a'
    rw [mul_div_right_comm]
    linarith
  replace mean : (average D w 1 m).mean - (average D w 1 m').mean ≤ 4 * √(B * E) := le_sqrt_of_forall pos nn fun η e => by
    have a := c.mean_mem.2
    have b := c'.mean_mem.1
    rw [show rk (⊤ : L.Sub Unit) = 1 by simp] at a b
    rcases le_total η 1 with le | le
    · linarith [le_div_self (by positivity : 0 ≤ 2 * E) e le, mul_nonneg e.le pos]
    · nlinarith [show 0 ≤ 2 * E / η by positivity]
  have := norm_sq_le (y := average D w 1 m') (ε := 12 * √(B * E)) pos (by positivity) c fun s => by
    linarith [put s, put (-s), excess_swap (average D w 1 m) 0 s, excess_swap (average D w 1 m') 0 s]
  linarith [show 0 ≤ B * √(B * E) by positivity]

end ShtukaTheory.ModelOverPrimes.Size
