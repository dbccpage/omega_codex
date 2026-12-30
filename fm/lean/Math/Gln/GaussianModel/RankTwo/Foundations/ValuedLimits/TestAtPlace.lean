import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Maass.Remote Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]
  (V : L.Div) (v : L.Place) (θ : ℝ) (f : Mat ι κ) (X Y : L.Sub ι)

@[simp] theorem ord_place_nonneg : 0 ≤ ord V v := ENNReal.toReal_nonneg

@[fun_prop] theorem measurable_ord_place : Measurable (ord V) := (continuous_ordAt V).measurable.ennreal_toReal

variable {V v} in
theorem hasOrder_ord (h : 0 ≤ V) (o : 0 < ord V v) : HasOrder v V (ord V v) := hasOrder_toReal h (ENNReal.toReal_pos_iff.1 o).2.ne

variable {V} in
theorem ord_place_smul (h : 0 ≤ V) {c : ℝ} (p : 0 ≤ c) : ord (c • V) v = c * ord V v := by simp [ord, ordAt_smul h p, p]

variable {V} in
theorem testAt_smul (h : 0 ≤ V) {c : ℝ} (p : 0 ≤ c) : testAt (c • V) v θ f X = testAt V v (c * θ) f X := by
  simp only [testAt, ord_place_smul v h p, mul_assoc, mul_left_comm c]

theorem intervalIntegrable_rkAt (a s t : ℝ) : IntervalIntegrable (fun t => rkAt v (t * a) f X) volume s t := by
  obtain h | h := le_total 0 a
  exacts [((monotone_rkAt v f X).comp (monotone_id.mul_const h)).intervalIntegrable,
    ((monotone_rkAt v f X).comp_antitone (antitone_mul_right h)).intervalIntegrable]

variable {V v θ f X} in
theorem testAt_le_of {c : ℝ} (h : ∀ t ∈ Set.Icc 0 1, rkAt v (t * (ord V v * θ)) f X ≤ c) : testAt V v θ f X ≤ c :=
  (intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_rkAt ..) intervalIntegrable_const h).trans_eq (by simp)

variable {V v θ f X} in
theorem le_testAt_of {c : ℝ} (h : ∀ t ∈ Set.Icc 0 1, c ≤ rkAt v (t * (ord V v * θ)) f X) : c ≤ testAt V v θ f X :=
  (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (intervalIntegrable_rkAt ..) h).trans_eq' (by simp)

@[simp] theorem testAt_nonneg : 0 ≤ testAt V v θ f X := le_testAt_of fun _ _ => rkAt_nonneg ..
@[simp] theorem testAt_le_rk_map : testAt V v θ f X ≤ rk (X.map f) := testAt_le_of fun _ _ => rkAt_le_rk ..
@[simp] theorem testAt_le_rk : testAt V v θ f X ≤ rk X := (testAt_le_rk_map ..).trans (rk_map_le ..)
@[simp] theorem testAt_le_card : testAt V v θ f X ≤ Nat.card κ := testAt_le_of fun _ _ => rkAt_le_card ..
@[simp] theorem rk_val_le_testAt : rk ((val v X).map f) ≤ testAt V v θ f X := le_testAt_of fun _ _ => rk_val_le_rkAt ..
@[simp] theorem abs_testAt : |testAt V v θ f X| = testAt V v θ f X := abs_of_nonneg (testAt_nonneg ..)

variable {V v θ f X} in
theorem testAt_eq_of_val (h : rk (X.map f) ≤ rk ((val v X).map f)) : testAt V v θ f X = rk (X.map f) :=
  (testAt_le_rk_map ..).antisymm (h.trans (rk_val_le_testAt ..))

variable {X} in
@[simp] theorem testAt_neutral (n : Neutral X) : testAt V v θ f X = rk (X.map f) := by simp [testAt, rkAt_neutral _ _ _ n]

@[simp] theorem testAt_one : testAt V v θ (1 : Mat ι ι) X = rk X := by simpa using testAt_eq_of_val (f := (1 : Mat ι ι)) (X := X) (by simp)
@[simp] theorem testAt_bot : testAt V v θ f ⊥ = 0 := by simpa using testAt_neutral V v θ f (Class.bot _)
@[simp] theorem testAt_perm (g) : testAt V v θ f (perm g X) = testAt V v θ f X := by simp [testAt]

variable {V v θ f X} in
theorem testAt_le_add_of {V' v' θ'} {g : Mat μ ν} {Y : L.Sub μ} {c : ℝ}
    (h : ∀ t ≥ 0, rkAt v (t * (ord V v * θ)) f X ≤ rkAt v' (t * (ord V' v' * θ')) g Y + c) : testAt V v θ f X ≤ testAt V' v' θ' g Y + c :=
  (intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_rkAt ..) ((intervalIntegrable_rkAt ..).add intervalIntegrable_const)
    fun t m => h t m.1).trans_eq (by simp [intervalIntegral.integral_add (intervalIntegrable_rkAt ..), testAt])

theorem testAt_le_add_excess : testAt V v θ f X ≤ testAt V v θ f Y + exc X Y := testAt_le_add_of fun _ _ => rkAt_le_add_excess ..
theorem testAt_le_add_dist : testAt V v θ f X ≤ testAt V v θ f Y + dist X Y := by grw [testAt_le_add_excess V v θ f X Y, excess_le_dist₂]
theorem lipschitz_testAt : LipschitzWith 1 (testAt V v θ f) := .of_le_add (testAt_le_add_dist V v θ f)

theorem abs_testAt_sub_le : |testAt V v θ f X - testAt V v θ f Y| ≤ dist X Y := by
  simpa [Real.dist_eq] using (lipschitz_testAt V v θ f).dist_le_mul X Y

theorem monotone_testAt : Monotone (testAt V v · f X) := fun _ _ l =>
  (testAt_le_add_of (c := 0) fun t p => by rw [add_zero]; gcongr; simp).trans_eq (add_zero _)

variable {θ X Y} in
@[gcongr] theorem testAt_mono {θ'} (h : θ ≤ θ') (l : X ≤ Y) : testAt V v θ f X ≤ testAt V v θ' f Y :=
  (monotone_testAt V v f X h).trans (by simpa [excess_eq_zero₂.2 l] using testAt_le_add_excess V v θ' f X Y)

@[fun_prop] theorem continuous_testAt {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : Continuous X) :
    Continuous fun t => testAt V v θ f (X t) := (lipschitz_testAt V v θ f).continuous.comp h

@[fun_prop] theorem measurable_testAt {α : Type*} [MeasurableSpace α] {v : α → L.Place} {θ : α → ℝ} (hv : Measurable v) (hθ : Measurable θ) :
    Measurable fun x => testAt V (v x) (θ x) f X := by
  simp only [testAt, intervalIntegral.integral_of_le zero_le_one]
  exact (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable (by fun_prop))).measurable

@[simp, fun_prop] theorem integrable_testAt (m : Measure L.Place) [IsFiniteMeasure m] : Integrable (fun v => testAt V v θ f X) m :=
  .of_bound (measurable_testAt V f X measurable_id measurable_const).aestronglyMeasurable (Nat.card κ) (.of_forall fun _ => by simp)

theorem mul_testAt : θ * testAt V v θ f X = ∫ s in 0..θ, rkAt v (s * ord V v) f X := by
  simpa [testAt, mul_assoc, mul_comm θ (ord V v)] using intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1) (c := θ)
    (f := fun s => rkAt v (s * ord V v) f X)

section
variable {θ} {θ' : ℝ}

theorem mul_testAt_sub_mem (l : θ ≤ θ') : θ' * testAt V v θ' f X - θ * testAt V v θ f X ∈
    Set.Icc ((θ' - θ) * rkAt v (ord V v * θ) f X) ((θ' - θ) * rkAt v (ord V v * θ') f X) := by
  have i := intervalIntegrable_rkAt v f X (ord V v)
  simp only [mul_testAt, intervalIntegral.integral_interval_sub_left (i _ _) (i _ _), mul_comm (ord V v)]
  rw [← smul_eq_mul, ← smul_eq_mul (θ' - θ), ← intervalIntegral.integral_const, ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on l (by simp) (i _ _) fun s m => by gcongr; exacts [by simp, m.1],
    intervalIntegral.integral_mono_on l (i _ _) (by simp) fun s m => by gcongr; exacts [by simp, m.2]⟩

theorem mul_loss_testAt_mono (l : θ ≤ θ') : θ * (rk (X.map f) - testAt V v θ f X) ≤ θ' * (rk (X.map f) - testAt V v θ' f X) := by
  nlinarith [(mul_testAt_sub_mem V v f X l).2, rkAt_le_rk v (ord V v * θ') f X]

theorem testAt_le_add_depth (l : θ ≤ θ') (p : 0 < θ') : testAt V v θ' f X ≤ testAt V v θ f X + (1 - θ / θ') * rk (X.map f) := by
  rw [one_sub_div p.ne', div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ p]
  nlinarith [mul_loss_testAt_mono V v f X l, testAt_nonneg V v θ f X]

theorem testAt_le_rkAt (p : 0 ≤ θ) : testAt V v θ f X ≤ rkAt v (ord V v * θ) f X :=
  testAt_le_of fun _ m => monotone_rkAt v f X (mul_le_of_le_one_left (mul_nonneg (by simp) p) m.2)

theorem mul_rkAt_le_testAt (p : 0 ≤ θ) (l : θ < θ') : (1 - θ / θ') * rkAt v (ord V v * θ) f X ≤ testAt V v θ' f X := by
  have q := p.trans_lt l
  rw [one_sub_div q.ne', div_mul_eq_mul_div, div_le_iff₀ q]
  nlinarith [(mul_testAt_sub_mem V v f X l.le).1, testAt_nonneg V v θ f X]

theorem continuous_mul_testAt : Continuous fun θ => θ * testAt V v θ f X := by
  simp only [mul_testAt]; exact intervalIntegral.continuous_primitive (intervalIntegrable_rkAt v f X _) 0

theorem continuousAt_testAt_depth (p : 0 < θ) : ContinuousAt (testAt V v · f X) θ :=
  ((continuous_mul_testAt V v f X).continuousAt.div continuousAt_id p.ne').congr ((eventually_ne_nhds p.ne').mono fun s n => by simp [n])

theorem convexOn_mul_testAt : ConvexOn ℝ .univ fun θ => θ * testAt V v θ f X :=
  convexOn_of_slope_mono_adjacent convex_univ fun _ _ l m =>
    ((div_le_iff₀' (sub_pos.2 l)).2 (mul_testAt_sub_mem V v f X l.le).2).trans ((le_div_iff₀' (sub_pos.2 m)).2 (mul_testAt_sub_mem V v f X m.le).1)

end

def sheafTest (F : L.Sheaf ι) : ℝ := ∫ t in 0..1, (Nat.card ι - tail F v (t * (ord V v * θ)))

section
variable {X} {F G : L.Sheaf ι}

theorem testAt_eq_sheafTest (b : Bdl X) : testAt V v θ f X = sheafTest V v θ ((sheaf X).map f) := by simp only [testAt, sheafTest, rkAt_eq _ _ _ b]

theorem sheafTest_sheaf (b : Bdl X) : sheafTest V v θ (sheaf X) = rk X := by
  rw [← testAt_one V v θ X, testAt_eq_sheafTest V v θ _ b, Lin.Sub.map_one]

omit [Places L] in
theorem map_sheaf_le (b : Bdl X) : (sheaf X).map f ≤ sheaf (X.map f) := (le_sheaf_iff (Bdl.map b)).2 (by simp [b])

variable {V v θ} in
theorem mul_sheafTest (p : 0 ≤ ord V v * θ) (F : L.Sheaf ι) : ord V v * θ * sheafTest V v θ F = lenTo F v (ord V v * θ) := by
  rw [sheafTest, intervalIntegral.mul_integral_comp_mul_right (f := (Nat.card ι - tail F v ·)), zero_mul, one_mul,
    intervalIntegral.integral_of_le p, lenTo]

private theorem tendsto_sheafTest (F : L.Sheaf ι) :
    Tendsto (fun b => lenTo F v b / b) (𝓝[>] (max (ord V v * θ) 0)) (𝓝 (sheafTest V v θ F)) := by
  obtain l | l := le_or_gt (ord V v * θ) 0
  · rw [max_eq_right l, sheafTest, intervalIntegral.integral_congr (g := fun _ => Nat.card ι - tail F v 0) fun t m => by
      rw [tail_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by simpa using m.1) l)]]
    simpa [slope_fun_def_field] using hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_lenTo F v le_rfl)
  · rw [max_eq_left l.le, ← mul_div_cancel_left₀ (sheafTest V v θ F) l.ne', mul_sheafTest l.le]
    exact ((continuous_lenTo F v).continuousAt.div continuousAt_id l.ne').continuousWithinAt

private theorem sub_le_of_lenTo {F' G' : L.Sheaf κ} (h : ∀ a, lenTo G' v a - lenTo F' v a ≤ lenTo G v a - lenTo F v a) :
    sheafTest V v θ G' - sheafTest V v θ F' ≤ sheafTest V v θ G - sheafTest V v θ F :=
  le_of_tendsto_of_tendsto ((tendsto_sheafTest ..).sub (tendsto_sheafTest ..)) ((tendsto_sheafTest ..).sub (tendsto_sheafTest ..)) <|
    eventually_nhdsWithin_of_forall fun a p => by
      simp only [← sub_div]; exact div_le_div_of_nonneg_right (h a) ((le_max_right ..).trans p.le)

theorem sheafTest_map_sub_le (l : F ≤ G) : sheafTest V v θ (G.map f) - sheafTest V v θ (F.map f) ≤ sheafTest V v θ G - sheafTest V v θ F :=
  sub_le_of_lenTo V v θ (lenTo_map_le f l v)

theorem sheafTest_sup_sub_le (l : F ≤ G) (H) : sheafTest V v θ (G ⊔ H) - sheafTest V v θ (F ⊔ H) ≤ sheafTest V v θ G - sheafTest V v θ F :=
  sub_le_of_lenTo V v θ (lenTo_sup_sub_le l H v)

@[gcongr] theorem sheafTest_mono (l : F ≤ G) : sheafTest V v θ F ≤ sheafTest V v θ G := by
  simpa using sub_le_of_lenTo V v θ (F' := F) (G' := F) (F := F) (G := G) fun a => by simpa using lenTo_mono l v le_rfl

@[simp] theorem sheafTest_bot : sheafTest V v θ (⊥ : L.Sheaf ι) = 0 := by simp [sheafTest]

@[simp] theorem sheafTest_prod (F : L.Sheaf ι) (G : L.Sheaf κ) : sheafTest V v θ (F.prod G) = sheafTest V v θ F + sheafTest V v θ G :=
  tendsto_nhds_unique (tendsto_sheafTest ..) (by simpa [add_div] using (tendsto_sheafTest V v θ F).add (tendsto_sheafTest V v θ G))

end

@[simp] theorem testAt_prod (g : Mat μ ν) (Y : L.Sub μ) : testAt V v θ (f.prod g) (X.prod Y) = testAt V v θ f X + testAt V v θ g Y := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [testAt_eq_sheafTest _ _ _ _ x, testAt_eq_sheafTest _ _ _ _ y, testAt_eq_sheafTest _ _ _ _ (Bdl.prod x y), sheaf_prod x y, ← sheafTest_prod,
    Lin.Sub.prod_map]

theorem testAt_comp_le (g : Mat κ μ) : testAt V v θ (g.comp f) X ≤ testAt V v θ f X := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  simpa [testAt_eq_sheafTest _ _ _ _ x, Lin.Sub.map_map] using sheafTest_map_sub_le V v θ g (bot_le (a := (sheaf X).map f))

theorem testAt_comp_le_map (g : Mat κ μ) : testAt V v θ (g.comp f) X ≤ testAt V v θ g (X.map f) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  rw [testAt_eq_sheafTest _ _ _ _ x, testAt_eq_sheafTest _ _ _ _ (Bdl.map x), ← Lin.Sub.map_map]
  exact sheafTest_mono _ _ _ (Lin.Sub.map_mono _ (map_sheaf_le f x))

theorem testAt_map_le (g : Mat κ μ) : testAt V v θ g (X.map f) ≤ testAt V v θ (g.comp f) X + (rk (X.map f) - testAt V v θ f X) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  simp only [testAt_eq_sheafTest _ _ _ _ x, testAt_eq_sheafTest _ _ _ _ (Bdl.map x), ← Lin.Sub.map_map]
  linarith [sheafTest_map_sub_le V v θ g (map_sheaf_le f x), sheafTest_sheaf V v θ (Bdl.map (f := f) x)]

variable {V v θ}

theorem testAt_eq_redAt [Locals L] (h : 0 ≤ V) (o : 0 < ord V v) (p : 0 < θ) (f : Mat ι κ) (X) :
    testAt V v θ f X = rk ((redAt v (ord V v * θ) X).map f) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  have q := mul_pos o p
  refine mul_left_cancel₀ q.ne' ?_
  rw [testAt_eq_sheafTest _ _ _ _ x, mul_sheafTest q.le, ← ((hasOrder_ord h o).regular o).rk_imAt q, imAt_map, imAt_sheaf _ _ x]

end RankTwoForms
