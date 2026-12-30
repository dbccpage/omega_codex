import Gln.GaussianModel.SteinbergForms.Leaf.Weight.GoodWeightReadings

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Roots (log)
open Filter Finset Matrix
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {U : Set (Pt n)} {ε : ℝ≥0} {v w : Pt n → ℝ≥0} {f g : Pt n → ℂ_[ℓ]}

theorem exists_negPower_between {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ, a < pw q ∧ pw q < b := by
  obtain ⟨c, l, k⟩ := exists_between h
  have e : pw (Real.logb (ℓ : ℝ)⁻¹ c) = c := NNReal.eq (Real.rpow_logb (inv_pos.2 ell_gt_zero) ell_inv_lt.ne l.pos)
  have : Continuous pw := continuous_iff_continuousAt.2 fun _ => tendsto_const_nhds.nnrpow tendsto_id (.inl (by simp))
  exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.preimage this) ⟨_, e.symm ▸ l, e.symm ▸ k⟩

structure Steady (U : Set (Pt n)) : Prop where
  out : ∃ r < 1, ∃ c > 0, ∀ z ∈ U, ‖z.base‖ ≤ r ∧ c ≤ ‖log z.base‖
  inv (γ : SL(n, ℚ_[ℓ])) : ∀ z ∈ U, γ • z ∈ U

namespace Steady
variable (h : Steady U)
include h
theorem log_ne {z} (m : z ∈ U) : log z.base ≠ 0 := let ⟨_, _, _, p, k⟩ := h.1; norm_pos_iff.1 (p.trans_le (k z m).2)

theorem size : ∃ a > 0, ∃ b, ∀ z ∈ U, z.base.size ∈ Set.Icc a b := by
  obtain ⟨r, l, c, p, k⟩ := h.1
  obtain ⟨d, q, D⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c, p.le⟩) p
  have o : -(1 - (ℓ : ℝ)⁻¹) < 0 := by simpa using ell_inv_lt
  refine ⟨_, mul_pos_of_neg_of_neg o (Real.logb_neg ell_gt (x := max r 2⁻¹) (by simp) (max_lt l (by norm_num))), -(1 - (ℓ : ℝ)⁻¹) * Real.logb ℓ d, fun z m => ?_⟩
  have := D _ ((k z m).2.trans z.base.nnnorm_log_le)
  constructor <;> refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le ell_gt ?_ ?_) o.le
  exacts [q.trans_le this, le_sup_of_le_left (k z m).1, q, this]

theorem leg_le (k) (a : Fin n → Curve) : ∃ C, ∀ z ∈ U, ∀ j, (z.side k).leg (a j) ≤ C := by
  obtain ⟨r, p, s, H⟩ := h.size
  simp only [Shtuka.side]; split; · exact ⟨univ.sup fun j => Roots.leg Roots.unity (a j), fun _ _ j => le_sup_of_le (mem_univ j) le_rfl⟩
  exact ⟨univ.sup fun j => max (gauss r (a j)) (gauss s (a j)), fun z m j => le_sup_of_le (mem_univ j) <|
    (Roots.leg_le_gauss _ (Roots.ne_of_log (h.log_ne m))).trans (Curve.maximum p (H z m).1 (H z m).2 _)⟩

theorem ratio_le {k b} (p : Above U (‖·.form k b‖₊)) (a) : ∃ C, ∀ z ∈ U, ‖z.form k a / z.form k b‖₊ ≤ C := by
  obtain ⟨⟨C, l⟩, c, p, b⟩ := And.intro (h.leg_le k a) p
  exact ⟨C / c, fun z m => (nnnorm_div ..).trans_le <| div_le_div₀ zero_le ((Roots.nnnorm_sharp _).trans_le <| Valuation.map_sum_le _ fun j _ =>
    (map_mul ..).trans_le (mul_le_of_le_of_le_one (l z m j) (z.leg_vector_le (h.log_ne m) k j))) p (b z m)⟩

theorem eventually_leg (k) (a : Fin n → Curve) {c} (p : 0 < c) : ∀ᶠ ε in 𝓝[>] 0, ∀ z ∈ U, ∀ j, ε * (z.side k).leg (a j) ≤ c :=
  let ⟨C, l⟩ := h.leg_le k a
  nhdsWithin_le_nhds <| ((tendsto_id.mul_const C).eventually_le_const (u := c) (by simpa)).mono fun ε h z m j => (mul_le_mul_right (l z m j) _).trans h
end Steady

theorem IsTerm.reads (h : IsTerm U f) (s : Steady U) : (∃ C, ∀ z ∈ U, ‖f z‖₊ ≤ C) ∧ (∀ (γ : SL(n, ℚ_[ℓ])) z, f (γ • z) = f z) ∧
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ S in readingsFilter U ε, ∃ g ∈ S.R, ∀ᶠ z in S.F, ‖f z - g z‖₊ ≤ z.base.blur * max η ‖f z‖₊ := by
  induction h with
  | const c => exact ⟨⟨_, fun _ _ => le_rfl⟩, by simp, fun _ _ => .of_forall fun _ => .of_forall fun S => ⟨_, S.R.algebraMap_mem c, by simp⟩⟩
  | @ratio k l a p =>
    replace p := Above.mono p fun z m => (z.wall_eq (s.log_ne m) k l).le
    refine ⟨s.ratio_le p a, by simp, fun η e => ?_⟩
    obtain ⟨c, p, b⟩ := p
    filter_upwards [s.eventually_leg k (algebraMap _ _ ∘ l) (mul_pos (negPower_pos 1) p), s.eventually_leg k a (mul_pos (mul_pos (negPower_pos 1) e) p)] with ε A B
    filter_upwards [eventually_readings_mem_filter, eventually_readings_mem_forms a, eventually_readings_mem_forms (algebraMap _ _ ∘ l)] with S m x y
    obtain ⟨g, r, H⟩ := S.ratio x y p (mul_pos (negPower_pos 1) e) (mem_of_superset m fun z m => ⟨b z m, A z m⟩)
    use g, r; filter_upwards [H, m, S.slack_mem] with z H m o
    refine H _ (mul_le_mul' z.base.le_blur le_sup_left) (mul_le_mul_right le_sup_right _) fun j => ?_
    grw [o.2.le, one_mul, B z m]; exact mul_le_mul' (mul_le_mul' z.base.le_blur le_sup_left) (b z m)
  | @mul f g _ _ A B =>
    obtain ⟨⟨⟨C, c⟩, i, A⟩, ⟨D, d⟩, j, B⟩ := And.intro A B
    refine ⟨⟨_, fun z m => nnnorm_mul_le_of_le (c z m) (d z m)⟩, by simp [i, j], fun η e => ?_⟩
    obtain ⟨δ, p, a, b⟩ : ∃ δ > 0, δ * max δ D ≤ η ∧ C * δ ≤ η :=
      (((by fun_prop : Continuous fun δ : ℝ≥0 => δ * max δ D).tendsto 0).eventually_le_const (by simpa)).and
        ((tendsto_id.const_mul C).eventually_le_const (by simpa)) |>.exists_gt
    filter_upwards [A δ p, B δ p] with ε A B
    filter_upwards [eventually_readings_mem_filter, A, B] with S m ⟨_, x, A⟩ ⟨_, y, B⟩
    refine ⟨_, mul_mem x y, ?_⟩; filter_upwards [m, A, B] with z m A B
    refine (nn_mul_sub_le z.base.blur_le_one le_sup_right le_sup_right A B).trans (mul_le_mul_right ?_ _)
    rw [max_mul, mul_max ‖f z‖₊]; exact max_le (le_sup_of_le_left (by grw [d z m, a])) (max_le_max (by grw [c z m, b]) (by simp))

theorem GoodWeight.ratio (h : GoodWeight U ε v) (s : Steady U) (o : Above U v) {k a b c} (p : 0 < c)
    (B : ∀ z ∈ U, c ≤ ‖z.form k b‖₊ ∧ ∀ j, ε * (z.side k).leg (b j) ≤ pw 1 * c) (A : ∀ z ∈ U, ∀ j, ε * (z.side k).leg (a j) ≤ v z * ‖z.form k b‖₊) :
    GoodWeight U ε (v ⊔ fun z => ‖z.form k a / z.form k b‖₊) := by
  obtain ⟨⟨_, x⟩, ⟨_, y⟩, η, e, o⟩ := And.intro h.2 (And.intro (s.ratio_le ⟨c, p, fun z m => (B z m).1⟩ a) o)
  refine ⟨.sup (h.1.mono fun _ h _ => h.mono fun _ h => h.mono (by simp)) (.single ?_), ⟨_, fun z m => max_le_max (x z m) (y z m)⟩, fun γ z m => by simp [h.3 γ z m]⟩
  filter_upwards [eventually_readings_mem_filter, eventually_readings_mem_forms a, eventually_readings_mem_forms b] with S m x y
  obtain ⟨g, r, H⟩ := S.ratio x y p (mul_pos (negPower_pos 1) e) (mem_of_superset m B)
  use 0, one_pos, g, r; filter_upwards [H, m, S.slack_mem] with z H m l
  rw [zero_max]; refine ⟨le_sup_right, H _ (mul_le_mul' (z.base.le_blur.trans l.1) (le_sup_of_le_left (o z m))) (mul_le_mul' l.1 le_sup_right) fun j => ?_⟩
  grw [mul_assoc, A z m, Pi.sup_apply, ← le_max_left, mul_assoc]

theorem exists_reads_dist (y) {c} (p : 0 < c) : ∃ g : Pt n → ℂ_[ℓ], (∀ ε (S : PeriodApproxReading n ε), g ∈ S.R) ∧ ∀ z, max c ‖g z‖₊ = max c ‖z.base - y‖₊ :=
  let ⟨k, l⟩ := exists_level p
  ⟨_, fun _ S => by convert pow_mem (sub_mem (S.R.smul_mem (S.base k) (y ((ℓ : ℚ_[ℓ])⁻¹ ^ k))⁻¹) (one_mem _)) (ℓ ^ k); simp [div_eq_inv_mul],
    fun z => (z.base - y).max_level k l⟩

theorem GoodWeight.dist (y) (q : ℚ) : GoodWeight U ε fun z => max (pw q) ‖z.base - y‖₊ := by
  obtain ⟨g, m, e⟩ := exists_reads_dist (n := n) y (negPower_pos q)
  exact ⟨.congr (.sup ((GoodWeight.pw q).1.mono fun _ h _ => h.mono fun _ h => h.mono (by simp))
    (.single (.of_forall fun S => (PeriodApproxReading.Has.of_mem (m _ S)).mono (by simp only [← e]; simp)))) fun z _ => e z,
    ⟨max (pw q) 1, fun _ _ => max_le_max_left _ (Roots.norm_lt_one _).le⟩, by simp⟩

theorem GoodWeight.inv_dist {y} (h : Above U (‖·.base - y‖₊)) : GoodWeight U ε (‖·.base - y‖₊⁻¹) := by
  obtain ⟨c, p, h⟩ := h
  obtain ⟨g, m, e⟩ := exists_reads_dist (n := n) y (half_pos p)
  replace e (z) (m : z ∈ U) : ‖g z‖₊ = ‖z.base - y‖₊ := by have := e z; have := (half_lt_self p).trans_le (h z m); grind
  exact ⟨.congr (.single (eventually_readings_mem_filter.mono fun S u => (PeriodApproxReading.Has.of_mem (S.inv (m _ S) ⟨c, p, mem_of_superset u fun z m => (h z m).trans (e z m).ge⟩)).mono
    (mem_of_superset u fun z m => by simp [e z m]))) fun z m => by simp [e z m], ⟨_, fun z m => inv_anti₀ p (h z m)⟩, by simp⟩

theorem GoodWeight.sum (h : Steady U) {ι : Type} {s : Finset ι} {f : ι → Pt n → ℂ_[ℓ]} {b} {r : ℚ} (t : ∀ i ∈ s, IsTerm U (f i)) (B : ∀ z ∈ U, z.base.blur ≤ b)
    (l : b < pw r) (q : ℚ) : ∀ᶠ ε in 𝓝[>] 0, GoodWeight U ε fun z => max (pw q) (max ‖∑ i ∈ s, f i z‖₊ (pw r * s.sup (‖f · z‖₊))) := by
  choose! D I H using fun i m => (t i m).reads h
  choose! C D using D
  filter_upwards [s.eventually_all.2 fun i m => H i m _ (div_pos (negPower_pos q) (negPower_pos r)), s.eventually_all.2 fun i m =>
    (((IsTerm.const (toC (scalar r))).mul (t i m)).reads h).2.2 _ (negPower_pos q)] with ε H K
  refine ⟨.sup ((GoodWeight.pw q).1.mono fun _ h _ => h.mono fun _ h => h.mono (by simp)) (.sup (.single ?_) ?_), ⟨max (pw q) (max (s.sup C) (pw r * s.sup C)), fun z m => ?_⟩,
    fun γ z _ => by rw [sum_congr rfl fun i m => I i m γ z, sup_congr rfl fun i m => congrArg nnnorm (I i m γ z)]⟩
  · filter_upwards [eventually_readings_mem_filter, s.eventually_all.2 H] with S m H
    choose! g R H using H
    refine ⟨b / pw r, (div_lt_one (negPower_pos _)).2 l, _, sum_mem R, ?_⟩
    filter_upwards [m, s.eventually_all.2 H] with z m H
    rw [Finset.sum_apply, ← sum_sub_distrib]; refine ⟨by simp, IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i x => ?_⟩
    grw [H i x, B z m, ← le_max_left (b / _), ← le_max_right ‖∑ i ∈ s, f i z‖₊, ← le_sup x, div_mul_comm, ← max_div_div_right zero_le]; simp [mul_comm]
  · refine (Gens.finsetSup (s := s) fun i m => .single (f := fun z => toC (scalar r) * f i z) ?_).congr fun _ _ => by simp [NNReal.mul_finset_sup]
    refine (K i m).mono fun S ⟨g, R, H⟩ => ⟨0, one_pos, g, R, ?_⟩
    filter_upwards [H, S.slack_mem] with z H o
    refine (fun l => ⟨l, H.trans (mul_le_mul' (le_sup_of_le_right o.1) (max_le le_sup_left l))⟩) ?_
    grw [← le_sup m]; simp
  have := sup_mono_fun (D · · z m)
  grw [Finset.nnnorm_sum_le_sup_nnnorm, this]

variable (U w) in
def Rooted : Prop := ∃ k ≠ 0, ∀ᶠ ε in 𝓝[>] 0, GoodWeight U ε (w ^ (k : ℕ))

variable (U w) in
structure Approximable : Prop where
  bdd : ∃ C, ∀ z ∈ U, w z ≤ C
  near : ∀ η > 0, ∃ v, Rooted U v ∧ ∀ z ∈ U, dist (w z) (v z) < η

theorem Rooted.mul : Rooted U v → Rooted U w → Rooted U (v * w)
  | ⟨i, p, a⟩, ⟨j, q, b⟩ => ⟨_, mul_ne_zero p q, (a.and b).mono fun _ h => by convert (h.1.pow j).mul (h.2.pow i) using 1; ring⟩
theorem Rooted.sup : Rooted U v → Rooted U w → Rooted U (v ⊔ w)
  | ⟨i, p, a⟩, ⟨j, q, b⟩ => ⟨_, mul_ne_zero p q, (a.and b).mono fun _ h => by
    convert (h.1.pow j).sup (h.2.pow i) using 1; ext1; simp [← pow_mul, mul_comm j, (pow_left_mono (M := ℝ≥0) _).map_max]⟩

namespace Approximable
theorem of_good (h : ∀ q : ℚ, ∀ᶠ ε in 𝓝[>] 0, GoodWeight U ε fun z => max (pw q) (w z)) : Approximable U w := by
  refine ⟨(h 0).exists.choose_spec.2.imp fun _ h z m => le_sup_right.trans (h z m), fun η e => ?_⟩
  obtain ⟨q, -, (l : (pw q : ℝ) < η)⟩ := exists_negPower_between (a := 0) (b := ⟨η, e.le⟩) e
  exact ⟨_, ⟨1, one_ne_zero, by simpa only [pow_one] using h q⟩, fun z _ => by have := (w z).coe_nonneg; rw [NNReal.dist_eq, NNReal.coe_max]; grind⟩

omit [NeZero n] in
theorem uniform {Φ : ℝ≥0 × ℝ≥0 → ℝ≥0} (c : Continuous Φ) (a : ∃ C, ∀ z ∈ U, v z ≤ C) (b : ∃ C, ∀ z ∈ U, w z ≤ C) {η} (e : 0 < η) :
    ∃ δ > 0, ∀ z ∈ U, ∀ a b, dist (v z) a < δ → dist (w z) b < δ → dist (Φ (v z, w z)) (Φ (a, b)) < η := by
  obtain ⟨⟨C, a⟩, D, b⟩ := And.intro a b
  obtain ⟨δ, p, h⟩ := Metric.mem_uniformity_dist.1 <| (isCompact_Icc (a := 0) (b := (C, D))).uniformContinuousAt_of_continuousAt Φ (fun _ _ => c.continuousAt) (Metric.dist_mem_uniformity e)
  exact ⟨δ, p, fun z m x y u k => h (a := (v z, w z)) (b := (x, y)) (max_lt u k) ⟨zero_le, a z m, b z m⟩⟩

theorem map₂ {Φ : ℝ≥0 × ℝ≥0 → ℝ≥0} (c : Continuous Φ) (M : Monotone Φ) (R : ∀ {v w}, Rooted U v → Rooted U w → Rooted U fun z => Φ (v z, w z))
    (a : Approximable U v) (b : Approximable U w) : Approximable U fun z => Φ (v z, w z) := by
  refine ⟨let ⟨C, a⟩ := a.1; let ⟨D, b⟩ := b.1; ⟨Φ (C, D), fun z m => M ⟨a z m, b z m⟩⟩, fun η e => ?_⟩
  obtain ⟨δ, p, h⟩ := uniform c a.1 b.1 e
  obtain ⟨⟨_, x, a⟩, _, y, b⟩ := And.intro (a.2 δ p) (b.2 δ p)
  exact ⟨_, R x y, fun z m => h z m _ _ (a z m) (b z m)⟩

theorem rpow (a : Approximable U v) {e : ℝ} (p : 0 < e) : Approximable U (v · ^ e) := by
  refine ⟨let ⟨_, a⟩ := a.1; ⟨_, fun z m => NNReal.rpow_le_rpow (a z m) p.le⟩, fun η o => ?_⟩
  lift e to ℝ≥0 using p.le
  obtain ⟨δ, q, h⟩ := uniform (Φ := fun x => x.1 ^ max (e : ℝ) x.2) (w := fun _ => e) (continuous_iff_continuousAt.2 fun x =>
    Tendsto.nnrpow continuousAt_fst (by fun_prop : ContinuousAt (fun x : ℝ≥0 × ℝ≥0 => max (e : ℝ) x.2) x) (.inr (lt_max_of_lt_left p))) a.1 ⟨e, by simp⟩ o
  obtain ⟨⟨w, ⟨k, o, g⟩, a⟩, r, x, y⟩ := And.intro (a.2 δ q) (exists_rat_btwn (lt_add_of_pos_right (e : ℝ) q))
  lift r to ℚ≥0 using Rat.cast_nonneg.1 (p.trans x).le
  rw [Rat.cast_nnratCast] at x y
  refine ⟨(w · ^ (r : ℝ)), ⟨r.den * k, by simp [o], g.mono fun _ g => ?_⟩, fun z m => ?_⟩
  · convert g.pow r.num using 1; ext1 z
    rw [Pi.pow_apply, pow_mul, ← NNReal.rpow_mul_natCast (w z), show (r * r.den : ℝ) = r.num from mod_cast r.mul_den_eq_num]; simp [pow_right_comm]
  · simpa [show (e : ℝ) ≤ (r : ℝ≥0) from x.le] using! h z m _ r (a z m) (show |(e : ℝ) - (r : ℝ)| < δ by grind)

theorem congr (h : Approximable U v) (e : U.EqOn v w) : Approximable U w :=
  ⟨h.1.imp fun _ h z m => e m ▸ h z m, fun η p => (h.2 η p).imp fun _ h => ⟨h.1, fun z m => e m ▸ h.2 z m⟩⟩

theorem const (c) : Approximable U fun _ => c := by
  refine ⟨⟨c, by simp⟩, fun η e => ?_⟩
  obtain ⟨q, (a : (c : ℝ) < pw q), (b : (pw q : ℝ) < c + η)⟩ := exists_negPower_between (lt_add_of_pos_right c (b := ⟨η, e.le⟩) e)
  exact ⟨_, ⟨1, one_ne_zero, .of_forall fun _ => (GoodWeight.pw q).pow 1⟩, fun _ _ => by rw [NNReal.dist_eq]; grind⟩
theorem mul (a : Approximable U v) (b : Approximable U w) : Approximable U (v * w) := .map₂ continuous_mul (fun _ _ h => mul_le_mul' h.1 h.2) .mul a b
theorem sup (a : Approximable U v) (b : Approximable U w) : Approximable U (v ⊔ w) := .map₂ continuous_max (fun _ _ h => max_le_max h.1 h.2) .sup a b

theorem inv (h : Approximable U w) (γ : SL(n, ℚ_[ℓ])) {z} (m : z ∈ U) (k : γ • z ∈ U) : w (γ • z) = w z := eq_of_forall_dist_le fun η e => by
  obtain ⟨v, ⟨j, o, g⟩, d⟩ := h.2 _ (half_pos e)
  have e := (pow_left_inj₀ zero_le zero_le o).1 (g.exists.choose_spec.3 γ z m)
  linarith [dist_triangle_right (w (γ • z)) (w z) (v z), d z m, e ▸ d _ k]

theorem of_term (s : Steady U) (h : IsTerm U f) : Approximable U (‖f ·‖₊) := by
  have l : 1 < pw (-1 : ℚ) := negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simp)
  refine (of_good (GoodWeight.sum s (s := {()}) (fun _ _ => (IsTerm.const (toC (scalar 1))).mul h) (fun z _ => z.base.blur_le_one) l)).congr fun z _ => ?_
  simpa [negPower_neg] using mul_le_of_le_one_left' (by simp)
end Approximable

theorem IsPeriod.approximable (h : IsPeriod U w) (s : Steady U) : Approximable U w := by
  induction h with
  | const c => exact .const c
  | @first a l p =>
    refine (Approximable.of_term s (.ratio (k := 0) (fun j => teich (Function.surjInv untilt_surjective (toC (a j)))) p)).congr fun z m => ?_
    simp only [nnnorm_div, ← z.wall_eq (s.log_ne m), ← nnnorm_toC (a ⬝ᵥ _)]
    simp [Shtuka.form, Shtuka.side, Shtuka.vector, Shtuka.wall, Roots.leg_unity_eq, dotProduct, Function.surjInv_eq]
  | @second a l p =>
    refine (Approximable.of_term s (.ratio (k := 1) a p)).congr fun z m => ?_
    simp only [nnnorm_div, ← z.wall_eq (s.log_ne m)]; simp [Shtuka.form, Shtuka.side, Shtuka.vector, Shtuka.wall]
  | dist y => exact .of_good fun q => .of_forall fun _ => .dist y q
  | inv p => exact .of_good fun q => .of_forall fun _ => (GoodWeight.pw q).sup (.inv_dist p)
  | mul _ _ a b => exact a.mul b
  | sup _ _ a b => exact a.sup b
  | rpow _ p a => exact a.rpow p
  | congr _ e a => exact a.congr e
  | @sum _ _ _ _ r t b l =>
    obtain ⟨q, l, k⟩ := exists_negPower_between l
    refine ((Approximable.of_good (GoodWeight.sum s t b l)).sup <| (Approximable.const r).mul <|
      sup_induction (p := Approximable U) (.const 0) (fun _ h _ => h.sup) fun i m => .of_term s (t i m)).congr fun z _ => ?_
    simp [max_assoc, ← max_mul, k.le]

theorem IsPeriod.exists_rooted (h : IsPeriod U w) (s : Steady U) (p : Above U w) {η : ℝ} (e : 0 < η) : ∃ v, Rooted U v ∧ ∀ z ∈ U, w z ≤ v z ∧ pw η * v z ≤ w z := by
  obtain ⟨⟨c, p, l⟩, q, a, b⟩ := And.intro p (exists_rat_btwn (half_pos e))
  have o : (pw q : ℝ) < 1 := powNeg_lt_one_iff.2 a
  obtain ⟨v, r, k⟩ := (h.approximable s).2 _ (mul_pos (sub_pos.2 o) (NNReal.coe_pos.2 p))
  refine ⟨_, Rooted.mul ⟨1, one_ne_zero, .of_forall fun _ => (GoodWeight.pw (-q)).pow 1⟩ r, fun z m => ?_⟩
  obtain ⟨x, y⟩ := abs_lt.1 (k z m); have l : (c : ℝ) ≤ w z := l z m; have := (pw q).coe_nonneg
  change _ < (w z : ℝ) - v z at x; change (w z : ℝ) - v z < _ at y
  simp only [Pi.mul_apply, Rat.cast_neg, ← mul_assoc, ← pw_add]
  grw [negPower_anti (show q ≤ η + -q by linarith), negPower_neg, le_inv_mul_iff₀ (negPower_pos _), ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast
  exact ⟨by nlinarith, by obtain h | h := le_total (c : ℝ) (v z) <;> nlinarith [(v z).coe_nonneg]⟩

end SteinbergForms.Leaf
