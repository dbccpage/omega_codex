import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.GreenFunctions
import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.TotalBoundedness

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open ConfigurationRing (var)
set_option linter.unusedSectionVars false

variable {F D R ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R]
  {d : Const F →ᵣ R} {S : Scaling F D} (Δ : Disc S) {P : Profile D} {p : Pt R} {x y z : Point d} {δ τ : ℝ}

theorem gr_conv {B : Profile D} (g : Good p y) (o : Off (B.adj.conv P) (lev p x - lev p y)) :
    Integrable (fun σ => gr Δ P p (S.move σ x) y) B.measure ∧ gr Δ (B.adj.conv P) p x y = ∫ σ, gr Δ P p (S.move σ x) y ∂B.measure := by
  have m : Measurable fun σ => Δ.GAt P (S.move σ x) y p := by
    simp only [Δ.greenAt_eq_green_map, S.map_move, Δ.G_move_left]
    exact ((Profile.lowerSemicontinuous_lintegral _).comp (g := P.sharp) (by fun_prop)).measurable
  have e : Δ.GAt (B.adj.conv P) x y p = ∫⁻ σ, Δ.GAt P (S.move σ x) y p ∂B.measure := by
    simp only [Δ.greenAt_eq_green_map, S.map_move, Δ.G_move_left]; exact Profile.lintegral_adj_conv ..
  have f := e ▸ greenFunctionAt_ne_top (Δ := Δ) g o
  exact ⟨integrable_toReal_of_lintegral_ne_top m.aemeasurable f, (congrArg _ e).trans (integral_toReal m.aemeasurable (ae_lt_top m f)).symm⟩

theorem frequently_smoothing (P : Profile D) (h : 0 < δ) : ∃ᶠ Q in 𝓝 P, ∃ M > 0, ∀ {R ι : Type} [NRing R] [HasConst R] [Nonempty ι] {d : Const F →ᵣ R} {p z τ}
    (x : ι → Point d) (s : Finset ι) (a : ι → ℝ), Good p z → (∀ i, Good p (x i)) → (∀ i, a i ≠ 0 → Under P (τ - lev p (x i))) → τ + δ ≤ lev p z →
      |∑ i ∈ s, a i * gr Δ Q p z (x i)| ≤ M * ∫ q, |∑ i ∈ s, a i * gr Δ P q (var F none) (var F (some i))| ∂gen Δ (conf p x) τ := by
  classical
  refine P.tendsto_thin_adj_conv.frequently (Eventually.frequently ?_)
  filter_upwards [Profile.thin_subset (σ := (1 : D)) (V := {σ | -(δ / 2) < pos σ}) ((isOpen_lt continuous_const continuous_pos).mem_nhds (by simpa))] with β t
  obtain ⟨B, t, e⟩ : ∃ B : Profile D, (∀ σ ∈ tsupport B, -(δ / 2) < pos σ) ∧ β.mass⁻¹ • β.adj.conv P = B.adj.conv P :=
    ⟨β.mass⁻¹ • β, fun σ m => t (tsupport_mul_subset_right m), by simp⟩
  obtain ⟨M, harnack⟩ := Δ.harnack B (Real.one_lt_exp_iff.2 (half_pos h))
  refine ⟨M + 1, by positivity, fun {R ι _ _ ne d p z τ} x s a g f u l => ?_⟩
  have := g.anchored
  have := ((good_configuration_var_iff x ne.some).2 (f _)).anchored
  have one (i) : Integrable (fun σ => a i * gr Δ P p (S.move σ z) (x i)) B.measure ∧
      a i * gr Δ (B.adj.conv P) p z (x i) = ∫ σ, a i * gr Δ P p (S.move σ z) (x i) ∂B.measure := by
    by_cases n : a i = 0; · simp [n]
    refine (gr_conv Δ (f i) ?_).imp (·.const_mul _) fun e => by rw [integral_const_mul, e]
    rw [Off, Profile.tsupport_conv]; rintro _ ⟨σ, m, ρ, k, rfl⟩ e
    have := t _ (mem_tsupport_adj.1 m); simp only [pos_inv, pos_mul] at this e; linarith [u i n ρ k]
  have int : Integrable (fun q => ∑ i ∈ s, a i * gr Δ P q (var F none) (var F (some i))) (gen Δ (conf p x) τ) := by
    refine integrable_finsetSum _ fun i _ => ?_
    by_cases n : a i = 0; · simp [n]
    obtain ⟨L, -, b⟩ := gr_bound Δ (P := P) (isCompact_singleton (x := (τ, lev p (x i)))) (by simpa using (u i n).off)
    refine .const_mul (.of_bound (by fun_prop) L ((ae_gen τ).mono fun q ⟨e, g, l⟩ => (abs_of_nonneg gr_nonneg).trans_le (b g ?_ ?_))) _
    · simpa using (e ▸ (good_configuration_var_iff x i).2 (f i) :)
    · simpa [l] using congr(lev $e (var F i))
  let V := Vars.tensor d
  have key := harnack V p (s := Real.exp τ) 0 (fun i : s => a i) (fun i => if a i = 0 then 0 else P) (fun i => x i) z (Real.exp_pos τ) (fun i σ m => by
    split_ifs at m with n; · simp at m
    rw [((f i).move S σ).1.depth, ((f i).move S σ).2]; gcongr; linarith [u i n σ (subset_closure m.ne')]) fun σ m => by
    rw [(g.move S σ).1.depth, (g.move S σ).2, ← Real.exp_add]; gcongr 2; linarith [t σ (subset_closure m.ne')]
  have sum (q) : 0 + ∑ i : s, a i * (Δ.GAt (if a i = 0 then 0 else P) (V.var ()) (V.old (x i)) q).toReal = ∑ i ∈ s, a i * gr Δ P q (V.var ()) (V.old (x i)) := by
    rw [zero_add, ← s.sum_coe_sort]; congr with i; split_ifs with n; exacts [by simp [n], rfl]
  have val (z i) : gr Δ P (V.point p z) (V.var ()) (V.old (x i)) = gr Δ P p z (x i) := by clear_value V; rw [gr, gr, Vars.point, greenFunctionAt_of_hom (x := z) (y := x i) (w := V.old (x i)) (V.lift_var _ _ _ _) fun _ => V.lift_alg ..]
  have right := ofReal_integral_norm_eq_lintegral_enorm int
  conv_rhs at right => rw [← map_gen V x (f ne.some), lintegral_map (by fun_prop) (continuous_configuration _).measurable]; simp only [gr_configuration_var, Option.elim]
  simp only [sum, val, ← right] at key
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_finsetSum _ fun i _ => (one i).1), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg M.coe_nonneg (by positivity))] at key
  simp only [e, fun i => (one i).2, ← integral_finsetSum s fun i _ => (one i).1]
  exact abs_integral_le_integral_abs.trans (key.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity)))

theorem gr_eq_of_generic [HasConst R] (x : Fin 2 → Point d) (g : Good p z) (f : ∀ i, Good p (x i)) (u : ∀ i, Under P (τ - lev p (x i))) (l : τ < lev p z)
    (e : ∀ᵐ q ∂gen Δ (conf p x) τ, gr Δ P q (var F none) (var F (some 0)) = gr Δ P q (var F none) (var F (some 1))) :
    gr Δ P p z (x 0) = gr Δ P p z (x 1) := by
  refine eq_of_forall_dist_le fun ε h => ?_
  obtain ⟨Q, ⟨M, -, b⟩, n⟩ := ((frequently_smoothing Δ P (sub_pos.2 l)).and_eventually (eventually_all.2 fun i => gr_near Δ (P := P)
    (isCompact_singleton (x := (lev p z, lev p (x i)))) (by simpa using ((u i).mono (sub_le_sub_right l.le _)).off) (half_pos h))).exists
  have := b x .univ ![1, -1] g f (fun i _ => u i) (by simp)
  rw [integral_eq_zero_of_ae (e.mono fun q e => by simp [e])] at this
  simp at this
  have := n 0 g (f 0) rfl; have := n 1 g (f 1) rfl; rw [Real.dist_eq]; grind

def tentFunction₇ (u r τ : ℝ) : ℝ := max 0 (r - dist τ u)

theorem mem_closedBall_of_tentFunction_ne_zero {u r} (h : tentFunction₇ u r τ ≠ 0) : τ ∈ Metric.closedBall u r := by simp [tentFunction₇] at h; exact h.le
theorem abs_tentFunction_le {u r} : |tentFunction₇ u r τ| ≤ |r| := by have := dist_nonneg (x := τ) (y := u); unfold tentFunction₇; grind

variable (D) in
def InnerReading : Type := {z : (Profile.exists_countable (D := D)).choose × ℚ × ℚ × ℚ // Under z.1.1 (z.2.1 - z.2.2.2 - (z.2.2.1 + z.2.2.2))}

instance : Countable (InnerReading D) := have := (Profile.exists_countable (D := D)).choose_spec.1.to_subtype; Subtype.countable

namespace InnerReading
variable (m : InnerReading D)

def readingProfile : Profile D := m.1.1
def u : ℝ := m.1.2.1
def w : ℝ := m.1.2.2.1
def r : ℝ := m.1.2.2.2
def box : Set (ℝ × ℝ) := Metric.closedBall m.u m.r ×ˢ Metric.closedBall m.w m.r

theorem isCompact : IsCompact m.box := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
theorem under : Under m.readingProfile (m.u - m.r - (m.w + m.r)) := m.2

theorem off (z) (h : z ∈ m.box) : Off m.readingProfile (z.1 - z.2) := by
  simp only [box, Real.closedBall_eq_Icc] at h; exact (m.under.mono (sub_le_sub h.1.1 h.2.2)).off

def inner (p : Pt R) (x y : Point d) : ℝ := tentFunction₇ m.u m.r (lev p x) * tentFunction₇ m.w m.r (lev p y) * gr Δ m.readingProfile p x y

theorem inner_eq_zero (n : (lev p x, lev p y) ∉ m.box) : m.inner Δ p x y = 0 :=
  mul_eq_zero_of_left (by_contra fun z => n ((mul_ne_zero_iff.1 z).imp mem_closedBall_of_tentFunction_ne_zero mem_closedBall_of_tentFunction_ne_zero)) _

theorem bound : ∃ M, ∀ {R : Type} [NRing R] {d : Const F →ᵣ R} {p} {x y : Point d}, Good p x → Good p y → |m.inner Δ p x y| ≤ M := by
  obtain ⟨M, pos, b⟩ := gr_bound Δ m.isCompact m.off
  refine ⟨|m.r| * |m.r| * M, fun {R _ d p x y} f g => ?_⟩
  by_cases n : (lev p x, lev p y) ∈ m.box
  · rw [inner, abs_mul, abs_mul, abs_of_nonneg gr_nonneg]
    exact mul_le_mul (mul_le_mul abs_tentFunction_le abs_tentFunction_le (by simp) (by simp)) (b f g n) gr_nonneg (by positivity)
  · rw [m.inner_eq_zero Δ n, abs_zero]; positivity

theorem continuousAt (f : Good p x) (g : Good p y) : ContinuousAt (m.inner Δ · x y) p := by
  have a := f.continuousAt
  have b := g.continuousAt
  by_cases n : (lev p x, lev p y) ∈ m.box
  · exact .mul (by unfold tentFunction₇; fun_prop) (continuousAt_gr f g (m.off _ n))
  · exact continuousAt_const.congr (mem_of_superset (a.prodMk b (m.isCompact.isClosed.compl_mem_nhds n)) fun _ n => (m.inner_eq_zero Δ n).symm)

theorem crowded [HasConst R] (p : Pt R) : Crowded fun x y : {x : Point d // Good p x} => m.inner Δ p x.1 y.1 := by
  intro ε e y
  obtain ⟨δ, h, u⟩ := m.under.room
  obtain ⟨Q, ⟨M, pos, one⟩, near, v⟩ := ((frequently_smoothing Δ m.readingProfile (half_pos h)).and_eventually
    ((gr_near Δ m.isCompact m.off (ε := ε / (4 * (|m.r| + 1) ^ 2)) (by positivity)).eventually_nhds.and
      (Profile.eventually_subset (isOpen_lt continuous_pos continuous_const) u))).exists
  obtain ⟨Q', ⟨M', pos', two⟩, near⟩ := ((frequently_smoothing Δ Q (half_pos h)).and_eventually near).exists
  let q := conf p fun i => (y i).1
  have : q.IsAnchored := ((good_configuration_var_iff _ 0).2 (y 0).2).anchored
  let b (i) := tentFunction₇ m.w m.r (lev p (y i).1)
  have low {P : Profile D} (u : Under P (m.u - m.r - (m.w + m.r) - δ)) {τ x} (l : m.u - m.r - δ ≤ τ) (n : x ∈ Metric.closedBall m.w m.r) : Under P (τ - x) :=
    u.mono (by linarith [(Real.closedBall_eq_Icc ▸ n).2])
  have ae (τ) : ∀ᵐ z ∂gen Δ q τ, ∀ i, Good z (var F (some i)) ∧ lev z (var F (some i)) = lev p (y i).1 :=
    (ae_gen τ).mono fun z e i => depth_iff.1 (by simpa [q, (y i).2.depth] using congr((var F i).depthAt $(e.1)))
  have bd {P : Profile D} (u : Under P (m.u - m.r - (m.w + m.r) - δ)) {τ} (l : m.u - m.r - δ ≤ τ) :
      ∃ L, ∀ i, ∀ᵐ z ∂gen Δ q τ, ‖b i * gr Δ P z (var F none) (var F (some i))‖ ≤ L := by
    obtain ⟨L, pos, k⟩ := gr_bound Δ ((isCompact_singleton (x := τ)).prod (isCompact_closedBall m.w m.r)) fun z n => (low u (l.trans n.1.ge) n.2).off
    refine ⟨|m.r| * L, fun i => ((ae τ).and (ae_gen τ)).mono fun z ⟨a, _, g, l⟩ => ?_⟩
    by_cases n : b i = 0; · simp [n]; positivity
    rw [norm_mul, Real.norm_of_nonneg gr_nonneg]
    exact mul_le_mul abs_tentFunction_le (k g (a i).1 ⟨l, (a i).2 ▸ mem_closedBall_of_tentFunction_ne_zero n⟩) gr_nonneg (by simp)
  have le : m.u - m.r - δ ≤ m.u - m.r - δ + δ / 2 := by linarith
  obtain ⟨L, l⟩ := bd u le_rfl
  obtain ⟨L', l'⟩ := bd v le
  obtain ⟨i, j, ne, small⟩ := montel' (ε := ε / (4 * (|m.r| + 1) * M')) (fun _ => by fun_prop) l (fun i => .of_bound (by fun_prop) _ (l' i)) pos.le (fun s a => by
    filter_upwards [ae _, ae_gen (q := q) _] with z f ⟨e, g, l⟩
    simpa only [e, mul_assoc] using one (fun i => var F (some i)) s (fun i => a i * b i) g (fun i => (f i).1)
      (fun i n => low u le_rfl ((f i).2 ▸ mem_closedBall_of_tentFunction_ne_zero (right_ne_zero_of_mul n))) l.ge) (by positivity)
  refine ⟨i, j, ne, fun x => ?_⟩
  by_cases z : tentFunction₇ m.u m.r (lev p x.1) = 0; · simpa [inner, z]
  have main := two (τ := m.u - m.r - δ + δ / 2) (fun i => (y i).1) {i, j} (fun k => (if k = i then 1 else -1) * b k) x.2 (fun i => (y i).2)
    (fun i n => low v le (mem_closedBall_of_tentFunction_ne_zero (right_ne_zero_of_mul n))) (by linarith [(Real.closedBall_eq_Icc ▸ mem_closedBall_of_tentFunction_ne_zero z).1])
  simp only [Finset.sum_pair ne, ne.symm, ite_true, ite_false, one_mul, neg_mul, ← sub_eq_add_neg] at main
  have main := main.trans (mul_le_mul_of_nonneg_left small.le pos'.le)
  rw [show M' * (ε / (4 * (|m.r| + 1) * M')) = ε / (4 * (|m.r| + 1)) by field_simp] at main
  have err (i) : |b i * gr Δ Q' p x.1 (y i).1 - b i * gr Δ m.readingProfile p x.1 (y i).1| ≤ ε / (4 * (|m.r| + 1)) := by
    by_cases n : b i = 0; · simp [n]; positivity
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (abs_tentFunction_le.trans (lt_add_one _).le) (near x.2 (y i).2 ⟨mem_closedBall_of_tentFunction_ne_zero z, mem_closedBall_of_tentFunction_ne_zero n⟩) (by simp) (by positivity)).trans_eq (by field_simp)
  simp only [inner, mul_assoc, ← mul_sub, abs_mul]
  refine (mul_le_mul (abs_tentFunction_le.trans (lt_add_one _).le) (d := 3 * (ε / (4 * (|m.r| + 1)))) ?_ (by simp) (by positivity)).trans_lt (by field_simp; norm_num)
  have := abs_le.1 (err i); have := abs_le.1 (err j); have := abs_le.1 main
  exact abs_le.2 ⟨by linarith, by linarith⟩

end InnerReading

def read (k : InnerReading D × Bool) (p : Pt R) (x y : Point d) : ℝ := if k.2 then k.1.inner Δ p x y else k.1.inner Δ p y x

variable (k : InnerReading D × Bool)

@[simp] theorem read_configuration_var (x : ι → Point d) (i j) : read Δ k (conf p x) (var F i) (var F j) = read Δ k p (x i) (x j) := by simp [read, InnerReading.inner]

@[fun_prop] theorem measurable_read (x y : Point d) : Measurable (read Δ k · x y) := by unfold read InnerReading.inner tentFunction₇; split <;> fun_prop

theorem continuousAt_read (f : Good p x) (g : Good p y) : ContinuousAt (read Δ k · x y) p := by
  unfold read; split; exacts [k.1.continuousAt Δ f g, k.1.continuousAt Δ g f]

theorem read_swap : read Δ (k.1, !k.2) p y x = read Δ k p x y := by rcases k with ⟨_, _ | _⟩ <;> simp [read]

theorem read_bound : ∃ M, ∀ {R : Type} [NRing R] {d : Const F →ᵣ R} {p} {x y : Point d}, Good p x → Good p y → |read Δ k p x y| ≤ M :=
  (k.1.bound Δ).imp fun M b _ _ _ _ _ _ f g => by unfold read; split; exacts [b f g, b g f]

theorem tame_read [HasConst R] (p : Pt R) : Tame fun y x : {x : Point d // Good p x} => read Δ k p x.1 y.1 := by
  obtain ⟨M, b⟩ := k.1.bound Δ
  unfold read; split
  exacts [(k.1.crowded Δ p).swap fun x y => b x.2 y.2, (k.1.crowded Δ p).tame fun x y => b x.2 y.2]

theorem read_eq_iff {R' : Type} [NRing R'] {d' : Const F →ᵣ R'} {p'} {x' y' : Point d'} (f : Good p x) (g : Good p y) (f' : Good p' x') (g' : Good p' y')
    (a : lev p' x' = lev p x) (b : lev p' y' = lev p y) :
    (∀ k, read Δ k p x y = read Δ k p' x' y') ↔ ∀ P, Off P (lev p x - lev p y) → gr Δ P p x y = gr Δ P p' x' y' := by
  have one {x y : Point d} {x' y' : Point d'} (f : Good p x) (g : Good p y) (f' : Good p' x') (g' : Good p' y') (a : lev p' x' = lev p x)
      (b : lev p' y' = lev p y) (e : ∀ m : InnerReading D, m.inner Δ p x y = m.inner Δ p' x' y') {P} (u : Under P (lev p x - lev p y)) :
      gr Δ P p x y = gr Δ P p' x' y' := by
    refine eq_of_forall_dist_le fun ε h => ?_
    obtain ⟨δ, pos, v⟩ := u.room
    obtain ⟨Q, m, n, v⟩ := (Profile.exists_countable (D := D)).choose_spec.2.1.inter_nhds_nonempty ((gr_near Δ (P := P)
      (isCompact_singleton (x := (lev p x, lev p y))) (by simpa using u.off) (half_pos h)).and (Profile.eventually_subset (isOpen_lt continuous_pos continuous_const) v))
    obtain ⟨r, z, l⟩ := exists_rat_btwn (show 0 < δ / 4 by positivity)
    obtain ⟨s, i⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (lev p x) _ z
    obtain ⟨t, j⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast (lev p y) _ z
    obtain ⟨k, rfl, u, w, r⟩ : ∃ m : InnerReading D, m.readingProfile = Q ∧ m.u = s ∧ m.w = t ∧ m.r = r :=
      ⟨⟨(⟨Q, m⟩, s, t, r), Under.mono v (by linarith [(abs_lt.1 i).2, (abs_lt.1 j).1])⟩, rfl, rfl, rfl, rfl⟩
    have := e k
    rw [InnerReading.inner, InnerReading.inner, a, b, u, w, r] at this
    have := mul_left_cancel₀ (mul_pos (lt_max_of_lt_right (sub_pos.2 i)) (lt_max_of_lt_right (sub_pos.2 j))).ne' this
    have := n f g rfl; have := n f' g' (by simp [a, b]); rw [Real.dist_eq, abs_le] at *; constructor <;> linarith
  refine ⟨fun e P o => ?_, fun e ⟨m, k⟩ => ?_⟩
  · obtain ⟨A, B, rfl, u, v⟩ := o.split
    rw [gr_add g o, gr_add g' (a ▸ b ▸ o), one f g f' g' a b (fun m => by simpa [read] using e (m, true)) u]
    rw [← gr_adj (P := B), one g f g' f' b a (fun m => by simpa [read] using e (m, false)) (neg_sub (lev p x) _ ▸ v), gr_adj]
  unfold read; split
  · by_cases n : (lev p x, lev p y) ∈ m.box
    · simp only [InnerReading.inner, a, b, e _ (m.off _ n)]
    · rw [m.inner_eq_zero Δ n, m.inner_eq_zero Δ (a ▸ b ▸ n)]
  · by_cases n : (lev p y, lev p x) ∈ m.box
    · simpa [InnerReading.inner, a, b] using Or.inl (e _ (m.off _ n).adj)
    · rw [m.inner_eq_zero Δ n, m.inner_eq_zero Δ (a ▸ b ▸ n)]

end QuaternionForms.Position
