import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Tower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Slices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RiemannSums

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit Line Set Filter Topology MeasureTheory
open Near.Line (pairVal Level)

variable {P ι : Type} [Divisors P] {d : ℕ} {u : P × ℝ → ℝ} {A B : P → ℝ} {a b t : ℝ}

theorem Line.isConvex_middle (h : IsConvex u) : IsConvex fun p => u (p, 0) := .of_limit fun ε z =>
  let ⟨_, _, _, _, _, c, n⟩ := exists_net h ε z
  ⟨_, .sup' Finset.univ_nonempty fun i _ => c i, .symm fun p => by simpa [majorant_eq] using n.abs_le (p, 0)⟩

theorem Line.integral_floor {f : ℤ → ℝ} {s : Finset ℤ} (h : ∀ j ∉ s, f j = 0) : Integrable (fun t : ℝ => f ⌊t⌋) ∧ ∫ t : ℝ, f ⌊t⌋ = ∑' j, f j := by
  have e (t : ℝ) : f ⌊t⌋ = ∑ j ∈ s, (Ico (j : ℝ) (j + 1)).indicator (fun _ => f j) t := by
    simpa [indicator_apply, ← Int.floor_eq_iff] using h ⌊t⌋
  have i (j : ℤ) (_ : j ∈ s) : Integrable ((Ico (j : ℝ) (j + 1)).indicator fun _ => f j) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  simp only [e]
  exact ⟨integrable_finsetSum _ i, by simp [integral_finsetSum _ i, tsum_eq_sum h]⟩

namespace Model
variable (X : Model P d) {l : Filter ι} {v : ι → P × ℝ → ℝ}

def profile (u : P × ℝ → ℝ) : ℝ → ℝ := (Ioo (lo u) (hi u)).indicator fun t => X.vol (slice u t)

def lineVol (u : P × ℝ → ℝ) : ℝ := ∫ t, X.profile u t

theorem lineVol_eq (h : HasEnds u a b) : X.lineVol u = ∫ t in a..b, X.vol (slice u t) := by
  rw [lineVol, profile, h.eq.1, h.eq.2, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo]

theorem lineVol_max (x : IsConvex A) (y : IsConvex B) (l : a ≤ b) :
    X.lineVol (fun p => max (A p.1 + a * p.2) (B p.1 + b * p.2)) = (b - a) * ∫ s in (0 : ℝ)..1, X.vol ((1 - s) • A + s • B) := by
  obtain ⟨⟨M, x⟩, N, y⟩ := And.intro x.exists_size y.exists_size
  rw [X.lineVol_eq (.of_le (isConvex_majorant.const_mul (le_max_of_le_left x.nonneg)) l fun p => (abs_max_sub_max_le_max ..).trans <| by
    simpa using And.intro (x.mono (le_max_left M N) p.1) (y.mono (le_max_right M N) p.1))]
  refine .trans (by simp) ((intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun t => X.vol (slice (fun p => max (A p.1 + a * p.2) (B p.1 + b * p.2)) t)) (b - a) a).symm.trans ?_)
  obtain rfl | l := l.eq_or_lt
  · simp
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun s m => congrArg X.vol (slice_eq (fun p υ => ?_) fun p => ⟨(A p - B p) / (b - a), ?_⟩))
  · rw [uIcc_of_le zero_le_one] at m
    exact (Convex.combo_le_max _ _ (sub_nonneg.2 m.2) m.1 (by simp)).trans_eq' (by dsimp; ring)
  · have := (sub_pos.2 l).ne'
    exact max_le (le_of_eq (by dsimp; field_simp; ring)) (le_of_eq (by dsimp; field_simp; ring))

theorem lineVol_box (x : IsConvex A) (l : a ≤ b) : X.lineVol (fun p => A p.1 + max (a * p.2) (b * p.2)) = (b - a) * X.vol A := by
  simpa [← add_smul, max_add_add_left] using X.lineVol_max x x l

structure Tends (l : Filter ι) (v : ι → P × ℝ → ℝ) (u : P × ℝ → ℝ) : Prop where
  terms (i) : IsConvex (v i)
  convex : IsConvex u
  lim : ∀ δ > 0, ∀ᶠ i in l, ∀ x, |v i x - u x| ≤ δ * (X.weak x.1 + |x.2|)

theorem tends_const (h : IsConvex u) : X.Tends l (fun _ => u) u :=
  ⟨fun _ => h, h, fun δ p => .of_forall fun _ x => by have := X.weak_pos x.1; rw [sub_self, abs_zero]; positivity⟩

theorem tendsto_weakly {f : ι → P → ℝ} (c : IsConvex A) (h : ∀ δ > 0, ∀ᶠ i in l, IsConvex (f i) ∧ ∀ p, |f i p - A p| ≤ δ * X.weak p) :
    Tendsto (fun i => X.vol (f i)) l (𝓝 (X.vol A)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => let ⟨δ, p, l⟩ := X.vol_near c ε q; (h δ p).mono fun _ k => l _ k.1 k.2

variable {X} in
theorem Tends.ends (h : X.Tends l v u) : Tendsto (fun i => (lo (v i), hi (v i))) l (𝓝 (lo u, hi u)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ q => (h.lim δ q).mono fun i k => by
    obtain ⟨p⟩ := Divisors.nonempty P
    have x := (hasEnds h.convex).compare (hasEnds (h.terms i)) (p := p) (δ := δ) (c := δ * X.weak p) fun υ => by linarith [abs_le.1 (k (p, υ))]
    have y := (hasEnds (h.terms i)).compare (hasEnds h.convex) (p := p) (δ := δ) (c := δ * X.weak p) fun υ => by linarith [abs_le.1 (k (p, υ))]
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]; grind

variable {X} in
theorem Tends.profile (h : X.Tends l v u) {s : ι → ℝ} (k : Tendsto s l (𝓝 t)) (a : t ≠ lo u) (b : t ≠ hi u) :
    Tendsto (fun i => X.profile (v i) (s i)) l (𝓝 (X.profile u t)) := by
  obtain a | a := a.lt_or_gt
  · exact tendsto_nhds_of_eventually_eq ((k.eventually_lt h.ends.fst_nhds a).mono fun i l => by simp [Model.profile, a.not_gt, show ¬lo _ < _ from l.not_gt])
  obtain b | b := b.symm.lt_or_gt
  · exact tendsto_nhds_of_eventually_eq ((h.ends.snd_nhds.eventually_lt k b).mono fun i l => by simp [Model.profile, b.not_gt, show ¬_ < hi _ from l.not_gt])
  have m : ∀ᶠ i in l, s i ∈ Ioo (lo (v i)) (hi (v i)) := (h.ends.fst_nhds.eventually_lt k a).and (k.eventually_lt h.ends.snd_nhds b)
  rw [Model.profile, indicator_of_mem (mem_Ioo.2 ⟨a, b⟩)]
  refine (X.tendsto_weakly (f := fun i => slice (v i) (s i)) (isConvex_slice h.convex ⟨a, b⟩) fun ε z => ?_).congr' (m.mono fun i m => by simp only [Model.profile, indicator_of_mem m])
  obtain ⟨δ, near, p⟩ := (((hasEnds h.convex).slice_near ⟨a, b⟩ X.le_weak z).and self_mem_nhdsWithin).exists
  filter_upwards [m, h.lim δ p, k.eventually (eventually_abs_sub_lt t p)] with i m x y using ⟨isConvex_slice (h.terms i) m, near _ _ x y.le⟩

theorem continuousOn_slice (c : IsConvex u) : ContinuousOn (fun t => X.vol (slice u t)) (Ioo (lo u) (hi u)) :=
  (continuousOn_of_forall_continuousAt fun _ m => (X.tends_const c).profile tendsto_id m.1.ne' m.2.ne).congr fun _ m => by simp only [profile, id, indicator_of_mem m]

theorem abs_vol_le (x : IsConvex A) (y : IsConvex B) (l : A ≤ B) : |X.vol A| ≤ X.vol B := by
  obtain ⟨⟨Q, a⟩, R, b⟩ := And.intro (X.exists_near x) (X.exists_near y)
  exact sup_of_le_right l ▸ le_of_tendsto_of_tendsto' a.tendsto.abs (a.sup b).tendsto fun n => ENNReal.abs_toReal.trans_le (Near.Line.vol_mono _ le_sup_left)

theorem abs_profile_le (c : IsConvex u) : |X.profile u t| ≤ X.vol fun p => u (p, 0) := by
  by_cases m : t ∈ Ioo (lo u) (hi u)
  · obtain ⟨η, z, M, -, k⟩ := (hasEnds c).proper m
    rw [profile, indicator_of_mem m]
    exact X.abs_vol_le (isConvex_slice c m) (isConvex_middle c) fun p =>
      (ciInf_le ⟨-(M * majorant p), forall_mem_range.2 fun υ => by linarith [(k p).2 υ, mul_nonneg z.le (abs_nonneg υ)]⟩ 0).trans (by simp)
  · rw [profile, indicator_of_notMem m, abs_zero]; exact (abs_nonneg _).trans (X.abs_vol_le (isConvex_middle c) (isConvex_middle c) le_rfl)

theorem measurable_profile (c : IsConvex u) : AEStronglyMeasurable (X.profile u) :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 ((X.continuousOn_slice c).aestronglyMeasurable measurableSet_Ioo)

theorem tendsto_lineVol {f : ℕ → ℝ → ℝ} {C} (m : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) ∧ ∀ t, |f n t| ≤ C ∧ (f n t ≠ 0 → t ∈ Icc a b))
    (h : ∀ t, t ≠ lo u → t ≠ hi u → Tendsto (f · t) atTop (𝓝 (X.profile u t))) : Tendsto (fun n => ∫ t, f n t) atTop (𝓝 (X.lineVol u)) := by
  refine tendsto_integral_filter_of_dominated_convergence ((Icc a b).indicator fun _ => C) (m.mono fun _ => And.left) (m.mono fun n k => .of_forall fun t => ?_)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (by filter_upwards [volume.ae_ne (lo u), volume.ae_ne (hi u)] using h)
  exact le_indicator_apply (fun _ => (k.2 t).1) fun e => norm_le_zero_iff.2 (not_imp_comm.1 (k.2 t).2 e)

variable {X} in
theorem Tends.vol {v : ℕ → P × ℝ → ℝ} (h : X.Tends atTop v u) : Tendsto (fun n => X.lineVol (v n)) atTop (𝓝 (X.lineVol u)) := by
  refine X.tendsto_lineVol (a := lo u - 1) (b := hi u + 1) (C := X.vol (fun p => u (p, 0)) + 1) ?_ fun t => h.profile tendsto_const_nhds
  filter_upwards [h.ends.fst_nhds.eventually_const_le (sub_one_lt _), h.ends.snd_nhds.eventually_le_const (lt_add_one _), (X.tendsto_weakly (isConvex_middle h.convex)
    fun δ z => (h.lim δ z).mono fun n k => ⟨isConvex_middle (h.terms n), fun p => by simpa using k (p, 0)⟩).eventually_le_const (lt_add_one _)] with n a b c
  exact ⟨X.measurable_profile (h.terms n), fun t => ⟨(X.abs_profile_le (h.terms n)).trans c, fun e => Icc_subset_Icc a b (Ioo_subset_Icc_self (mem_of_indicator_ne_zero e))⟩⟩

abbrev lineVal (n : ℕ) (x : P × ℝ) : Val (X.E n × ℚ) := pairVal (X.val n x.1) x.2

theorem lineVal_mem (n φ) : (X.lineVal n · φ) ∈ units (P × ℝ) :=
  Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := .funLeft ℝ ℝ Prod.fst) (X.unit n φ.1)) (Submodule.smul_mem _ (φ.2 : ℝ) (Submodule.mem_span_singleton_self Prod.snd))

variable {n : ℕ} {Q : Val (X.E n × ℚ) → ℝ}

theorem isConvex_line (q : IsPolytope Q) : IsConvex (Q ∘ X.lineVal n) := by
  obtain ⟨s, h, rfl⟩ := q; exact IsConvex.sup' h fun φ _ => .of_unit (X.lineVal_mem n φ)

theorem tendsto_riemann (q : IsPolytope Q) : Tendsto (riemann (X.chart n).variety Q) atTop (𝓝 (X.lineVol (Q ∘ X.lineVal n))) := by
  have c := X.isConvex_line q
  have le : -Q (pairVal 0 (-1)) ≤ Q (pairVal 0 1) := neg_le_iff_add_nonneg.2 ((q.add_le ..).trans_eq' (.trans (congrArg Q (by ext <;> simp)) q.toric.map_zero))
  have eq υ : Q (pairVal 0 υ) = max (-Q (pairVal 0 (-1)) * υ) (Q (pairVal 0 1) * υ) := by
    have k {c} (z : 0 ≤ c) s : Q (pairVal 0 (c * s)) = Q (pairVal 0 s) * c := by rw [mul_comm _ c, ← q.map_smul z]; congr 1; ext <;> simp [mul_left_comm]
    obtain z | z := le_total 0 υ
    · rw [max_eq_right (by gcongr), ← k z, mul_one]
    · rw [max_eq_left (mul_le_mul_of_nonpos_right le z)]; simpa using k (neg_nonneg.2 z) (-1)
  have ends := (HasEnds.of_le (u := Q ∘ X.lineVal n) (X.isConvex ((q.comp (.fst ..)).sup (q.comp (-.fst ..)))) le fun x => eq _ ▸ (q.abs_sub_le ..).trans_eq
    (congrArg₂ (fun x y => max (Q x) (Q y)) (AddMonoidHom.ext (by simp)) (AddMonoidHom.ext (by simp)))).eq
  have int {m : ℕ} (p : 0 < m) := integral_floor (f := fun j => area (X.chart n).variety Q (j / m)) fun _ k => ite_eq_right (mt (mem_window p) k)
  refine (X.tendsto_lineVol (f := fun m t => area (X.chart n).variety Q (⌊t * m⌋ / m)) (a := -Q (pairVal 0 (-1))) (b := Q (pairVal 0 1) + 1)
    (C := X.vol fun p => Q (X.lineVal n (p, 0))) ((eventually_gt_atTop 0).mono fun m p => ⟨((int p).1.comp_mul_right' (by positivity)).1, fun t => ?_⟩) fun t a b => ?_).congr'
    ((eventually_gt_atTop 0).mono fun m p => (Measure.integral_comp_mul_right (fun t : ℝ => area _ Q (⌊t⌋ / m)) m).trans (by simp [(int p).2, riemann, inv_mul_eq_div]))
  · unfold area; split_ifs with h
    · have k := mem_of_level h
      have z : (1 : ℝ) ≤ m := mod_cast p
      push_cast at k
      rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at k
      rw [X.vol_eq (h.slice q).1]
      exact ⟨X.abs_vol_le (X.isConvex (h.slice q).1) (isConvex_middle c) fun p => by simpa using h.le q (X.val n p) 0,
        fun _ => ⟨by nlinarith [Int.floor_le (t * m)], by nlinarith [Int.lt_floor_add_one (t * m)]⟩⟩
    · simpa using (abs_nonneg _).trans (X.abs_profile_le (t := 0) c)
  have lim : Tendsto (fun m : ℕ => ((⌊t * m⌋ / m : ℚ) : ℝ)) atTop (𝓝 t) := by
    refine Tendsto.squeeze' (sub_zero t ▸ tendsto_one_div_atTop_nhds_zero_nat.const_sub t :) tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with m p <;> push_cast
    · grw [← (Int.sub_one_lt_floor _).le]; field_simp; simp
    · grw [Int.floor_le]; field_simp; simp
  refine ((X.tends_const c).profile lim a b).congr' ?_
  filter_upwards [lim.eventually_ne a, lim.eventually_ne b] with m a b
  generalize (⌊t * m⌋ / m : ℚ) = s at a b
  have k : (s : ℝ) ∈ Ioo (lo (Q ∘ X.lineVal n)) (hi (Q ∘ X.lineVal n)) ↔ Level Q s := by
    rw [mem_Ioo, ← a.symm.le_iff_lt, ← b.le_iff_lt, ends.1, ends.2]
    exact ⟨fun h υ => eq υ ▸ le_max_iff.2 ((le_total υ 0).imp (mul_le_mul_of_nonpos_right h.1) (mul_le_mul_of_nonneg_right h.2)), mem_of_level⟩
  classical exact ite_congr (propext k) (fun h => (X.vol_eq (h.slice q).1).symm) fun _ => rfl

theorem isVolume (n) : IsVolume (X.chart n).variety fun Q => X.lineVol (Q ∘ X.lineVal n) := ⟨X.tendsto_riemann, fun {D t} q z => by
  have z : (0 : ℝ) ≤ t := mod_cast z
  convert X.lineVol_box (X.isConvex q) (neg_le_self z) using 2
  exacts [funext fun _ => by simp [box, abs_eq_max_neg, mul_max_of_nonneg _ _ z, max_comm], by ring, X.vol_eq q]⟩

end Model
end FormsAsCovers.Summit
