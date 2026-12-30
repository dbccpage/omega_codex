import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.AnalyticTower
open Set Function Filter Topology Metric

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [MetricSpace G] {j : Irrep G → ℂ} (T : Tower j)
  {d i l : ℕ} {s : ℕ → ℝ × G} {p : ℕ → Point φ} {δ ε y y' : ℝ} {u : (ℕ → ℝ × G) → ℝ}

def depth (δ y : ℝ) : ℕ := ⌊y / δ⌋₊ + 1

theorem depth_pos : 0 < depth δ y := Nat.succ_pos _
theorem depth_mono (o : 0 < δ) (l : y ≤ y') : (depth δ y : ℝ) ≤ depth δ y' := by unfold depth; gcongr

theorem depth_bounds (o : 0 < δ) (l : 0 < y) : y < δ * depth δ y ∧ δ * depth δ y ≤ y + δ := by
  have := (le_div_iff₀' o).1 (Nat.floor_le (div_pos l o).le)
  have := (div_lt_iff₀' o).1 (Nat.lt_floor_add_one (y / δ))
  constructor <;> push_cast [depth] <;> linarith

def states : Set (ℕ → ℝ × G) := {s | s 0 = (1 / 2, 1) ∧ ∀ i, (s i).1 ∈ Icc (T.lo i : ℝ) (T.hi i)}

structure Over (δ : ℝ) (s : ℕ → ℝ × G) (p : ℕ → Point φ) : Prop where
  pos : 0 < δ
  mem : s ∈ states T
  eq (i : ℕ) : (p i).n = depth δ (s i).1

variable (φ) in
def origin (δ : ℝ) (i : ℕ) : Point φ := ⟨1, depth δ (T.mid i), one_ne_zero, depth_pos⟩

theorem centre_mem : T.centre ∈ states T := by
  refine ⟨by simp [Tower.centre, T.zero], fun i => i.strong_induction_on fun i q => ?_⟩
  obtain rfl | rfl | l : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp [Tower.centre, T.zero]
  · norm_num [Tower.centre, T.one]
  · rw [Tower.centre, T.mid_eq i l]; exact Ioo_subset_Icc_self (T.maps i l _ (q _ (T.k_lt i l)))

theorem hi_lt_lo (h : l < i) : (T.hi l : ℝ) < T.lo i := by
  induction i, h using Nat.le_induction with
  | base => exact mod_cast T.hi_lt l
  | succ i _ q => have m := (centre_mem T).2 i; exact (q.trans_le (m.1.trans m.2)).trans (mod_cast T.hi_lt i)

variable (φ) in
theorem over_origin (o : 0 < δ) : Over T δ T.centre (origin φ T δ) := ⟨o, centre_mem T, fun _ => rfl⟩

variable {T}

theorem pos_of_mem (h : y ∈ Icc (T.lo i : ℝ) (T.hi i)) : 0 < y := by
  obtain rfl | l := i.eq_zero_or_pos
  exacts [h.1.trans_lt' (by simp [T.zero]), ((hi_lt_lo T l).trans_le h.1).trans' (by simp [T.zero])]

theorem update_mem (m : s ∈ states T) (o : 0 < d) (h : y ∈ Icc (T.lo d : ℝ) (T.hi d)) (g) : update s d (y, g) ∈ states T :=
  ⟨by simp [o.ne, m.1], fun i => by have := m.2 i; grind [update]⟩

theorem Over.le (h : Over T δ s p) (d) : ∀ i < d, ((p i).n : ℝ) ≤ depth δ (T.hi d) := fun i l =>
  h.eq i ▸ depth_mono h.pos (by linarith [(h.mem.2 i).2, hi_lt_lo T l, (h.mem.2 d).1, (h.mem.2 d).2])

theorem eventually_small (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, 0 < δ ∧ δ < ε := Ioo_mem_nhdsGT o

variable (φ T) in
theorem eventually_lt (h : l < i) : ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃s⦄ ⦃p : ℕ → Point φ⦄, Over T δ s p → (p l).n < (p i).n := by
  filter_upwards [eventually_small (sub_pos.2 (hi_lt_lo T h))] with δ ⟨o, _⟩ s p ⟨_, ⟨_, m⟩, e⟩
  rw [e, e, ← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_right₀ o]
  linarith [(depth_bounds o (pos_of_mem (m l))).2, (depth_bounds o (pos_of_mem (m i))).1, (m l).2, (m i).1]

theorem exists_solves (m : s ∈ states T) (h : ∀ i < d, 2 ≤ i → (s i).1 = (T.h i).eval j (s (T.k i)) (1 / 2, 1)) :
    ∃ s', T.Solves s' ∧ ∀ i < d, s' i = s i := by
  let f : ℕ → ℝ × G := Nat.strongRec fun i f => if l : 2 ≤ i then ((T.h i).eval j (f _ (T.k_lt i l)) (1 / 2, 1), (s i).2) else s i
  have e (i) : f i = if 2 ≤ i then ((T.h i).eval j (f (T.k i)) (1 / 2, 1), (s i).2) else s i := Nat.strongRec_eq ..
  refine ⟨f, ⟨(e 0).trans m.1, fun i l => by simp [e i, l]⟩, fun i => i.strong_induction_on fun i q b => ?_⟩
  rw [e]; split_ifs with l
  exacts [by rw [q _ (T.k_lt i l) ((T.k_lt i l).trans b), ← h i b l], rfl]

theorem harmonic_congr (h : T.Harmonic u) : ∀ᶠ d in atTop, ∀ s s', (∀ i < d, s i = s' i) → u s = u s' := by
  induction h with
  | @term _ i _ l => exact (eventually_gt_atTop i).mono fun d k s s' e => by simp only [e _ k, e _ (l.trans k)]
  | add _ _ h k => filter_upwards [h, k] with d h k s s' e using by simp [h _ _ e, k _ _ e]

theorem isCompact_states [CompactSpace G] : IsCompact (states T) := by
  convert (isCompact_univ_pi fun i => (isCompact_Icc (a := (T.lo i : ℝ)) (b := T.hi i)).prod (isCompact_univ (X := G))).inter_left
    (isClosed_eq (continuous_apply 0) (continuous_const (y := (1 / 2, 1))))
  ext; simp [states]

variable [IsTopologicalGroup G] (τ : Tower.Term G)

theorem continuousAt_eval {x : (ℝ × G) × ℝ × G} (h : 0 < x.1.1) (k : 0 < x.2.1) : ContinuousAt (fun x => τ.eval j x.1 x.2) x := by
  have := τ.rep.continuous
  simp only [Tower.Term.eval, Irrep.H, Matrix.mul_smul, Matrix.trace_smul]
  refine .add (by fun_prop) (Complex.continuous_re.continuousAt.comp (.mul (.mul ?_ ?_) (Continuous.continuousAt (by fun_prop)))) <;>
    exact .cpow (by fun_prop) (by fun_prop) (by simpa)

theorem continuousOn_eval (i l) : ContinuousOn (fun s => τ.eval j (s i) (s l)) (states T) := fun s m =>
  (continuousAt_eval τ (x := (s i, s l)) (pos_of_mem (m.2 i)) (pos_of_mem (m.2 l))).comp_continuousWithinAt (f := fun s : ℕ → ℝ × G => (s i, s l))
    (Continuous.continuousWithinAt (by fun_prop))

theorem harmonic_continuousOn (h : T.Harmonic u) : ContinuousOn u (states T) := by
  induction h with
  | term τ => exact (continuousOn_eval τ _ _).sub continuousOn_const
  | add _ _ h k => exact h.add k

variable (φ T i l) in
theorem eventually_eval [CompactSpace G] (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃s⦄ ⦃p : ℕ → Point φ⦄, Over T δ s p → ∀ g, dist g ((s i).2⁻¹ * (s l).2) < 14 * δ →
    |τ.eval j (s i) (s l) - (τ.b + δ * (τ.b' * (p i).n + (τ.C * τ.rep.H j ((p i).n, 1) ((p l).n, g)).trace.re))| < ε := by
  obtain ⟨κ, k, h⟩ := mem_uniformity_dist.1 <| ((isCompact_states (T := T)).image (f := fun s => (((s i).1, (1 : G)), (s l).1, (s i).2⁻¹ * (s l).2))
    (by fun_prop)).uniformContinuousAt_of_continuousAt _ (forall_mem_image.2 fun s m => continuousAt_eval (j := j) τ (pos_of_mem (m.2 i)) (pos_of_mem (m.2 l)))
    (dist_mem_uniformity o)
  filter_upwards [eventually_small (ε := κ / 14) (by positivity)] with δ ⟨o, _⟩ s p ⟨_, m, e⟩ g b
  have n (i) : dist (s i).1 (δ * (p i).n) < κ := by have := depth_bounds o (pos_of_mem (m.2 i)); rw [e, Real.dist_eq]; grind
  have H : τ.rep.H j (δ * (p i).n, 1) (δ * (p l).n, g) = (δ : ℂ) • τ.rep.H j ((p i).n, 1) ((p l).n, g) := by
    simp only [Irrep.H, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg o.le (Nat.cast_nonneg _), smul_smul]
    rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ (mod_cast o.ne')]; simp
  refine lt_of_eq_of_lt (congrArg abs ?_) (h (b := ((δ * (p i).n, 1), δ * (p l).n, g)) (by simp [Prod.dist_eq, n, dist_comm _ g]; linarith) ⟨s, m, rfl⟩)
  simp only [Tower.Term.eval, H, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Irrep.H, inv_one, one_mul]; ring

end GaussianFoundations.Laurent.Dirichlet.AnalyticTower
