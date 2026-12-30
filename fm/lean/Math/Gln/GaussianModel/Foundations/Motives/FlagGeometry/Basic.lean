import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {P : α → Prop}

section
variable [CompleteSpace α] (x y y' z z' a a' b b' : Flag α)

theorem d2_add_sq_le : d2 x (y + z) ^ 2 ≤ d2 x y ^ 2 + ‖z‖ ^ 2 + 2 * pair y z - 2 * pair x z := by
  rw [d2_sq, d2_sq, Flag.norm_add_sq]; linarith [le_pair_add_right x y z]

theorem d2_add_add_le : d2 (y + z) (y' + z') ≤ d2 y y' + d2 z z' :=
  (d2_triangle _ (y' + z) _).trans (add_le_add (d2_add_le ..) (by simpa only [add_comm y'] using d2_add_le z z' y'))

theorem dist_add_add_le : dist (y + z) (y' + z') ≤ dist y y' + dist z z' :=
  (dist_triangle _ (y' + z) _).trans (add_le_add (dist_add_le ..) (by simpa only [add_comm y'] using dist_add_le z z' y'))

theorem le_pair_add_add : pair y z + pair y z' + pair y' z + pair y' z' ≤ pair (y + y') (z + z') := by
  linarith [le_pair_add_left y y' (z + z'), le_pair_add_right y z z', le_pair_add_right y' z z']

private theorem cross_le : pair a b - pair a' b - pair a b' + pair a' b' ≤ d2 a a' * d2 b b' := by
  obtain h | h := le_total (pair a b - pair a' b - pair a b' + pair a' b') 0
  · exact h.trans (mul_nonneg (by simp) (by simp))
  refine le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
  rw [mul_pow]
  refine sq_le_of_quad fun t => ?_
  obtain l | l := le_total t 0
  · nlinarith [sq_nonneg (d2 a a' * t), sq_nonneg (d2 b b')]
  have e := d2_sq (t • a + b') (t • a' + b)
  have k := le_pair_add_add (t • a) b' (t • a') b
  simp only [Flag.norm_add_sq, Flag.norm_smul _ l, pair_smul_left _ _ l, pair_smul_right _ _ l, pair_comm b'] at e k
  rw [d2_sq, d2_sq]; linarith [sq_nonneg (d2 (t • a + b') (t • a' + b))]

theorem mid_comm : mid y z = mid z y := by rw [mid, add_comm, mid]
@[simp] theorem mid_self : mid y y = y := by rw [mid, add_self, Flag.smul_smul _ (by simp) (by simp)]; simp
theorem two_smul_mid : (2 : ℝ) • mid y z = y + z := by rw [mid, Flag.smul_smul _ (by simp) (by simp)]; simp
@[simp] theorem mean_mid : (mid y z).mean = (y.mean + z.mean) / 2 := by rw [mid, mean_smul _ (by simp), mean_add]; ring
theorem pair_mid : pair (mid y z) x = pair (y + z) x / 2 := by rw [mid, pair_smul_left _ _ (by simp)]; ring

theorem smul_mid {c : ℝ} (h : 0 ≤ c) : c • mid y z = mid (c • y) (c • z) := by
  rw [mid, mid, ← Flag.smul_add _ _ h, Flag.smul_smul _ h (by simp), Flag.smul_smul _ (by simp) h, mul_comm]

theorem le_pair_mid : (pair y x + pair z x) / 2 ≤ pair (mid y z) x := by rw [pair_mid]; linarith [le_pair_add_left y z x]

theorem norm_mid_sq : ‖mid y z‖ ^ 2 = (‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2) / 4 := by
  rw [mid, Flag.norm_smul _ (by simp), mul_pow, Flag.norm_add_sq]; ring

theorem norm_mid_le : ‖mid y z‖ ≤ (‖y‖ + ‖z‖) / 2 := by rw [mid, Flag.norm_smul _ (by simp)]; linarith [y.norm_add_le z]

theorem d2_mid_sq_le : d2 x (mid y z) ^ 2 ≤ d2 x y ^ 2 / 2 + d2 x z ^ 2 / 2 - d2 y z ^ 2 / 4 := by
  simp only [d2_sq, norm_mid_sq, pair_comm x]; linarith [le_pair_mid x y z]

@[simp] theorem d2_mid_left : d2 (mid y z) y = d2 y z / 2 := by
  rw [← sq_eq_sq₀ (by simp) (div_nonneg (by simp) (by simp)), div_pow, d2_sq, d2_sq, norm_mid_sq, pair_mid, pair_add_self]; ring

@[simp] theorem d2_mid_right : d2 (mid y z) z = d2 y z / 2 := by rw [mid_comm, d2_mid_left, d2_comm]

theorem d2_mid_mid_le : d2 (mid a a') (mid b b') ≤ (d2 a b + d2 a' b') / 2 := by
  rw [mid, mid, d2_smul _ _ (by simp)]; linarith [d2_add_add_le a b a' b']

theorem dist_mid_mid_le : dist (mid a a') (mid b b') ≤ (dist a b + dist a' b') / 2 := by
  rw [mid, mid, Flag.dist_smul _ _ (by simp)]; linarith [dist_add_add_le a b a' b']

theorem d2_mid_mid_sq_le : d2 (mid a a') (mid b b') ^ 2 ≤ d2 a b ^ 2 / 2 + d2 a' b' ^ 2 / 2 - (d2 a a' - d2 b b') ^ 2 / 4 := by
  rw [mid, mid, d2_smul _ _ (by simp), mul_pow, sub_sq]
  simp only [d2_sq, Flag.norm_add_sq]; linarith [cross_le a a' b b', le_pair_add_add a a' b b']

variable {y z} in
theorem In.mid (h : y.In P) (h' : z.In P) (hP : IsLat P) (c : IsClosed {a | P a}) : (mid y z).In P := (h.add h' hP c).smul hP _

theorem Map.IsEmb.map_mid [CompleteSpace β] {f : Map α β} (h : f.IsEmb) (y z : Flag α) : (mid y z).map f = mid (y.map f) (z.map f) := by
  simp [mid, h.map_add]

end

theorem abs_pair_cross_le (a a' b b' : Flag α) : |pair a b - pair a' b - pair a b' + pair a' b'| ≤ d2 a a' * d2 b b' := by
  have h (a a' : Flag α) := cross_le (a.map Compl.emb) (a'.map Compl.emb) (b.map Compl.emb) (b'.map Compl.emb)
  simp only [Compl.isEmb.pair, Compl.isEmb.d2] at h
  exact abs_le.2 ⟨by linarith [d2_comm a a' ▸ h a' a], h a a'⟩

theorem d2_cross_le (a a' b b' : Flag α) : d2 a b' ^ 2 + d2 a' b ^ 2 ≤ d2 a b ^ 2 + d2 a' b' ^ 2 + 2 * d2 a a' * d2 b b' := by
  simp only [d2_sq]; linarith [le_of_abs_le (abs_pair_cross_le a a' b b')]

theorem dist_le_d2 (y z : Flag α) : dist y z ≤ √(rk (⊤ : α)) * d2 y z :=
  le_of_sq_le_sq (by simpa [mul_pow] using dist_sq_le y z) (mul_nonneg (by simp) (by simp))

theorem d2_le_norm_add (y z : Flag α) : d2 y z ≤ ‖y‖ + ‖z‖ := by simpa [d2_comm 0] using d2_triangle y 0 z

theorem smul_max (y : Flag α) (c : ℝ) : max c 0 • y = c • y := by simp [smul_def]

theorem d2_smul_smul (y : Flag α) {c d : ℝ} (h : 0 ≤ c) (k : 0 ≤ d) : d2 (c • y) (d • y) = |c - d| * ‖y‖ := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg (by simp) (by simp)), d2_sq, Flag.norm_smul _ h, Flag.norm_smul _ k, pair_smul_left _ _ h,
    pair_smul_right _ _ k, pair_self, mul_pow |_|, sq_abs]; ring

theorem d2_shift_shift (y : Flag α) (c d : ℝ) : d2 (y.shift c) (y.shift d) = |c - d| * √(rk (⊤ : α)) := by
  rw [← sq_eq_sq₀ (by simp) (by positivity), d2_sq, norm_shift_sq, norm_shift_sq, pair_shift_left, pair_shift_right]
  simp [mul_pow]; ring

namespace Sq
variable {T : Type*} [TopologicalSpace T]

theorem lipschitz_val : LipschitzWith (√(rk (⊤ : α))).toNNReal (val : Sq α → Flag α) := .of_dist_le' fun _ _ => dist_le_d2 ..
@[fun_prop] theorem continuous_val : Continuous (val : Sq α → Flag α) := lipschitz_val.continuous
theorem continuous_norm : Continuous fun y : Sq α => ‖y.1‖ := by simpa using continuous_id.dist (continuous_const (y := (⟨0⟩ : Sq α)))
theorem continuous_d2 : Continuous fun p : Sq α × Sq α => d2 p.1.1 p.2.1 := continuous_dist (α := Sq α)

theorem continuous_pair : Continuous fun p : Sq α × Sq α => pair p.1.1 p.2.1 :=
  ((((continuous_norm.fst'.pow 2).add (continuous_norm.snd'.pow 2)).sub (continuous_d2.pow 2)).div_const 2).congr fun p => by
    simp [d2_sq]

private theorem continuous_of {f : T → Sq α} (g : T → T → ℝ) (h : ∀ s t, dist (f s) (f t) ≤ g s t) (c : ∀ t, Continuous (g · t))
    (z : ∀ t, g t t = 0) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (h · t) (z t ▸ (c t).tendsto t))

theorem continuous_smul : Continuous fun p : ℝ × Sq α => mk (p.1 • p.2.1) :=
  continuous_of (fun p q => max p.1 0 * dist p.2 q.2 + |max p.1 0 - max q.1 0| * ‖q.2.1‖) (fun p q => by
    rw [dist_eq, dist_eq, ← d2_smul _ _ (by simp), ← d2_smul_smul _ (by simp) (by simp)]; simpa only [smul_max] using d2_triangle ..)
    (by fun_prop) (by simp)

theorem continuous_shift : Continuous fun p : Sq α × ℝ => mk (p.1.1.shift p.2) :=
  continuous_of (fun p q => dist p.1 q.1 + |p.2 - q.2| * √(rk (⊤ : α))) (fun p q => by
    rw [dist_eq, dist_eq, ← d2_shift_shift q.1.1, ← d2_shift p.1.1 _ p.2]; exact d2_triangle ..) (by fun_prop) (by simp)

variable [CompleteSpace α]

theorem continuous_add : Continuous fun p : Sq α × Sq α => mk (p.1.1 + p.2.1) :=
  continuous_of (fun p q => dist p.1 q.1 + dist p.2 q.2) (fun _ _ => d2_add_add_le ..) (by fun_prop) (by simp)

end Sq

@[fun_prop] theorem continuous_mean : Continuous (mean : Flag α → ℝ) := (LipschitzWith.mk_one abs_mean_sub_le).continuous

theorem continuous_flagMap (f : Map α β) (h : f.IsSpec) : Continuous fun y : Sq α => Sq.mk (y.1.map f) :=
  (LipschitzWith.mk_one fun _ _ => h.d2_le ..).continuous

theorem exists_dist_step_le (y z : Flag α) {s t : ℝ} (l : s < t) : ∃ u ∈ Ioo s t, dist (y u) (z u) ≤ dist y z / (t - s) := by
  have i := integrates_dist y z
  obtain ⟨u, m, h⟩ := exists_le_setAverage (s := Ioo s t) (by simpa) (by simp) i.1.integrableOn
  refine ⟨u, m, h.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioo_of_le l.le, smul_eq_mul, inv_mul_eq_div, ← i.2]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral i.1 (.of_forall fun _ => dist_nonneg)) (by linarith)

theorem isClosed_in (c : IsClosed {a | P a}) : IsClosed {y : Flag α | y.In P} := by
  refine isClosed_of_closure_subset fun y h t => c.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨s, l, k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 (y.tendsto_lt t) _ (half_pos p))
  obtain ⟨z, m, d⟩ := Metric.mem_closure_iff.1 h (ε / 2 * (t - s)) (mul_pos (half_pos p) (sub_pos.2 l))
  obtain ⟨u, hu, e⟩ := exists_dist_step_le y z l
  have : dist (y u) (y t) < ε / 2 := k hu
  exact ⟨z u, m u, by linarith [dist_triangle_left (y t) (z u) (y u), (div_lt_iff₀ (sub_pos.2 l)).2 d]⟩

variable {l : Filter ι} {y z : ι → Flag α} {a b : Flag α}

theorem converges_iff : Converges y l a ↔ Tendsto (fun i => Sq.mk (y i)) l (𝓝 ⟨a⟩) := (tendsto_iff_dist_tendsto_zero (α := Sq α) (a := ⟨a⟩)
  (f := fun i => ⟨y i⟩)).symm

theorem converges_iff_eventually : Converges y l a ↔ ∀ ε > 0, ∀ᶠ i in l, d2 (y i) a < ε := converges_iff.trans Metric.tendsto_nhds

namespace Converges

theorem const (a : Flag α) : Converges (fun _ => a) l a := converges_iff.2 tendsto_const_nhds

theorem of_le {e : ι → ℝ} (t : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, d2 (y i) a ≤ e i) : Converges y l a := squeeze_zero' (by simp) h t

variable (h : Converges y l a) (k : Converges z l b)
include h

theorem sq : Tendsto (fun i => Sq.mk (y i)) l (𝓝 ⟨a⟩) := converges_iff.1 h
theorem tendsto : Tendsto y l (𝓝 a) := (Sq.continuous_val.tendsto _).comp h.sq
protected theorem norm : Tendsto (fun i => ‖y i‖) l (𝓝 ‖a‖) := (Sq.continuous_norm.tendsto _).comp h.sq
protected theorem mean : Tendsto (fun i => (y i).mean) l (𝓝 a.mean) := (continuous_mean.tendsto _).comp h.tendsto

theorem of_near (t : Tendsto (fun i => d2 (z i) (y i)) l (𝓝 0)) : Converges z l a :=
  of_le (by simpa using t.add h) (.of_forall fun i => d2_triangle _ (y i) _)

theorem isIn [l.NeBot] (c : IsClosed {a | P a}) (m : ∀ᶠ i in l, (y i).In P) : a.In P := (isClosed_in c).mem_of_tendsto h.tendsto m

protected theorem map {f : Map α β} (s : f.IsSpec) : Converges (fun i => (y i).map f) l (a.map f) := of_le h (.of_forall fun _ => s.d2_le ..)

protected theorem smul {c : ι → ℝ} {d : ℝ} (t : Tendsto c l (𝓝 d)) : Converges (fun i => c i • y i) l (d • a) :=
  converges_iff.2 ((Sq.continuous_smul.tendsto _).comp (t.prodMk_nhds h.sq))

protected theorem shift {c : ι → ℝ} {d : ℝ} (t : Tendsto c l (𝓝 d)) : Converges (fun i => (y i).shift (c i)) l (a.shift d) :=
  converges_iff.2 ((Sq.continuous_shift.tendsto _).comp (h.sq.prodMk_nhds t))

theorem unique [l.NeBot] (h' : Converges y l b) : a = b := tendsto_nhds_unique h.tendsto h'.tendsto

include k

protected theorem d2 : Tendsto (fun i => d2 (y i) (z i)) l (𝓝 (d2 a b)) := h.sq.dist k.sq
protected theorem pair : Tendsto (fun i => pair (y i) (z i)) l (𝓝 (pair a b)) := (Sq.continuous_pair.tendsto _).comp (h.sq.prodMk_nhds k.sq)

variable [CompleteSpace α]

protected theorem add : Converges (fun i => y i + z i) l (a + b) := of_le (by simpa using Tendsto.add h k) (.of_forall fun _ => d2_add_add_le ..)
protected theorem mid : Converges (fun i => mid (y i) (z i)) l (mid a b) := (h.add k).smul tendsto_const_nhds

end Converges
end GaussianFoundations.Flag
