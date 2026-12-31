import Gln.GaussianModel.TensorProducts.Windows.WindowsAndStretches
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.PeriodBound

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 MeasureTheory Set Filter Topology
open FormsAsCovers.Boundary

variable {n p k j : ℕ} (c : Chain n)

def re : (Fin n → 𝔸) →+ Fin n → ℝ := .mk' (fun x i => (x i).1) fun _ _ => rfl

def ball (r : ℝ) : AddSubgroup (Fin n → ℝ) := (c.fwd.stab r ⊓ integralVectors₃ n).map re

def Low (k : ℕ) (u : Fin n → ℝ) : Prop := ∀ i : Fin n, k ≤ i → u i = 0

def Born (k : ℕ) (r : ℝ) : Prop := ∀ i : Fin n, i < k → Pi.single i 1 ∈ ball c r

def Entire (k : ℕ) (i : Fin n) (r : ℝ) : Prop := ∀ u ∈ ball c r, Low k u → ∃ m : ℤ, u i = m

def HasIntegralTailCovectors (k : ℕ) (r : ℝ) : Prop := ∀ i : Fin n, k ≤ i → Entire c (i + 1) i r

variable (n) in
def cube (k : ℕ) (t : ℝ) : Set (Fin n → 𝔸) := {x | x ∈ integralVectors₃ n ∧ Low k (re x) ∧ ∀ i, re x i ∈ Ico 0 t}

def timeOfRadius (r : ℝ) : ℝ := (c.fwd.green 0 r).real (cube n n 1) - (c.fwd.green r 0).real (cube n n 1)

def next (p : ℕ) : ℝ ≃o ℝ := c.fwd.scale (p : ℚ)⁻¹

def per (p : ℕ) (r : ℝ) : ℝ := timeOfRadius c (next c p r) - timeOfRadius c r

structure Std (j : ℕ) (r s L : ℝ) : Prop where
  sharp (a) : Sharp c a
  atomic {a} : a < s → c.Atomic a
  lt : r < s
  pos : 0 < L
  born : Born c j r
  before {a} (i) : a < s → Entire c j i a
  full : ∃ a, Born c n a
  first {b} : timeOfRadius c b - timeOfRadius c s < L → HasIntegralTailCovectors c j b
  later {a b} : r ≤ a → timeOfRadius c b - timeOfRadius c a < L → ∃ k ≥ j, Born c k a ∧ HasIntegralTailCovectors c k b

variable {c} {a b r t : ℝ} {x : Fin n → 𝔸} {u : Fin n → ℝ} {i : Fin n}

theorem re_apply : re x i = (x i).1 := rfl

@[fun_prop] theorem continuous_re (i) : Continuous fun x : Fin n → 𝔸 => re x i := (continuous_apply i).fst

theorem re_smul (q : ℚ) : re (q • x) i = q * re x i := Rat.smul_def q (x i).1

theorem mem_ball : u ∈ ball c r ↔ ∃ x, (x ∈ c.fwd.stab r ∧ x ∈ integralVectors₃ n) ∧ re x = u := .rfl

theorem re_mem (a : x ∈ c.fwd.stab r) (b : x ∈ integralVectors₃ n) : re x ∈ ball c r := ⟨x, ⟨a, b⟩, rfl⟩

theorem ball_mono (l : a ≤ b) : ball c a ≤ ball c b := AddSubgroup.map_mono (inf_le_inf_right _ (c.stab_mono l))

theorem low_top (l : n ≤ k := by rfl) : Low k u := fun i h => by omega

theorem Low.mono (h : Low j u) (l : j ≤ k) : Low k u := fun i m => h i (l.trans m)

theorem Low.eq_zero (h : Low 0 u) : u = 0 := funext fun i => h i (Nat.zero_le _)

theorem born_zero : Born c 0 a := nofun

theorem Born.mono (h : Born c k a) (l : a ≤ b) (m : j ≤ k := by rfl) : Born c j b := fun i o => ball_mono l (h i (o.trans_le m))

theorem Entire.mono (h : Entire c k i b) (l : a ≤ b) (m : j ≤ k := by rfl) : Entire c j i a := fun u x y => h u (ball_mono l x) (y.mono m)

theorem hasIntegralTailCovectors_of_le (l : n ≤ k := by rfl) : HasIntegralTailCovectors c k a := fun i h => by omega

theorem HasIntegralTailCovectors.mono (h : HasIntegralTailCovectors c j b) (l : a ≤ b) (m : j ≤ k := by rfl) : HasIntegralTailCovectors c k a := fun i o => (h i (m.trans o)).mono l

theorem single_eq (i : Fin n) (m : ℤ) : Pi.single i (m : ℝ) = m • (Pi.single i 1 : Fin n → ℝ) := by rw [← Pi.single_smul, zsmul_one]

theorem Born.mem (h : Born c k a) (l : Low k u) (m : ∀ i, ∃ m : ℤ, u i = m) : u ∈ ball c a := by
  rw [← Finset.univ_sum_single u]
  refine sum_mem fun i _ => ?_
  obtain lt | le := lt_or_ge i.1 k
  · obtain ⟨m, e⟩ := m i
    rw [e, single_eq]; exact zsmul_mem (h i lt) _
  simp [l i le]

theorem HasIntegralTailCovectors.low (h : HasIntegralTailCovectors c k b) (m : u ∈ ball c b) (s : ∀ i, |u i| < 1) : Low k u := fun i => by
  induction i using WellFoundedGT.induction with | _ i ih
  intro l
  obtain ⟨z, e⟩ := h i l u m fun o lt => ih o lt (by omega)
  have := s i
  rw [e] at this ⊢
  exact_mod_cast Int.abs_lt_one_iff.1 (mod_cast this)

section
variable [NeZero p]

theorem mem_next : x ∈ c.fwd.stab (next c p r) ↔ p • x ∈ c.fwd.stab r := by
  have z : (p : ℚ) ≠ 0 := NeZero.ne _
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact ⟨fun h => Bars.scale_inv c z r ▸ Bars.smul_mem_stab z h, fun h => inv_smul_smul₀ z x ▸ Bars.smul_mem_stab (inv_ne_zero z) h⟩

theorem smul_mem_ball : u ∈ ball c (next c p r) → p • u ∈ ball c r
  | ⟨x, ⟨a, b⟩, e⟩ => ⟨p • x, ⟨mem_next.1 a, (integralVectors₃ n).nsmul_mem b _⟩, by rw [map_nsmul, e]⟩

theorem green_next {K} (m : MeasurableSet K) : c.fwd.green (next c p a) (next c p b) K = c.fwd.green a b (((p : ℚ)⁻¹ • ·) ⁻¹' K) := by
  rw [next, ← c.fwd.map_smul (inv_ne_zero (NeZero.ne _)), Measure.map_apply (continuous_const_smul _).measurable m]

end

theorem measurableSet_cube : MeasurableSet (cube n k t) := by
  refine Bars.isClopen_integralPoints.isOpen.measurableSet.inter (measurableSet_setOfPred.2 ?_)
  have := fun i => (continuous_re (n := n) i).measurable
  exact .and (.forall fun i => measurable_const.imp ((this i).eq_const 0)) (.forall fun i => measurableSet_setOfPred.1 (this i measurableSet_Ico))

theorem cube_subset : cube n k t ⊆ Bars.cube n t := fun _ h => ⟨h.1, fun i => (abs_of_nonneg (h.2.2 i).1).trans_le (h.2.2 i).2.le⟩

theorem cube_ne_top : c.fwd.green a b (cube n k t) ≠ ⊤ :=
  ((measure_mono cube_subset).trans_lt ((c.fwd.finiteOnCompacts a b).1 (Bars.isCompact_cube t))).ne

theorem timeOfRadius_sub (l : a ≤ b) : timeOfRadius c b - timeOfRadius c a = (c.fwd.green a b).real (cube n n 1) := by
  have add {a b d} (x : a ≤ b) (y : b ≤ d) := c.fwd.add x y ▸ measureReal_add_apply (cube_ne_top (c := c) (a := a) (b := b) (k := n) (t := 1))
    (cube_ne_top (c := c) (a := b) (b := d))
  unfold timeOfRadius
  obtain x | x := le_total 0 a
  · simp [c.fwd.eq_zero x, c.fwd.eq_zero (x.trans l), add x l]
  obtain y | y := le_total 0 b
  · simp [c.fwd.eq_zero x, c.fwd.eq_zero y, add x y, add_comm]
  simp [c.fwd.eq_zero x, c.fwd.eq_zero y, add l y]

variable (c) in
theorem timeOfRadius_mono : Monotone (timeOfRadius c) := fun _ _ l => sub_nonneg.1 (measureReal_nonneg.trans_eq (timeOfRadius_sub l).symm)

theorem lt_of_clock_lt_clock (h : timeOfRadius c a < timeOfRadius c b) : a < b := (timeOfRadius_mono c).reflect_lt h

@[fun_prop] theorem continuous_timeOfRadius : Continuous (timeOfRadius c) := by
  obtain ⟨C, _, h⟩ := Bars.exists_real_le' (Bars.isCompact_cube (n := n) 1)
  have le (a b) : dist (timeOfRadius c b) (timeOfRadius c a) ≤ C * dist (Bars.bumpMass c b) (Bars.bumpMass c a) := by
    wlog l : a ≤ b generalizing a b
    · simpa only [dist_comm] using this b a (not_le.1 l).le
    rw [Real.dist_eq, Real.dist_eq, timeOfRadius_sub l, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sub_nonneg.2 (Bars.bumpMass_mono c l))]
    exact (measureReal_mono cube_subset ((c.fwd.finiteOnCompacts a b).1 (Bars.isCompact_cube 1)).ne).trans (h c l)
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (le a) ?_)
  exact (continuous_const.mul ((Bars.continuous_bumpMass c).dist continuous_const)).tendsto' _ _ (by simp)

@[fun_prop] theorem continuous_next : Continuous (next c p) := (next c p).continuous

@[fun_prop] theorem continuous_per : Continuous (per c p) := by unfold per; fun_prop

theorem HasIntegralTailCovectors.green_eq (h : HasIntegralTailCovectors c k b) (s : Sharp c b) : c.fwd.green a b (cube n n 1) = c.fwd.green a b (cube n k 1) :=
  measure_congr <| (s a).mono fun _ m => propext ⟨fun o => ⟨o.1, h.low (re_mem m o.1) fun i => (abs_of_nonneg (o.2.2 i).1).trans_lt (o.2.2 i).2, o.2.2⟩,
    fun o => ⟨o.1, low_top, o.2.2⟩⟩

theorem HasIntegralTailCovectors.timeOfRadius_sub_of_sharp (h : HasIntegralTailCovectors c k b) (s : Sharp c b) (l : a ≤ b) : timeOfRadius c b - timeOfRadius c a = (c.fwd.green a b).real (cube n k 1) :=
  (Period.timeOfRadius_sub l).trans (congrArg ENNReal.toReal (h.green_eq s))

theorem green_add (m : x ∈ c.fwd.stab a) (K) : c.fwd.green a b ((x + ·) ⁻¹' K) = c.fwd.green a b K := by
  rw [← (measurableEmbedding_addLeft x).map_apply, m _ _ le_rfl]

theorem Born.clock_lt_clock_of_lt (o : Born c k a) (h : HasIntegralTailCovectors c k b) (s : Sharp c b) (l : a < b) : timeOfRadius c a < timeOfRadius c b := by
  rw [← sub_pos, h.timeOfRadius_sub_of_sharp s l.le]
  refine ENNReal.toReal_pos (fun z => ?_) cube_ne_top
  choose γ m e using fun v : {v : Fin n → ℤ // Low k fun i => (v i : ℝ)} => o.mem v.2 fun _ => ⟨_, rfl⟩
  have U : ∀ᶠ x in 𝓝 0, x ∈ integralVectors₃ n ∧ ∀ i, |re x i| < 1 := (Bars.isClopen_integralPoints.isOpen.eventually_mem (zero_mem (integralVectors₃ n))).and <|
    eventually_all.2 fun i => ((continuous_re i).abs.tendsto' 0 0 (by simp)).eventually_lt_const one_pos
  refine c.fwd.pos l U (measure_mono_null_ae ((s a).mono fun x y ⟨w, t⟩ => ?_) (measure_iUnion_null fun v => (green_add (m v).1 _).trans z))
  have low := h.low (re_mem y w) t
  refine mem_iUnion.2 ⟨⟨fun i => -⌊re x i⌋, fun i l => by simp [low i l]⟩, add_mem (m _).2 w, fun i l => by simp [e, low i l], fun i => ?_⟩
  simp [e, Int.floor_le]

end GaussianTensorProducts.Window.Period
