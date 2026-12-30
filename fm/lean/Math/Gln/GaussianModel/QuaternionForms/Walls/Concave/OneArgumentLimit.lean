import Gln.GaussianModel.QuaternionForms.Walls.Concave.Limit

noncomputable section
namespace QuaternionForms.Walls.Concave.Setup
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [IsCone H] [Boxed H]
  [LocallyCompactSpace X] {S : Setup H ι} {K L C : Set X} {f f' g a b : X → ℝ} {i : ι} {δ : ℝ}

theorem exists_clipped (k : IsCompact K) (s : L ⊆ K) (c : IsUniformLimitOfMinima H K f) (c' : IsUniformLimitOfMinima H K f') (ha : S.Pot a) (hb : S.Pot b) (e : ∀ x ∉ L, a x = b x)
    (l : ∀ x, |f x - f' x| ≤ a x - b x) (d : 0 < δ) :
    ∃ A A', S.Pair i L A A' ∧ Near H K δ A (f + b) ∧ Near H K δ A' (f' + b) ∧ ∀ x ∈ K, |A x - A' x - (f x - f' x)| ≤ δ + δ := by
  obtain ⟨p, P, n⟩ := c δ d
  obtain ⟨p', P', n'⟩ := c' δ d
  obtain ⟨u, u', w, m, m', t, h⟩ := P.common k P'
  have r {f g} (p : IsMin H f) (q : IsMin H g) := S.potential_min (S.potential_add (S.potential_of_isMin p) hb) (S.potential_add (S.potential_of_isMin q) ha)
  obtain ⟨A, A', P, -, v, -⟩ := S.exists_pair i k s (r m m') (r m' m) fun x m => by simp only [e x m, min_comm]
  have (x : X) (m : x ∈ K) : |A x - (1 + w x) - (f x + b x)| ≤ δ ∧ |A' x - (1 + w x) - (f' x + b x)| ≤ δ := by
    simp only [v x m, h x m]
    have n := abs_le.1 (n x m)
    have n' := abs_le.1 (n' x m)
    have l := abs_le.1 (l x)
    clear * - n n' l
    simp only [abs_le]
    grind
  have t := (term_const zero_le_one).add t
  refine ⟨A, A', P, t.near fun x m => (this x m).1, t.near fun x m => (this x m).2, fun x m => ?_⟩
  convert (abs_sub ..).trans (add_le_add (this x m).1 (this x m).2) using 2
  ring

variable (S K i) in
structure Slots (m : ℕ → (X → ℝ) → Measure X) (ν : (X → ℝ) → Measure X) : Prop where
  compact : IsCompact K
  slot (n) : S.IsSlot i (m n)
  conv {f : X → ℝ} {ψ} : S.Approx atTop K i f ψ → Conv (inside H K) (fun n => m n (ψ n)) (ν f)

namespace Slots
variable {m : ℕ → (X → ℝ) → Measure X} {ν : (X → ℝ) → Measure X} (M : S.Slots K i m ν)
include M

theorem radon (c : IsUniformLimitOfMinima H K f) : Radon (inside H K) (ν f) := let ⟨_, p⟩ := S.exists_approx i M.compact c; (M.conv p).1

theorem congr (c : IsUniformLimitOfMinima H K f) (e : EqOn f g K) : (ν f).restrict (inside H K) = (ν g).restrict (inside H K) :=
  let ⟨_, p⟩ := S.exists_approx i M.compact c
  (M.conv p).unique (M.conv (p.congr e)) isOpen_inside (by simp)

theorem add (c : IsUniformLimitOfMinima H K f) (d : IsUniformLimitOfMinima H K g) : (ν (f + g)).restrict (inside H K) = (ν f + ν g).restrict (inside H K) := by
  obtain ⟨ψ, p⟩ := S.exists_approx i M.compact c
  obtain ⟨χ, q⟩ := S.exists_approx i M.compact d
  exact (M.conv (p.add q)).unique ((M.conv p).add (M.conv q)) isOpen_inside (.of_forall fun n => by rw [(M.slot n).add (p.1 n) (q.1 n)])

theorem smul {r : ℝ≥0} (c : IsUniformLimitOfMinima H K f) (q : 0 < r) : (ν ((r : ℝ) • f)).restrict (inside H K) = (r • ν f).restrict (inside H K) := by
  obtain ⟨ψ, p⟩ := S.exists_approx i M.compact c
  exact (M.conv (p.smul q)).unique ((M.conv p).smul r) isOpen_inside (.of_forall fun n => by rw [(M.slot n).smul (p.1 n) q])

theorem wall (c : IsUniformLimitOfMinima H K f) (o : IsOpen C) (s : C ⊆ inside H K) (d : 0 < δ) (l : ∀ x ∈ C, δ < f x) : ν (fun x => min (f x) 0) C = 0 := by
  have (n : ℕ) : ∃ ψ, S.Proper i ψ ∧ Near H K (1 / (n + 1)) ψ (fun x => min (f x) 0) ∧ (1 / (n + 1) ≤ δ → m n ψ C = 0) := by
    obtain ⟨p, ⟨u, w, a, t, e⟩, b⟩ := c (1 / (n + 1)) (by positivity)
    obtain ⟨ψ, q, r, v⟩ := S.exists_proper i M.compact (S.potential_of_isMin a)
    obtain ⟨h, j, R, k, z⟩ := t.exists_tr M.compact
    refine ⟨_, S.proper_min q (S.potential_of_isMin (.tr R j)), ((term_const zero_le_one).add t).near fun x m => le_trans ?_ (b x m),
      fun d => measure_mono_null (fun x m => ?_) ((M.slot n).wall R (r a) j)⟩
    · simp only [v x m, e x m, z x m]
      clear * -
      grind
    · have n := inside_subset (s m)
      exact ⟨k.continuousAt (nhds_le_boxes (s m)), (z x n).1, by linarith [v x n, e x n, (z x n).2, l x m, (abs_le.1 (b x n)).2]⟩
  choose ψ p n z using this
  simpa using (M.conv (approx_of_near p n) |>.mono s).unique (conv_const (μ := 0) inferInstance inferInstance) o <|
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d).mono fun n l => by simpa using z n l

theorem reciprocity (c : IsUniformLimitOfMinima H K f ∧ ContinuousOn f K) (c' : IsUniformLimitOfMinima H K f' ∧ ContinuousOn f' K) {ψ : ℕ → X → ℝ} (d : S.Approx atTop K i g ψ)
    (cg : ContinuousOn g K) (k : IsCompact C) (s : C ⊆ inside H K) (e : ∀ x ∉ C, f x = f' x)
    (loc : (ν f).restrict (inside H K ∩ Cᶜ) = (ν f').restrict (inside H K ∩ Cᶜ)) :
    ∫ x in C, f x - f' x ∂ν g = ∫ x in C, g x ∂ν f - ∫ x in C, g x ∂ν f' := by
  have (n : ℕ) := (M.slot n).finite
  obtain ⟨L, l, o, u, v⟩ := exists_between k s
  have LK := v.trans inside_subset
  obtain ⟨χ, cχ, iχ, one⟩ := exists_cutoff l isOpen_inside v
  have cc {g} (c : ContinuousOn g K) : IsCompactlySupportedIn (inside H K) fun x => χ x * g x := cχ.mul fun x m => c.continuousAt (nhds_le_boxes m)
  obtain ⟨r, bound⟩ := k.exists_bound_of_continuousOn ((c.2.sub c'.2).mono (s.trans inside_subset))
  obtain ⟨a, b, ha, hb, le, out, high⟩ := Concave.exists_isMin_pair_separating (fun _ p => S.bounded (S.potential_of_isMin p)) k u r.toNNReal
  have tent (x) : |f x - f' x| ≤ a x - b x := by
    by_cases m : x ∈ C
    · linarith [show |f x - f' x| ≤ r from bound x m, high x m, r.le_coe_toNNReal]
    · simpa [e x m] using le x
  have pos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose A A' P N N' near using fun n => exists_clipped (i := i) M.compact LK c.1 c'.1 (S.potential_of_isMin ha) (S.potential_of_isMin hb) out tent (pos n)
  choose j J using fun n => (d.2 _ (pos n)).exists
  have T := (M.conv (approx_of_near (fun n => d.1 (j n)) J)).tendsto_of_near (cc (g := fun x => f x - f' x) (c.2.sub c'.2)) cχ
    (F := fun n x => A n x - A' n x) (fun n => (S.integrable (S.pot (P n).1)).sub (S.integrable (S.pot (P n).2))) (add_zero (0 : ℝ) ▸ lim.add lim) fun n x => by
      by_cases m : x ∈ L
      · simpa only [one x m, one_mul, mul_one] using near n x (LK m)
      · simp only [(P n).eq x m, e x fun h => m (inside_subset (u h)), sub_self, mul_zero, abs_zero]
        exact mul_nonneg (by positivity) (iχ x).1
  choose w lin close using J
  have int (n A) : Integrable (fun x => χ x * (ψ (j n) x - w n x)) (m n A) := by
    simp only [mul_sub]
    exact ((S.integrable (S.pot (d.1 _))).bdd_mul cχ.1.aestronglyMeasurable (.of_forall fun x => (abs_of_nonneg (iχ x).1).trans_le (iχ x).2)).sub
      (cc (Elem.continuousOn_linear (lin n))).integrable
  have T' {f A} (c : IsUniformLimitOfMinima H K f) (p : S.Approx atTop K i (f + b) A) :
      Tendsto (fun n => ∫ x, χ x * (ψ (j n) x - w n x) ∂m n (A n)) atTop (𝓝 (∫ x, χ x * g x ∂ν f + ∫ x, χ x * g x ∂ν b)) := by
    rw [← integral_add_measure ((M.radon c).integrable (cc cg)) ((M.radon hb.poly.isUniformLimitOfMinima₂).integrable (cc cg)), ← (cc cg).integral_congr (M.add c hb.poly.isUniformLimitOfMinima₂)]
    refine (M.conv p).tendsto_of_near (cc cg) cχ (fun n => int n _) lim fun n x => ?_
    by_cases m : x ∈ K
    · grw [← mul_sub, abs_mul, close n x m, abs_of_nonneg (iχ x).1, mul_comm]
    · simp [(cχ.mono inside_subset).zero m]
  have drop {C} (k : IsCompact C) (s : C ⊆ L) (g : X → ℝ) (μ) : ∫ x in C, χ x * g x ∂μ = ∫ x in C, g x ∂μ :=
    setIntegral_congr_fun k.measurableSet fun x m => by simp [one x (s m)]
  have := tendsto_nhds_unique T <| ((T' c.1 (approx_of_near (fun n => (P n).1) N)).sub (T' c'.1 (approx_of_near (fun n => (P n).2) N'))).congr fun n => by
    rw [integral_sub_eq l.measurableSet ((M.slot n).congr_region (P n).1 (P n).2 o (P n).eq) (int ..) (int ..), drop l le_rfl, drop l le_rfl]
    exact ((M.slot n).reciprocity M.compact v o (P n) (d.1 _) ⟨w n, lin n, by simp⟩).symm
  rw [add_sub_add_right_eq_sub, ← integral_add_compl k.measurableSet ((M.radon c.1).integrable (cc cg)),
    ← integral_add_compl k.measurableSet ((M.radon c'.1).integrable (cc cg)),
    (cc cg).integral_congr (μ := (ν f).restrict Cᶜ) (ν := (ν f').restrict Cᶜ) (by simpa only [Measure.restrict_restrict isOpen_inside.measurableSet]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) fun x m => by simp [e x m]] at this
  simpa only [drop k (u.trans inside_subset), add_sub_add_right_eq_sub] using this

end Slots
end QuaternionForms.Walls.Concave.Setup
