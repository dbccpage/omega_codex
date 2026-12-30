import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Sections
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Restrict
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step tail prim Slot Indep gap_le_sum)

variable {R : Type*} {Λ : Type} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] [CompleteLattice Λ] [GaussianFoundations.RankLattice Λ] [CompleteSpace Λ] {φ : BoundedLatticeHom Λ R} {n m : ℕ} {a ε : ℝ}

theorem gap_le_conds {T X K : R} {k : Fin n → R} (s : ∀ i, Slot φ T (k i)) (le : X ≤ T) (Y Y' : Fin n → Λ) :
    GaussianFoundations.exc X K ≤ GaussianFoundations.exc X (univ.inf fun i => k i ⊔ φ (Y i)) + GaussianFoundations.exc X (univ.inf fun i => k i ⊔ φ (Y' i)) +
      ∑ i, GaussianFoundations.exc T (k i) * GaussianFoundations.rk (Y i ⊓ Y' i) + GaussianFoundations.exc (T ⊓ univ.inf k) K := by
  set D := univ.inf fun i => k i ⊔ φ (Y i)
  set D' := univ.inf fun i => k i ⊔ φ (Y' i)
  have h₁ : GaussianFoundations.exc X (T ⊓ (D ⊓ D')) ≤ GaussianFoundations.exc X D + GaussianFoundations.exc X D' := by
    have := GaussianFoundations.excess_inf_inf X X D D'
    have b := GaussianFoundations.excess_inf_inf X X T (D ⊓ D')
    simp only [inf_idem, FiniteCoverTheory.Flags.exc_eq_zero_of_le le] at this b
    linarith
  have e (i) (Y : Λ) : T ⊓ (k i ⊔ φ Y) = Scaling.cond φ T (k i) Y := by
    rw [Scaling.cond, inf_comm, sup_inf_assoc_of_le _ (s i).le, inf_comm]
  have h₂ : GaussianFoundations.exc (T ⊓ (D ⊓ D')) (univ.inf k) ≤ ∑ i, GaussianFoundations.exc T (k i) * GaussianFoundations.rk (Y i ⊓ Y' i) := by
    refine (gap_le_sum ..).trans (sum_le_sum fun i hi => ?_)
    have : T ⊓ (D ⊓ D') ≤ Scaling.cond φ T (k i) (Y i ⊓ Y' i) := by
      rw [(s i).cond_inf, ← e, ← e, ← inf_inf_distrib_left]
      exact inf_le_inf_left _ (inf_le_inf (inf_le hi) (inf_le hi))
    refine (FiniteCoverTheory.Flags.excess_mono_left this _).trans ?_
    rw [GaussianFoundations.excess_of_ge₂ Scaling.le_cond, (s i).len_cond]
    linarith
  have h₃ := GaussianFoundations.excess_inf_inf (T ⊓ (D ⊓ D')) (T ⊓ (D ⊓ D')) T (univ.inf k)
  rw [inf_idem, FiniteCoverTheory.Flags.exc_eq_zero_of_le (inf_le_left : T ⊓ (D ⊓ D') ≤ T)] at h₃
  linarith [GaussianFoundations.excess_triangle₄ X (T ⊓ (D ⊓ D')) K, GaussianFoundations.excess_triangle₄ (T ⊓ (D ⊓ D')) (T ⊓ univ.inf k) K]

theorem sum_step_le (one : GaussianFoundations.rk (⊤ : Λ) = 1) {y : GaussianFoundations.Flag Λ} (cap : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (ha : 0 ≤ a) (le : a ≤ ε) (hm : m * a = 1 - ε) :
    a * ∑ t ∈ range m, GaussianFoundations.rk (step y (ε + (t + 1 : ℕ) * a + ε)) ≤ 1 + GaussianFoundations.Flag.mean y + 2 * ε := by
  have h := sum_le_sum (s := range m) fun t _ =>
    Scaling.prim_sub_le y (x := ε + (t + 1 : ℕ) * a + ε) (y := ε + (t + 1 + 1 : ℕ) * a + ε) (by push_cast; linarith)
  rw [sum_range_sub fun t => prim y (ε + (t + 1 : ℕ) * a + ε),
    Scaling.prim_of_one_le one cap (by push_cast; linarith)] at h
  have e (t : ℕ) : ε + (t + 1 + 1 : ℕ) * a + ε - (ε + (t + 1 : ℕ) * a + ε) = a := by push_cast; ring
  simp only [e, Scaling.tail_eq, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h
  have := Scaling.prim_le_self cap (ε + (0 + 1 : ℕ) * a + ε)
  push_cast at h this ⊢
  linarith

theorem exists_points {α : Type*} [MeasurableSpace α] {μ : Measure α} {D : Set α} {A : Fin n → Set α} {g : α → ℝ} {b : ℝ}
    (hD : MeasurableSet D) (fin : μ D ≠ ⊤) (hA : ∀ i, MeasurableSet (A i)) (pos : ∀ i, μ (A i) ≠ 0) (sub : ∀ i, A i ⊆ D)
    (dj : Pairwise fun i j => Disjoint (A i) (A j)) (int : IntegrableOn g D μ) (lb : ∀ z ∈ D, -b ≤ g z) :
    ∃ z : Fin n → α, (∀ i, z i ∈ A i) ∧ ∑ i, μ.real (A i) * g (z i) ≤ ∫ z in D, g z ∂μ + b * μ.real (D \ ⋃ i, A i) := by
  have f (i) : μ (A i) ≠ ⊤ := measure_ne_top_of_subset (sub i) fin
  choose z hz le using fun i => exists_le_setAverage (pos i) (f i) (int.mono_set (sub i))
  refine ⟨z, hz, ?_⟩
  have h₁ : ∑ i, μ.real (A i) * g (z i) ≤ ∫ z in ⋃ i, A i, g z ∂μ := by
    rw [integral_iUnion_fintype hA dj fun i => int.mono_set (sub i)]
    refine sum_le_sum fun i _ => ?_
    rw [← measure_smul_setAverage _ (f i)]
    exact mul_le_mul_of_nonneg_left (le i) measureReal_nonneg
  have h₂ := setIntegral_ge_of_const_le_real (μ := μ) (hD.diff (.iUnion hA)) (measure_ne_top_of_subset Set.sdiff_subset fin)
    (fun z hz => lb z hz.1) (int.mono_set Set.sdiff_subset)
  rw [setIntegral_sdiff (.iUnion hA) int (Set.iUnion_subset sub)] at h₂
  linarith

theorem markov {α : Type*} [MeasurableSpace α] {μ : Measure α} {e : α → ℝ} {b δ H : ℝ} (me : Measurable e) (hb : 0 < b)
    (int : ∫⁻ x, .ofReal (e x) ∂μ ≤ .ofReal H) (le : H ≤ b * δ) : μ {x | b < e x} ≤ .ofReal δ := by
  have h := (mul_meas_ge_le_lintegral (μ := μ) me.ennreal_ofReal (.ofReal b)).trans (int.trans (ENNReal.ofReal_le_ofReal le))
  rw [ENNReal.ofReal_mul hb.le, ENNReal.mul_le_mul_iff_right (by simpa) (by simp)] at h
  exact (measure_mono fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)).trans h

theorem lintegral_sum_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι) {e : ι → α → ℝ}
    (me : ∀ i ∈ s, Measurable (e i)) : ∫⁻ x, .ofReal (∑ i ∈ s, e i x) ∂μ ≤ ∑ i ∈ s, ∫⁻ x, .ofReal (e i x) ∂μ := by
  rw [← lintegral_finsetSum _ fun i hi => (me i hi).ennreal_ofReal]
  exact lintegral_mono fun x => le_sum_of_subadditive _ (by simp) (fun _ _ => ENNReal.ofReal_add_le) _ _

end ShtukaTheory.Positive.Cover.Restrict
