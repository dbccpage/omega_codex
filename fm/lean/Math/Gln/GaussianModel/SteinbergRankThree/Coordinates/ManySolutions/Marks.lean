import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Mathlib.Topology.Separation.PerfectlyNormal
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass MeasureTheory Set
open SteinbergRankThree.Line (unitCube)
open scoped Pointwise

variable [Datum]

theorem exists_coordinate {V : Set Addr} (c : IsCompact V) : ∃ (χ : Addr →+ Fin 1 → ℝ) (x₀ : Fin 1 → ℝ), Continuous χ ∧ ∃ C ≠ ⊤,
    ∀ S, MeasurableSet S → volume (V ∩ {u | x₀ + χ u ∈ S}) ≤ C * volume.restrict (unitCube 1) S := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace E))
  obtain ⟨R, R₀, l⟩ := (c.image (f := fun u => realMat u w 0 0) (by fun_prop)).isBounded.exists_pos_norm_lt
  let χ : Addr →+ Fin 1 → ℝ := .mk' (fun u _ => realMat u w 0 0 / (2 * R)) fun _ _ => by ext; simp [add_div]
  let e (t : Fin 1 → ℝ) : Addr := realAddr fun _ => (2 * R * t 0) • 1
  have inv (t) : χ (e t) = t := by ext i; simp [χ, e, Fin.eq_zero i, R₀.ne']
  have cont : Continuous χ := by simp only [χ, AddMonoidHom.mk'_apply]; fun_prop
  let x₀ (_ : Fin 1) : ℝ := 2⁻¹
  have big := c.add ((isCompact_Icc (a := 0) (b := 1)).image (f := e) (by fun_prop))
  refine ⟨χ, x₀, cont, _, (big.measure_lt_top (μ := volume)).ne, fun S m => ?_⟩
  have m' := m.inter (Line.measurableSet_unitCube (d := 1))
  have pairs : MeasurableSet {p : Addr × (Fin 1 → ℝ) | x₀ + χ p.1 - p.2 ∈ S ∩ unitCube 1} := m'.preimage (by fun_prop)
  calc _ = ∫⁻ _ in unitCube 1, volume (V ∩ {u | x₀ + χ u ∈ S}) := by simp
    _ ≤ (volume.restrict (V + e '' Icc 0 1)).prod volume {p : Addr × (Fin 1 → ℝ) | x₀ + χ p.1 - p.2 ∈ S ∩ unitCube 1} := by
      rw [Measure.prod_apply_symm pairs]
      refine (setLIntegral_mono' Line.measurableSet_unitCube fun t h => ?_).trans (setLIntegral_le_lintegral ..)
      rw [Measure.restrict_apply' big.measurableSet]
      conv_rhs => rw [← measure_preimage_add_right _ (e t)]
      refine measure_mono fun u k => ⟨?_, add_mem_add k.1 ⟨t, Line.unitCube_subset h, rfl⟩⟩
      have := abs_lt.1 (l _ ⟨u, k.1, rfl⟩)
      change x₀ + χ (u + e t) - t ∈ S ∩ unitCube 1
      rw [map_add, inv, ← add_assoc, add_sub_cancel_right]
      refine ⟨k.2, fun _ _ => ?_⟩
      change 2⁻¹ + realMat u w 0 0 / (2 * R) ∈ Ico 0 1
      constructor <;> field_simp <;> linarith
    _ = _ := by
      rw [Measure.prod_apply pairs, Measure.restrict_apply m, mul_comm, ← setLIntegral_const]
      exact lintegral_congr fun u => (Measure.measurePreserving_sub_left volume (x₀ + χ u)).measure_preimage m'.nullMeasurableSet

theorem exists_pieces {α : Type} [Fintype α] {A : Addr → ℝ} (h : IsThickness A) {U : α → Set Addr} (o : ∀ a, IsOpen (U a))
    (c : ∀ᵐ u, 0 < A u → ∃ a, u ∈ U a) {δ : ℝ} (p : 0 < δ) :
    ∃ B : α → Addr → ℝ, (∀ a, IsThickness (B a)) ∧ (∀ a, B a ≤ A) ∧ (∀ a u, 0 < B a u → u ∈ U a) ∧ mass A - δ ≤ ∑ a, mass (B a) := by
  choose f zeros range using fun a => perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance _ (o a).isClosed_compl
  have support (a) : Function.support (f a) = U a := compl_eq_comm.1 (zeros a)
  have nonneg (a u) : 0 ≤ f a u := (range a u).1
  let B (k : ℕ) a u := min (A u) (k * f a u)
  have t (k a) : IsThickness (B k a) := h.of_le (h.1.min (by fun_prop)) fun _ => inf_le_of_left_le
  let g k u := min (max (A u) 0 ^ 3 / 6) (∑ a, max (B k a u) 0 ^ 3 / 6)
  have i (k) := integrable_finsetSum Finset.univ fun a _ => (t k a).integrable_cube
  have lim := tendsto_integral_of_dominated_convergence (F := g) (f := fun u => max (A u) 0 ^ 3 / 6) _ (fun k => (h.integrable_cube.inf (i k)).1) h.integrable_cube
    (fun k => .of_forall fun u => (abs_of_nonneg (by positivity)).trans_le inf_le_left) <| c.mono fun u c => tendsto_nhds_of_eventually_eq <| by
      simp only [g, inf_eq_left]
      obtain l | l := le_or_gt (A u) 0
      · exact .of_forall fun _ => by simp only [max_eq_right l, zero_pow three_ne_zero, zero_div]; positivity
      obtain ⟨a, m⟩ := c l
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ((nonneg a u).lt_of_ne' ((support a).ge m))).eventually_ge_atTop (A u)] with k l
      exact le_trans (by rw [show B k a u = A u from min_eq_left l]) (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ a))
  obtain ⟨k, l⟩ := ((lim.const_mul density).eventually_const_le (sub_lt_self (mass A) p)).exists
  refine ⟨B k, t k, fun _ _ => inf_le_left, fun a u l => (support a).le (right_ne_zero_of_mul (lt_min_iff.1 l).2.ne'), l.trans ?_⟩
  simp only [mass, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun a _ => (t k a).integrable_cube]
  exact mul_le_mul_of_nonneg_left (integral_mono (h.integrable_cube.inf (i k)) (i k) fun _ => inf_le_right) density_pos.le

theorem mass_le_volume {A : Addr → ℝ} (h : IsThickness A) {S : Set Addr} {H : ℝ} (n : 0 ≤ H) (m : MeasurableSet S) (f : volume S ≠ ⊤)
    (l : ∀ u, 0 < A u → A u ≤ H ∧ u ∈ S) : mass A ≤ density * (volume.real S * (H ^ 3 / 6)) := by
  rw [← smul_eq_mul (volume.real S), ← integral_indicator_const _ m]
  refine mul_le_mul_of_nonneg_left (integral_mono h.integrable_cube ((integrableOn_const f).integrable_indicator m) fun u => ?_) density_pos.le
  obtain k | k := le_or_gt (A u) 0
  · simpa [k] using indicator_nonneg (fun _ _ => by positivity) u
  · simp only [indicator_of_mem (l u k).2, max_eq_left k.le]; grw [(l u k).1]

variable {L : Lin} [World L]

def HasMarks (s : Set (L.Sub Unit)) : Prop := ∀ r : ℕ, ∀ ρ > 0, ∀ ε > 0, ∃ c > 0, ∀ δ > 0, ∀ R : ℕ, ∃ P : Legs.Pattern L (Fin 1 → ℝ),
  range P ⊆ s ∧ (∃ δ' ≤ δ, ∃ ρ' ≤ ρ, Line.Balanced P δ' ρ') ∧
  ∀ u₀ (u : Fin r → Fin 1 → ℝ), ∃ Y, Neutral Y ∧ rk Y = c ∧ ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ R) → exc Y (P (u₀ + ∑ i, m i • u i)) ≤ ε * c

theorem exists_hasMarks (pat : Line.HasPatterns L) : ∃ s : Set (L.Sub Unit), s.Countable ∧ (∀ X ∈ s, Neutral X) ∧ HasMarks s := by
  let I := {q : ℚ // (q : ℝ) ∈ Ioo 0 1}
  have small {x : ℝ} (p : 0 < x) : ∃ q : I, q.1 ≤ x :=
    let ⟨q, a, b⟩ := exists_rat_btwn (lt_min p one_pos); ⟨⟨q, a, (lt_min_iff.1 b).2⟩, (lt_min_iff.1 b).1.le⟩
  choose c c₀ h using fun r (ρ ε : I) => pat 1 one_pos r _ ρ.2 _ ε.2.1
  choose P bal tilt using fun r ρ ε (δ : I) => h r ρ ε _ δ.2.1
  refine ⟨⋃ (r) (ρ) (ε) (δ) (R), range (P r ρ ε δ R), ?_, ?_, fun r _ ρ₀ _ ε₀ => ?_⟩
  · simp only [countable_iUnion_iff]; exact fun _ _ _ _ _ => (P ..).finite.countable
  · simp only [mem_iUnion]; rintro _ ⟨_, _, _, _, _, x, rfl⟩; exact (P ..).neutral x
  obtain ⟨⟨ρ, a⟩, ε, b⟩ := And.intro (small ρ₀) (small ε₀)
  refine ⟨_, c₀ r ρ ε, fun _ δ₀ R => ?_⟩
  obtain ⟨δ, d⟩ := small δ₀
  refine ⟨P r ρ ε δ R, fun _ m => by simpa only [mem_iUnion] using ⟨r, ρ, ε, δ, R, m⟩, ⟨_, d, _, a, bal ..⟩, fun u₀ u => ?_⟩
  obtain ⟨Y, n, e, l⟩ := tilt r ρ ε δ R u₀ u
  exact ⟨Y, n, e, fun m k => (l m k).trans (mul_le_mul_of_nonneg_right b (c₀ ..).le)⟩

theorem exists_marks {s : Set (L.Sub Unit)} (pat : HasMarks s) {A : Addr → ℝ} (h : IsThickness A) (r : ℕ) {ρ ε : ℝ} (ρ₀ : 0 < ρ) (ε₀ : 0 < ε) : ∃ c > 0, ∀ δ > 0, ∀ R : ℕ,
    ∃ (n : ℕ) (B : Fin n → Addr → ℝ) (Y : Fin n → L.Sub Unit), (∀ a, IsThickness (B a)) ∧ (∀ a, Y a ∈ s) ∧ (∀ a, Neutral (Y a)) ∧ (∀ a, B a ≤ A) ∧
      (∀ a b u, 0 < B a u → 0 < B b u → b = a) ∧
      (∀ (u₀ : Addr) (u : Fin r → Addr), ∃ X, Neutral X ∧ rk X = c ∧
        ∀ n : Fin r → ℤ, (∀ i, |n i| ≤ R) → ∀ a, 0 < B a (u₀ + ∑ i, n i • u i) → exc X (Y a) ≤ ε * c) ∧
      ∀ {K : Lin} [Ranked K] (j : PartialRankEmbedding (Neutral : Class L) K) X, mass A * rk X ≤ ∑ a, mass (B a) * exc X (j (Y a)) + ρ * rk X + δ := by
  obtain ⟨V, cV, out⟩ := h.compact
  replace out {u} (l : 0 < A u) : u ∈ V := by_contra fun n => (out u n).not_gt l
  obtain ⟨H, H₀, top⟩ := h.exists_le
  obtain ⟨χ, x₀, cont, C, fin, dens⟩ := exists_coordinate cV
  have d₀ := density_pos
  let C' := density * (C.toReal * (H ^ 3 / 6))
  obtain ⟨ρ', ρ₁, ρ₂⟩ := exists_pos_mul_lt ρ₀ C'
  obtain ⟨c, c₀, pat⟩ := pat r ρ' ρ₁ ε ε₀
  refine ⟨c, c₀, fun δ δ₀ R => ?_⟩
  obtain ⟨δ', δ₁, δ₂⟩ := exists_pos_mul_lt (half_pos δ₀) C'
  obtain ⟨P, sub, ⟨δ'', δ₃, ρ'', ρ₃, bal⟩, tilt⟩ := pat δ' δ₁ R
  obtain ⟨n, Y, range⟩ := P.finite.fin_embedding
  let O a := interior {x | P x = Y a}
  have eq {a x} (m : x ∈ O a) : P x = Y a := interior_subset (s := {x | P x = Y a}) m
  have meas (a) : MeasurableSet (O a) := measurableSet_interior
  have cover : ∀ᵐ x ∂volume.restrict (unitCube 1), x ∈ ⋃ a, O a := ae_restrict_of_ae <| P.steady.mono fun x s => by
    obtain ⟨a, e⟩ := range.superset (mem_range_self x)
    exact mem_iUnion.2 ⟨a, mem_interior_iff_mem_nhds.2 (e ▸ s)⟩
  obtain ⟨B, t, le, mem, sum⟩ := exists_pieces h (U := fun a => (x₀ + χ ·) ⁻¹' O a) (fun a => isOpen_interior.preimage (by fun_prop))
    ((measure_eq_zero_iff_ae_notMem.1 (le_zero_iff.1 ((dens _ (MeasurableSet.iUnion meas).compl).trans_eq (mul_eq_zero_of_right _ cover)))).mono
      fun u n l => by simpa [out l] using n) (half_pos δ₀)
  refine ⟨n, B, Y, t, range_subset_iff.1 (range.subset.trans sub), fun a => forall_mem_range.2 P.neutral _ (range.subset (mem_range_self a)), le,
    fun a b u x y => Y.injective ((eq (mem _ _ y)).symm.trans (eq (mem _ _ x))), fun u₀ u => ?_, fun j X => ?_⟩
  · obtain ⟨X, a, b, l⟩ := tilt (x₀ + χ u₀) (χ <| u ·)
    exact ⟨X, a, b, fun m k a p => by simpa only [← eq (mem _ _ p), map_add, map_sum, map_zsmul, add_assoc] using l m k⟩
  have mean := bal.le_of_mem j X P.neutral
  rw [integral_congr_ae (g := fun x => ∑ a, (O a).indicator (fun _ => rk (X ⊓ j (Y a))) x) (cover.mono fun x m => by
      obtain ⟨a, m⟩ := mem_iUnion.1 m
      dsimp only
      rw [Fintype.sum_eq_single a fun b n => indicator_of_notMem (fun k => n (Y.injective ((eq k).symm.trans (eq m)))) _, indicator_of_mem m, eq m]),
    integral_finsetSum _ fun a _ => (integrable_const _).indicator (meas a)] at mean
  simp only [integral_indicator_const _ (meas _), smul_eq_mul] at mean
  have each (a) : mass (B a) ≤ C' * (volume.restrict (unitCube 1)).real (O a) := by
    have l := ENNReal.toReal_mono (by finiteness) (dens _ (meas a))
    grw [mass_le_volume (t a) (S := V ∩ {u | x₀ + χ u ∈ O a}) H₀.le (cV.measurableSet.inter ((meas a).preimage (by fun_prop)))
      (measure_inter_ne_top_of_left_ne_top cV.measure_ne_top) fun u p => ⟨(le a u).trans (top u), out (p.trans_le (le a u)), mem a u p⟩, Measure.real, l]
    simp only [C', ENNReal.toReal_mul, Measure.real]; linarith
  have meets : ∑ a, mass (B a) * rk (X ⊓ j (Y a)) ≤ C' * (rk X * ρ' + δ') := by
    have := rk_nonneg X
    grw [← ρ₃, ← δ₃, ← mean, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (each a) (rk_nonneg _)
  have : rk X ≤ 1 := by simpa using rk_mono (le_top (a := X))
  simp only [excess_eq_rank_sub_rank_inf₂, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  nlinarith [rk_nonneg X]

end SteinbergRankThree.Coordinates.Many
