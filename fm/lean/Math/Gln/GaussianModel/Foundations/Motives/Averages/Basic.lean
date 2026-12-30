import Gln.GaussianModel.Foundations.Motives.Averages.Marks
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Moments
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {w w' : Nat.Primes →₀ ℝ} {s s' a b C : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {y z R : L.SubspaceFlag} {S : Finset Nat.Primes} {X : L.Sub Unit}

variable (L) in
class Averages.Quotients : Prop where
  le {D : PrimeDivisors L Nat.Primes} {w s m S} {K V : L.Sub Unit} (c : ℝ) : Avg D w s m → (∀ ω, (m ω).In (On S ·)) → On Sᶜ K → Bdl K → Bdl V →
    K ≤ V → s * (∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind V) ∂loads D w) - ht V + ht K ≤
      s * (average D w s m).meanOn V + c * (rk V - rk K) + h0 K ⊤ (-c)

theorem _root_.GaussianFoundations.Flag.excess_nonpos_iff {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {c : ℝ} :
    excess y z c ≤ 0 ↔ y ≤ z.shift c := by
  have e := (integrates_excess y z c).unique (integrates_rk_sub (y.shift (-c) ⊔ z) z) (by simp [exc])
  refine ⟨fun h t => ?_, fun h => (integrates_excess y z c).le .zero fun t => (excess_eq_zero₂.2 (by simpa using h (t + c))).le⟩
  simpa using right_eq_sup.1 (eq_of_le_of_mean_le (le_sup_right (a := y.shift (-c)) (b := z)) (by linarith)) (t - c)

variable [Averages L]

namespace Avg
variable (h : Avg D w s m)
include h

theorem integrable (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  h.marks.integrable_rampPairing (.const z) (by fun_prop)

theorem integral_pair_le (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂loads D w ≤ pair (average D w s m) z :=
  (integral_mono (h.marks.integrable (pair · z)) (h.integrable z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n] using integral_rampPairing_le (z := z) h

theorem le_pair (n : z.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, C ≤ pair (m ω) z) : w.degree * C ≤ pair (average D w s m) z := by
  simpa [loads_real_univ h.nonneg] using (integral_mono_ae (integrable_const C) (h.marks.integrable (pair · z)) l).trans (h.integral_pair_le n)

theorem integral_ind_le (b : Bdl X) : ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind X) ∂loads D w ≤ (average D w s m).meanOn X + ht X / s := by
  simpa [eht_eq_ofReal_of_finiteHeight b, ht_nonneg b] using integral_rampPairing_le (z := ind X) h

theorem energy_add_le : ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s ≤ (∫ ω, ‖m ω‖ ∂loads D w) * ‖average D w s m‖ := by
  rw [← integral_rampPairing_average h, ← integral_mul_const]
  exact integral_mono (h.integrable _) ((h.marks.integrable (‖·‖)).mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem norm_le : ‖average D w s m‖ ≤ ∫ ω, ‖m ω‖ ∂loads D w := by
  have : 0 ≤ ∫ ω, ‖m ω‖ ∂loads D w := integral_nonneg fun _ => Flag.norm_nonneg _
  nlinarith [h.energy_add_le, div_nonneg (average D w s m).height.toReal_nonneg h.pos.le]

theorem height_le : (average D w s m).height ≤ .ofReal (s * (∫ ω, ‖m ω‖ ∂loads D w) ^ 2 / 4) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (height_average_ne_top h) (by have := h.pos; positivity), mul_div_assoc, ← div_le_iff₀' h.pos]
  linarith [h.energy_add_le, sq_nonneg (2 * ‖average D w s m‖ - ∫ ω, ‖m ω‖ ∂loads D w)]

omit [Averages L] in
theorem integral_le {f : PrimePlace L → ℝ} (n : ∀ ω, 0 ≤ f ω) (l : ∀ᵐ ω ∂loads D w, f ω ≤ C) : ∫ ω, f ω ∂loads D w ≤ w.degree * C := by
  simpa [loads_real_univ h.nonneg] using integral_mono_of_nonneg (.of_forall n) (integrable_const C) l

theorem height_le_scale (e : w.degree ≤ 1) (l : ∀ᵐ ω ∂loads D w, ‖m ω‖ ≤ 1) : (average D w s m).height ≤ .ofReal s := by
  have := pow_le_one₀ (n := 2) (integral_nonneg fun ω => (m ω).norm_nonneg) ((h.integral_le (by simp) l).trans (by simpa))
  exact h.height_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith [h.pos]))

theorem ht_step_le (t) : ht (average D w s m t) ≤ 2 * s * ∫ ω, ‖m ω‖ ∂loads D w := by
  have r : ‖ind (average D w s m t)‖ ≤ 1 := by simpa using rk_le_top (average D w s m t)
  have a := integral_mono (h.integrable (ind (average D w s m t))) (h.marks.integrable (‖·‖)) fun _ =>
    (le_of_abs_le (abs_rampPairing_le ..)).trans (mul_le_of_le_one_right (by simp) r)
  have b := neg_le_of_abs_le ((abs_pair_le (average D w s m) _).trans (mul_le_of_le_one_right (by simp) r))
  rw [integral_rampPairing_step h] at a
  rw [pair_ind] at b
  rw [mul_right_comm, ← div_le_iff₀ h.pos]; linarith [h.norm_le]

theorem d2_le (k : IsMarks D m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w :=
  (d2_average_le h k).trans (integral_mono_of_nonneg (.of_forall (by simp)) ((h.marks.map₂ k d2).integrable id) (.of_forall fun _ => rampDist_le_l2Dist ..))

theorem d2_le_of_le (k : IsMarks D m') (l : ∀ᵐ ω ∂loads D w, d2 (m ω) (m' ω) ≤ C) : d2 (average D w s m) (average D w s m') ≤ w.degree * C :=
  (h.d2_le k).trans (h.integral_le (by simp) l)

theorem congr (k : IsMarks D m') (e : ∀ᵐ ω ∂loads D w, m ω = m' ω) : average D w s m = average D w s m' :=
  d2_eq_zero.1 (le_antisymm (by simpa using h.d2_le_of_le (C := 0) k (e.mono fun _ e => by simp [e])) (by simp))

theorem unit_loads (l : w.support ⊆ S) : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) ∧
    s • average D w s m = average D (.indicator S fun _ _ => 1) 1 fun ω => (s * w ω.1) • m ω := by
  classical
  have k : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) :=
    ⟨fun p => by by_cases m : p ∈ S <;> simp [m], one_pos, (IsMarks.of_prime (s * w ·)).map₂ h.marks _⟩
  refine ⟨k, (average_congr h k fun p => .of_forall fun v => ?_).trans (Flag.one_smul _)⟩
  by_cases m : p ∈ S
  · simp [m]
  · simp [m, Finsupp.notMem_support_iff.1 fun k => m (l k)]

omit h [Averages L] in
theorem integral_unit {f : PrimePlace L → ℝ} (i : IsMarks D f) : ∫ ω, f ω ∂loads D (.indicator S fun _ _ => 1) = ∑ p ∈ S, ∫ v, f (p, v) ∂placesOver D p := by
  classical
  rw [integral_loads (fun p => by by_cases m : p ∈ S <;> simp [m]) (Finsupp.support_indicator_subset ..) (f := f) (i.integrable id)]
  exact Finset.sum_congr rfl fun p m => by simp [m]

theorem d2_smul_le_sum (k : Avg D w' s' m') (l : w.support ⊆ S) (l' : w'.support ⊆ S) : d2 (s • average D w s m) (s' • average D w' s' m') ≤
    ∑ p ∈ S, ∫ v, d2 ((s * w p) • m (p, v)) ((s' * w' p) • m' (p, v)) ∂placesOver D p := by
  obtain ⟨a, e⟩ := h.unit_loads l
  obtain ⟨b, f⟩ := k.unit_loads l'
  rw [e, f]; exact (a.d2_le b.marks).trans_eq (integral_unit (a.marks.map₂ b.marks d2))

theorem le_shift (k : IsMarks D m') {c : PrimePlace L → ℝ} (i : Integrable c (loads D w)) (l : ∀ᵐ ω ∂loads D w, m ω ≤ (m' ω).shift (c ω)) :
    average D w s m ≤ (average D w s m').shift (∫ ω, c ω ∂loads D w) :=
  excess_nonpos_iff.1 ((excess_average_le h k i).trans (integral_nonpos_of_ae (l.mono fun _ => excess_nonpos_iff.2)))

theorem smul_le_shift (k : Avg D w' s' m') (l : w.support ⊆ S) (l' : w'.support ⊆ S) {c : Nat.Primes → ℝ}
    (e : ∀ p ∈ S, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) ≤ ((s' * w' p) • m' (p, v)).shift (c p)) :
    s • average D w s m ≤ (s' • average D w' s' m').shift (∑ p ∈ S, c p) := by
  obtain ⟨a, g⟩ := h.unit_loads l
  obtain ⟨b, f⟩ := k.unit_loads l'
  simpa [g, f, integral_unit (IsMarks.of_prime c)] using a.le_shift b.marks ((IsMarks.of_prime c).integrable id)
    (ae_loads.2 fun p n => e p (Finsupp.support_indicator_subset _ _ (Finsupp.mem_support_iff.2 n.ne')))

theorem energy_rise (k : IsMarks D m') : 2 * ((∫ ω, response ω.2 (markOrder D w s ω) (m' ω) (average D w s m) ∂loads D w) -
    ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (average D w s m) ∂loads D w) + d2 (average D w s m') (average D w s m) ^ 2 ≤
      ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 := by
  linarith [integral_rampPairing_average h, integral_rampPairing_le (h.of_marks k) (height_average_ne_top h), d2_sq (average D w s m') (average D w s m)]

theorem const_neutral (n : y.In (Neutral ·)) : average D w s (fun _ => y) = w.degree • y := by
  have k := h.of_marks (.const y)
  have a := k.le_pair n (.of_forall fun _ => (pair_self y).ge)
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) (k.norm_le.trans (h.integral_le (by simp) (.of_forall fun _ => le_rfl))) 2
  refine eq_of_le_pair ?_
  rw [pair_smul_right _ _ h.degree_nonneg, Flag.norm_smul _ h.degree_nonneg]; nlinarith [h.degree_nonneg]

theorem const_const (c : ℝ) : average D w s (fun _ => const c) = const (w.degree * c) := by
  rw [h.const_neutral ((isLat_class Neutral).const c), smul_eq _ h.degree_nonneg, const_comp]

theorem zero : average D w s (fun _ => 0) = 0 := by simpa using h.const_const 0

theorem average_lawSupportedIn (l : ∀ᵐ ω ∂loads D w, (m ω).LawSupportedIn (Icc a b)) : (average D w s m).LawSupportedIn (Icc (w.degree * a) (w.degree * b)) := by
  have e (y : L.SubspaceFlag) (a b) : y.LawSupportedIn (Icc a b) ↔ const a ≤ y ∧ y ≤ const b := by
    simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
    refine and_congr ⟨fun h t => ?_, fun h => by simpa using h a⟩ (forall_congr' fun t => by split_ifs with k <;> simp [← not_le, k])
    split_ifs with k; exacts [h ▸ y.step_le k, bot_le]
  simp only [e, ← h.const_const] at l ⊢
  exact ⟨by simpa using (h.of_marks (.const (const a))).le_shift h.marks (integrable_const 0) (l.mono fun _ l => by simpa using l.1),
    by simpa using h.le_shift (.const (const b)) (integrable_const 0) (l.mono fun _ l => by simpa using l.2)⟩

theorem lintegral_le {φ} (c : IsYoung φ) (e : w.degree ≤ 1) {B} (l : ∀ᵐ ω ∂loads D w, ∫⁻ x, .ofReal (φ x) ∂(m ω).law ≤ B) :
    ∫⁻ x, .ofReal (φ x) ∂(average D w s m).law ≤ B := by
  have := convex_cost_average_le h (.const 0) c e
  simp only [h.zero, cost_differenceMean_zero _ c.continuous.measurable] at this
  refine (this.trans (lintegral_mono_ae l)).trans ?_
  rw [lintegral_const, loads_univ h.nonneg]; exact mul_le_of_le_one_right' (by simpa)

theorem d2_const_le (e : w.degree = 1) (f : y.height ≠ ∞) : d2 (average D w s fun _ => y) y ≤ √(2 * y.height.toReal / s) := by
  have k := h.of_marks (.const y)
  have a := integral_rampPairing_le k f
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) k.norm_le 2
  simp only [response_self_eq_norm_sq, integral_const, loads_real_univ h.nonneg, e, one_smul] at a b
  exact Real.le_sqrt_of_sq_le (by rw [d2_sq, mul_div_assoc]; linarith)

theorem d2_le_integral (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    d2 y z ≤ (∫ ω, rampDist ω.2 (markOrder D w s ω) y z ∂loads D w) + √(2 * y.height.toReal / s) + √(2 * z.height.toReal / s) := by
  linarith [h.d2_const_le e f, h.d2_const_le e g, d2_average_le (h.of_marks (.const y)) (.const z), d2_comm y (average D w s fun _ => y),
    d2_triangle y (average D w s fun _ => y) z, d2_triangle (average D w s fun _ => y) (average D w s fun _ => z) z]

theorem integral_le_pair (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    ∫ ω, response ω.2 (markOrder D w s ω) y z ∂loads D w ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / s) + z.height.toReal / s := by
  linarith [mul_le_mul_of_nonneg_right (h.d2_const_le e f) z.norm_nonneg, integral_rampPairing_le (h.of_marks (.const y)) g,
    le_of_abs_le (abs_pair_sub_le (average D w s fun _ => y) y z)]

theorem integral_neutral_le (n : y.In (Neutral ·)) (g : z.height ≠ ∞) :
    ∫ ω, response ω.2 (markOrder D w s ω) y z ∂loads D w ≤ w.degree * pair y z + z.height.toReal / s := by
  simpa only [h.const_neutral n, pair_smul_left _ _ h.degree_nonneg] using integral_rampPairing_le (h.of_marks (.const y)) g

theorem d2_add_smul_le (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) {c : PrimePlace L → ℝ} (i : IsMarks D c) (p : ∀ ω, 0 ≤ c ω)
    {ε : ℝ} (e : ∫ ω, c ω ∂loads D w = ε) :
    d2 (average D w s fun ω => m ω + c ω • R) (average D w s m + ε • R) ≤ √(2 * ε * pair (average D w s m) R) := by
  have k := h.marks.map₂ i fun y c => y + c • R
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) ((h.of_marks k).d2_le h.marks) 2
  have b := (integral_mono_ae (i.integrable (· * ‖R‖ ^ 2)) (k.integrable (pair · R)) (l.mono fun ω l => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]; linarith) (le_pair_add_left (m ω) (c ω • R) R))).trans ((h.of_marks k).integral_pair_le n)
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans ?_)
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem d2_add_le (e : w.degree = 1) (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) :
    d2 (average D w s fun ω => m ω + R) (average D w s m + R) ≤ √(2 * pair (average D w s m) R) := by
  simpa using h.d2_add_smul_le n l (.const 1) (by simp) (ε := 1) (by simp [loads_real_univ h.nonneg, e])

theorem unmarked_le_load (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) (u : w p = 0) {Δ ε : ℝ} (d : 0 < Δ) (e : 0 < ε) :
    ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      pair (average D w s m) R + √(2 * ε * pair (average D w s m) R) / ε * ‖average D w s m‖ + ε * s / Δ / 2 * ‖R‖ ^ 2 := by
  classical
  have o := Finsupp.single_nonneg (i := p).2 e.le
  have k : Avg D (w + .single p ε) s fun ω => if ω.1 = p then 0 else m ω :=
    ⟨fun q => add_nonneg (h.nonneg q) (o q), h.pos, (IsMarks.of_prime id).map₂ h.marks fun q y => if q = p then 0 else y⟩
  have same : average D (w + .single p ε) s (fun ω => if ω.1 = p then 0 else m ω) = average D w s m := by
    have := congrArg (s⁻¹ • ·) (average_congr k h fun q => .of_forall fun v => by by_cases x : q = p <;> simp [x, u])
    simpa [Flag.smul_smul _ (inv_nonneg.2 h.pos.le) h.pos.le, h.pos.ne'] using this
  have split {f g : PrimePlace L → ℝ} (i : Integrable f (loads D (w + .single p ε))) (x : ∀ ω, ω.1 ≠ p → f ω = g ω) :
      ∫ ω, f ω ∂loads D (w + .single p ε) = ∫ ω, g ω ∂loads D w + ε * ∫ v, f (p, v) ∂placesOver D p := by
    rw [loads_add h.nonneg o] at i ⊢
    rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure, integral_loads_single e.le,
      integral_congr_ae (ae_loads.2 fun q n => .of_forall fun v => x _ fun (y : q = p) => n.ne' (y ▸ u))]
  have i : IsMarks D fun ω => if ω.1 = p then (1 : ℝ) else 0 := .of_prime fun q => if q = p then 1 else 0
  have a := k.d2_add_smul_le n (ae_loads.2 fun q n => by
    by_cases x : q = p
    · simp [x]
    · simpa [x] using ae_loads.1 l q (by simpa [x] using n)) i (fun _ => by positivity) (ε := ε)
    (by simpa using split (g := 0) (i.integrable id) (by simp))
  have k' := k.of_marks (k.marks.map₂ i fun y c => y + c • R)
  have b := integral_rampPairing_le k' (height_average_ne_top h)
  rw [split (g := fun ω => response ω.2 (markOrder D w s ω) (m ω) (average D w s m)) (k'.integrable _) (fun ω x => by simp [markOrder, x]),
    integral_rampPairing_average h] at b
  rw [same] at a
  generalize average D (w + .single p ε) s _ = Y' at a b
  generalize average D w s m = Y at a b ⊢
  have c := (le_of_abs_le (abs_pair_sub_le Y' (Y + ε • R) Y)).trans (mul_le_mul_of_nonneg_right a Y.norm_nonneg)
  rw [pair_add_self, pair_smul_right _ _ e.le] at c
  have j (c : ℝ) (y z : L.SubspaceFlag) : Integrable (fun v => response v (c * D.ord p v) y z) (placesOver D p) :=
    .of_bound (measurable_id.response ((measurable_order _).const_mul c)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)
  have x := integral_mono_ae (j Δ Y R) ((j (s * ε) R Y).add (integrable_const (ε * s / Δ / 2 * ‖R‖ ^ 2))) <| (ae_ord_pos D p).mono fun v q =>
    (rampPairing_exchange v Y R (mul_pos d q) (div_pos (mul_pos e h.pos) d)).trans_eq (by simp only [Pi.add_apply]; congr 2; field_simp)
  rw [integral_add' (j ..) (integrable_const _), integral_const] at x
  simp only [markOrder, Finsupp.add_apply, u, Finsupp.single_eq_same, zero_add, ite_true, Flag.one_smul] at b
  refine x.trans (add_le_add (le_of_mul_le_mul_left ?_ e) (by simp))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ e.ne']; linarith

theorem unmarked_le (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) (u : w p = 0) {Δ η : ℝ} (d : 0 < Δ)
    (e : pair (average D w s m) R ≤ η) : ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by
  have c : Continuous fun η => η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by fun_prop
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi η)) (eventually_nhdsWithin_of_forall fun t (k : η < t) => ?_)
  have q : 0 < t := by linarith [h.le_pair n l]
  have e := e.trans k.le
  refine (h.unmarked_le_load n l u d (Real.sqrt_pos.2 q)).trans (add_le_add (add_le_add e (mul_le_mul_of_nonneg_right ?_ (by simp))) ?_)
  · rw [div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt q.le, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_pos.2 q]
  · have : 0 ≤ √t * ‖R‖ ^ 2 * (s / Δ) := by have := h.pos; positivity
    exact le_of_eq_of_le (by ring) (half_le_self this)

end Avg

variable (D p) {Δ : ℝ} (d : 0 < Δ) (f : y.height ≠ ∞) (g : z.height ≠ ∞)
include d f g

theorem d2_le_integral_rampDist :
    d2 y z ≤ (∫ v, rampDist v (Δ * D.ord p v) y z ∂placesOver D p) + √(2 * y.height.toReal / Δ) + √(2 * z.height.toReal / Δ) := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).d2_le_integral (by simp) f g

theorem integral_rampPairing_le_pair :
    ∫ v, response v (Δ * D.ord p v) y z ∂placesOver D p ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / Δ) + z.height.toReal / Δ := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).integral_le_pair (by simp) f g

end GaussianFoundations.Motives
