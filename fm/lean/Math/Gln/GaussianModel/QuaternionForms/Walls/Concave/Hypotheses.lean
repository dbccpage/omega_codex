import Gln.GaussianModel.QuaternionForms.Walls.Concave.Radon
import Gln.GaussianModel.QuaternionForms.Walls.Concave.Minima

noncomputable section
namespace QuaternionForms.Walls.Concave
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] {H : Set (X → ℝ≥0∞)}

structure Setup (H : Set (X → ℝ≥0∞)) (ι : Type) where
  Pot : (X → ℝ) → Prop
  Proper : ι → (X → ℝ) → Prop
  θ : ι → X → ℝ
  nonneg {u} : Pot u → ∀ x, 0 ≤ u x
  bounded {u} : Pot u → ∃ C : ℝ≥0, ∀ x, u x ≤ C
  measurable {u} : Pot u → Measurable u
  potential_of_isMin {u} : IsMin H u → Pot u
  potential_add {u w} : Pot u → Pot w → Pot fun x => u x + w x
  potential_min {u w} : Pot u → Pot w → Pot fun x => min (u x) (w x)
  dense {φ : X → ℝ} {K} : Continuous φ → IsCompact K → ∀ ε > 0, ∃ f g, Pot f ∧ Pot g ∧ ∀ x ∈ K, |φ x - (f x - g x)| ≤ ε
  continuous (i) : Continuous (θ i)
  pos (i x) : 0 < θ i x
  pot {i ψ} : Proper i ψ → Pot ψ
  proper_depth (i) : Proper i (θ i)
  proper_add {i ψ χ} : Proper i ψ → Proper i χ → Proper i (ψ + χ)
  proper_smul {i ψ} {r : ℝ≥0} : Proper i ψ → 0 < r → Proper i ((r : ℝ) • ψ)
  proper_min {i ψ u} : Proper i ψ → Pot u → Proper i fun x => min (ψ x) (1 + u x)

namespace Setup
variable (S : Setup H ι) (i : ι)

inductive ProperMinimum : (X → ℝ) → Prop
  | depth {n : ℝ≥0} : 0 < n → ProperMinimum ((n : ℝ) • S.θ i)
  | add {ψ χ} : ProperMinimum ψ → ProperMinimum χ → ProperMinimum (ψ + χ)
  | min {ψ u} : ProperMinimum ψ → IsMin H u → ProperMinimum fun x => min (ψ x) (1 + u x)

structure IsSlot (m : (X → ℝ) → Measure X) : Prop where
  finite (ψ) : IsFiniteMeasure (m ψ)
  inner (ψ) : (m ψ).InnerRegular
  add {ψ χ} : S.Proper i ψ → S.Proper i χ → m (ψ + χ) = m ψ + m χ
  smul {ψ} {r : ℝ≥0} : S.Proper i ψ → 0 < r → m ((r : ℝ) • ψ) = r • m ψ
  comm {ψ χ} : S.Proper i ψ → S.Proper i χ → ∫ x, ψ x ∂m χ = ∫ x, χ x ∂m ψ
  wall {ψ h} (R : ℝ≥0) : S.ProperMinimum i ψ → h ∈ H → m (fun x => min (ψ x) (1 + tr h R x)) {x | ContinuousAt h x ∧ h x < R ∧ 1 + tr h R x < ψ x} = 0

structure IsZeros [DecidableEq ι] (z : (ι → X → ℝ) → Measure X) : Prop where
  finite (ψ) : IsFiniteMeasure (z ψ)
  slot {ψ : ι → X → ℝ} : (∀ j, S.Proper j (ψ j)) → ∀ i, S.IsSlot i fun w => z (update ψ i w)

structure Pair (L : Set X) (A A' : X → ℝ) : Prop where
  left : S.Proper i A
  right : S.Proper i A'
  eq : ∀ x ∉ L, A x = A' x

variable {K L : Set X} {u w φ : X → ℝ}

theorem integrable {μ : Measure X} [IsFiniteMeasure μ] (p : S.Pot u) : Integrable u μ :=
  let ⟨C, h⟩ := S.bounded p
  .of_bound (S.measurable p).aestronglyMeasurable C (.of_forall fun x => (abs_of_nonneg (S.nonneg p x)).trans_le (h x))

theorem exists_steep (k : IsCompact K) (p : S.Pot u) : ∃ n > (0 : ℝ≥0), ∀ x ∈ K, 1 + u x < n * S.θ i x := by
  obtain ⟨C, h⟩ := S.bounded p
  obtain ⟨c, q, l⟩ := k.exists_forall_le' (S.continuous i).continuousOn fun x _ => S.pos i x
  lift c to ℝ≥0 using q.le
  refine ⟨(2 + C) / c, div_pos (by positivity) q, fun x m => ?_⟩
  grw [← l x m, h x]
  simp [q.ne']

theorem exists_proper (k : IsCompact K) (p : S.Pot u) : ∃ ψ, S.Proper i ψ ∧ (IsMin H u → S.ProperMinimum i ψ) ∧ ∀ x ∈ K, ψ x = 1 + u x :=
  let ⟨_, q, l⟩ := S.exists_steep i k p
  ⟨_, S.proper_min (S.proper_smul (S.proper_depth i) q) p, .min (.depth q), fun x m => min_eq_right (l x m).le⟩

theorem exists_pair (k : IsCompact K) (s : L ⊆ K) (p : S.Pot u) (q : S.Pot w) (e : ∀ x ∉ L, u x = w x) : ∃ A A', S.Pair i L A A' ∧
    (IsMin H u → IsMin H w → S.ProperMinimum i A ∧ S.ProperMinimum i A') ∧ (∀ x ∈ K, A x = 1 + u x ∧ A' x = 1 + w x) ∧ ∀ x, A x - A' x = u x - w x := by
  obtain ⟨n, a, l⟩ := S.exists_steep i k (S.potential_add p q)
  have b := S.proper_smul (S.proper_depth i) a
  have := S.nonneg p
  have := S.nonneg q
  refine ⟨_, _, ⟨S.proper_min b p, S.proper_min b q, by grind⟩, fun p q => ⟨.min (.depth a) p, .min (.depth a) q⟩, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨by grind, fun x => ?_⟩
  by_cases m : x ∈ L
  · grind
  · simp [e x m]

variable [BorelSpace X] [T2Space X] [LocallyCompactSpace X] [IsCone H]

theorem exists_properMinimum_pair_measure_le_integral (k : IsCompact K) (l : IsCompact L) (s : K ⊆ inside H L) : ∃ A A', S.Pair i L A A' ∧ S.ProperMinimum i A ∧ S.ProperMinimum i A' ∧
    ∀ (μ : Measure X) [IsFiniteMeasure μ], μ.real K ≤ ∫ x, A x - A' x ∂μ := by
  obtain ⟨a, b, p, q, n, e, o⟩ := Concave.exists_isMin_pair_separating (fun _ p => S.bounded (S.potential_of_isMin p)) k s 1
  obtain ⟨A, A', P, m, -, h⟩ := S.exists_pair i l le_rfl (S.potential_of_isMin p) (S.potential_of_isMin q) e
  refine ⟨A, A', P, (m p q).1, (m p q).2, fun μ _ => real_le_integral ((S.integrable (S.pot P.1)).sub (S.integrable (S.pot P.2))) ?_ ?_⟩
  · simpa only [h, sub_nonneg]
  · simpa only [h, le_sub_iff_add_le']

theorem exists_near (c : IsCompactlySupportedIn (inside H L) φ) (l : IsCompact L) {ε} (p : 0 < ε) : ∃ A A', S.Pair i L A A' ∧
    ∀ (μ : Measure X) [IsFiniteMeasure μ], |∫ x, φ x ∂μ - ∫ x, A x - A' x ∂μ| ≤ ε * μ.real L := by
  obtain ⟨C, B⟩ := c.1.bounded_above_of_compact_support c.2
  obtain ⟨a, b, ha, hb, n, e, o⟩ := Concave.exists_isMin_pair_separating (fun _ p => S.bounded (S.potential_of_isMin p)) c.2 c.3 C.toNNReal
  obtain ⟨f, g, hf, hg, d⟩ := S.dense c.1 l ε p
  have t {f g} (p : S.Pot f) (q : S.Pot g) := S.potential_min (S.potential_add p (S.potential_of_isMin hb)) (S.potential_add q (S.potential_of_isMin ha))
  obtain ⟨A, A', P, -, -, h⟩ := S.exists_pair i l le_rfl (t hf hg) (t hg hf) fun x m => by simp only [e x m, min_comm]
  refine ⟨A, A', P, fun μ _ => ?_⟩
  rw [← integral_sub c.integrable (g := fun x => A x - A' x) ((S.integrable (S.pot P.1)).sub (S.integrable (S.pot P.2))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) fun x m => by simp [P.eq x m, (c.mono inside_subset).zero m]]
  refine norm_setIntegral_le_of_norm_le_const (E := ℝ) (measure_lt_top ..) fun x m => ?_
  have : |φ x| ≤ a x - b x := by
    by_cases m : x ∈ tsupport φ
    · linarith [show |φ x| ≤ C from B x, o x m, C.le_coe_toNNReal]
    · simpa [image_eq_zero_of_notMem_tsupport m] using n x
  have d := d x m
  rw [h, Real.norm_eq_abs]
  clear * - this d
  grind

end Setup
end QuaternionForms.Walls.Concave
