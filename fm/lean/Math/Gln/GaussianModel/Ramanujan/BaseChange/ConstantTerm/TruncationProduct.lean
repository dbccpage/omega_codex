import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.UnitMinorTruncation
import Gln.GaussianModel.Foundations.Hecke.LFunctions.EulerProduct
import Gln.GaussianModel.Foundations.Ideles.BoxRadius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {e : E} {F φ : GA (a + b) E → ℂ} {K : Set (Adele E)} {s X : ℝ}

@[fun_prop] theorem measurable_const' (m : Measurable φ) : Measurable (const φ) :=
  (StronglyMeasurable.integral_prod_right' (ν := cell E _) (f := fun q : _ × Rad a b E => φ (radical q.2 * q.1)) (m.comp (by fun_prop)).stronglyMeasurable).measurable

theorem measurable_res (m : Measurable φ) : Measurable (res (const φ)) := .mul (by fun_prop) ((measurable_const' m).comp measurable_levi)

def Confined (K : Set (Adele E)) (F : GA (a + b) E → ℂ) : Prop := ∀ g, F g ≠ 0 → minor g ∈ K

theorem Confined.times (k : Confined K F) (χ) : Confined K (times χ F) := fun g ne => k g (right_ne_zero_of_mul ne)

theorem Confined.mem (k : Confined K F) {m : Levi a b E} (ne : res (along F) m ≠ 0) : m.1.1.det ∈ K := by
  obtain ⟨x, ne⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul ne)
  simpa using k _ ne

theorem exists_low (c : IsCompact K) (ne : e ≠ 0) : ∃ B, ∀ F : GA (a + b) E → ℂ, IsSeed e F → Confined K F → ∀ m, term F m ≠ 0 → B ≤ detPos m.1 := by
  obtain ⟨B, l⟩ := exists_inorm_le c
  refine ⟨-B.log, fun F s k m z => ?_⟩
  rw [term, res_const s ne] at z
  obtain ⟨c, z⟩ : ∃ c, res (along F) (rep c * m) ≠ 0 := by contrapose! z; simp only [double, z, tsum_zero]
  have : -B.log ≤ detPos (rep c * m).1 := neg_le_neg (Real.log_le_log (inorm_pos _) (l _ (k.mem z)))
  simpa [rep, -map_inv] using this

theorem mass_lt_top (c : IsCompact K) (ne : e ≠ 0) (h : IsSeed e F) (k : Confined K F) : mass s X (term F) < ⊤ := by
  obtain ⟨⟨B, low⟩, ⟨T, t⟩, C, l⟩ := exists_low (a := a) (b := b) c ne, h.support_series_subset_slab, h.series_bounded
  let R := |B| + |X| + |T|
  obtain ⟨A, le⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).bddAbove_image (f := fun t => (-s * t.1).exp * ((-((a * t.2 - b * t.1) / 2)).exp * C)) (by fun_prop)
  refine (eLpNorm_mono (measurable_weighted (measurable_res h.measurable_series)).aestronglyMeasurable fun m => ?_).trans_lt
    (memLp_indicator_const (s := boundedDeterminantSet₂ a E R ×ˢ boundedDeterminantSet₂ b E R) 2 (isClosed_boundedDeterminantSet₂.measurableSet.prod isClosed_boundedDeterminantSet₂.measurableSet) A
      (.inr (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (vol_slab_lt_top _).ne (vol_slab_lt_top _).ne))).eLpNorm_lt_top
  by_cases z : weight s X (detPos m.1) * res (const (series F)) m = 0
  · simp [z]
  have p : detPos m.1 ≤ X := by_contra fun h => z (by simp [weight, h])
  have q := low F h k m (right_ne_zero_of_mul z)
  obtain ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul z))
  have r : |detPos m.1 + detPos m.2| ≤ T := by simpa [detPos] using mem_boundedDeterminantSet_iff.1 (t z)
  have mem : |detPos m.1| ≤ R ∧ |detPos m.2| ≤ R := by simp only [R]; clear * - p q r; grind
  rw [Set.indicator_of_mem (by exact mem)]
  refine .trans ?_ ((le ⟨(detPos m.1, detPos m.2), by simpa using mem, rfl⟩).trans (le_abs_self _))
  grw [norm_mul, norm_weight_le, res, norm_mul, const, norm_integral_le_of_norm_le_const (C := C) (.of_forall fun _ => enorm_le_coe.1 (l _))]
  simp [-Complex.ofReal_exp, rho]

theorem mass_close {Y Y' : Levi a b E → ℂ} {ε : ℝ} (p : 0 ≤ ε) (q : ε ≤ 1 / 2) (fin : mass s X Y' < ⊤) (l : mass s X (Y - Y') ≤ .ofReal ε * mass s X Y') :
    mass s X Y ≤ .ofReal (2 * ε).exp * mass s X Y' ∧ mass s X Y' ≤ .ofReal (2 * ε).exp * mass s X Y := by
  have u : mass s X Y ≤ mass s X Y' + .ofReal ε * mass s X Y' := by grw [← l, ← mass_add, add_sub_cancel]
  have v : mass s X Y' ≤ mass s X Y + .ofReal ε * mass s X Y' := by
    grw [← l, ← show mass s X ((-1 : ℂ) • (Y - Y')) = mass s X (Y - Y') by rw [mass_smul]; simp, ← mass_add]; simp
  lift mass s X Y' to ℝ≥0 using fin.ne with y
  lift mass s X Y to ℝ≥0 using ne_top_of_le_ne_top (by finiteness) u with x
  grw [← Real.add_one_le_exp]
  lift ε to ℝ≥0 using p
  rw [show (2 * ε + 1 : ℝ) = (2 * ε + 1 : ℝ≥0) from rfl, ENNReal.ofReal_coe_nnreal] at *
  replace u : (x : ℝ) ≤ y + ε * y := mod_cast u
  replace v : (y : ℝ) ≤ x + ε * y := mod_cast v
  exact_mod_cast show (x : ℝ) ≤ (2 * ε + 1) * y ∧ (y : ℝ) ≤ (2 * ε + 1) * x by
    have := mul_nonneg ε.coe_nonneg y.coe_nonneg
    constructor <;> nlinarith [ε.coe_nonneg]

theorem exists_cut (pa : 0 < a) (pb : 0 < b) (t : ∀ p : Place E, Tempered a p) (t' : ∀ p : Place E, Tempered b p) (ne : e ≠ 0) :
    ∃ G ∈ (cofinite : Filter (Place E)), ∀ s > 0, ∃ C : ℝ≥0, ∀ (T : Finset (Place E)) (F : GA (a + b) E → ℂ) K X, IsSeed e F → IsCompact K → Confined K F →
      (∀ p ∈ T, p ∈ G ∧ Basic p F) →
      mass s X (term F) ≤ C * mass s X (term (times (units T) F)) ∧ mass s X (term (times (units T) F)) ≤ C * mass s X (term F) := by
  classical
  obtain ⟨C, pos, H⟩ := one_prime a b E pa pb
  refine ⟨_, (eventually_selfDual ne).and (finite_pnorm_le E (2 * C)).eventually_cofinite_notMem, fun s ps => ?_⟩
  let ε (p : Place E) := C * ((pnorm p : ℝ) ^ (1 + s))⁻¹
  have sum : Summable ε := ((GaussianFoundations.Statement.Hecke.summable_ideals (K := E) (lt_add_of_pos_right 1 ps)).comp_injective fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext).mul_left C
  refine ⟨(2 * ∑' p, ε p).exp.toNNReal, fun T F K X h c k good => ?_⟩
  grw [ENNReal.ofNNReal_toNNReal, ← sum.sum_le_tsum T fun _ _ => by positivity]
  induction T using Finset.induction with
  | empty => simp [show times (units ∅) F = F by ext; simp [times, units]]
  | insert p T new ih =>
    obtain ⟨⟨⟨dual, large⟩, basic⟩, good⟩ := (Finset.forall_mem_insert ..).1 good
    have q := one_lt_pnorm' p
    obtain ⟨u, v⟩ := mass_close (ε := ε p) (by positivity) (by
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith [(not_le (b := 2 * C)).1 large, Real.self_le_rpow_of_one_le q.le (le_add_of_nonneg_right ps.le)])
      (mass_lt_top c ne (seed_units (seed_units h T) {p}) ((k.times _).times _)) (H p e _ s X (t p) (t' p) ne dual (seed_units h T) (basic.units new) ps.le)
    have : times (units {p}) (times (units T) F) = times (units (insert p T)) F := by ext; simp [times, units, ← ite_and, and_comm]
    rw [this] at u v
    rw [Finset.sum_insert new, mul_add, add_comm (2 * ε p), Real.exp_add, ENNReal.ofReal_mul (by positivity), mul_assoc, mul_assoc]
    exact ⟨by grw [← u]; exact (ih good).1, by grw [mul_left_comm, ← (ih good).2]; exact v⟩

end RamanujanBound.Change.Constant
