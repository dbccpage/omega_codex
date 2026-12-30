import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Invariance
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.TestFunction
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.HeckeOperators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

namespace Compare

theorem slow_of_slabs [NeZero n] (t : Tempered n v) {a : E} (ne : a ≠ 0) {Θ κ : GA n E → ℂ} (c : Continuous Θ) (left : ∀ γ g, Θ (global γ * g) = Θ g)
    (u : IsUnramified v Θ) (near : ∀ T p : ℝ, 1 ≤ p → p < 2 → ∫⁻ g in boundedDeterminantSet₂ n E T, ‖Θ g‖ₑ ^ p ∂vol n E < ⊤) (c' : Continuous κ) (k : HasCompactSupport κ)
    {m : ℕ} {h : Hecke n} (s : Small (n * m) h) : Slow fun k => ‖∫ g, κ g * whittaker a (hecke v (h ^ k) (m * k) Θ) g ∂.haar‖ₑ := by
  obtain ⟨T, sub⟩ := exists_subset_slab_of_isCompact₂ k
  obtain ⟨χ, one, -, k', le⟩ := exists_continuous_one_zero_of_isCompact (isCompact_closedBall (0 : ℝ) T) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨T', sub'⟩ := k'.isCompact.isBounded.subset_closedBall 0
  have := t.slow ne (Θ := fun g => χ (detPos g) * Θ g) (by fun_prop) (by simp [left]) (fun x m g => ?_) (fun p l lt => ?_) c' k s
  · refine (congrArg Slow (funext fun k => congrArg _ (congrArg _ (funext fun g => ?_)))).mp this
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg (MeasureTheory.integral _) (funext fun y => congrArg (· * _) ?_))
    obtain ⟨r, w, e, l⟩ := exists_sum (h ^ k) (m * k) (v.adicCompletionIntegers E) (Loc v)
    simp only [hecke, e]
    refine Finset.sum_congr rfl fun x i => ?_
    rw [detPos_mul, detPos_mul, Spectral.detPos_matrixAt ((l _ (s.pow k).1 x i).trans (by push_cast; ring)), show detPos (upper y) = 0 by simp [detPos]]
    simp [one (x := detPos g) (mem_closedBall_zero_iff.2 (sub (subset_closure z)))]
  · simp [u x m, Spectral.detPos_matrixAt (k := x) (by rw [Lat.smul_std_eq.2 m, Lat.level_std])]
  refine lt_of_le_of_lt ?_ (near T' p l lt)
  rw [← lintegral_indicator isClosed_boundedDeterminantSet₂.measurableSet]
  refine lintegral_mono fun g => ?_
  by_cases z : χ (detPos g) = 0
  · simp [z, zero_lt_one.trans_le l]
  rw [Set.indicator_of_mem (show g ∈ boundedDeterminantSet₂ n E T' from mem_closedBall_zero_iff.1 (sub' (subset_closure z))), enorm_mul]
  refine ENNReal.rpow_le_rpow (mul_le_of_le_one_left' ?_) (zero_le_one.trans l)
  rw [← ofReal_norm, Complex.norm_of_nonneg (le _).1, ENNReal.ofReal_le_one]; exact (le _).2

theorem exists_average {α : Type} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α] {s : GA n E → α} (c : Continuous s) {P : α → Prop}
    {K : ℕ → α → ℂ} {W : ℕ → GA n E → ℂ} (z : ℂ) (p : ∀ᶠ g in 𝓝 1, P (s g)) (e : ∀ᶠ g in 𝓝 1, ∀ k, K k (s g) = z * W k g)
    (w : ∀ κ : GA n E → ℂ, Continuous κ → HasCompactSupport κ → Slow fun k => ‖∫ g, κ g * W k g ∂.haar‖ₑ) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, P x) ∧ Slow fun k => ‖∫ x, K k x ∂ν‖ₑ := by
  obtain ⟨C, m, sub, k⟩ := local_compact_nhds (p.and e)
  obtain ⟨κ, b⟩ := Bounded.exists_bump m
  have me := b.continuous.measurable.ennreal_ofReal
  let μ := Measure.haar.withDensity fun g => .ofReal (κ g)
  have : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (b.continuous.integrable_of_hasCompactSupport b.compact)
      (ae_of_all _ b.nonneg), b.mass, ENNReal.ofReal_one]⟩
  refine ⟨μ.map s, inferInstance, ?_, fun r l => ?_⟩
  · exact ((ae_map_iff c.aemeasurable (k.image c).measurableSet).2 ((ae_withDensity_iff me).2
      (ae_of_all _ fun g z => ⟨g, b.mem g fun e => by simp [e] at z, rfl⟩))).mono fun _ ⟨g, m, e⟩ => e ▸ (sub m).1
  obtain ⟨B, le⟩ := w (κ ·) (Complex.continuous_ofReal.comp b.continuous) (b.compact.comp_left Complex.ofReal_zero) r l
  refine ⟨‖z‖₊ * B, fun k => ?_⟩
  by_cases a : AEStronglyMeasurable (K k) (μ.map s)
  swap; · simp [integral_non_aestronglyMeasurable a]
  rw [ENNReal.coe_mul, mul_assoc]
  refine le_of_eq_of_le ((congrArg _ ?_).trans (enorm_mul z _)) (mul_le_mul_right (le k) _)
  rw [integral_map c.aemeasurable a, integral_withDensity_eq_integral_toReal_smul me (by simp), ← integral_const_mul]
  refine congrArg _ (funext fun g => ?_)
  by_cases h : κ g = 0
  · simp [h]
  rw [ENNReal.toReal_ofReal (b.nonneg g), (sub (b.mem g h)).2, Complex.real_smul, mul_left_comm]

theorem constant_factor {S : Finset (Place E)} (T : Twist S) : IsLocallyConstant fun t : Fin n → (Loc T.u)ˣ => T.char (atFin T.u (minors t)) := by
  refine IsLocallyConstant.comp_continuous (g := fun x => T.char (atFin T.u x)) ((IsLocallyConstant.iff_exists_open _).2 fun x => ?_) (by unfold minors; fun_prop)
  refine ⟨{y | ‖(x⁻¹ * y).1 - 1‖ < 1}, isOpen_lt (by fun_prop) continuous_const, by simp, fun y l => ?_⟩
  rw [← mul_inv_cancel_left x y, map_mul, map_mul, T.tame _ l, mul_one]

end Compare
open Compare

theorem slowKuznetsov [NeZero n] (t : ∀ (L : Type) [Field L] [NumberField L] (w : Place L), ¬w.asIdeal.absNorm.Prime → Tempered n w) :
    SlowKuznetsov n v := by
  intro a S na mv d
  obtain ⟨T, ne, no⟩ := exists_twist mv
  obtain ⟨L, _, _, ⟨M⟩⟩ := exists_model (T.integral v) (T.unit v ne.symm) no
  obtain ⟨R⟩ := exists_root T ne.symm
  obtain ⟨b, nb, tr⟩ := M.trace na
  classical
  have mv' : v ∉ insert T.u S := by simp [ne.symm, mv]
  obtain ⟨z, nz, expand⟩ := whittaker_theta (n := n) (u := T.u) M tr
  obtain ⟨z', nz', same⟩ := total_eq (n := n) T R d mv'
  refine ⟨T.u, T.notMem, ne, fun f f' test bas step cell m h small V mem => ?_⟩
  obtain ⟨φ, st, ce, orb⟩ := exists_transfer (d _ T.notMem) (algebraMap E _ T.c) step cell (constant_factor T)
  obtain ⟨s, cs, one, near⟩ := carried_near M R T.integral st
  have fixed := fixed_basic (n := n) M (T.integral v)
  have cf : Continuous fun g => f (spread S g) := test.1.comp continuous_spread
  have kf := compact_spread (S := S) test.2
  have compact {χ : _ → ℂ} {F} (k : HasCompactSupport χ) (k' : HasCompactSupport F) : HasCompactSupport (carried (v := v) φ χ R F) :=
    R.compact T.notMem mv ne (compact_wide k') st.2 k
  have regular {χ F} (X) (z : carried (v := v) φ χ R F X ≠ 0) := ce _ (left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul z)))
  have cont : Continuous fun g => (spread S (s g).1, spread S (s g).2) := by fun_prop
  refine exists_average cont (z * z')⁻¹ ?_ (near.mono fun g e k => ?_) fun κ c k =>
    slow_of_slabs (t L M.w (M.inert.absNorm ▸ Nat.Prime.not_prime_pow le_rfl)) nb
      (continuous_theta M (compact compact_basic kf) (continuous_carried M R T.integral st fixed cf)) (theta_left M) (unramified_theta M R ne mv fixed)
      (fun T p => ?_) c k small
  · filter_upwards [(cont.tendsto' 1 (1, 1) (by simp [one])).eventually (prod_mem_nhds mem mem)] with g h
    exact ⟨h.1, h.2, fun p m => ⟨comp_spread m _, comp_spread m _⟩⟩
  · have shift (Φ) : whittaker b (theta M Φ) g = whittaker b (theta M fun X => Φ (turn M g X)) 1 := by simp only [whittaker, theta, mul_one, turn_mul]
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero nz nz'), kuznetsov_graft test bas step cell T.notMem mv', hecke_theta M R ne mv (compact compact_basic kf), shift,
      funext fun X => e _ _ X fixed.pushed, expand _ (compact (compact_pushed M compact_basic) ?_) (continuous_carried M R T.integral st fixed.pushed ?_) regular,
      mul_assoc, ← tsum_mul_left]
    · refine congrArg _ (tsum_congr fun t => (same t _ (orb fun i => fin T.u (GaussianFoundations.Ideles.diag (t i))) ?_).symm)
      rw [← map_pow, mul_assoc]
      exact orbital_hecke (d v mv) (T.integral v) (T.unit v ne.symm) (fun i => (map_ne_zero _).2 (t i).ne_zero) M.inert ..
    · exact (kf.comp_homeomorph (.mulRight _)).comp_homeomorph (.mulLeft _)
    · exact cf.comp (by fun_prop)
  obtain ⟨B, l⟩ := st.2.exists_bound_of_continuous st.1.continuous
  obtain ⟨C, l'⟩ := kf.exists_bound_of_continuous cf
  refine theta_near M (compact compact_basic kf) (fun X => norm_mul_le_of_le (norm_mul_le_of_le norm_basic (norm_mul_le_of_le (l _) norm_away))
    (?_ : _ ≤ C)) regular _
  by_cases u : IsUnit (R.split X)
  · rw [← u.unit_spec, wide_coe]; exact l' _
  · rw [wide_eq_zero u, norm_zero]; exact (norm_nonneg _).trans (l' 1)

end RamanujanBound.Change
