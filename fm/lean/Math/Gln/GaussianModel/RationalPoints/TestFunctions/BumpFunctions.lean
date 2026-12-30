import Gln.GaussianModel.RationalPoints.TestFunctions.Basic

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology MeasureTheory Set Rules Tests Function
open Real (smoothTransition)
open scoped ContDiff Matrix.Norms.Frobenius
variable {Z : Flow} {f g w ψ β : Z → ℝ} {δ : ℝ}

namespace Tests

def plateau (x : ℝ) : ℝ := smoothTransition (2 - x ^ 2)

@[fun_prop] theorem contDiff_plateau : ContDiff ℝ ∞ plateau := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem compact_plateau : HasCompactSupport plateau := .intro (isCompact_Icc (a := -2) (b := 2)) fun x n =>
  Real.smoothTransition.zero_of_nonpos (by contrapose! n; constructor <;> nlinarith)

def cutoff (n : ℕ) (z : Z) : ℝ := plateau ((n + 1 : ℝ)⁻¹ * Z.pos z)

theorem cutoff_nonneg (n) (z : Z) : 0 ≤ cutoff n z := Real.smoothTransition.nonneg _
theorem cutoff_le_one (n) (z : Z) : cutoff n z ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_one {n : ℕ} {z : Z} (h : |Z.pos z| ≤ n + 1) : cutoff n z = 1 := Real.smoothTransition.one_of_one_le <| by
  have : ((n + 1 : ℝ)⁻¹ * Z.pos z) ^ 2 ≤ 1 := by
    rwa [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
  linarith

theorem cutoff_mem (n) : cutoff n ∈ Zeros.flowTestFunctions Z :=
  Zeros.flowTestFunctions.comp_pos (by fun_prop) (compact_plateau.comp_smul (c := (n + 1 : ℝ)⁻¹) (by positivity))

theorem smooth_cutoff (n) : Smooth (cutoff (Z := Z) n) :=
  ⟨.comp_pos (by fun_prop) (compact_plateau.comp_smul (c := (n + 1 : ℝ)⁻¹) (by positivity)), cutoff_nonneg n⟩

theorem flat_cutoff (n) : ∃ C, ∀ r, Below n (cutoff (Z := Z) r) fun _ => C := by
  have b (j) : ∀ᶠ C in atTop, ∀ y, |iteratedDeriv j plateau y| ≤ C := by
    obtain ⟨C, h⟩ := (compact_plateau.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous (contDiff_plateau.continuous_iteratedFDeriv (mod_cast le_top))
    exact (eventually_ge_atTop C).mono fun _ l y => (norm_iteratedFDeriv_eq_norm_iteratedDeriv.ge.trans (h y)).trans l
  obtain ⟨C, h⟩ := ((finite_le_nat n).eventually_all.2 fun j _ => b j).exists
  refine ⟨C, fun r => below_pos (φ := fun x => plateau ((r + 1 : ℝ)⁻¹ * x)) (v := fun _ => C) (by fun_prop) fun j l _ y _ => ?_⟩
  rw [iteratedDeriv_comp_const_mul (contDiff_plateau.of_le (mod_cast le_top)), abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp)))).trans (h j l _)

def quad (z : Z) : ℝ := Z.pos z ^ 2 + ‖(faithful Z).hom z - 1‖ ^ 2

theorem quad_nonneg (z : Z) : 0 ≤ quad z := by unfold quad; positivity
theorem quad_le (z : Z) : quad z ≤ size z ^ 2 := by rw [quad, size, add_sq', sq_abs]; exact le_add_of_nonneg_right (by positivity)
theorem le_quad (z : Z) : size z ^ 2 ≤ 2 * quad z := by rw [quad, size, ← sq_abs (Z.pos z)]; exact add_sq_le

theorem quad_mem {n} : cutoff n * quad ∈ Zeros.flowTestFunctions Z := by
  have m (i j) := sub_mem ((faithful Z).entry_mem i j) (algebraMap_mem (Zeros.polys Z) ((1 : Matrix _ _ ℂ) i j))
  convert add_mem (Zeros.flowTestFunctions.smooth_mul (cutoff_mem n) (φ := (· ^ 2)) (by fun_prop)) (Zeros.flowTestFunctions.poly_mul (cutoff_mem n)
    (sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => mul_mem (m i j) (star_mem (m i j))))
  ext z
  simp only [Pi.mul_apply, quad, Zeros.frobenius_sq, Pi.add_apply, ← add_mul, mul_comm (cutoff n z)]
  simp only [Finset.sum_apply, Complex.re_sum]
  congr! 4; simp [Complex.sq_norm, Complex.normSq_apply]; ring

structure Mollifier (δ : ℝ) (β : Z → ℝ) : Prop where
  smooth : Smooth β
  compact : HasCompactSupport β
  mass : ∫ z, β z = 1
  small (z : Z) : β z ≠ 0 → size z ≤ δ ∧ |Z.pos z| ≤ 1

theorem Mollifier.below {n} (b : Mollifier δ β) {F : Z → Z → ℝ} (c : ∀ x, Continuous (F · x)) (p : ∀ x, 0 ≤ w x)
    (h : ∀ y, |Z.pos y| ≤ 1 → Below n (F y - f) (size y • w)) : Below n (fun x => (∫ y, β y * F y x) - f x) (δ • w) := by
  have := b.smooth.continuous
  have i := b.smooth.test.integrable
  refine (Below.integral (μ := volume) (F := fun y x => β y * (F y x - f x)) (W := fun y x => β y * (δ * w x)) (.of_forall fun y => ?_)
    (fun _ => by fun_prop) fun _ => i.mul_const _).congr (fun x => ?_) (by simp [integral_mul_const, b.mass])
  · by_cases e : β y = 0
    · exact Below.zero.congr (by simp [e]) (by simp [e])
    refine ((h y (b.small y e).2).smul (β y)).mono fun x => ?_
    rw [abs_of_nonneg (b.smooth.nonneg y)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b.small y e).1 (p x)) (b.smooth.nonneg y)
  · simp only [mul_sub]
    rw [integral_sub (f := fun y => β y * F y x) ((this.mul (c x)).integrable_of_hasCompactSupport b.compact.mul_right) (i.mul_const _),
      integral_mul_const, b.mass, one_mul]

theorem Mollifier.left {n} (b : Mollifier δ β) (h : Below (n + 1) f w) : Below n (Zeros.conv β f - f) (δ • w) :=
  have := h.continuous
  (b.below (F := fun y x => f (y⁻¹ * x)) (f := f) (fun _ => by fun_prop) h.nonneg fun y p => size_inv y ▸ h.2 y⁻¹ (by simpa)).congr
    (by simp [Zeros.conv_apply']) fun _ => le_rfl

theorem Mollifier.right {n} (b : Mollifier δ β) (h : Below (n + 1) f w) : Below n (Zeros.conv f β - f) (δ • w) :=
  have := h.continuous
  (b.below (F := fun y x => f (x * y⁻¹)) (f := f) (fun _ => by fun_prop) h.nonneg fun y p => size_inv y ▸ h.sub_right (y := y⁻¹) (by simpa)).congr
    (by simp [Zeros.conv, mul_comm]) fun _ => le_rfl

end Tests

theorem Test.converges_cutoff (h : Test f) : Converges atTop (fun n => f * cutoff n) f :=
  ⟨fun n => h.mul (smooth_cutoff n).test, h, h.bounded.mul fun n => (flat_cutoff n).imp fun _ => .of_forall, fun z =>
    tendsto_nhds_of_eventually_eq ((tendsto_natCast_atTop_atTop.eventually_ge_atTop |Z.pos z|).mono fun n l => by
      simp [cutoff_eq_one (n := n) (z := z) (by linarith)])⟩

theorem Smooth.exists_cutoffs (h : Smooth ψ) : ∃ F : ℕ → Z → ℝ, Monotone F ∧ Converges atTop F ψ ∧
    ∀ n, Smooth (F n) ∧ HasCompactSupport (F n) ∧ F n ≤ ψ ∧ ∀ z, |Z.pos z| ≤ n → F n z = ψ z :=
  ⟨fun n => ψ * cutoff n, fun a b l z => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by simp only [mul_pow]; gcongr)) (h.nonneg z),
    h.test.converges_cutoff, fun n => ⟨h.mul (smooth_cutoff n), (Zeros.flowTestFunctions.compact (cutoff_mem n)).mul_left,
      fun z => mul_le_of_le_one_right (h.nonneg z) (cutoff_le_one n z), fun z l => by simp [cutoff_eq_one (n := n) (z := z) (by linarith)]⟩⟩

theorem Test.exists_below_conv (h : Test f) (k : HasCompactSupport f) (n) : ∃ C ≥ (0 : ℝ), ∀ {g W : Z → ℝ}, Slowly W → AEStronglyMeasurable g →
    (∀ z, |g z| ≤ W z) → Below n (Zeros.conv f g) (C • W) := by
  obtain ⟨r, s⟩ := k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  obtain ⟨A, p, a⟩ := exists_below_compact (Z := Z) (by fun_prop) (compact_plateau.comp_smul (c := (⌈r⌉₊ + 1 : ℝ)⁻¹) (by positivity)) n
  obtain ⟨B, b⟩ := h.flat n
  have q := b.nonneg 1
  have d : Below n f fun z => 2 ^ n * A * B * (Real.exp (-(1 / 2) * |Z.pos z|) * decay z) := (a.mul b zero_le_one (by simp)).congr (fun x => by
    by_cases e : f x = 0
    · simp [e]
    · change _ = cutoff ⌈r⌉₊ x * f x
      rw [cutoff_eq_one ((s x (subset_tsupport f e)).trans (by linarith [Nat.le_ceil r])), one_mul]) fun x => by
        have : Real.exp (-(2 * |Z.pos x|)) ≤ Real.exp (-(1 / 2) * |Z.pos x|) * decay x := by
          rw [decay, ← Real.exp_add, Real.exp_le_exp]; linarith [le_abs_self (Z.pos x)]
        grw [← this]; exact le_of_eq (by simp; ring)
  refine ⟨2 ^ n * A * B * ∫ z, Real.exp (-(1 / 2) * |Z.pos z|), by positivity, fun {g W} s m l => d.conv m h.continuous
    (fun x => (((integrable_exp_abs one_half_pos).comp_div_left x).const_mul (2 ^ n * A * B)).mul_const (W x)) (fun x y => ?_) fun x => ?_⟩
  · have := s.le (x * y⁻¹) y
    rw [inv_mul_cancel_right] at this
    have := decay_pos (x * y⁻¹)
    grw [← ‹_ ≤ W x›, l y, div_eq_mul_inv x y]; exact le_of_eq (by ring)
  · rw [integral_mul_const, integral_const_mul, integral_div_left_eq_self (fun z => Real.exp (-(1 / 2) * |Z.pos z|))]; rfl

theorem Test.conv_rough (h : Test f) (k : HasCompactSupport f) (r : Rough g) : Test (Zeros.conv f g) := ⟨fun n =>
  let ⟨A, p, a⟩ := r.le; let ⟨C, _, c⟩ := h.exists_below_conv k n
  ⟨C * A, (c (Slowly.decay.smul p) r.1 a).mono fun _ => (mul_assoc ..).ge⟩⟩

theorem exists_smooth_bump (lie : Z.Lie) {K U : Set Z} (k : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) :
    ∃ ψ, Smooth ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ ψ ≤ 1 ∧ ∀ z ∈ K, ψ z = 1 := by
  obtain ⟨f, one, zero, c, -⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
  obtain ⟨B, m, -, b⟩ := Zeros.flowTestFunctions.dense f.continuous c isOpen_univ (subset_univ _) (ε := 1 / 4) (by norm_num)
  have := Zeros.flowTestFunctions.continuous m
  let Φ (x : ℝ) := smoothTransition (2 * x - 1)
  have z {x : ℝ} (h : x ≤ 1 / 2) : Φ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨Φ ∘ B, ⟨(Test.of_mem lie m).comp (Real.smoothTransition.contDiff.comp (by fun_prop)) (z (by simp)), fun _ => Real.smoothTransition.nonneg _⟩,
    (Zeros.flowTestFunctions.compact m).comp_left (z (by simp)), (closure_minimal (t := {x | 1 / 2 ≤ B x}) (fun x (n : Φ (B x) ≠ 0) => le_of_not_ge (n <| z ·))
      (isClosed_le continuous_const this)).trans fun x l => by_contra fun n => ?_, fun _ => Real.smoothTransition.le_one _,
    fun x n => Real.smoothTransition.one_of_one_le (by linarith [(b x).1, show f x = 1 from one n])⟩
  linarith [(b x).2, show f x = 0 from zero n, l.out]

theorem exists_smooth_lt (lie : Z.Lie) (c : Continuous f) (k : HasCompactSupport f) (p : 0 ≤ f) {ε : ℝ} (pos : 0 < ε) :
    ∃ ψ, Smooth ψ ∧ HasCompactSupport ψ ∧ (∀ z ∈ tsupport ψ, ψ z < f z) ∧ ∀ z, ψ z ≤ f z ∧ f z ≤ ψ z + ε := by
  obtain ⟨B, m, -, b⟩ := Zeros.flowTestFunctions.dense c k isOpen_univ (subset_univ _) (ε := ε / 4) (by positivity)
  let Φ (x : ℝ) := (x - ε / 2) * smoothTransition ((x - ε / 2) / (ε / 2))
  have z {x : ℝ} (h : x ≤ ε / 2) : Φ x = 0 :=
    mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have le {x : ℝ} (h : ε / 2 ≤ x) : 0 ≤ Φ x ∧ Φ x ≤ x - ε / 2 :=
    ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg _), mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)⟩
  have q (x) : 0 ≤ Φ x := (le_total x (ε / 2)).elim (z · |>.ge) (le · |>.1)
  refine ⟨Φ ∘ B, ⟨(Test.of_mem lie m).comp (.mul (by fun_prop) (Real.smoothTransition.contDiff.comp (by fun_prop))) (z (by positivity)), fun _ => q _⟩,
    (Zeros.flowTestFunctions.compact m).comp_left (z (by positivity)), fun x n => (le (closure_minimal (t := {x | ε / 2 ≤ B x}) (fun x (n : Φ (B x) ≠ 0) => le_of_not_ge (n <| z ·))
      (isClosed_le continuous_const (Zeros.flowTestFunctions.continuous m)) n)).2.trans_lt (by linarith [(b x).2]), fun x =>
    ⟨(le_total (B x) (ε / 2)).elim (fun h => (z h).trans_le (p x)) fun h => (le h).2.trans (by linarith [(b x).2]), (b x).1.trans ?_⟩⟩
  rcases le_total (B x) ε with h | h
  · exact le_add_of_nonneg_of_le (q _) h
  · simp only [comp, Φ]; rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))]; linarith

theorem exists_smooth_diagonal (lie : Z.Lie) {U : Set Z} (n : U ∈ 𝓝 1) :
    ∃ ψ, Smooth ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ Z.adj ψ = ψ ∧ 0 < ψ 1 ∧ mass ψ = 1 := by
  obtain ⟨β, s, k, sub, -, one⟩ := exists_smooth_bump lie isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (inter_mem n (inv_mem_nhds_one Z n))))
  have h := s.add s.adj
  have c : HasCompactSupport (β + Z.adj β) := k.add (s.profile.isProfile k).adj.compact
  have o : 0 < (β + Z.adj β) 1 := by simp [Flow.adj, one]
  have p : 0 < mass (β + Z.adj β) := h.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c h.nonneg o.ne'
  refine ⟨_, h.smul (inv_pos.2 p).le, c.mul_left, fun x m => ?_, ?_, mul_pos (inv_pos.2 p) o, by rw [mass_smul, inv_mul_cancel₀ p.ne']⟩
  · obtain m | m := tsupport_add β (Z.adj β) (tsupport_mul_subset_right (f := fun _ => _) m)
    · exact (interior_subset (sub m)).1
    · simpa using (interior_subset (sub ((Zeros.tsupport_transpose β).le m))).2
  · ext x; have := Z.exp_pos x; simp [Flow.adj]; field_simp; ring

theorem Tests.exists_mollifier (lie : Z.Lie) (p : 0 < δ) : ∃ β : Z → ℝ, Mollifier δ β :=
  let ⟨β, s, k, sub, _, _, m⟩ := exists_smooth_diagonal lie ((tendsto_size.eventually_le_const p).and (tendsto_size.eventually_le_const one_pos))
  ⟨β, s, k, m, fun z n => (sub (subset_tsupport β n)).imp_right (abs_pos_le_size z).trans⟩

theorem Smooth.exists_partition (lie : Z.Lie) (h : Smooth ψ) (k : HasCompactSupport ψ) {U : Z → Set Z} (n : ∀ z, U z ∈ 𝓝 z) :
    ∃ (s : Finset Z) (F : Z → Z → ℝ), ↑s ⊆ tsupport ψ ∧ ∑ z ∈ s, F z = ψ ∧
      ∀ z, Smooth (F z) ∧ HasCompactSupport (F z) ∧ F z ≤ ψ ∧ tsupport (F z) ⊆ U z := by
  classical
  choose K nK sK cK using fun z => local_compact_nhds (interior_mem_nhds.2 (n z))
  choose β b c sub le one using fun z => exists_smooth_bump lie (cK z) isOpen_interior (sK z)
  obtain ⟨s, m, cov⟩ := k.elim_nhds_subcover K fun z _ => nK z
  suffices ∃ F : Z → Z → ℝ, ∑ z ∈ s, F z = ψ ∧ ∀ z, Smooth (F z) ∧ F z ≤ ψ ∧ support (F z) ⊆ support (β z) from
    let ⟨F, e, f⟩ := this
    ⟨s, F, m, e, fun z => ⟨(f z).1, (c z).mono (f z).2.2, (f z).2.1, ((closure_mono (f z).2.2).trans (sub z)).trans interior_subset⟩⟩
  replace cov := (subset_tsupport ψ).trans cov
  clear m k
  induction s using Finset.induction generalizing ψ with
  | empty => exact ⟨0, by simp_all⟩
  | insert z s n ih =>
    have l : ψ * β z ≤ ψ := fun x => mul_le_of_le_one_right (h.nonneg x) (le z x)
    obtain ⟨F, e, f⟩ := ih (h.sub (h.mul (b z)) l) fun x m => by
      have := @cov x fun e => m (by simp [e])
      rw [Finset.set_biUnion_insert] at this
      exact this.resolve_left fun e => m (by simp [one z x e])
    refine ⟨update F z (ψ * β z), by rw [Finset.sum_insert n, Finset.sum_update_of_notMem n, e]; simp, fun y => ?_⟩
    obtain rfl | ne := eq_or_ne y z
    · rw [update_self]; exact ⟨h.mul (b y), l, support_mul_subset_right _ _⟩
    · rw [update_of_ne ne]; exact ⟨(f y).1, (f y).2.1.trans (sub_le_self _ (h.mul (b z)).nonneg), (f y).2.2⟩

end GaussianFoundations.Points
