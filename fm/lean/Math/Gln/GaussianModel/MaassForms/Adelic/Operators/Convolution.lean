import Gln.GaussianModel.MaassForms.Adelic.HaarMeasure
import Gln.GaussianModel.MaassForms.Adelic.Operators.SmoothFamily

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set
open scoped MatrixGroups ContDiff Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {φ ψ : G ℓ → ℝ} {M : ℕ}

def conv (φ ψ : G ℓ → ℝ) (g : G ℓ) : ℝ := ∫ u, φ u * ψ (u⁻¹ * g)

namespace Operators
variable {R S : Type} [CommRing R] [CommRing S]

abbrev Mat := Fin 2 → Fin 2 → ℝ

def conjSL (k : GL (Fin 2) R) (s : SL(2, R)) : SL(2, R) := ⟨k.1 * s.1 * k⁻¹.1, (Matrix.det_units_conj k s.1).trans s.2⟩

@[simp] theorem conjSL_one (k : GL (Fin 2) R) : conjSL k 1 = 1 := Subtype.ext (by simp [conjSL])
theorem map_conjSL (f : R →+* S) (k s) : (conjSL k s).map f = conjSL (k.map f) (s.map f) :=
  Subtype.ext ((f.mapMatrix.map_mul ..).trans (congrArg (· * _) (f.mapMatrix.map_mul ..)))

theorem conj_pairSL (k r) (u : SL(2, Af ℓ)) :
    conj k (ofSL (pairSL (r, u))) = ofSL (pairSL (conjSL (k.map (RingHom.fst ..)) r, conjSL (k.map (RingHom.snd ..)) u)) := by
  have := pairSL_map (conjSL k (pairSL (r, u)))
  rw [map_conjSL, map_conjSL, show (pairSL (r, u)).map (RingHom.fst ..) = r from rfl, show (pairSL (r, u)).map (RingHom.snd ..) = u from rfl] at this
  simp only [this, ofSL, MonoidHom.comp_apply, conj_cls]
  exact congrArg cls (Subtype.ext (Units.ext (by rw [MulAut.conjNormal_apply]; rfl)))

theorem isHomeomorph_conj (k) : IsHomeomorph (conj (ℓ := ℓ) k) :=
  have c k : Continuous (conj (ℓ := ℓ) k) := by simpa only [Function.comp_def] using continuous_conj.comp (.prodMk_right k)
  isHomeomorph_iff_exists_inverse.2 ⟨c k, conj k⁻¹, fun _ => by simp, fun _ => by simp, c _⟩

theorem conj_real_eq (k r) : conj k (real (ℓ := ℓ) r) = real (conjSL (k.map (RingHom.fst ..)) r) := by simpa [real] using conj_pairSL k r 1
theorem conj_fin_eq (k) (u : SL(2, Af ℓ)) : conj k (fin u) = fin (conjSL (k.map (RingHom.snd ..)) u) := by simpa [fin] using conj_pairSL k 1 u

theorem continuous_conjSL : Continuous fun p : SL(2, Af ℓ) × GL (Fin 2) (𝔸 ℓ) => conjSL (p.2.map (RingHom.snd ..)) p.1 :=
  continuous_induced_rng.2 <| (((Units.continuous_val.snd'.matrix_map continuous_snd).mul continuous_subtype_val.fst').mul
    (Units.continuous_coe_inv.snd'.matrix_map continuous_snd))

theorem exists_nhds_mat {s : Set SL(2, ℝ)} (h : s ∈ 𝓝 1) : ∃ t ∈ nhds (X := Mat) (1 : SL(2, ℝ)), ∀ ⦃r : SL(2, ℝ)⦄, (r : Mat) ∈ t → r ∈ s :=
  (mem_nhds_induced (fun r : SL(2, ℝ) => r.1) ..).1 h

def det₂ (m : Mat) : ℝ := m 0 0 * m 1 1 - m 0 1 * m 1 0
theorem det₂_coe (r : SL(2, ℝ)) : det₂ r = 1 := (Matrix.det_fin_two r.1).symm.trans r.2

def extend (f : SL(2, ℝ) → ℝ) (m : Mat) : ℝ :=
  if h : 0 < det₂ m then (2 * det₂ m - 1).smoothTransition * f ⟨.of fun i j => m i j / √(det₂ m), by
    simp only [Matrix.det_fin_two, Matrix.of_apply, div_mul_div_comm, Real.mul_self_sqrt h.le, ← sub_div]; exact div_self h.ne'⟩ else 0

theorem extend_coe (f) (r : SL(2, ℝ)) : extend f r = f r := by norm_num [extend, det₂_coe]; rfl

theorem exists_extend {f : SL(2, ℝ) → ℝ} {F : Mat → ℝ} (d : ContDiff ℝ ∞ F) (e : ∀ r, f r = F r) :
    ∃ H : Mat → Mat → ℝ, ContDiff ℝ ∞ H.uncurry ∧ ∀ s : SL(2, ℝ), extend (fun r => f (s * r)) = H s := by
  refine ⟨fun p m => (2 * det₂ m - 1).smoothTransition * F fun i j => ∑ k, p i k * (m k j / √(det₂ m)), contDiff_iff_contDiffAt.2 fun z => ?_, fun s => ?_⟩
  · have D : ContDiff ℝ ∞ fun z : Mat × Mat => det₂ z.2 := by unfold det₂; fun_prop
    obtain h | h := lt_or_ge 0 (det₂ z.2)
    · refine .mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul D).sub contDiff_const)).contDiffAt (d.contDiffAt.comp z ?_)
      exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => .sum fun k _ => .mul (by fun_prop)
        (.div (by fun_prop) (D.contDiffAt.sqrt h.ne') (by positivity))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(D.continuous.tendsto z).eventually_lt_const (h.trans_lt one_half_pos)] with z h
      exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
  · ext m; unfold extend; split_ifs
    · exact congrArg _ (e _)
    · exact (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _).symm

theorem eventually_real_fin (g : G ℓ) {s t} (a : s ∈ 𝓝 1) (b : t ∈ 𝓝 1) : ∀ᶠ x in 𝓝 g, ∃ r ∈ s, ∃ u ∈ t, x = g * real r * fin u := by
  obtain ⟨M, n, l⟩ := hasBasis_principal.mem_iff.1 b
  have := (isOpen_real_mul_V (ℓ := ℓ) (M := M) (by rintro rfl; simp at n) (isOpen_interior (s := s))).mem_nhds (x := 1)
    ⟨_, ⟨1, mem_interior_iff_mem_nhds.2 a, rfl⟩, 1, one_mem _, by simp⟩
  filter_upwards [(continuous_const_mul g⁻¹).tendsto' g 1 (by simp) this]
  rintro x ⟨_, ⟨r, a, rfl⟩, _, ⟨u, b, rfl⟩, e⟩
  exact ⟨r, interior_subset a, u, l b, by rw [mul_assoc]; exact (eq_inv_mul_iff_mul_eq.1 e).symm⟩

end Operators
open Operators

namespace Smooth
theorem integrable (h : Smooth φ) : Integrable φ := h.continuous.integrable_of_hasCompactSupport h.compact
theorem zero : Smooth (0 : G ℓ → ℝ) := ⟨continuous_const, .zero, by simp, fun _ => ⟨0, contDiff_const, fun _ => rfl⟩⟩

theorem comp₂ (h : Smooth φ) (k : Smooth ψ) {f : ℝ × ℝ → ℝ} (d : ContDiff ℝ ∞ f) (z : f 0 = 0) : Smooth fun g => f (φ g, ψ g) where
  continuous := d.continuous.comp (h.continuous.prodMk k.continuous)
  compact := h.compact.comp₂_left (m := f.curry) k.compact z
  invariant := by filter_upwards [h.invariant, k.invariant] with u a b g; rw [a, b]
  smooth g := by
    obtain ⟨⟨F, a, e⟩, F', b, e'⟩ := And.intro (h.smooth g) (k.smooth g)
    exact ⟨_, d.comp (a.prodMk b), fun _ => by rw [e, e']; rfl⟩

theorem add (h : Smooth φ) (k : Smooth ψ) : Smooth (φ + ψ) := h.comp₂ k contDiff_add (by simp)
theorem sub (h : Smooth φ) (k : Smooth ψ) : Smooth (φ - ψ) := h.comp₂ k (contDiff_fst.sub contDiff_snd) (by simp)
theorem mul (h : Smooth φ) (k : Smooth ψ) : Smooth (φ * ψ) := h.comp₂ k contDiff_mul (by simp)
theorem comp (h : Smooth φ) {f : ℝ → ℝ} (d : ContDiff ℝ (⊤ : ℕ∞) f) (z : f 0 = 0) : Smooth (f ∘ φ) := h.comp₂ h d.fst' z
theorem smul (h : Smooth φ) (c : ℝ) : Smooth (c • φ) := h.comp (contDiff_const_smul c) (smul_zero c)
theorem sum {ι : Type} {s : Finset ι} {φ : ι → G ℓ → ℝ} (h : ∀ i ∈ s, Smooth (φ i)) : Smooth fun g => ∑ i ∈ s, φ i g :=
  Finset.sum_fn s φ ▸ Finset.sum_induction φ Smooth (fun _ _ => add) zero h

theorem conj (h : Smooth φ) (k) : Smooth fun g => φ (conj k g) where
  continuous := h.continuous.comp (isHomeomorph_conj k).continuous
  compact := h.compact.comp_isClosedEmbedding (isHomeomorph_conj k).isClosedEmbedding
  invariant := by
    filter_upwards [((continuous_conjSL.comp (.prodMk_left k)).tendsto' 1 1 (by simp)).eventually h.invariant] with u e g
    rw [map_mul, conj_fin_eq]; exact e _
  smooth g := by
    obtain ⟨F, d, e⟩ := h.smooth (Adelic.conj k g)
    simp only [map_mul, conj_real_eq, e]
    generalize k.map (RingHom.fst ℝ (Af ℓ)) = a
    exact ⟨fun m => F fun i j => ∑ y, (∑ x, a.1 i x * m x y) * a⁻¹.1 y j, by fun_prop, fun _ => rfl⟩

theorem translate_left (h : Smooth φ) (a) : Smooth fun g => φ (a * g) :=
  ⟨h.continuous.comp (continuous_const_mul a), h.compact.comp_homeomorph (.mulLeft a), h.invariant.mono fun u e g => by rw [← mul_assoc, e],
    fun g => by simpa only [mul_assoc] using h.smooth (a * g)⟩

theorem translate (h : Smooth φ) (a b) : Smooth fun g => φ (a * g * b) := by
  obtain ⟨k, e⟩ := cls_surjective b⁻¹
  simpa [conj_coe, e, mul_assoc] using (h.translate_left (a * b)).conj k.1

theorem invariant_left (h : Smooth φ) : ∀ᶠ u in 𝓝 1, ∀ g, φ (fin u * g) = φ g := by
  have : ∀ᶠ u in 𝓝 1, ∀ g, φ g ≠ 0 → φ (fin u * g) = φ g := by
    obtain ⟨K, c, l⟩ := exists_compact_lift h.compact.isCompact.inv
    filter_upwards [(c.image continuous_subtype_val).eventually_forall_of_forall_eventually (x₀ := 1)
      (P := fun u k => ∀ g, φ (g * fin (conjSL (k.map (RingHom.snd ..)) u)) = φ g)
      fun k _ => (continuous_conjSL.tendsto' (1, k) 1 (by simp)).eventually h.invariant] with u e g n
    obtain ⟨k, m, q⟩ := l (inv_mem_inv.2 (subset_tsupport φ n))
    simpa [← conj_fin_eq, conj_coe, q, mul_assoc] using e k ⟨k, m, rfl⟩ g
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with u a b g
  have := b (fin u * g)
  rw [map_inv, inv_mul_cancel_left] at this
  grind

theorem inv (h : Smooth φ) : Smooth fun g => φ g⁻¹ where
  continuous := h.continuous.comp continuous_inv
  compact := h.compact.comp_homeomorph (.inv _)
  invariant := ((continuous_inv.tendsto' 1 1 inv_one).eventually h.invariant_left).mono fun u e g => by simpa using e g⁻¹
  smooth g := by
    obtain ⟨F, d, e⟩ := (h.translate 1 g⁻¹).smooth 1
    refine ⟨fun m => F ![![m 1 1, -m 0 1], ![-m 1 0, m 0 0]], d.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_), fun r => ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
    · exact Eq.trans (by simp) ((e r⁻¹).trans (by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]))

theorem exists_level (h : Smooth φ) : ∃ M, ¬ℓ ∣ M ∧ ∀ u ∈ V ℓ M, ∀ g, φ (g * u) = φ g ∧ φ (u * g) = φ g := by
  obtain ⟨M, n, e⟩ := hasBasis_principal.eventually_iff.1 (h.invariant.and h.invariant_left)
  exact ⟨M, n, by rintro _ ⟨u, m, rfl⟩ g; exact ⟨(e m).1 g, (e m).2 g⟩⟩

theorem isFamily (h : Smooth φ) : IsFamily fun g => extend fun r => φ (g * real r) := fun g => by
  obtain ⟨F, d, e⟩ := h.smooth g
  obtain ⟨H, d, e⟩ := exists_extend d e
  refine ⟨H, (1 : SL(2, ℝ)), d, by simpa only [one_mul] using e 1, fun s n => ?_⟩
  filter_upwards [eventually_real_fin g (continuous_subtype_val.tendsto (1 : SL(2, ℝ)) n) h.invariant]
  rintro _ ⟨r, a, u, b, rfl⟩
  refine ⟨r, a, Eq.trans (congrArg Operators.extend (funext fun t => ?_)) (e r)⟩
  rw [← (commute_real_fin t u).right_comm, b, map_mul, mul_assoc]

theorem conv (h : Smooth ψ) (c : Continuous φ) (s : HasCompactSupport φ) : Smooth (conv φ ψ) where
  continuous := by
    have := h.continuous
    exact (continuous_parametric_integral_of_continuous (μ := volume) (f := fun g u => φ u * ψ (u⁻¹ * g)) (by fun_prop) s).congr fun g =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u n => by simp [image_eq_zero_of_notMem_tsupport n]
  compact := .intro (s.isCompact.mul h.compact) fun g n => integral_eq_zero_of_ae <| .of_forall fun u => not_not.1 fun e =>
    n ⟨u, subset_tsupport φ (left_ne_zero_of_mul e), _, subset_tsupport ψ (right_ne_zero_of_mul e), by simp⟩
  invariant := h.invariant.mono fun u e g => by simp only [Adelic.conv, ← mul_assoc, e]
  smooth g := ⟨_, (h.isFamily.comp (f := (·⁻¹ * g)) (by fun_prop)).contDiff_integral (μ := volume) c s, fun r => by
    simp only [extend_coe, Adelic.conv, smul_eq_mul, mul_assoc]⟩

theorem integral_sub_le (h : Smooth φ) : ∃ C, ∀ r : SL(2, ℝ), ∫ g, |φ (g * real r) - φ g| ≤ C * ∑ i, ∑ j, |(r.1 - 1) i j| := by
  obtain ⟨B, c, n⟩ := exists_compact_mem_nhds (1 : SL(2, ℝ))
  have c := h.compact.isCompact.mul (c.image continuous_real).inv
  obtain ⟨C, l⟩ := h.isFamily.lipschitz c (1 : SL(2, ℝ))
  obtain ⟨t, n', b⟩ := exists_nhds_mat n
  obtain ⟨ε, p, s⟩ := Metric.mem_nhds_iff.1 (inter_mem n' (Metric.closedBall_mem_nhds _ one_pos))
  refine ⟨max (volume.real (tsupport φ * (real '' B)⁻¹) * C) (2 * (∫ g, |φ g|) / ε), fun r => ?_⟩
  have : dist (α := Mat) r (1 : SL(2, ℝ)) ≤ ∑ i, ∑ j, |(r.1 - 1) i j| := by
    rw [← Fintype.sum_prod_type']
    exact (dist_pi_le_iff (by positivity)).2 fun i => (dist_pi_le_iff (by positivity)).2 fun j =>
      Finset.single_le_sum (f := fun x : Fin 2 × Fin 2 => |(r.1 - 1) x.1 x.2|) (by simp) (Finset.mem_univ (i, j))
  grw [← this]
  have := dist_nonneg (α := Mat) (x := r) (y := (1 : SL(2, ℝ)))
  obtain d | d := lt_or_ge (dist (α := Mat) r (1 : SL(2, ℝ))) ε
  · grw [← le_max_left, mul_assoc, mul_comm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ * (real '' B)⁻¹)]
    · exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (E := ℝ) c.measure_lt_top fun g m => by
        simpa only [extend_coe, Real.norm_eq_abs, abs_abs, map_one, mul_one] using (l g m r (s d).2).trans_eq (congrArg _ (dist_eq_norm ..).symm))
    · intro g m
      have z r (i : r ∈ B) : φ (g * real r) = 0 := not_not.1 fun e => m ⟨_, subset_tsupport φ e, _, inv_mem_inv.2 ⟨r, i, rfl⟩, by simp⟩
      simpa [z r (b (s d).1)] using z 1 (mem_of_mem_nhds n)
  · have i := h.integrable
    have j := i.comp_mul_right (real r)
    grw [← le_max_right, ← d, div_mul_cancel₀ _ p.ne']
    refine (integral_mono (j.sub i).abs (j.abs.add i.abs) fun g => abs_sub _ _).trans ?_
    rw [integral_add' j.abs i.abs, integral_mul_right_eq_self fun g => |φ g|, two_mul]

end Smooth

theorem OfLevel.conv (h : OfLevel M φ) (k : OfLevel M ψ) : OfLevel M (conv φ ψ) where
  mul_right u m g := by simp only [Adelic.conv, ← mul_assoc, k.mul_right u m]
  conj a m g := by
    rw [Adelic.conv, ← (measurePreserving_conj (finiteAdelicGL a)).integral_comp (isHomeomorph_conj _).isClosedEmbedding.measurableEmbedding]
    simp only [Adelic.conv, ← map_inv, ← map_mul, h.conj a m, k.conj a m]

end Maass.Adelic
