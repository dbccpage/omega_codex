import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.ChainDecomposition
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Volumes
namespace FormsAsCovers.Blur.Equation
open Grand Chain 𝔸 MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n p : ℕ} {H : AddSubgroup (Fin n → 𝔸)}

theorem exists_primitive (pp : p.Prime) {y} (z : y ≠ 0) (loc : IsLocal p y) (line : ∀ q : ℚ, vec 0 (q • y) ∈ H) :
    ∃ y, vec 0 y ∈ H ∧ y ∈ lattice (Fin n) 1 ∧ y ∉ lattice (Fin n) p := by
  by_contra! no
  have all (N : ℕ) (q : ℚ) (m : q • y ∈ lattice (Fin n) 1) : (q / N) • y ∈ lattice (Fin n) 1 := by
    induction N using induction_on_primes with
    | zero => simp
    | one => simpa
    | prime_mul l N prime ih =>
      rw [Nat.cast_mul, div_mul_eq_div_div_swap, div_eq_inv_mul, mul_smul, smul_mem_lattice_iff (by simpa using prime.ne_zero)]
      suffices (q / N) • y ∈ lattice (Fin n) l by simpa
      obtain rfl | ne := eq_or_ne p l
      · exact no _ (line _) ih
      exact (loc.map (DistribSMul.toAddMonoidHom _ (q / N)) (continuous_const_smul _)).mem_lattice pp ih (by rwa [Nat.prime_dvd_prime_iff_eq pp prime])
  obtain ⟨k, m⟩ := isLocal_iff.1 loc 1 one_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_one] at m
  obtain ⟨q, out⟩ := Curves.exists_smul_notMem (u := vec 0 (((p ^ k : ℕ) : ℚ) • y)) (fun e => by simpa [z, pp.ne_zero] using congrArg finite e) (Chain.isCompact_box (ι := Fin n) 0 1)
  refine out ⟨by simp, ?_⟩
  convert zsmul_mem (all q.den _ m) q.num using 1
  rw [map_smul, finite_vec, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, ← mul_comm_div, Rat.num_div_den]

structure IsShrinkingTestFamily (p : ℕ) (r : ℝ) (D : ℕ → Test (Fin n) ℝ) : Prop where
  support (m x) : D m x ≠ 0 → x ∈ box (m + 1 : ℝ)⁻¹ 1
  bound : ∃ C, ∀ m x, |D m x| ≤ C
  value (m x) : real x = 0 → finite x ∈ lattice (Fin n) p → D m x = r

theorem IsShrinkingTestFamily.add {r s t : ℝ} {D D' : ℕ → Test (Fin n) ℝ} (h : IsShrinkingTestFamily p r D) (k : IsShrinkingTestFamily p s D') (c : ℝ) (e : r + c * s = t) : IsShrinkingTestFamily p t fun m => D m + c • D' m := by
  obtain ⟨C, l⟩ := h.bound; obtain ⟨C', l'⟩ := k.bound
  exact ⟨fun m x z => by_contra fun out => z (by simp [not_imp_comm.1 (h.1 m x) out, not_imp_comm.1 (k.1 m x) out]),
    ⟨C + |c| * C', fun m x => (abs_add_le (D m x) (c * D' m x)).trans (by grw [abs_mul, l, l'])⟩, fun m x a b => by simpa [h.3 m x a b, k.3 m x a b]⟩

open Classical in
theorem exists_testFamily_eq_ite {g : Euc (Fin n) → ℝ} (smooth : ContDiff ℝ ∞ g) (sub : tsupport g ⊆ Metric.closedBall 0 1) {w} (int : w ∈ lattice (Fin n) 1) {q : ℕ} (z : q ≠ 0)
    (le : lattice (Fin n) p ≤ lattice (Fin n) q) : ∃ D, IsShrinkingTestFamily p (if w ∈ lattice (Fin n) q then g 0 else 0) D ∧
      ∀ m x, D m x = if finite x - w ∈ lattice (Fin n) q then g ((m + 1 : ℝ) • real x) else 0 := by
  have c : HasCompactSupport g := (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) sub
  obtain ⟨D, e⟩ : ∃ D : ℕ → Test (Fin n) ℝ, ∀ m x, D m x = if finite x - w ∈ lattice (Fin n) q then g ((m + 1 : ℝ) • real x) else 0 :=
    ⟨fun m => .cell ((c.comp_smul (Nat.cast_add_one_ne_zero (R := ℝ) m)).toSchwartzMap (smooth.comp (contDiff_const_smul _))) w q,
      fun m x => by rw [Test.cell_apply _ _ (by simpa)]; rfl⟩
  obtain ⟨C, l⟩ := c.exists_bound_of_continuous smooth.continuous
  refine ⟨D, ⟨fun m x k => ?_, ⟨C, fun m x => ?_⟩, fun m x a b => by simp [e, a, sub_eq_add_neg, add_mem_cancel_left (le b)]⟩, e⟩
  · rw [e, ite_ne_right_iff] at k
    have small := sub (subset_tsupport _ k.2)
    rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity), ← le_div_iff₀' (by positivity), one_div] at small
    exact ⟨small, by simpa using add_mem (lattice_le_one k.1) int⟩
  rw [e]; split; exacts [l _, by simpa using (norm_nonneg _).trans (l 0)]

def Killed (H : AddSubgroup (Fin n → 𝔸)) (φ : Test (Fin n) ℝ) : Prop :=
  ∀ μ : Measure (Fin n → 𝔸), SFinite μ → Integrates μ → (∀ u ∈ H, μ.map (u + ·) = μ) → ∫ x, φ x ∂μ = 0

theorem killed_of_deriv {u : Euc (Fin n)} (line : ∀ t : ℝ, vec (t • u) 0 ∈ H) {F φ : Test (Fin n) ℝ}
    (h : ∀ x t, HasDerivAt (fun t : ℝ => F (vec (t • u) 0 + x)) (φ (vec (t • u) 0 + x)) t) : Killed H φ := fun μ _ int inv => by
  have keep (t : ℝ) : MeasurePreserving (vec (t • u) 0 + ·) μ μ := ⟨by fun_prop, inv _ (line t)⟩
  have same (t) (f : _ → ℝ) := (keep t).integral_comp (measurableEmbedding_addLeft _) f
  have c : Continuous fun z : ℝ × (Fin n → 𝔸) => φ (vec (z.1 • u) 0 + z.2) := by fun_prop
  have swap := integral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := μ) (f := fun t x => φ (vec (t • u) 0 + x)) <|
    (integrable_prod_iff c.aestronglyMeasurable).2 ⟨.of_forall fun t => (keep t).integrable_comp_of_integrable (int φ), by simp only [same _ (‖φ ·‖)]; exact integrable_const _⟩
  have ftc (x) := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h x t) (Continuous.intervalIntegrable (by fun_prop) ..)
  simp only [same _ φ, ← intervalIntegral.integral_of_le zero_le_one, ftc] at swap
  rw [integral_sub (by exact (keep 1).integrable_comp_of_integrable (int F)) (by exact (keep 0).integrable_comp_of_integrable (int F)), same, same] at swap
  simpa using swap

variable (n) in
theorem exists_finite_real_test_functions (p : ℕ) : ∃ 𝓓 : Set (ℕ → Test (Fin n) ℝ), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsShrinkingTestFamily p 1 D) ∧ ∀ H, HasRealLine H → ∀ (m : ℕ) (T : Test (Fin n) ℝ →ₗ[ℝ] ℝ),
    (∀ φ : Test (Fin n) ℝ, (∀ x, φ x ≠ 0 → x ∈ box (m + 1 : ℝ)⁻¹ 1) → Killed H φ → T φ = 0) → ∃ D ∈ 𝓓, T (D m) ≤ 0 := by
  let β : ContDiffBump (0 : Euc (Fin n)) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  obtain ⟨f, smooth, sub, one⟩ : ∃ f : Fin n → Euc (Fin n) → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) ∧ (∀ b, tsupport (f b) ⊆ Metric.closedBall 0 1) ∧
      ∀ b, fderiv ℝ (f b) 0 = EuclideanSpace.proj b :=
    ⟨fun b y => β y * EuclideanSpace.proj (𝕜 := ℝ) b y, fun b => β.contDiff.mul (ContinuousLinearMap.contDiff _), fun b => tsupport_mul_subset_left.trans β.tsupport_eq.le,
      fun b => (EventuallyEq.fderiv_eq (β.eventuallyEq_one.mono fun y e => by simp [e])).trans (ContinuousLinearMap.fderiv _)⟩
  have le : lattice (Fin n) p ≤ lattice (Fin n) (1 : ℕ) := by simpa using lattice_le_one
  choose F _ eF using fun b => exists_testFamily_eq_ite (smooth b) (sub b) (zero_mem _) one_ne_zero le
  choose D probe eD using fun a b => exists_testFamily_eq_ite (((smooth b).fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := EuclideanSpace.single a (1 : ℝ))))
    ((tsupport_fderiv_apply_subset ..).trans (sub b)) (zero_mem _) one_ne_zero le
  refine ⟨_, finite_range fun (k : Fin n × Fin n × SignType) m => D k.2.1 k.2.1 m + (if k.1 = k.2.1 then 0 else -(n * k.2.2) : ℝ) • D k.1 k.2.1 m,
    forall_mem_range.2 fun k => (probe ..).add (probe ..) _ (by simp +contextual [one, eq_comm]), fun H ⟨u, z, line⟩ m T kills => ?_⟩
  obtain ⟨i, ne⟩ : ∃ i, u i ≠ 0 := by by_contra! e; exact z (by ext; exact e _)
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨b, max⟩ := Finite.exists_max fun a => |u a|
  have pos := (abs_pos.2 ne).trans_le (max i)
  have zero := kills (∑ a, u a • D a b m) (fun x z => by_contra fun out => z (by simp [fun a => not_imp_comm.1 ((probe a b).1 m x) out])) <|
    killed_of_deriv line (F := (m + 1 : ℝ)⁻¹ • F b m) fun x t => by
      by_cases int : finite x ∈ lattice (Fin n) 1
      swap; simpa [eF, eD, int] using hasDerivAt_const t (0 : ℝ)
      have d := (((smooth b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id t).smul_const u).add_const (real x)).fun_const_smul (m + 1 : ℝ))).const_mul (m + 1 : ℝ)⁻¹
      have sum (l : Euc (Fin n) →L[ℝ] ℝ) : ∑ a, u a * l (EuclideanSpace.single a 1) = l u := by
        simpa using congrArg l ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u)
      simpa [eF, eD, int, sum, Nat.cast_add_one_ne_zero] using d
  by_contra! no
  rw [forall_mem_range] at no
  have small (a) (ne : a ≠ b) : n * |T (D a b m)| < T (D b b m) := by simpa [ne, mul_assoc] using no (a, b, SignType.sign (T (D a b m)))
  have big : 0 < T (D b b m) := by simpa using no (b, b, 0)
  simp only [map_sum, map_smul, smul_eq_mul] at zero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_eq_zero_iff_eq_neg] at zero
  have key := norm_sum_le_of_le (Finset.univ.erase b) (f := fun a => n * (u a * T (D a b m))) (n := fun _ => |u b| * T (D b b m)) fun a k => by
    grw [Real.norm_eq_abs, mul_left_comm, abs_mul, abs_mul, Nat.abs_cast, max a, small a (Finset.ne_of_mem_erase k)]
  rw [← Finset.mul_sum, Real.norm_eq_abs, abs_mul, ← abs_neg (∑ _ ∈ _, _), ← zero, abs_mul, abs_of_pos big] at key
  simp [Nat.cast_pred i.pos] at key
  linarith [mul_pos pos big]

variable (n) in
theorem exists_finite_testFamilies_nonpos (pp : p.Prime) : ∃ 𝓓 : Set (ℕ → Test (Fin n) ℝ), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsShrinkingTestFamily p 1 D) ∧ ∀ H, HasLine H → ∀ (m : ℕ) (T : Test (Fin n) ℝ →ₗ[ℝ] ℝ),
    (∀ φ : Test (Fin n) ℝ, (∀ x, φ x ≠ 0 → x ∈ box (m + 1 : ℝ)⁻¹ 1) → Killed H φ → T φ = 0) → ∃ D ∈ 𝓓, T (D m) ≤ 0 := by
  obtain ⟨𝓓, fin, probes, key⟩ := exists_finite_real_test_functions n p
  let β : ContDiffBump (0 : Euc (Fin n)) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  have o := isOpen_lattice (ι := Fin n) (q := p) (by simpa using pp.ne_zero)
  obtain ⟨s, sub, cover⟩ := ((isCompact_lattice (q := 1)).diff o).elim_nhds_subcover (fun w => (· - w) ⁻¹' lattice (Fin n) p) fun w _ =>
    (o.preimage (continuous_sub_right w)).mem_nhds (by simp)
  choose! D probe e using fun w m => exists_testFamily_eq_ite (w := w) β.contDiff β.tsupport_eq.le m pp.ne_zero le_rfl
  refine ⟨_, fin.union (s.finite_toSet.image fun w m => D 0 m + (-1 : ℝ) • D w m), ?_, fun H line m T kills => ?_⟩
  · rintro _ (k | ⟨w, k, rfl⟩)
    exacts [probes _ k, (probe 0 (zero_mem _)).add (probe w (sub w k).1) _ (by simp [show w ∉ lattice (Fin n) p from (sub w k).2, β.eventuallyEq_one.eq_of_nhds])]
  obtain line | line := line
  · exact (key H line m T kills).imp fun _ => .imp_left .inl
  obtain ⟨y, z, loc, line⟩ := line p pp
  obtain ⟨y, mem, prim⟩ := exists_primitive (H := H) pp z loc fun q => by simpa only [algebraMap_smul] using line (algebraMap ℚ _ q)
  obtain ⟨w, k, (near : y - w ∈ lattice (Fin n) p)⟩ := mem_iUnion₂.1 (cover prim)
  refine ⟨_, .inr ⟨w, k, rfl⟩, (kills _ (((probe 0 (zero_mem _)).add (probe w (sub w k).1) _ rfl).1 m) fun μ _ int inv => ?_).le⟩
  have same := MeasurePreserving.integral_comp ⟨by fun_prop, inv _ mem⟩ (measurableEmbedding_addLeft _) (D w m)
  have eq (x) : D w m (vec 0 y + x) = D 0 m x := by
    rw [e w (sub w k).1, e 0 (zero_mem _)]
    have k : finite (vec 0 y + x) - w ∈ lattice (Fin n) p ↔ finite x - 0 ∈ lattice (Fin n) p := by
      rw [map_add, finite_vec, sub_zero, add_sub_right_comm, add_mem_cancel_left near]
    split_ifs with a b b
    exacts [by simp, (b (k.1 a)).elim, (a (k.2 b)).elim, rfl]
  simp only [eq] at same
  simp [← sub_eq_add_neg, integral_sub (int _) (int _), same]

end FormsAsCovers.Blur.Equation
