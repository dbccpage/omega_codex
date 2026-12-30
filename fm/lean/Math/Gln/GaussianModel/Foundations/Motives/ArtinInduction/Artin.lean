import Gln.GaussianModel.Foundations.Motives.ArtinInduction.WeylMeasure
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.Characters
import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g : G}

section
variable [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure ν] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {I : Type}
  {χ : I → C(G, ℂ)}

variable (ν) in
def mean : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨fun f => ∫ x, f x ∂ν, fun f g => integral_add (integrable f.2) (integrable g.2)⟩,
  fun c f => integral_smul c f⟩ (ν.real univ) fun f => (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm ..)

namespace Characters
variable (h : Characters μ χ)
include h
set_option linter.unusedSectionVars false

theorem comm (i x y) : χ i (x * y) = χ i (y * x) := by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simp [e, Matrix.trace_mul_comm (π x)]

theorem cyclic (i) : Cyclic (χ i) := fun g => by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simpa [e] using trace_mem (π g)

theorem cyclic_conj (i) : Cyclic (conj <| χ i ·) := fun g => by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simpa only [e, map_pow, ← Matrix.conjTranspose_pow, Matrix.trace_conjTranspose] using! trace_mem (π g).conjTranspose

theorem weyl (w : IsWeyl g ν) (c) {f : G → ℂ} (cont : Continuous f) (comm : ∀ x y, f (x * y) = f (y * x)) :
    ∫ x in coset c, f x ∂ν = (ν.real (coset c) / μ.real (coset c)) • ∫ x in coset c, f x ∂μ := by
  refine (mean (ν.restrict (coset c))).eqOn_closure_span (g := (ν.real (coset c) / μ.real (coset c)) • mean (μ.restrict (coset c))) ?_ (h.dense ⟨f, cont⟩ comm)
  rintro _ ⟨i, rfl⟩
  obtain ⟨_, _, _, π, k, u, irr, e⟩ := h.rep i
  change ∫ x in coset c, χ i x ∂ν = (ν.real (coset c) / μ.real (coset c)) • ∫ x in coset c, χ i x ∂μ
  obtain one | ⟨a, b⟩ := or_and_left.2 ⟨w.kills c π k u irr, kills_of_invariant (fun _ => invariant_coset (measurePreserving_mul_left μ _) c) π k u irr⟩
  swap; · simp [e, a, b]
  have : EqOn (χ i) (fun _ => (QuotientGroup.lift _ π (Subgroup.normalClosure_le_normal (range_subset_iff.2 one)) c).trace) (coset c) := by
    rintro x rfl; exact e x
  simp only [setIntegral_congr_fun (measurableSet_coset c) this, setIntegral_const, smul_smul]
  rw [div_mul_cancel₀ _ ((measureReal_ne_zero_iff).2 ((isClopen_coset c).2.measure_ne_zero μ (QuotientGroup.mk_surjective c)))]

theorem dominated (w : IsWeyl g ν) : ∃ C, ∀ f : G → ℝ, Continuous f → (∀ x y, f (x * y) = f (y * x)) → 0 ≤ f → ∫ x, f x ∂ν ≤ C * ∫ x, f x ∂μ := by
  refine ⟨∑ c, ν.real (coset c) / μ.real (coset c), fun f cont comm pos => ?_⟩
  rw [← setIntegral_univ, show univ = ⋃ c : Component G, coset c by ext; simp, integral_iUnion_fintype measurableSet_coset
    (pairwise_disjoint_fiber _) fun _ => integrable cont, Finset.sum_mul]
  gcongr with c
  have := h.weyl w c (f := (f ·)) (by fun_prop) fun x y => by rw [comm]
  simp only [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj] at this
  exact this.trans_le (mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable cont) (.of_forall pos)) (by positivity))

theorem integral_sum (t : Finset I) (a : I → ℂ) {j} (m : j ∉ t → a j = 0) : ∫ x, (∑ i ∈ t, a i * χ i x) * conj (χ j x) ∂μ = a j := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun _ _ => by exact integrable]
  classical simp +contextual [integral_const_mul, h.orthonormal, m]

theorem bessel (w : IsWeyl g ν) {F : G → ℂ} (c : Continuous F) (s : (fun k => F (g ^ (k + 1))) ∈ sums) :
    ∀ᶠ i in cofinite, ∫ x, F x * conj (χ i x) ∂ν = 0 := by
  choose m e using fun i => w.int (F := fun x => F x * conj (χ i x)) (by fun_prop) (sums.mul_mem s (h.cyclic_conj i g))
  obtain ⟨C, dom⟩ := h.dominated w
  obtain ⟨K, le⟩ := c.bounded_above_of_compact_support (.of_compactSpace _)
  suffices Summable fun i => (m i : ℝ) ^ 2 from (this.tendsto_cofinite_zero.eventually_lt_const one_pos).mono fun i l => by
    rw [sq_lt_one_iff_abs_lt_one] at l
    simp [e, Int.abs_lt_one_iff.1 (mod_cast l)]
  refine summable_of_sum_le (c := (K * C) ^ 2) (fun _ => sq_nonneg _) fun t => ?_
  let p (x) := ∑ i ∈ t, m i * χ i x
  have : Continuous p := by fun_prop
  have pair (ν : Measure G) [IsFiniteMeasure ν] {F : G → ℂ} (c : Continuous F) (e : ∀ i ∈ t, ∫ x, F x * conj (χ i x) ∂ν = m i) :
      ∫ x, F x * conj (p x) ∂ν = (∑ i ∈ t, (m i : ℝ) ^ 2 : ℝ) := by
    simp only [p, map_sum, map_mul, Finset.mul_sum, mul_left_comm (F _)]
    rw [integral_finsetSum _ fun _ _ => by exact integrable]
    simp +contextual [integral_const_mul, e, sq]
  have two := pair μ this fun i n => h.integral_sum t (m ·) (absurd n)
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_inj] at two
  have := calc ∑ i ∈ t, (m i : ℝ) ^ 2
    _ ≤ ‖∫ x, F x * conj (p x) ∂ν‖ := by rw [pair ν c fun i _ => e i, Complex.norm_real]; exact le_abs_self _
    _ ≤ ∫ x, K * ‖p x‖ ∂ν := norm_integral_le_of_norm_le integrable (.of_forall fun x => norm_mul_le_of_le (le x) (by simp))
    _ ≤ ∫ x, K * (C * ‖p x‖) ∂μ := by
      simp only [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (dom _ this.norm (fun x y => by simp [p, h.comm _ x]) fun _ => norm_nonneg _) ((norm_nonneg _).trans (le 1))
    _ ≤ ∫ x, ((K * C) ^ 2 + ‖p x‖ ^ 2) / 2 ∂μ := integral_mono integrable integrable fun x => by linarith [sq_nonneg (K * C - ‖p x‖)]
  rw [integral_div, integral_add integrable integrable, two, integral_const, probReal_univ, one_smul] at this
  linarith

theorem eventually_zero {φ : G → ℂ} (cont : Continuous φ) (comm : ∀ x y, φ (x * y) = φ (y * x)) (cyc : Cyclic φ) (c : Component G) :
    ∀ᶠ i in cofinite, ∫ x in coset c, φ x * conj (χ i x) ∂μ = 0 := by
  classical
  obtain ⟨g, e : _ = c, ν, _, w⟩ := exists_weyl c
  have : NeZero (orderOf c) := ⟨(orderOf_pos c).ne'⟩
  have key (z : ℂ) (one : z ^ orderOf c = 1) :
      ∀ᶠ i in cofinite, ∑ j : Fin (orderOf c), z ^ j.1 * ∫ x in coset (c ^ j.1), φ x * conj (χ i x) ∂ν = 0 := by
    have k (c) : Continuous ((coset c).indicator φ) := (isClopen_coset c).continuous_indicator cont
    refine (h.bessel w (F := fun x => ∑ j : Fin (orderOf c), z ^ j.1 * (coset (c ^ j.1)).indicator φ x) (by fun_prop) ?_).mono fun i zero => ?_
    · convert sums.mul_mem (geom_mem z) (cyc g) with k
      rw [Fintype.sum_eq_single (Fin.ofNat _ (k + 1)) fun j n => ?_]
      · simp [e, ← pow_eq_pow_mod _ one]
      · have : c ^ (k + 1) ≠ c ^ j.1 := fun e => n (Fin.ext ((pow_inj_mod.1 e).trans (Nat.mod_eq_of_lt j.2)).symm)
        simp [e, this]
    simp only [Finset.sum_mul, mul_assoc] at zero
    rw [integral_finsetSum _ fun _ _ => by exact integrable] at zero
    simpa only [integral_const_mul, ← integral_indicator (measurableSet_coset _), indicator_mul_left] using zero
  obtain ⟨z, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (orderOf c)
  filter_upwards [eventually_all.2 fun j : Fin (orderOf c) => key (z ^ j.1) (by rw [pow_right_comm, root.1, one_pow])] with i zero
  have := congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (fun a b e => Fin.ext (root.pow_inj a.2 b.2 e)) zero) 1
  rw [Fin.val_one', pow_mod_orderOf, pow_one, h.weyl w c (by fun_prop) fun x y => by rw [comm, h.comm]] at this
  exact (smul_eq_zero.1 this).resolve_left <| div_ne_zero (e ▸ w.pos.ne') <|
    (measureReal_ne_zero_iff).2 ((isClopen_coset c).2.measure_ne_zero μ (QuotientGroup.mk_surjective c))

theorem mem_span (φ : C(G, ℂ)) (comm : ∀ x y, φ (x * y) = φ (y * x)) (cyc : Cyclic φ) : φ ∈ Submodule.span ℂ (range χ) := by
  let a (i) := ∫ x, φ x * conj (χ i x) ∂μ
  have fin : {i | a i ≠ 0}.Finite := eventually_cofinite.1 <| (eventually_all.2 (h.eventually_zero φ.continuous comm cyc)).mono fun i z => by
    unfold a
    rw [← setIntegral_univ, show univ = ⋃ c : Component G, coset c by ext; simp, integral_iUnion_fintype measurableSet_coset
      (pairwise_disjoint_fiber _) fun _ => by exact integrable]
    simp [z]
  suffices φ - ∑ i ∈ fin.toFinset, a i • χ i = 0 from sub_eq_zero.1 this ▸ Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  generalize e : φ - _ = f
  have e (x) : f x = φ x - ∑ i ∈ fin.toFinset, a i * χ i x := by simp [← e]
  have zero (j) : ∫ x, f x * conj (χ j x) ∂μ = 0 := by
    simp only [e, sub_mul]
    rw [integral_sub integrable integrable, h.integral_sum _ a (by simp), sub_self]
  have : ∫ x, conj (f x) * f x ∂μ = 0 := (mean μ ∘L ContinuousLinearMap.mul ℂ _ (star f)).eqOn_closure_span (g := 0)
    (forall_mem_range.2 fun j => by simpa [← integral_conj] using! congrArg conj (zero j)) (h.dense f fun x y => by simp only [e, comm x, h.comm _ x])
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  ext x
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) (f := fun x => ‖f x‖ ^ 2) (f.continuous.norm.pow 2) (.of_compactSpace _)
    (fun _ => sq_nonneg _) (by simpa)).ne' this

end Characters
end

theorem Cyclic.isRationalCharacter {φ : G → ℂ} (cyc : Cyclic φ) (cont : Continuous φ) (comm : ∀ x y, φ (x * y) = φ (y * x)) : IsRationalCharacter φ := by
  borelize G
  have := metrizable (G := G)
  obtain ⟨μ, _, _⟩ := Galois.exists_haar G
  obtain ⟨I, χ, h⟩ := exists_characters μ
  refine Submodule.span_mono ?_ (cyc.mem_span (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h.cyclic i)
    (Submodule.apply_mem_span_image_of_mem_span (ContinuousMap.coeFnLinearMap ℂ) (h.mem_span ⟨φ, cont⟩ comm cyc)))
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  obtain ⟨ι, _, _, π, c, -, -, e⟩ := h.rep i
  have f := Fintype.equivFin ι
  exact ⟨Fintype.card ι, ⟨(Matrix.reindexAlgEquiv ℂ ℂ f).toMulEquiv.toMonoidHom.comp π, c.matrix_reindex f f⟩,
    funext fun g => (e g).trans (f.symm.sum_comp fun i => π g i i).symm⟩

end GaussianFoundations.Motives.Induction
