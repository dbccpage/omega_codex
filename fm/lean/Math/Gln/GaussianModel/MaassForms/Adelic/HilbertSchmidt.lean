import Mathlib

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type} {A B : E →L[ℝ] E}

variable (E) in
def someBasis : HilbertBasis (exists_hilbertBasis ℝ E).choose ℝ E := (exists_hilbertBasis ℝ E).choose_spec.choose

def IsHilbertSchmidt₃ (A : E →L[ℝ] E) : Prop := Summable fun i => ‖A (someBasis E i)‖ ^ 2
def hs (A : E →L[ℝ] E) : ℝ := √(∑' i, ‖A (someBasis E i)‖ ^ 2)
def hsInner (A B : E →L[ℝ] E) : ℝ := ∑' i, ⟪A (someBasis E i), B (someBasis E i)⟫

theorem hs_nonneg (A : E →L[ℝ] E) : 0 ≤ hs A := Real.sqrt_nonneg _

theorem hasSum_inner_sq (b : HilbertBasis ι ℝ E) (v : E) : HasSum (fun i => ⟪v, b i⟫ ^ 2) (‖v‖ ^ 2) := by
  simpa only [real_inner_comm v, ← sq, real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner v v

theorem hasSum_adjoint {κ : Type} {b : HilbertBasis ι ℝ E} (c : HilbertBasis κ ℝ E) {s} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) s) :
    HasSum (fun j => ‖A.adjoint (c j)‖ ^ 2) s := by
  have a i := hasSum_inner_sq c (A (b i))
  have S : Summable fun p : ι × κ => ⟪A (b p.1), c p.2⟫ ^ 2 :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun i => (a i).summable, h.summable.congr fun i => (a i).tsum_eq.symm⟩
  rw [h.unique (S.hasSum.prod_fiberwise a)]
  refine ((Equiv.prodComm κ ι).hasSum_iff.2 S.hasSum).prod_fiberwise fun j => ?_
  simpa [A.adjoint_inner_left, real_inner_comm (c j)] using hasSum_inner_sq b (A.adjoint (c j))

theorem hasSum_adjoint_iff {κ : Type} (b : HilbertBasis ι ℝ E) (c : HilbertBasis κ ℝ E) {s} :
    HasSum (fun j => ‖A.adjoint (c j)‖ ^ 2) s ↔ HasSum (fun i => ‖A (b i)‖ ^ 2) s :=
  ⟨fun h => by simpa using hasSum_adjoint b h, hasSum_adjoint c⟩

theorem isHilbertSchmidt_iff (b : HilbertBasis ι ℝ E) : IsHilbertSchmidt₃ A ↔ Summable fun i => ‖A (b i)‖ ^ 2 :=
  exists_congr fun _ => (hasSum_adjoint_iff _ b).symm.trans (hasSum_adjoint_iff b b)
theorem hs_sq (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) : hs A ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 :=
  (Real.sq_sqrt (by positivity)).trans (tsum_eq_tsum_of_hasSum_iff_hasSum ((hasSum_adjoint_iff _ b).symm.trans (hasSum_adjoint_iff b b)))
theorem IsHilbertSchmidt₃.hasSum (h : IsHilbertSchmidt₃ A) (b : HilbertBasis ι ℝ E) : HasSum (fun i => ‖A (b i)‖ ^ 2) (hs A ^ 2) := hs_sq b A ▸ ((isHilbertSchmidt_iff b).1 h).hasSum
theorem hs_of_hasSum (b : HilbertBasis ι ℝ E) {s} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) s) : IsHilbertSchmidt₃ A ∧ hs A ^ 2 = s :=
  ⟨(isHilbertSchmidt_iff b).2 h.summable, (hs_sq b A).trans h.tsum_eq⟩

theorem isHilbertSchmidt_iff_memℓp : IsHilbertSchmidt₃ A ↔ Memℓp (fun i => A (someBasis E i)) 2 := by simp [memℓp_gen_iff, IsHilbertSchmidt₃]
theorem isHilbertSchmidt_zero : IsHilbertSchmidt₃ (0 : E →L[ℝ] E) := isHilbertSchmidt_iff_memℓp.2 zero_memℓp
theorem IsHilbertSchmidt₃.add (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : IsHilbertSchmidt₃ (A + B) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).add (isHilbertSchmidt_iff_memℓp.1 k))
theorem IsHilbertSchmidt₃.sub (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : IsHilbertSchmidt₃ (A - B) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).sub (isHilbertSchmidt_iff_memℓp.1 k))
theorem IsHilbertSchmidt₃.smul (h : IsHilbertSchmidt₃ A) (c : ℝ) : IsHilbertSchmidt₃ (c • A) := isHilbertSchmidt_iff_memℓp.2 ((isHilbertSchmidt_iff_memℓp.1 h).const_smul c)

variable (E) in
theorem exists_embedding : ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (j : (E →L[ℝ] E) →ₗ[ℝ] F),
    ∀ A, IsHilbertSchmidt₃ A → ‖j A‖ = hs A ∧ ∀ B, IsHilbertSchmidt₃ B → ⟪j A, j B⟫ = hsInner A B := by
  let S : Submodule ℝ (E →L[ℝ] E) := ⟨⟨⟨{A | IsHilbertSchmidt₃ A}, IsHilbertSchmidt₃.add⟩, isHilbertSchmidt_zero⟩, fun c _ h => IsHilbertSchmidt₃.smul h c⟩
  let f : S →ₗ[ℝ] lp (fun _ : (exists_hilbertBasis ℝ E).choose => E) 2 := ⟨⟨fun A => ⟨_, isHilbertSchmidt_iff_memℓp.1 A.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨j, e⟩ := f.exists_extend
  have k A (a : IsHilbertSchmidt₃ A) B (b : IsHilbertSchmidt₃ B) : ⟪j A, j B⟫ = hsInner A B := congr(⟪$e ⟨A, a⟩, $e ⟨B, b⟩⟫)
  exact ⟨_, _, _, j, fun A a => ⟨by rw [norm_eq_sqrt_real_inner, k A a A a]; simp [hs, hsInner], k A a⟩⟩

theorem hs_add_le (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : hs (A + B) ≤ hs A + hs B := by
  obtain ⟨F, _, _, j, e⟩ := exists_embedding E
  rw [← (e _ h).1, ← (e _ k).1, ← (e _ (h.add k)).1, map_add]; exact norm_add_le ..
theorem hs_sub_sq (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : hs (A - B) ^ 2 = hs A ^ 2 - 2 * hsInner A B + hs B ^ 2 := by
  obtain ⟨F, _, _, j, e⟩ := exists_embedding E
  rw [← (e _ h).1, ← (e _ k).1, ← (e _ (h.sub k)).1, ← (e _ h).2 _ k, map_sub, norm_sub_sq_real]
theorem abs_hsInner_le (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : |hsInner A B| ≤ hs A * hs B := by
  obtain ⟨F, _, _, j, e⟩ := exists_embedding E
  rw [← (e _ h).1, ← (e _ k).1, ← (e _ h).2 _ k]; exact abs_real_inner_le_norm ..
theorem hasSum_hsInner (b : HilbertBasis ι ℝ E) (h : IsHilbertSchmidt₃ A) (k : IsHilbertSchmidt₃ B) : HasSum (fun i => ⟪A (b i), B (b i)⟫) (hsInner A B) := by
  convert (((h.hasSum b).add (k.hasSum b)).sub ((h.sub k).hasSum b)).div_const 2 using 1
  · ext i; rw [_root_.sub_apply, norm_sub_sq_real]; ring
  · rw [hs_sub_sq h k]; ring

theorem IsHilbertSchmidt₃.adjoint (h : IsHilbertSchmidt₃ A) : IsHilbertSchmidt₃ A.adjoint := (hasSum_adjoint _ (h.hasSum (someBasis E))).summable
theorem hs_adjoint (A : E →L[ℝ] E) : hs A.adjoint = hs A := congrArg Real.sqrt (tsum_eq_tsum_of_hasSum_iff_hasSum (hasSum_adjoint_iff ..))
theorem hs_smul (c : ℝ) (A : E →L[ℝ] E) : hs (c • A) = |c| * hs A := by
  simp [hs, norm_smul, mul_pow, tsum_mul_left, sq_nonneg, Real.sqrt_sq_eq_abs]
theorem hs_sub_comm (A B : E →L[ℝ] E) : hs (A - B) = hs (B - A) := by simp [hs, norm_sub_rev]

theorem IsHilbertSchmidt₃.of_le (h : IsHilbertSchmidt₃ A) {c : ℝ} (n : 0 ≤ c) (l : ∀ v, ‖B v‖ ≤ c * ‖A v‖) : IsHilbertSchmidt₃ B ∧ hs B ≤ c * hs A := by
  have l v : ‖B v‖ ^ 2 ≤ c ^ 2 * ‖A v‖ ^ 2 := by grw [l, mul_pow]
  have k : IsHilbertSchmidt₃ B := .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => l _) (Summable.mul_left _ h)
  refine ⟨k, le_of_sq_le_sq ?_ (mul_nonneg n (hs_nonneg _))⟩
  rw [mul_pow]; exact hasSum_le (fun _ => l _) (k.hasSum (someBasis E)) ((h.hasSum _).mul_left _)

theorem IsHilbertSchmidt₃.mul_left (h : IsHilbertSchmidt₃ A) (B) : IsHilbertSchmidt₃ (B * A) := (h.of_le (norm_nonneg B) fun _ => B.le_opNorm _).1
theorem hs_mul_left (h : IsHilbertSchmidt₃ A) (B) : hs (B * A) ≤ ‖B‖ * hs A := (h.of_le (norm_nonneg B) fun _ => B.le_opNorm _).2
theorem IsHilbertSchmidt₃.mul_right (h : IsHilbertSchmidt₃ A) (B) : IsHilbertSchmidt₃ (A * B) := by simpa [ContinuousLinearMap.mul_def] using (h.adjoint.mul_left B.adjoint).adjoint
theorem hs_mul_right (h : IsHilbertSchmidt₃ A) (B) : hs (A * B) ≤ hs A * ‖B‖ := by
  rw [← hs_adjoint]; simpa [ContinuousLinearMap.mul_def, hs_adjoint, mul_comm] using hs_mul_left h.adjoint B.adjoint

theorem IsHilbertSchmidt₃.norm_le (h : IsHilbertSchmidt₃ A) : ‖A‖ ≤ hs A := A.opNorm_le_bound (hs_nonneg A) fun v => by
  refine le_of_sq_le_sq ?_ (mul_nonneg (hs_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← hs_adjoint, mul_comm]
  refine hasSum_le (fun i => ?_) (hasSum_inner_sq (someBasis E) _) ((h.adjoint.hasSum (someBasis E)).mul_left _)
  grw [← A.adjoint_inner_right, ← sq_abs, abs_real_inner_le_norm, mul_pow]

theorem hasSum_rankOne (b : HilbertBasis ι ℝ E) (u v : E) : HasSum (fun i => ‖rankOne ℝ u v (b i)‖ ^ 2) ((‖u‖ * ‖v‖) ^ 2) := by
  simpa [norm_smul, mul_pow, mul_comm] using (hasSum_inner_sq b v).mul_left (‖u‖ ^ 2)
theorem isHilbertSchmidt_rankOne (u v : E) : IsHilbertSchmidt₃ (rankOne ℝ u v) := (hasSum_rankOne ..).summable
theorem hs_rankOne (u v : E) : hs (rankOne ℝ u v) = ‖u‖ * ‖v‖ := by rw [hs, (hasSum_rankOne ..).tsum_eq, Real.sqrt_sq (by positivity)]
theorem hsInner_rankOne (u v : E) (A) : hsInner (rankOne ℝ u v) A = ⟪u, A v⟫ := by
  simpa [hsInner, inner_smul_left, inner_smul_right, HilbertBasis.repr_apply_apply, real_inner_comm v] using
    ((innerSL ℝ u ∘L A).hasSum ((someBasis E).hasSum_repr v)).tsum_eq

theorem IsHilbertSchmidt₃.tendsto (h : IsHilbertSchmidt₃ A) {l : Filter ι} {T : ι → E →L[ℝ] E} {C : ℝ} (b : ∀ i, ‖T i‖ ≤ C) (t : ∀ v, Tendsto (T · v) l (𝓝 (B v))) :
    Tendsto (fun i => hs (T i * A - B * A)) l (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (Summable.mul_left ((C + ‖B‖) ^ 2) h)
    (fun k => (tendsto_iff_norm_sub_tendsto_zero.1 (t (A (someBasis E k)))).pow 2) (.of_forall fun i k => by
      grw [norm_pow, norm_norm, norm_sub_le, (T i).le_opNorm, B.le_opNorm, b, ← add_mul, mul_pow])
  simpa [hs] using this.sqrt

theorem IsHilbertSchmidt₃.isCompactOperator (h : IsHilbertSchmidt₃ A) : IsCompactOperator A := by
  classical
  let U (s : Finset E) := Submodule.span ℝ (s : Set E)
  have t := h.tendsto (B := 1) (l := atTop) (fun s => (U s).starProjection_norm_le) fun v => tendsto_atTop_of_eventually_const (i₀ := {v})
    fun s m => Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (by simpa using m))
  refine isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => ((h.mul_left _).sub h).norm_le) t)) (.of_forall fun s => ?_)
  exact (isCompactOperator_of_locallyCompactSpace_dom ((U s).orthogonalProjectionOnto ∘L A)).clm_comp (U s).subtypeL

theorem hs_of_kernel {X : Type} [MeasurableSpace X] {μ : Measure X} (j : E →ₗᵢ[ℝ] Lp ℝ 2 μ) {k : X → E} (m : MemLp k 2 μ)
    (h : ∀ v, j (A v) =ᵐ[μ] fun x => ⟪k x, v⟫) : IsHilbertSchmidt₃ A ∧ hs A ^ 2 = ∫ x, ‖k x‖ ^ 2 ∂μ := by
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℝ E
  have e v : ‖A v‖ ^ 2 = ∫ x, ⟪k x, v⟫ ^ 2 ∂μ := by
    rw [← j.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae ((h v).mono fun x e => by simp [e])
  obtain ⟨_, ⟨t, c, l⟩, a⟩ := m.aestronglyMeasurable.isSeparable_ae_range
  let S := ⋃ y ∈ t, Function.support fun i => ⟪y, b i⟫ ^ 2
  have : Countable S := c.biUnion fun y _ => (hasSum_inner_sq b y).summable.countable_support
  have z : ∀ᵐ x ∂μ, ∀ i ∉ S, ⟪k x, b i⟫ ^ 2 = 0 := a.mono fun x m i n =>
    Set.EqOn.closure (f := (⟪·, b i⟫ ^ 2)) (g := fun _ => 0) (fun y m => not_not.1 fun e => n (Set.mem_biUnion m e)) (by fun_prop) (by fun_prop) (l m)
  have s : ∀ᵐ x ∂μ, HasSum (fun i : S => ⟪k x, b i⟫ ^ 2) (‖k x‖ ^ 2) :=
    z.mono fun x z => (hasSum_subtype_iff_of_support_subset (Function.support_subset_iff'.2 z)).2 (hasSum_inner_sq b _)
  refine hs_of_hasSum b ?_
  simp only [e]
  rw [← hasSum_subtype_iff_of_support_subset (s := S) (Function.support_subset_iff'.2 fun i n => integral_eq_zero_of_ae (z.mono fun x z => z i n))]
  exact hasSum_integral_of_dominated_convergence (fun (i : S) x => ⟪k x, b i⟫ ^ 2) (fun i => m.aestronglyMeasurable.inner_const.pow 2) (by simp)
    (s.mono fun _ s => s.summable) (m.norm.integrable_sq.congr (s.mono fun _ s => s.tsum_eq.symm)) s

end Maass.Adelic
