import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.Field
open Weights.Statement Filter Topology TensorProduct IntermediateField

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem dense_algebraic : Dense {y : PadicAlgCl ℓ | IsAlgebraic ℚ y} := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  set n := (minpoly ℚ_[ℓ] x).natDegree with hn
  have ε0 : 0 < (r / max ‖x‖ 1) ^ n / (n + 1) := by positivity
  obtain ⟨g, hg, deg, close⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic hx) ε0
  obtain ⟨y, hy, lt⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt ε0 (minpoly.aeval ℚ_[ℓ] x)
    (minpoly.monic hx) (hg.map (algebraMap ℚ ℚ_[ℓ])) (by rw [Polynomial.natDegree_map, deg]) close (IsAlgClosed.splits _)
  rw [← hn, mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) (minpoly.natDegree_pos hx).ne',
    div_mul_cancel₀ _ (by positivity)] at lt
  refine ⟨y, mem_ball_iff_norm'.2 lt, g, hg.ne_zero, ?_⟩
  rw [← Polynomial.aeval_map_algebraMap ℚ_[ℓ]]
  exact (Polynomial.mem_aroots.1 hy).2

private theorem exists_algebraic_generator (x : PadicAlgCl ℓ) : ∃ y : PadicAlgCl ℓ, IsAlgebraic ℚ y ∧ x ∈ ℚ_[ℓ]⟮y⟯ := by
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 x, ∀ x' ∈ (minpoly ℚ_[ℓ] x).rootSet (PadicAlgCl ℓ), x ≠ x' → ‖x - y‖ < ‖x - x'‖ :=
    (Polynomial.rootSet_finite _ _).eventually_all.2 fun x' _ => eventually_imp_distrib_left.2 fun ne =>
      mem_of_superset (Metric.ball_mem_nhds x (norm_sub_pos_iff.2 ne)) fun y => mem_ball_iff_norm'.1
  obtain ⟨y, hy, h⟩ := dense_algebraic.inter_nhds_nonempty this
  exact ⟨y, hy, IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x) (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral y) fun x' c => h x' ((isConjRoot_iff_mem_minpoly_rootSet hx).1 c)⟩

theorem _root_.Weights.exists_larger {I : Type} [Finite I] (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]
    (f : I → PadicAlgCl ℓ) :
    ∃ E' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E' ∧ E ≤ E' ∧ ∀ i, f i ∈ E' :=
  have := finiteDimensional_adjoin (K := ℚ_[ℓ]) (S := Set.range f) fun x _ => Algebra.IsIntegral.isIntegral x
  ⟨E ⊔ adjoin ℚ_[ℓ] (Set.range f), inferInstance, le_sup_left,
    fun i => le_sup_right (a := E) (subset_adjoin _ _ ⟨i, rfl⟩)⟩

section Product
variable {k G I : Type} [Field k] [Group G] [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

theorem trace_pi [DecidableEq I] [∀ i, FiniteDimensional k (V i)] (f : Module.End k (∀ i, V i)) :
    LinearMap.trace k _ f = ∑ i, LinearMap.trace k (V i) ((LinearMap.proj i ∘ₗ f) ∘ₗ LinearMap.single k V i) := by
  have : f = ∑ i, LinearMap.single k V i ∘ₗ LinearMap.proj i ∘ₗ f :=
    LinearMap.ext fun x => by simp [Finset.univ_sum_single]
  conv_lhs => rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _

def product (ρ : ∀ i, Representation k G (V i)) : Representation k G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => ρ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp

omit [Fintype I] in
theorem product_block [DecidableEq I] (ρ : ∀ i, Representation k G (V i)) (g i) :
    (LinearMap.proj i ∘ₗ product ρ g) ∘ₗ LinearMap.single k V i = ρ i g :=
  LinearMap.ext fun x => congrArg (ρ i g) (Pi.single_eq_same i x)

omit [Fintype I] in
theorem product_eq_one {ρ : ∀ i, Representation k G (V i)} {g} (h : ∀ i, ρ i g = 1) : product ρ g = 1 :=
  LinearMap.ext fun x => funext fun i => congr($(h i) (x i))

theorem isContinuous_product [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]
    {ρ : ∀ i, Representation k G (V i)} (h : ∀ i, IsContinuous (ρ i)) : IsContinuous (product ρ) := by
  classical
  intro x l
  convert continuous_finsetSum Finset.univ fun i _ => h i (x i) (l ∘ₗ LinearMap.single k V i)
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
  rfl
end Product

variable {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup U] [Module (PadicAlgCl ℓ) U] [FiniteDimensional (PadicAlgCl ℓ) U]

private theorem exists_entries {I : Type} [Fintype I] [DecidableEq I] (A : G →* Matrix I I (PadicAlgCl ℓ))
    (h : ∀ i j, Continuous fun g => A g i j) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧ ∀ g i j, A g i j ∈ E := by
  have := (Algebraic.countable ℚ (PadicAlgCl ℓ)).to_subtype
  let E (y : I × I → {y : PadicAlgCl ℓ | IsAlgebraic ℚ y}) := adjoin ℚ_[ℓ] (Set.range fun i => (y i).val)
  have fin (y) : FiniteDimensional ℚ_[ℓ] (E y) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨y, hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun y => ⋂ i : I × I, {g | A g i.1 i.2 ∈ E y})
    (fun y => isClosed_iInter fun i =>
      have : FiniteDimensional ℚ_[ℓ] (Subalgebra.toSubmodule (E y).toSubalgebra) := fin y
      (Subalgebra.toSubmodule (E y).toSubalgebra).closed_of_finiteDimensional.preimage (h _ _))
    (Set.iUnion_eq_univ_iff.2 fun g => by
      choose y h1 h2 using fun i : I × I => exists_algebraic_generator (A g i.1 i.2)
      exact ⟨fun i => ⟨y i, h1 i⟩, Set.mem_iInter.2 fun i =>
        adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_range_self i)) (h2 i)⟩)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ hy
  obtain ⟨E', fin', le, mem⟩ := exists_larger (E y) fun x : t × I × I => A x.1.val⁻¹ x.2.1 x.2.2
  refine ⟨E', fin', fun g i j => ?_⟩
  obtain ⟨a, ha, hg⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g))
  rw [← inv_mul_cancel_left a g, map_mul, Matrix.mul_apply]
  exact sum_mem fun m _ => mul_mem (mem (⟨a, ha⟩, i, m)) (le (Set.mem_iInter.1 hg (m, j)))

variable {ρ : Representation (PadicAlgCl ℓ) G U}

omit [FiniteDimensional (PadicAlgCl ℓ) U] in
theorem exists_entries_basis {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (PadicAlgCl ℓ) U)
    (h : IsContinuous ρ) : ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E :=
  exists_entries ((LinearMap.toMatrixAlgEquiv b : _ →* _).comp ρ) fun i j =>
    (h (b j) (b.coord i)).congr fun g => (LinearMap.toMatrix_apply b b (ρ g) i j).symm

theorem exists_values (h : IsContinuous ρ) (Φ : Module.End (PadicAlgCl ℓ) U →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧ ∀ g, Φ (ρ g) ∈ E := by
  let b := Module.finBasis (PadicAlgCl ℓ) U
  obtain ⟨E, _, hE⟩ := exists_entries_basis b h
  obtain ⟨E', fin, le, mem⟩ := exists_larger E fun i => Φ (b.end i)
  refine ⟨E', fin, fun g => ?_⟩
  rw [← b.end.sum_repr (ρ g), map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  exact mul_mem (le (by simpa [Matrix.stdBasis] using hE g i.1 i.2)) (mem i)

theorem exists_restriction (h : IsContinuous ρ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ_[ℓ] W) (_ : FiniteDimensional ℚ_[ℓ] W)
      (R : Representation ℚ_[ℓ] G W), IsContinuous R ∧ (∀ g, ρ g = 1 → R g = 1) ∧
      (∃ n : ℕ, ∀ g (a : ℤ), LinearMap.trace _ _ (ρ g) = a → LinearMap.trace _ _ (R g) = n * a) ∧
      (∃ π : PadicAlgCl ℓ ⊗[ℚ_[ℓ]] W →ₗ[PadicAlgCl ℓ] U,
        Function.Surjective π ∧ ∀ σ x, π (overClosure R σ x) = ρ σ (π x)) ∧
      ∀ (Φ : Module.End (PadicAlgCl ℓ) U →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) (l : PadicAlgCl ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]),
        ∃ f : Module.End ℚ_[ℓ] W →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ g, f (R g) = l (Φ (ρ g)) := by
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) (PadicAlgCl ℓ) U) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨E, _, hE⟩ := exists_entries_basis b h
  let _ : Module ℚ_[ℓ] U := Module.compHom U (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  have : IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) U := .of_compHom _ _ _
  let A (g : G) : Matrix (Fin d) (Fin d) E := .of fun i j => ⟨_, hE g i j⟩
  let j : (Fin d → E) →ₗ[ℚ_[ℓ]] U :=
    b.equivFun.symm.toLinearMap.restrictScalars ℚ_[ℓ] ∘ₗ E.val.toLinearMap.compLeft (Fin d)
  have repr (x i) : b.repr (j x) i = x i := congr($(b.equivFun.apply_symm_apply fun i => (x i : PadicAlgCl ℓ)) i)
  have inj : Function.Injective j := fun x y e => funext fun i => Subtype.ext (by rw [← repr, ← repr, e])
  have single (i) : j (Pi.single i 1) = b i := b.ext_elem fun m => by
    rw [repr]
    by_cases e : m = i <;> simp [e]
  let R₀ (g : G) : Module.End ℚ_[ℓ] (Fin d → E) := (A g).mulVecLin.restrictScalars ℚ_[ℓ]
  have R₀_apply (g x i) : (R₀ g x i : PadicAlgCl ℓ) = ∑ m, LinearMap.toMatrix b b (ρ g) i m * x m :=
    map_sum E.val _ _
  have eqv (g x) : j (R₀ g x) = ρ g (j x) := b.ext_elem fun i => by
    rw [repr, R₀_apply, ← LinearMap.toMatrix_mulVec_repr b b]
    simp only [Matrix.mulVec, dotProduct, repr]
  have one (g) (e : ρ g = 1) : R₀ g = 1 := LinearMap.ext fun x => inj (by rw [eqv, e]; rfl)
  let R : Representation ℚ_[ℓ] G (Fin d → E) := ⟨⟨R₀, one 1 ρ.map_one⟩, fun g g' =>
    LinearMap.ext fun x => inj (by simp only [eqv, map_mul, Module.End.mul_apply])⟩
  refine ⟨Fin d → E, inferInstance, inferInstance, inferInstance, R, fun x l => ?_, one,
    ⟨Module.finrank ℚ_[ℓ] E, fun g a ha => ?_⟩, ⟨j.liftBaseChange (PadicAlgCl ℓ), ?_, fun g x => ?_⟩, fun Φ l => ?_⟩
  · refine l.continuous_of_finiteDimensional.comp (continuous_pi fun i => continuous_induced_rng.2 ?_)
    exact (h (j x) (b.coord i)).congr fun g => by rw [← eqv]; exact repr _ i
  · have e : ∑ i, A g i i = algebraMap ℚ_[ℓ] E a := E.val.injective (by
      rw [map_intCast, map_intCast, ← ha, LinearMap.trace_eq_matrix_trace _ b, map_sum]
      rfl)
    rw [trace_pi, ← nsmul_eq_mul, ← Algebra.trace_algebraMap, ← e, map_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg (LinearMap.trace _ _) (LinearMap.ext fun x => ?_)
    exact dotProduct_single _ x i
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨1 ⊗ₜ Pi.single i 1, by rw [LinearMap.liftBaseChange_one_tmul, single]⟩
  · induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x =>
      change c • j (R₀ g x) = ρ g (c • j x)
      rw [eqv, map_smul]
  · refine ⟨l ∘ₗ (Φ ∘ₗ (b.constr (PadicAlgCl ℓ)).toLinearMap).restrictScalars ℚ_[ℓ] ∘ₗ
      LinearMap.pi fun i => j ∘ₗ LinearMap.applyₗ (Pi.single i 1), fun g => congrArg (fun T => l (Φ T)) ?_⟩
    exact b.constr_eq (PadicAlgCl ℓ) fun i => (eqv g _).trans (congrArg _ (single i))

end Weights.Field
