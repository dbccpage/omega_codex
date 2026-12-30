import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Traces
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Reformulation
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice

set_option autoImplicit false

open NumberField Matrix Polynomial FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

section Linear

variable {G E : Type} [Group G] [Field E] {n r : ℕ} {T : G →* GL (Fin n) E} {R : G →* GL (Fin r) E}

theorem isImage_of_isSubquotient (h : IsSubquotient T R) : IsImage T R := by
  obtain ⟨W, p, onto, hp⟩ := h
  have ex (j : Fin n) : ∃ v ∈ W, p v = Pi.single j 1 := Submodule.mem_map.1 (onto.ge Submodule.mem_top)
  choose s mem hs using ex
  refine ⟨⟨⟨fun A => Matrix.of fun i j => p (A *ᵥ s j) i, fun A B => ?_⟩, fun c A => ?_⟩, fun g => ?_⟩
  · ext i j
    simp [Matrix.add_mulVec]
  · ext i j
    simp [Matrix.smul_mulVec]
  · ext i j
    show _ = p ((R g).val *ᵥ s j) i
    rw [(hp g _ (mem j)).2, hs]
    simp

theorem IsImage.isRoot (h : IsImage T R) (g : G) {α : E} (root : (T g).val.charpoly.IsRoot α) : (R g).val.charpoly.IsRoot α := by
  obtain ⟨L, hL⟩ := h
  have key (P : E[X]) : aeval (T g).val P = L (aeval (R g).val P) := by
    induction P using Polynomial.induction_on' with
    | add p q a b => rw [map_add, map_add, map_add, a, b]
    | monomial k c =>
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, hL]
  have mem := spectrum.subset_polynomial_aeval (T g).val (R g).val.charpoly ⟨α, Matrix.mem_spectrum_iff_isRoot_charpoly.2 root, rfl⟩
  rw [key, Matrix.aeval_self_charpoly, map_zero, spectrum.mem_iff, sub_zero] at mem
  by_contra ne
  exact mem ((IsUnit.mk0 _ ne).map _)

theorem IsImage.eq_one (h : IsImage T R) {g : G} (one : R g = 1) : T g = 1 := by
  obtain ⟨L, hL⟩ := h
  exact Units.ext (by rw [hL, one, ← map_one R, ← hL, map_one])

theorem IsImage.exists_sum (h : IsImage T R) :
    ∃ C : Fin r → Fin r → Matrix (Fin n) (Fin n) E, ∀ g, (T g).val = ∑ a, ∑ b, (R g).val a b • C a b := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun a b => L (Matrix.single a b 1), fun g => ?_⟩
  rw [hL]
  conv_lhs => rw [Matrix.matrix_eq_sum_single (R g).val]
  simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem IsImage.continuous [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E] [IsTopologicalRing E] (h : IsImage T R)
    (cont : Continuous R) : Continuous T := by
  obtain ⟨C, hC⟩ := h.exists_sum
  have val : Continuous fun g => (T g).val := by
    simp only [hC]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((Units.continuous_val.comp cont).matrix_elem a b).smul continuous_const
  refine Units.continuous_iff.2 ⟨val, ?_⟩
  simpa only [Function.comp_def, map_inv] using val.comp continuous_inv

end Linear

variable {K : Type} [Field K] [NumberField K] {ℓ n r : ℕ} [Fact ℓ.Prime]
  {τ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (PadicAlgCl ℓ)} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [NumberField K] in
theorem IsImage.exists_field (h : IsImage τ ρ) (geo : Geometric ρ) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧ ∀ g i j, (τ g).val i j ∈ E := by
  obtain ⟨C, hC⟩ := h.exists_sum
  obtain ⟨-, -, E, _, _, _, j, ρ₀, eq, -⟩ := geo
  let S : Set (PadicAlgCl ℓ) := Set.range fun x : (Fin r × Fin r) × Fin n × Fin n => C x.1.1 x.1.2 x.2.1 x.2.2
  have : Finite S := Set.finite_range _
  have : FiniteDimensional ℚ_[ℓ] (IntermediateField.adjoin ℚ_[ℓ] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ_[ℓ] j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  refine ⟨j.fieldRange ⊔ IntermediateField.adjoin ℚ_[ℓ] S, inferInstance, fun g a b => ?_⟩
  simp only [hC, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_mem fun c _ => sum_mem fun d _ => mul_mem (le_sup_left (a := j.fieldRange) ?_)
    (le_sup_right (a := j.fieldRange) (IntermediateField.subset_adjoin _ S ⟨((c, d), a, b), rfl⟩))
  exact ⟨(ρ₀ g).val c d, by rw [eq]; rfl⟩

omit [NumberField K] in
theorem IsImage.coefficientsIn (h : IsImage τ ρ) (k : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) :
    FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ τ := fun e φ v => by
  obtain ⟨C, hC⟩ := h.exists_sum
  choose f mem eq using fun a b : Fin r => k e
    (φ.comp (((LinearMap.proj a : (Fin r → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ).smulRight (C a b *ᵥ v)).restrictScalars ℚ_[ℓ]))
    (Pi.single b 1)
  refine ⟨∑ a, ∑ b, f a b, sum_mem fun a _ => sum_mem fun b _ => mem a b, fun g s comm => ?_⟩
  simp only [hC, Matrix.sum_mulVec, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => .trans (congrArg _ ?_) (eq a b g s comm)
  simp [Matrix.smul_mulVec]

theorem IsImage.isDeRham (h : IsImage τ ρ) (geo : Geometric ρ) : FontaineMazurTheory.IsDeRham τ := by
  obtain ⟨E, _, mem⟩ := h.exists_field geo
  have k := h.coefficientsIn ((geometric_iff ρ).1 geo).2.2.coefficientsIn
  refine (isDeRham_iff τ).2 fun e => ?_
  let φ : (localField e).fixingSubgroup →* Gal(AlgebraicClosure K/K) := .mk' (restrict e) fun a b =>
    AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, restrict_spec, restrict_spec, restrict_spec]; rfl)
  have : IsDomain (PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) := PeriodRingTheory.isDomain_deRhamPlus (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  exact FontaineMazurTheory.Automorphy.CMFields.span_of_entries (B := FontaineMazurTheory.DeRhamPeriods ℓ) (α := FontaineMazurTheory.DeRham.Kummer.action ℓ)
    (H := (localField e).fixingSubgroup) ((Units.coeHom _).comp (τ.comp φ)) E (fun g => mem _) fun ψ v =>
      (k e ψ v).imp fun f hf => ⟨hf.1, fun g => hf.2 g.1 _ (restrict_spec e g)⟩

theorem st_image : St_image := fun F _ i ℓ _ n r T R => by
  refine ⟨isImage_of_isSubquotient, fun h => ⟨fun geo => ?_, fun σ w pure => pure.mono fun 𝔭 k 𝔓 a b g c α root =>
    k 𝔓 a b g c α (h.isRoot _ root)⟩⟩
  have h' : IsImage (T.comp i.autCongr.symm.toMonoidHom) (R.comp i.autCongr.symm.toMonoidHom) := h.imp fun L hL g => hL _
  exact ⟨h'.continuous geo.1, geo.2.subset fun 𝔭 ⟨𝔓, a, b, g, c, ne⟩ => ⟨𝔓, a, b, g, c, mt h'.eq_one ne⟩,
    h'.isDeRham ((geometric_iff _).2 ⟨geo.1, geo.2, geo.3⟩)⟩

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
