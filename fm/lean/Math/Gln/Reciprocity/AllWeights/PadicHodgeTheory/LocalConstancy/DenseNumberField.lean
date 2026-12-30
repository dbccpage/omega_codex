import Mathlib

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "𝕂" => PadicAlgCl p

namespace DenseAux

open Polynomial IntermediateField

theorem exists_root_near (a : 𝕂) {δ : ℝ} (pos : 0 < δ) :
    ∃ (b : 𝕂) (g : ℚ[X]), g.Monic ∧ g.natDegree = (minpoly ℚ_[p] a).natDegree ∧ aeval b g = 0 ∧ ‖a - b‖ < δ := by
  have int : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have monic := minpoly.monic int
  have root := minpoly.aeval ℚ_[p] a
  have deg := (minpoly.natDegree_pos int).ne'
  generalize minpoly ℚ_[p] a = f at *
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast p) monic hε
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε root monic (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff (IsAlgClosed.splits _)
  refine ⟨b, g, gmon, gdeg.symm, ?_, ?_⟩
  · have := (mem_aroots.1 hb).2
    rwa [aeval_map_algebraMap] at this
  · rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos pos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [deg]
    · positivity

theorem exists_adjoin_eq (a : 𝕂) : ∃ (b : 𝕂) (g : ℚ[X]), g.Monic ∧ aeval b g = 0 ∧ adjoin ℚ_[p] {a} = adjoin ℚ_[p] {b} := by
  have int : ∀ x : 𝕂, IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral
  have fin : ((minpoly ℚ_[p] a).rootSet 𝕂 \ {a}).Finite := (rootSet_finite _ _).diff
  obtain ⟨δ, pos, hδ⟩ := Metric.isOpen_iff.1 fin.isClosed.isOpen_compl a (by simp)
  obtain ⟨b, g, monic, deg, root, hb⟩ := exists_root_near a pos
  have mem : a ∈ adjoin ℚ_[p] {b} := by
    refine IsKrasner.krasner (Algebra.IsSeparable.isSeparable ℚ_[p] a) (IsAlgClosed.splits _) (int b)
      fun x conj ne => hb.trans_le (not_lt.1 fun h => ?_)
    refine hδ (a := x) (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]) ⟨?_, fun e => ne (Eq.symm e)⟩
    exact (isConjRoot_iff_mem_minpoly_rootSet (int a)).1 conj
  haveI := adjoin.finiteDimensional (int b)
  refine ⟨b, g, monic, root, eq_of_le_of_finrank_le (adjoin_simple_le_iff.2 mem) ?_⟩
  rw [adjoin.finrank (int a), adjoin.finrank (int b), ← deg, ← g.natDegree_map (algebraMap ℚ ℚ_[p])]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ (by rwa [aeval_map_algebraMap])) (monic.map _).ne_zero

variable {Q : Type} [Field Q] [Algebra ℚ Q] [IsAlgClosed Q]

theorem exists_generator (F : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] F] (ε : Q →+* 𝕂) :
    ∃ y : Q, F = adjoin ℚ_[p] {ε y} := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ_[p] F
  have e : F = adjoin ℚ_[p] {a.1} := by rw [← lift_adjoin_simple, ha, lift_top]
  obtain ⟨b, g, monic, root, e'⟩ := exists_adjoin_eq a.1
  obtain ⟨y, rfl⟩ : b ∈ ε.range := by
    refine (IsAlgClosed.splits (g.map (algebraMap ℚ Q))).mem_range_of_isRoot (monic.map _).ne_zero ?_
    rw [Polynomial.map_map, Subsingleton.elim (ε.comp (algebraMap ℚ Q)) (algebraMap ℚ 𝕂), IsRoot, eval_map_algebraMap, root]
  exact ⟨y, e.trans e'⟩

theorem exists_numberField [Algebra.IsAlgebraic ℚ Q] {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (F : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] F] (ε : Q →+* 𝕂) (b : A →+* Q)
    (fixed : ∀ g ∈ F.fixingSubgroup, ∀ z, g (ε (b z)) = ε (b z)) :
    ∃ (k : IntermediateField ℚ Q) (_ : NumberField k) (b₀ : A →+* k), (algebraMap k _).comp b₀ = b ∧
      ∀ g : Gal(𝕂/ℚ_[p]), g ∈ F.fixingSubgroup ↔ ∀ x ∈ k, g (ε x) = ε x := by
  obtain ⟨y, hy⟩ := exists_generator F ε
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  have rat : ∀ q : ℚ, b (algebraMap ℚ A q) = algebraMap ℚ Q q := fun q =>
    RingHom.congr_fun (Subsingleton.elim (b.comp (algebraMap ℚ A)) (algebraMap ℚ Q)) q
  have fin : FiniteDimensional ℚ (adjoin ℚ (insert y (b '' (s : Set A)))) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have all : ∀ x, b x ∈ adjoin ℚ (insert y (b '' (s : Set A))) := by
    intro x
    have hx : x ∈ Algebra.adjoin ℚ (s : Set A) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ (.inr ⟨x, hx, rfl⟩)
    | algebraMap q => rw [rat]; exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨adjoin ℚ (insert y (b '' (s : Set A))),
    @NumberField.of_module_finite ℚ _ _ _ _ (IntermediateField.algebra' _) fin, b.codRestrict _ all,
    RingHom.ext fun _ => rfl, fun g => ⟨fun hg x hx => ?_, fun hg => ?_⟩⟩
  · induction hx using adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨z, -, rfl⟩
      · exact (mem_fixingSubgroup_iff F g).1 hg _ (hy ▸ mem_adjoin_simple_self _ _)
      · exact fixed g hg z
    | algebraMap q => rw [← rat]; exact fixed g hg _
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  · refine (mem_fixingSubgroup_iff F g).2 fun x hx => ?_
    rw [hy] at hx
    induction hx using adjoin_induction with
    | mem x hx => rw [hx]; exact hg y (subset_adjoin _ _ (.inl rfl))
    | algebraMap q => exact g.commutes q
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]

end DenseAux

theorem exists_numberField {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] (F : IntermediateField ℚ_[p] 𝕂)
    [FiniteDimensional ℚ_[p] F] (ε : AlgebraicClosure ℚ →+* 𝕂) (b : A →+* AlgebraicClosure ℚ)
    (fixed : ∀ g ∈ F.fixingSubgroup, ∀ z, g (ε (b z)) = ε (b z)) :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k) (b₀ : A →+* k), (algebraMap k _).comp b₀ = b ∧
      ∀ g : Gal(𝕂/ℚ_[p]), g ∈ F.fixingSubgroup ↔ ∀ x ∈ k, g (ε x) = ε x :=
  haveI : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra := AlgebraicClosure.isAlgebraic ℚ
  DenseAux.exists_numberField F ε b fixed

theorem finiteIndex_fixingSubgroup (F : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] F] : F.fixingSubgroup.FiniteIndex :=
  haveI := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  Subgroup.finiteIndex_of_finite_quotient

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
