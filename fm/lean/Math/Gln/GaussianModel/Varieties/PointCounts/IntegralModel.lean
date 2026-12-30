import Gln.GaussianModel.Varieties.PointCounts.GeneralCoordinates
import Gln.GaussianModel.Varieties.Statement.WeilCohomology

noncomputable section

namespace GaussianVarieties.Count
open MvPolynomial GaussianCohomology.Weil Ideal Filter
open scoped Matrix

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable {ι K A : Type} [Fintype ι] [Field K] [CommRing A] [Algebra A K]

local notation "toℚ" => MvPolynomial.map (Int.castRingHom ℚ)

theorem aeval_rep {f : MvPolynomial ι A} (h : ∃ n, f.IsHomogeneous n) {x : ι → K} (z : x ≠ 0) : aeval (Projectivization.mk K x z).rep f = 0 ↔ aeval x f = 0 := by
  obtain ⟨⟨n, h⟩, a, e⟩ := And.intro h (Projectivization.exists_smul_eq_mk_rep K x z)
  have : aeval (a • x) f = a ^ n * aeval x f := by
    simp only [aeval_def, eval₂_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d m => by
      simp [Units.smul_def, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support m, mul_left_comm]
  simp [← e, this]

theorem mem_points {K' : Type} [Field K'] {X : Factor} (e : K →+* K') {x} (h : x ∈ X.points K) (n : e ∘ x.rep ≠ 0) : .mk K' _ n ∈ X.points K' := fun f m => by
  have (f : MvPolynomial X.Var ℤ) : aeval (e ∘ x.rep) f = e (aeval x.rep f) := by induction f using MvPolynomial.induction_on <;> simp [*]
  rw [aeval_rep (X.homogeneous m), this, h f m, map_zero]

theorem exists_equations {S : Set (MvPolynomial ι ℚ)} (h : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) :
    ∃ E : Set (MvPolynomial ι ℤ), E.Finite ∧ (∀ f ∈ E, ∃ n, f.IsHomogeneous n) ∧ span (toℚ '' E) = sat (span S) := by
  let H := {f : MvPolynomial ι ℤ | (∃ n, f.IsHomogeneous n) ∧ toℚ f ∈ sat (span S)}
  obtain ⟨E, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset H).1 (IsNoetherian.noetherian (span H))
  refine ⟨E, E.finite_toSet, fun _ m => (sub m).1, ?_⟩
  rw [← map_span, ← show span H = span E from e]
  refine .trans (congrArg _ (le_antisymm (span_le.2 fun _ m => m.2) fun f m => ?_)) (IsLocalization.map_under ((nonZeroDivisors ℤ).map (C (σ := ι))) _ (sat (span S)))
  refine sum_homogeneousComponent f ▸ sum_mem _ fun n _ => subset_span ⟨⟨n, homogeneousComponent_isHomogeneous ..⟩, fun j => (m j).mono fun k m => ?_⟩
  convert homogeneous_span (homogeneousSubmodule ι ℚ) S h (k + n) m using 1
  rw [DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule ι ℚ) (isHomogeneous_X_pow j k)]
  exact congrArg _ (.trans (by ext; simp [coeff_map, coeff_homogeneousComponent]) (decomposition.decompose'_apply ..).symm)

theorem exists_good {E E' : Set (MvPolynomial ι ℤ)} (h : toℚ '' E ⊆ sat (span (toℚ '' E'))) :
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p], ∀ x ≠ (0 : ι → K), (∀ f ∈ E', aeval x f = 0) → ∀ f ∈ E, aeval x f = 0 := by
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).1 (IsNoetherian.noetherian (span E))
  have (f : s) (j) : ∃ n, ∃ D ≠ 0, C D * (X j ^ n * f.1) ∈ span E' := (h ⟨f, sub f.2, rfl⟩ j).exists.imp fun n m => by
    obtain ⟨_, ⟨D, z, rfl⟩, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors ℤ).map (C (σ := ι))) (MvPolynomial ι ℚ) (span E') (X j ^ n * f.1)).1
      (by simpa [map_span] using m)
    exact ⟨D, nonZeroDivisors.ne_zero z, m⟩
  choose n D z m using this
  filter_upwards [eventually_all.2 fun f => eventually_all.2 fun j => eventually_gt_atTop (D f j).natAbs] with p l K _ _ x x0 k f a
  obtain ⟨j, x0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.1 x0
  refine (span_le (I := RingHom.ker (aeval x))).2 (fun f a => ?_) (e.le (subset_span a))
  have : (D ⟨f, a⟩ j : K) ≠ 0 := fun h => z _ _ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff K p _).1 h) (l _ _))
  simpa [this, x0] using (span_le (I := RingHom.ker (aeval x))).2 k (m ⟨f, a⟩ j)

variable {d c : ℕ}

theorem exists_factor {S : Set (MvPolynomial (Fin (d + c + 1)) ℚ)} (s : SmoothEquations S c) : ∃ (E : _) (g : Matrix _ _ ℤ), g.det ≠ 0 ∧ Set.Finite E ∧ SmoothEquations (toℚ '' E) c ∧
    (∀ j f, X j * f ∈ span (toℚ '' E) → f ∈ span (toℚ '' E)) ∧ span (toℚ '' E) = sat (span (subst (g.map (↑)) '' S)) := by
  obtain ⟨g, h, e, gen⟩ := exists_subst (span S)
  replace s := smooth_subst s e
  obtain ⟨E, fin, hom, eq⟩ := exists_equations s.1
  rw [map_span] at gen
  refine ⟨E, g, fun z => by simpa [← Int.cast_det, z] using congr(($e).det), fin, smooth_of_near s (Set.forall_mem_image.2 fun f m => (hom f m).imp fun _ h => h.map _)
    fun x n => ⟨fun f m => ⟨1, by simpa [eq] using le_sat _ (subset_span m)⟩, span_le.1 (eq.trans_le (sat_le n _))⟩, fun j f m => ?_, eq⟩
  obtain ⟨n, m⟩ := (eq.le m j).exists
  exact eq.ge (gen j (n + 1) f (by rwa [pow_succ, mul_assoc]))

theorem exists_general {S : Set (MvPolynomial (Fin (d + c + 1)) ℚ)} (s : SmoothEquations S c) : ∃ (X : Factor) (g : Matrix (Fin (d + c + 1)) X.Var ℤ), X.d = d ∧
    Set.BijOn (g.map (↑)).mulVec {x : X.Var → Qbar | x ≠ 0 ∧ ∀ f ∈ X.eqs, aeval x f = 0} {x | x ≠ 0 ∧ ∀ f ∈ S, aeval x f = 0} := by
  obtain ⟨E, g, z, fin, sm, reg, eq⟩ := exists_factor s
  have u : IsUnit (g.map ((↑) : ℤ → Qbar)) := by simpa [Matrix.isUnit_iff_isUnit_det, ← Int.cast_det]
  refine ⟨⟨d, c, E, fin, sm, reg⟩, g, rfl, (Equiv.ofBijective _ ⟨Matrix.mulVec_injective_of_isUnit u, Matrix.mulVec_surjective_iff_isUnit.2 u⟩).bijOn fun x => ?_⟩
  refine (((Matrix.mulVec_injective_of_isUnit u).ne_iff' (Matrix.mulVec_zero _)).and .rfl).trans (and_congr_right fun n => ?_)
  have A (f) : aeval x (toℚ f) = aeval x f := aeval_map_algebraMap ℚ x f
  have B (f) : aeval x (subst (g.map ((↑) : ℤ → ℚ)) f) = aeval (g.map (↑) *ᵥ x) f := by simp [aeval_subst, Function.comp_def]
  exact ⟨fun h f m => A f ▸ aeval_near (Set.forall_mem_image.2 fun f m => (B f).trans (h f m)) (sat_le n _ (eq.le (subset_span ⟨f, m, rfl⟩))),
    fun h f m => (B f).symm.trans (aeval_near (Set.forall_mem_image.2 fun f m => (A f).trans (h f m)) (sat_le n _ (le_sat _ (eq.ge (le_sat _ (subset_span ⟨f, m, rfl⟩))))))⟩

theorem exists_points {S : Set (MvPolynomial (Fin (d + c + 1)) ℤ)} (s : SmoothEquations (toℚ '' S) c) : ∃ X : Factor, X.d = d ∧
    ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p], (X.points K).ncard = {x : Projectivization K (Fin (d + c + 1) → K) | ∀ f ∈ S, aeval x.rep f = 0}.ncard := by
  obtain ⟨E, g, z, fin, sm, reg, eq⟩ := exists_factor s
  let X : Factor := ⟨d, c, E, fin, sm, reg⟩
  rw [Set.image_comm (g' := toℚ) (f' := subst g) fun f => by induction f using MvPolynomial.induction_on <;> simp_all [subst, Algebra.smul_def]] at eq
  refine ⟨X, rfl, ?_⟩
  filter_upwards [exists_good (span_le.1 eq.le), exists_good (span_le.1 (((le_sat _).trans eq.ge).trans (le_sat _))), eventually_gt_atTop g.det.natAbs] with p A B l K _ _
  have u : IsUnit (g.map (algebraMap ℤ K)) := (Matrix.isUnit_iff_isUnit_det _).2 <| (algebraMap ℤ K).map_det g ▸ Ne.isUnit fun h =>
    z (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff K p _).1 h) l)
  let T := (u.map Matrix.toLinAlgEquiv').unit
  refine Nat.card_congr ((MulAction.toPerm T).subtypeEquiv fun x => ?_)
  refine Iff.trans ⟨B K _ x.rep_nonzero, A K _ x.rep_nonzero⟩ (Set.forall_mem_image.trans (forall₂_congr fun f m => ?_))
  conv_rhs => rw [← x.mk_rep]
  rw [aeval_subst]
  exact (aeval_rep ((s.1 _ ⟨f, m, rfl⟩).imp fun _ h => h.of_map Int.cast_injective) _).symm

end GaussianVarieties.Count
