import Mathlib
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.KernelLifting
section

namespace SemistableCompatibility.IdempotentSpannedSubalgebra
noncomputable section
variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] [Fintype ι]

theorem coef_mul {e : ι → A} (he : CompleteOrthogonalIdempotents e) (c : ι → K) (q : ι) :
    e q * ∑ r, algebraMap K A (c r) * e r = algebraMap K A (c q) * e q := by
  rw [Finset.mul_sum, Finset.sum_eq_single q (fun r _ hr => by rw [mul_left_comm, he.ortho hr.symm, mul_zero])
    (by simp), mul_left_comm, (he.idem q).eq]

theorem red_of (V : Subalgebra K A) {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hV : ∀ y ∈ V, ∃ c : ι → K, y = ∑ q, algebraMap K A (c q) * e q) : IsReduced V := by
  refine ⟨fun y ⟨k, hk⟩ => ?_⟩
  obtain ⟨c, hc⟩ := hV y y.2
  have hk' : (y : A) ^ k = 0 := by simpa using congrArg Subtype.val hk
  have pw : ∀ q j, e q * (y : A) ^ j = algebraMap K A (c q) ^ j * e q := fun q j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, coef_mul he, ← mul_assoc, ← pow_succ]
  have z : ∀ q, algebraMap K A (c q) * e q = 0 := fun q => by
    by_cases h0 : c q = 0
    · simp [h0]
    have := pw q k
    rw [hk', mul_zero] at this
    have hu : IsUnit (algebraMap K A (c q) ^ k) := ((IsUnit.mk0 _ h0).map _).pow k
    rw [hu.mul_right_eq_zero.1 this.symm, mul_zero]
  exact Subtype.ext (by rw [hc, Finset.sum_eq_zero fun q _ => z q]; rfl)

theorem fd_of (V : Subalgebra K A) (e : ι → A)
    (hV : ∀ y ∈ V, ∃ c : ι → K, y = ∑ q, algebraMap K A (c q) * e q) : FiniteDimensional K V := by
  have h : Subalgebra.toSubmodule V ≤ Submodule.span K (Set.range e) := fun y hy => by
    obtain ⟨c, rfl⟩ := hV y hy
    exact Submodule.sum_mem _ fun q _ => by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range e)
  exact Subalgebra.finiteDimensional_toSubmodule.1 (Submodule.finiteDimensional_of_le h)

theorem decomp [IsAlgClosed K] (V : Subalgebra K A) (e : ι → A) (he : CompleteOrthogonalIdempotents e)
    (hV : ∀ y ∈ V, ∃ c : ι → K, y = ∑ q, algebraMap K A (c q) * e q) :
    ∃ (κ : Type) (_ : Fintype κ) (ε : κ → A), CompleteOrthogonalIdempotents ε ∧ (∀ m, ε m ∈ V) ∧
      (∀ m, ε m ≠ 0) ∧ ∀ y ∈ V, ∃ c : κ → K, y = ∑ m, algebraMap K A (c m) * ε m := by
  classical
  have := red_of V he hV
  have := fd_of V e hV
  have : IsArtinianRing V := IsArtinianRing.of_finite K V
  have : Algebra.IsIntegral K V := Algebra.IsIntegral.of_finite K V
  let Φ := IsArtinianRing.equivPi V
  have hs : ∀ m : MaximalSpectrum V, Function.Surjective (algebraMap K (V ⧸ m.asIdeal)) := fun m => by
    have := m.isMaximal
    have : Algebra.IsIntegral K (V ⧸ m.asIdeal) :=
      Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ K m.asIdeal) Ideal.Quotient.mk_surjective
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  letI : Fintype (MaximalSpectrum V) := Fintype.ofFinite _
  let ε : MaximalSpectrum V → A := fun m => ((Φ.symm (Pi.single m 1) : V) : A)
  refine ⟨MaximalSpectrum V, inferInstance, ε, ?_, fun m => (Φ.symm (Pi.single m 1)).2, fun m h0 => ?_,
    fun y hy => ?_⟩
  · exact (CompleteOrthogonalIdempotents.single (fun m : MaximalSpectrum V => V ⧸ m.asIdeal)).map
      (V.val.toRingHom.comp Φ.symm.toRingEquiv.toRingHom)
  · have := m.isMaximal
    have : Φ.symm (Pi.single m 1) = 0 := Subtype.ext h0
    rw [AlgEquiv.symm_apply_eq, map_zero] at this
    exact one_ne_zero (α := V ⧸ m.asIdeal) (by simpa using congrFun this m)
  · choose c hc using fun m : MaximalSpectrum V => hs m (Ideal.Quotient.mk m.asIdeal ⟨y, hy⟩)
    refine ⟨c, ?_⟩
    have key : (⟨y, hy⟩ : V) = ∑ m, algebraMap K V (c m) * Φ.symm (Pi.single m 1) := by
      refine Φ.injective (funext fun m' => ?_)
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single m']
      · rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same, mul_one,
          IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply, ← hc, Ideal.Quotient.mk_algebraMap]
      · intro m _ hm
        rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_of_ne hm.symm, mul_zero]
      · simp
    have := congrArg Subtype.val key
    simpa [ε] using this

end
end SemistableCompatibility.IdempotentSpannedSubalgebra
end
section

namespace SemistableCompatibility.OrthogonalIdempotentPermutation
noncomputable section
open SemistableCompatibility.IdempotentSpannedSubalgebra
variable {K A κ : Type} [Field K] [CommRing A] [Algebra K A] [Fintype κ]

theorem idem_coef (V : Subalgebra K A) {ε : κ → A} (hε : CompleteOrthogonalIdempotents ε) (h0 : ∀ m, ε m ≠ 0)
    (hV : ∀ y ∈ V, ∃ c : κ → K, y = ∑ m, algebraMap K A (c m) * ε m) {z : A} (hz : z ∈ V) (hzz : z * z = z)
    (m : κ) : ε m * z = 0 ∨ ε m * z = ε m := by
  obtain ⟨c, hc⟩ := hV z hz
  have e1 : ε m * z = algebraMap K A (c m) * ε m := by rw [hc, coef_mul hε]
  have e2 : (algebraMap K A (c m * c m - c m)) * ε m = 0 := by
    have : ε m * z * z = ε m * z := by rw [mul_assoc, hzz]
    rw [e1, mul_assoc, e1, ← mul_assoc] at this
    rw [map_sub, map_mul, sub_mul, this, sub_self]
  by_cases h1 : c m * c m - c m = 0
  · have : c m * (c m - 1) = 0 := by rw [mul_sub, mul_one]; exact h1
    rcases mul_eq_zero.1 this with h | h
    · left; rw [e1, h, map_zero, zero_mul]
    · right; rw [e1, sub_eq_zero.1 h, map_one, one_mul]
  · exact absurd ((((IsUnit.mk0 _ h1).map (algebraMap K A)).mul_right_eq_zero).1 e2) (h0 m)

theorem ortho_sum [DecidableEq κ] {ε : κ → A} (hε : CompleteOrthogonalIdempotents ε) (s : Finset κ) (m : κ) :
    ε m * ∑ r ∈ s, ε r = if m ∈ s then ε m else 0 := by
  rw [Finset.mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single m (fun r _ hr => hε.ortho hr.symm) (fun h' => absurd h h'), (hε.idem m).eq]
  · exact Finset.sum_eq_zero fun r hr => hε.ortho (fun e => h (e ▸ hr))

theorem perm_of (V : Subalgebra K A) {ε : κ → A} (hε : CompleteOrthogonalIdempotents ε) (h0 : ∀ m, ε m ≠ 0)
    (hεV : ∀ m, ε m ∈ V) (hV : ∀ y ∈ V, ∃ c : κ → K, y = ∑ m, algebraMap K A (c m) * ε m)
    (ψ : A →ₐ[K] A) (hψ : ∀ y ∈ V, ψ y ∈ V) (inj : ∀ y ∈ V, ψ y = 0 → y = 0)
    (fix : ∀ y ∈ V, ψ y = y → ∃ c, y = algebraMap K A c) :
    (∀ j, ∃ j', ψ (ε j) = ε j') ∧ ∀ j j', ∃ k : ℕ, ψ^[k] (ε j) = ε j' := by
  classical
  have sp : ∀ y, y = ∑ m, ε m * y := fun y => by rw [← Finset.sum_mul, hε.complete, one_mul]
  let S : κ → Finset κ := fun j => Finset.univ.filter fun m => ε m * ψ (ε j) ≠ 0
  have hid : ∀ j, ψ (ε j) * ψ (ε j) = ψ (ε j) := fun j => by rw [← map_mul, (hε.idem j).eq]
  have mem : ∀ j m, m ∈ S j → ε m * ψ (ε j) = ε m := fun j m h =>
    ((idem_coef V hε h0 hV (hψ _ (hεV j)) (hid j) m).resolve_left (Finset.mem_filter.1 h).2)
  have hS : ∀ j, ψ (ε j) = ∑ m ∈ S j, ε m := fun j => by
    conv_lhs => rw [sp (ψ (ε j))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · exact mem j m (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact not_not.1 h
  have ne : ∀ j, 1 ≤ (S j).card := fun j => Finset.one_le_card.2 (by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact h0 j (inj _ (hεV j) (by rw [hS, h, Finset.sum_empty])))
  have dis : ∀ j k, j ≠ k → Disjoint (S j) (S k) := fun j k hjk => Finset.disjoint_left.2 fun m h1 h2 => h0 m (by
    rw [← mem j m h1, ← mem k m h2, mul_assoc, ← map_mul, hε.ortho hjk.symm, map_zero, mul_zero])
  have c1 : ∀ j, (S j).card = 1 := by
    have h1 : ∑ j, (S j).card ≤ ∑ _j : κ, 1 := by
      rw [← Finset.card_biUnion fun j _ k _ h => dis j k h, ← Finset.card_eq_sum_ones]
      exact Finset.card_le_univ _
    have h2 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun j _ => ne j).1
      (le_antisymm (Finset.sum_le_sum fun j _ => ne j) h1)
    exact fun j => (h2 j (Finset.mem_univ _)).symm
  choose π hπ using fun j => Finset.card_eq_one.1 (c1 j)
  have hψε : ∀ j, ψ (ε j) = ε (π j) := fun j => by rw [hS, hπ, Finset.sum_singleton]
  have πi : Function.Injective π := fun j k e => by_contra fun h =>
    Finset.disjoint_left.1 (dis j k h) (by rw [hπ]; exact Finset.mem_singleton_self _) (by rw [hπ, e]; exact Finset.mem_singleton_self _)
  refine ⟨fun j => ⟨π j, hψε j⟩, fun j j' => ?_⟩
  have it : ∀ k, ψ^[k] (ε j) = ε (π^[k] j) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hψε, Function.iterate_succ_apply']
  let B : Finset κ := Finset.univ.filter fun m => ∃ k, π^[k] j = m
  have hB : B.image π = B := Finset.eq_of_subset_of_card_le (fun m hm => by
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hm').2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k + 1, by rw [Function.iterate_succ_apply', hk]⟩)
    (Finset.card_image_of_injective _ πi).ge
  have xV : ∑ m ∈ B, ε m ∈ V := Subalgebra.sum_mem _ fun m _ => hεV m
  have hx : ψ (∑ m ∈ B, ε m) = ∑ m ∈ B, ε m := by
    rw [map_sum]
    conv_rhs => rw [← hB]
    rw [Finset.sum_image fun a _ b _ e => πi e]
    exact Finset.sum_congr rfl fun m _ => hψε m
  obtain ⟨c, hc⟩ := fix _ xV hx
  have jB : j ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩
  have c1' : algebraMap K A c = 1 := by
    have e := ortho_sum hε B j
    rw [if_pos jB, hc] at e
    have : algebraMap K A (c - 1) * ε j = 0 := by rw [map_sub, map_one, sub_mul, one_mul, mul_comm, e, sub_self]
    by_cases h : c - 1 = 0
    · rw [← map_one (algebraMap K A), sub_eq_zero.1 h]
    · exact absurd ((((IsUnit.mk0 _ h).map (algebraMap K A)).mul_right_eq_zero).1 this) (h0 j)
  have e := ortho_sum hε B j'
  rw [hc, c1', mul_one] at e
  split_ifs at e with h
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 h).2
    exact ⟨k, by rw [it, hk]⟩
  · exact absurd e (h0 j')

end
end SemistableCompatibility.OrthogonalIdempotentPermutation
end
section

open Polynomial Matrix Module

namespace SemistableCompatibility.DiagonalisationCriterion

theorem diag_of {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (α : Fin n → K)
    (hc : A.charpoly = ∏ l, (X - C (α l))) (hα : Function.Injective α) :
    ∃ S : GL (Fin n) K, A * S.val = S.val * Matrix.diagonal α := by
  have root : ∀ l, A.charpoly.IsRoot (α l) := fun l => by
    rw [hc, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  have ev : ∀ l, End.HasEigenvalue (toLin' A) (α l) := fun l =>
    (End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rw [Matrix.charpoly_toLin']; exact root l)
  choose v hv using fun l => (ev l).exists_hasEigenvector
  have hv' : ∀ l, A *ᵥ v l = α l • v l := fun l => by
    have := (End.hasEigenvector_iff.1 (hv l)).1
    rw [End.mem_eigenspace_iff, toLin'_apply] at this
    exact this
  have li : LinearIndependent K v := End.eigenvectors_linearIndependent' _ α hα v hv
  let T : Matrix (Fin n) (Fin n) K := Matrix.of v
  have hT : IsUnit T := linearIndependent_rows_iff_isUnit.1 li
  refine ⟨(Matrix.GeneralLinearGroup.mk'' Tᵀ (by simpa [Matrix.isUnit_iff_isUnit_det] using hT)), ?_⟩
  ext i l
  have := congrFun (hv' l) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  change (A * Tᵀ) i l = (Tᵀ * diagonal α) i l
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simpa [T, mul_comm] using this

end SemistableCompatibility.DiagonalisationCriterion
end
section

open MvPolynomial

namespace SemistableCompatibility.DegreeWeightScaling

theorem deg_weight {ι : Type} {σ : ι → Type} (m : (Σ i, σ i) →₀ ℕ) :
    (Finsupp.weight (fun v : Σ i, σ i => Finsupp.single v.1 1) m).degree = m.degree := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single v k => simp [Finsupp.weight_single, Finsupp.degree_single]

theorem scale {ι : Type} {σ : ι → Type} {F : MvPolynomial (Σ i, σ i) ℤ} {d : ι →₀ ℕ}
    (hF : IsWeightedHomogeneous (fun v : Σ i, σ i => Finsupp.single v.1 1) F d)
    {R : Type} [CommRing R] (c : R) (x : (Σ i, σ i) → R) :
    aeval (fun v => c * x v) F = c ^ d.degree * aeval x F := by
  have hdeg : ∀ m ∈ F.support, m.degree = d.degree := fun m hm => by
    rw [← hF (mem_support_iff.1 hm), deg_weight]
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, ← hdeg m hm]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

end SemistableCompatibility.DegreeWeightScaling
end
section

open Polynomial

namespace SemistableCompatibility
namespace PolynomialRootInterpolation

theorem roots_zero {S : Type} [CommRing S] (hu : ∀ k : ℕ, k ≠ 0 → IsUnit (k : S)) (D : ℕ) :
    ∀ (G : S[X]) (s : S), G.natDegree ≤ D → (∀ a : ℕ, a ≤ D → G.eval (s + a) = 0) → G = 0 := by
  induction D with
  | zero =>
    intro G s hd hz
    rw [eq_C_of_natDegree_le_zero hd]
    have := hz 0 le_rfl
    rw [eq_C_of_natDegree_le_zero hd, eval_C] at this
    rw [this, C_0]
  | succ D ih =>
    intro G s hd hz
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have r : G.IsRoot s := by simpa using hz 0 (Nat.zero_le _)
    have hG : (X - C s) * (G /ₘ (X - C s)) = G := mul_divByMonic_eq_iff_isRoot.2 r
    have deg : (G /ₘ (X - C s)).natDegree ≤ D := by
      rw [natDegree_divByMonic G (monic_X_sub_C s), natDegree_X_sub_C]; omega
    have z := ih _ (s + 1) deg fun a ha => by
      have := hz (a + 1) (by omega)
      rw [← hG, eval_mul, eval_sub, eval_X, eval_C] at this
      have u := hu (a + 1) (Nat.succ_ne_zero a)
      rw [show s + ((a + 1 : ℕ) : S) - s = ((a + 1 : ℕ) : S) by ring] at this
      have := (u.mul_right_eq_zero).1 this
      rw [show s + ((a + 1 : ℕ) : S) = s + 1 + a by push_cast; ring] at this
      exact this
    rw [← hG, z, mul_zero]

theorem interp {R : Type} [CommRing R] (hu : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R)) (I : Ideal R) (F : R[X]) (y : R)
    (hF : ∀ a : ℕ, a ≤ F.natDegree → F.eval (y + a) ∈ I) (j : ℕ) : F.coeff j ∈ I := by
  let π := Ideal.Quotient.mk I
  have hu' : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R ⧸ I) := fun k hk => by
    simpa using (hu k hk).map π
  let G := (F.map π).comp (X + C (π y))
  have deg : G.natDegree ≤ F.natDegree := by
    refine natDegree_comp_le.trans ?_
    calc _ ≤ F.natDegree * 1 := Nat.mul_le_mul natDegree_map_le
          ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp)))
      _ = F.natDegree := mul_one _
  have z : G = 0 := roots_zero hu' F.natDegree G 0 deg fun a ha => by
    simp only [G, eval_comp, eval_add, eval_X, eval_C, zero_add]
    rw [show (a : R ⧸ I) + π y = π (y + a) by rw [map_add, map_natCast, add_comm], eval_map, eval₂_at_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hF a ha)
  have hF' : F.map π = 0 := by
    have : (F.map π) = G.comp (X - C (π y)) := by
      simp only [G, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    rw [this, z, zero_comp]
  have := congrArg (coeff · j) hF'
  simp only [coeff_map, coeff_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end PolynomialRootInterpolation
end SemistableCompatibility
end
section

namespace SemistableCompatibility.GeneralisedEigenspaceScaling
open Module End
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem isInt (f : End K V) : DirectSum.IsInternal fun μ => f.maxGenEigenspace μ :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
    (iSup_maxGenEigenspace_eq_top f)

def sc (f : End K V) (s : K → K) : End K V :=
  (DirectSum.toModule K K V fun μ => s μ • (f.maxGenEigenspace μ).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInt f)).symm.toLinearMap

theorem sc_apply (f : End K V) (s : K → K) (μ : K) (v : V) (hv : v ∈ f.maxGenEigenspace μ) :
    sc f s v = s μ • v := by
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInt f)).symm v =
      DirectSum.lof K K (fun μ => f.maxGenEigenspace μ) μ ⟨v, hv⟩ := by
    exact (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of _ μ ⟨v, hv⟩).symm
  simp only [sc, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, e, DirectSum.toModule_lof]
  rfl

theorem ext_gen (f : End K V) {g g' : End K V} (h : ∀ μ, ∀ v ∈ f.maxGenEigenspace μ, g v = g' v) : g = g' := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ, f.maxGenEigenspace μ := by rw [iSup_maxGenEigenspace_eq_top]; trivial
  exact Submodule.iSup_induction (motive := fun v => g v = g' v) _ hv (fun μ x hx => h μ x hx) (by simp)
    fun x y a b => by rw [map_add, map_add, a, b]

theorem sc_comm (f : End K V) (s : K → K) {g : End K V} (h : Commute f g) : sc f s ∘ₗ g = g ∘ₗ sc f s :=
  ext_gen f fun μ v hv => by
    simp only [LinearMap.comp_apply]
    rw [sc_apply f s μ _ (mapsTo_maxGenEigenspace_of_comm h μ hv), sc_apply f s μ v hv, map_smul]

theorem sc_mul (f : End K V) (s s' : K → K) : sc f s ∘ₗ sc f s' = sc f fun μ => s μ * s' μ :=
  ext_gen f fun μ v hv => by
    simp only [LinearMap.comp_apply]
    rw [sc_apply f s' μ v hv, map_smul, sc_apply f s μ v hv, sc_apply f _ μ v hv, smul_smul, mul_comm]

theorem sc_one (f : End K V) : sc f (fun _ => 1) = LinearMap.id :=
  ext_gen f fun μ v hv => by rw [sc_apply f _ μ v hv, one_smul, LinearMap.id_apply]

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem pow_N (f N : End K V) (Q μ : K) (hQ : Q ≠ 0) (h : N ∘ₗ f = Q • (f ∘ₗ N)) (k : ℕ) :
    ((f - (μ / Q) • 1) ^ k) ∘ₗ N = (Q⁻¹ ^ k) • (N ∘ₗ ((f - μ • 1) ^ k)) := by
  have e : (f - (μ / Q) • 1) ∘ₗ N = Q⁻¹ • (N ∘ₗ (f - μ • 1)) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, h, smul_sub, LinearMap.smul_comp, smul_smul,
      inv_mul_cancel₀ hQ, one_smul]
    ext v
    simp [div_eq_inv_mul, mul_smul]
  induction k with
  | zero => ext; simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih, LinearMap.comp_smul, ← LinearMap.comp_assoc, e,
      LinearMap.smul_comp, smul_smul, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_succ]
    congr 1
    rw [pow_succ' (f - μ • 1)]; rfl

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem N_mem (f N : End K V) (Q μ : K) (hQ : Q ≠ 0) (h : N ∘ₗ f = Q • (f ∘ₗ N)) (v : V)
    (hv : v ∈ f.maxGenEigenspace μ) : N v ∈ f.maxGenEigenspace (μ / Q) := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hv
  refine (mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  have := LinearMap.congr_fun (pow_N f N Q μ hQ h k) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [this, hk, map_zero, smul_zero]

theorem sc_N (f N : End K V) (Q c : K) (hQ : Q ≠ 0) (hf : Function.Injective f) (h : N ∘ₗ f = Q • (f ∘ₗ N))
    (s : K → K) (hs : ∀ μ, μ ≠ 0 → s (μ / Q) = c * s μ) : sc f s ∘ₗ N = c • (N ∘ₗ sc f s) :=
  ext_gen f fun μ v hv => by
    by_cases h0 : μ = 0
    · subst h0
      obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hv
      have : v = 0 := by
        simp only [zero_smul, sub_zero] at hk
        have hi : Function.Injective ⇑(f ^ k) := by rw [Module.End.coe_pow]; exact hf.iterate k
        exact hi (by rw [hk, map_zero])
      simp [this]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [sc_apply f s _ _ (N_mem f N Q μ hQ h v hv), sc_apply f s μ v hv, hs μ h0, map_smul, smul_smul]

theorem scale_mat {n : ℕ} (T N : Matrix (Fin n) (Fin n) K) (hT : IsUnit T) (Q c : K) (hQ : Q ≠ 0)
    (h : N * T = Q • (T * N)) (s : K → K) (hs : ∀ μ, μ ≠ 0 → s (μ / Q) = c * s μ) (h0 : ∀ μ, s μ ≠ 0) :
    ∃ k : GL (Fin n) K, k.val * N = c • (N * k.val) ∧ ∀ Y, Y * T = T * Y → Y * k.val = k.val * Y := by
  let f := Matrix.toLin' T
  have fi : Function.Injective f := by
    obtain ⟨u, rfl⟩ := hT
    refine Function.LeftInverse.injective (g := Matrix.toLin' u⁻¹.val) fun v => ?_
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
  have hN : Matrix.toLin' N ∘ₗ f = Q • (f ∘ₗ Matrix.toLin' N) := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_smul, h]
  have toM : ∀ g : End K (Fin n → K), Matrix.toLin' (LinearMap.toMatrix' g) = g := Matrix.toLin'_toMatrix'
  let k := LinearMap.toMatrix' (sc f s)
  let k' := LinearMap.toMatrix' (sc f fun μ => (s μ)⁻¹)
  have e1 : k * k' = 1 := by
    rw [← LinearMap.toMatrix'_comp, sc_mul]
    simp only [mul_inv_cancel₀ (h0 _)]
    rw [sc_one, LinearMap.toMatrix'_id]
  refine ⟨⟨k, k', e1, mul_eq_one_comm.1 e1⟩, ?_, fun Y hY => ?_⟩
  · change k * N = c • (N * k)
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, map_smul, Matrix.toLin'_mul, toM, sc_N f _ Q c hQ fi hN s hs]
  · change Y * k = k * Y
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, toM, sc_comm f s (g := Matrix.toLin' Y)]
    change f ∘ₗ Matrix.toLin' Y = Matrix.toLin' Y ∘ₗ f
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hY]

end
end SemistableCompatibility.GeneralisedEigenspaceScaling
end
section

open scoped Matrix
open Matrix

namespace SemistableCompatibility.ColumnFrameConstruction
noncomputable section
variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {m : ℕ}

def extendScalarsVec (c : Fin m → k) : Fin m → F := fun i => algebraMap k F (c i)

def stepM (E : Matrix (Fin m) (Fin m) F) {j : ℕ} (C : Fin j → Fin m → k) (X : Fin j → Fin m → F) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i l => E i l - ∑ a, (E *ᵥ extendScalarsVec (C a)) i * (X a ᵥ* E) l

theorem stepM_mulVec (E : Matrix (Fin m) (Fin m) F) {j : ℕ} (C : Fin j → Fin m → k)
    (X : Fin j → Fin m → F) (v : Fin m → F) :
    stepM E C X *ᵥ v = E *ᵥ v - ∑ a, ((X a ᵥ* E) ⬝ᵥ v) • (E *ᵥ extendScalarsVec (C a)) := by
  ext i
  change ∑ l, stepM E C X i l * v l = (E *ᵥ v) i - (∑ a, ((X a ᵥ* E) ⬝ᵥ v) • (E *ᵥ extendScalarsVec (C a))) i
  rw [Finset.sum_apply]
  simp only [stepM, of_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Pi.smul_apply, smul_eq_mul,
    dotProduct]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring

theorem stepM_diag {n : ℕ} (E : Matrix (Fin m) (Fin m) F) (hE : E * E = E) (htr : E.trace = n) {j : ℕ}
    (C : Fin j → Fin m → k) (X : Fin j → Fin m → F)
    (h : ∀ a b, X a ⬝ᵥ (E *ᵥ extendScalarsVec (C b)) = if a = b then 1 else 0) :
    ∑ l, stepM E C X l l = (n : F) - j := by
  simp only [stepM, of_apply, Finset.sum_sub_distrib]
  rw [show ∑ l, E l l = E.trace from rfl, htr]
  congr 1
  rw [Finset.sum_comm]
  have e : ∀ a, ∑ l, (E *ᵥ extendScalarsVec (C a)) l * (X a ᵥ* E) l = 1 := fun a => by
    rw [show ∑ l, (E *ᵥ extendScalarsVec (C a)) l * (X a ᵥ* E) l = (X a ᵥ* E) ⬝ᵥ (E *ᵥ extendScalarsVec (C a)) by
      simp [dotProduct, mul_comm], ← dotProduct_mulVec, mulVec_mulVec, hE, h a a, if_pos rfl]
  simp [e]

theorem stepM_E (E : Matrix (Fin m) (Fin m) F) (hE : E * E = E) {j : ℕ} (C : Fin j → Fin m → k)
    (X : Fin j → Fin m → F) (w : Fin m → F) : stepM E C X *ᵥ (E *ᵥ w) = stepM E C X *ᵥ w := by
  rw [stepM_mulVec, stepM_mulVec, mulVec_mulVec, hE]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← dotProduct_mulVec, mulVec_mulVec, hE, dotProduct_mulVec]

theorem stepM_col (E : Matrix (Fin m) (Fin m) F) (hE : E * E = E) {j : ℕ} (C : Fin j → Fin m → k)
    (X : Fin j → Fin m → F) (h : ∀ a b, X a ⬝ᵥ (E *ᵥ extendScalarsVec (C b)) = if a = b then 1 else 0) (b : Fin j) :
    stepM E C X *ᵥ (E *ᵥ extendScalarsVec (C b)) = 0 := by
  rw [stepM_E E hE, stepM_mulVec]
  simp_rw [← dotProduct_mulVec, h]
  simp [ite_smul]

theorem stepM_row (E : Matrix (Fin m) (Fin m) F) {j : ℕ} (C : Fin j → Fin m → k)
    (X : Fin j → Fin m → F) (y w : Fin m → F) :
    (y ᵥ* E - ∑ a, (y ⬝ᵥ (E *ᵥ extendScalarsVec (C a))) • (X a ᵥ* E)) ⬝ᵥ w = y ⬝ᵥ (stepM E C X *ᵥ w) := by
  rw [stepM_mulVec, dotProduct_sub, sub_dotProduct, dotProduct_mulVec]
  congr 1
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_))
  ring

theorem lc_eq (S : Matrix (Fin m) (Fin m) F) (c : Fin m → k) (i : Fin m) :
    (Fintype.linearCombination k fun l => S i l) c = (S *ᵥ extendScalarsVec c) i := by
  simp [Fintype.linearCombination_apply, mulVec, dotProduct, extendScalarsVec, Algebra.smul_def, mul_comm]

theorem step [Infinite k] [CharZero k] [IsArtinianRing F] {n : ℕ} (E : Matrix (Fin m) (Fin m) F)
    (hE : E * E = E) (htr : E.trace = n) {j : ℕ} (hj : j < n) (C : Fin j → Fin m → k)
    (X : Fin j → Fin m → F) (h : ∀ a b, X a ⬝ᵥ (E *ᵥ extendScalarsVec (C b)) = if a = b then 1 else 0) :
    ∃ (C' : Fin (j + 1) → Fin m → k) (X' : Fin (j + 1) → Fin m → F),
      ∀ a b, X' a ⬝ᵥ (E *ᵥ extendScalarsVec (C' b)) = if a = b then 1 else 0 := by
  have hu : IsUnit ((n : F) - j) := by
    have h0 : ((n - j : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have := (isUnit_iff_ne_zero.2 h0).map (algebraMap k F)
    rwa [map_natCast, Nat.cast_sub hj.le] at this
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K := k)
    (fun M : MaximalSpectrum F => ⨅ i, (M.asIdeal.restrictScalars k).comap
      (Fintype.linearCombination k fun l => stepM E C X i l)) fun M hM => by
    have hd : ∑ l, stepM E C X l l ∈ M.asIdeal := sum_mem fun l _ => by
      simpa using (Submodule.mem_iInf _).1 (hM.ge (x := Pi.single l 1) trivial) l
    rw [stepM_diag E hE htr C X h] at hd
    exact M.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
  have h1 : Ideal.span (Set.range fun i => (Fintype.linearCombination k fun l => stepM E C X i l) c) = ⊤ := by
    by_contra h1
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ h1
    exact hc ⟨M, hM⟩ ((Submodule.mem_iInf _).2 fun i => le (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 h1)
  simp only [lc_eq] at hy
  have hy' : y ⬝ᵥ (stepM E C X *ᵥ extendScalarsVec c) = 1 := hy
  set r := y ᵥ* E - ∑ a, (y ⬝ᵥ (E *ᵥ extendScalarsVec (C a))) • (X a ᵥ* E) with hr
  have r1 : r ⬝ᵥ (E *ᵥ extendScalarsVec c) = 1 := by rw [hr, stepM_row, stepM_E E hE, hy']
  have r2 : ∀ b, r ⬝ᵥ (E *ᵥ extendScalarsVec (C b)) = 0 := fun b => by rw [hr, stepM_row, stepM_col E hE C X h, dotProduct_zero]
  refine ⟨Fin.snoc (α := fun _ => Fin m → k) C c,
    Fin.snoc (α := fun _ => Fin m → F) (fun a => X a - (X a ⬝ᵥ (E *ᵥ extendScalarsVec c)) • r) r, fun a b => ?_⟩
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp [r1]
    | cast b => simp [r2, (Fin.castSucc_lt_last b).ne']
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [sub_dotProduct, r1, (Fin.castSucc_lt_last a).ne]
    | cast b => simp [sub_dotProduct, r2, h]

theorem core [Infinite k] [CharZero k] [IsArtinianRing F] {n : ℕ} (E : Matrix (Fin m) (Fin m) F)
    (hE : E * E = E) (htr : E.trace = n) : ∀ j ≤ n, ∃ (C : Fin j → Fin m → k) (X : Fin j → Fin m → F),
      ∀ a b, X a ⬝ᵥ (E *ᵥ extendScalarsVec (C b)) = if a = b then 1 else 0
  | 0, _ => ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | j + 1, hj => by
    obtain ⟨C, X, h⟩ := core E hE htr j (by omega)
    exact step E hE htr (by omega) C X h

variable {T : Type} [CommRing T] [Algebra k T]
theorem frame [Infinite k] [CharZero k] {n : ℕ} (A : Matrix (Fin n) (Fin m) T) (B : Matrix (Fin m) (Fin n) T)
    (hAB : A * B = 1) (hi : ∀ i l, IsIntegral k ((B * A) i l)) :
    ∃ (C : Matrix (Fin m) (Fin n) k) (Y : Matrix (Fin n) (Fin n) T), Y * (A * C.map (algebraMap k T)) = 1 := by
  let S := Algebra.adjoin k (Set.range fun z : Fin m × Fin m => (B * A) z.1 z.2)
  have : Module.Finite k S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    (by rintro _ ⟨z, rfl⟩; exact hi _ _)
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  let E : Matrix (Fin m) (Fin m) S := Matrix.of fun i l => ⟨(B * A) i l, Algebra.subset_adjoin ⟨(i, l), rfl⟩⟩
  have hv : E.map S.val = B * A := by ext; rfl
  have inj : Function.Injective fun M : Matrix (Fin m) (Fin m) S => M.map S.val := fun M N h => by
    ext i l; exact congrFun (congrFun h i) l
  have hE : E * E = E := inj (by
    change (E * E).map S.val = E.map S.val
    rw [Matrix.map_mul, hv, Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul])
  have ht : (B * A).trace = n := by rw [Matrix.trace_mul_comm, hAB, Matrix.trace_one, Fintype.card_fin]
  have htr : E.trace = n := Subtype.ext (by simpa [Matrix.trace, E] using ht)
  obtain ⟨C, X, h⟩ := core (k := k) E hE htr n le_rfl
  refine ⟨Matrix.of fun i b => C b i, Matrix.of fun a b => ∑ i, (X a i : T) * B i b, ?_⟩
  ext a b
  have e := congrArg Subtype.val (h a b)
  rw [apply_ite Subtype.val, OneMemClass.coe_one, ZeroMemClass.coe_zero] at e
  rw [Matrix.one_apply, ← e]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, dotProduct, mulVec, extendScalarsVec,
    AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, E, Subalgebra.coe_algebraMap, Finset.sum_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_)))
  ring

end
end SemistableCompatibility.ColumnFrameConstruction
end
section

open Matrix

namespace SemistableCompatibility.MatrixDescent

theorem descent {K L : Type} [Field K] [Infinite K] [CommRing L] [Nontrivial L] [Algebra K L] {n : ℕ}
    {ι : Type} (A B : ι → Matrix (Fin n) (Fin n) K) (Y : Matrix (Fin n) (Fin n) L) (hY : IsUnit Y.det)
    (h : ∀ j, (A j).map (algebraMap K L) * Y = Y * (B j).map (algebraMap K L)) :
    ∃ Z : GL (Fin n) K, ∀ j, A j * Z.val = Z.val * B j := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  let Yi : Module.Basis.ofVectorSpaceIndex K L → Matrix (Fin n) (Fin n) K := fun i => Matrix.of fun k l => b.repr (Y k l) i
  have key1 : ∀ i j, A j * Yi i = Yi i * B j := fun i j => by
    ext k l
    have := congrArg (fun M => b.repr (M k l) i) (h j)
    simp only [mul_apply, map_apply] at this
    simp only [mul_apply, Yi, of_apply]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at this
    convert this using 2 with m _ m _
    · rw [← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    · rw [mul_comm (Y _ _), ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  let s : Finset (Module.Basis.ofVectorSpaceIndex K L) :=
    Finset.univ.biUnion fun kl : Fin n × Fin n => (b.repr (Y kl.1 kl.2)).support
  have key2 : ∀ k l, Y k l = ∑ i ∈ s, Yi i k l • b i := fun k l => by
    conv_lhs => rw [← b.linearCombination_repr (Y k l), Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun i hi => Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hi⟩) _
      (fun i _ => zero_smul _ _)
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Module.Basis.ofVectorSpaceIndex K L) K) :=
    Matrix.of fun k l => ∑ i ∈ s, MvPolynomial.C (Yi i k l) * MvPolynomial.X i
  have e1 : (MvPolynomial.aeval fun i => b i) M.det = Y.det := by
    rw [AlgHom.map_det]
    congr 1
    ext k l
    simp only [AlgHom.mapMatrix_apply, map_apply, M, of_apply, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, key2 k l, Algebra.smul_def]
  have hP : M.det ≠ 0 := fun h0 => hY.ne_zero (by rw [← e1, h0, map_zero])
  obtain ⟨t, ht⟩ : ∃ t, MvPolynomial.eval t M.det ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun t => by rw [hc t, map_zero])
  let Z : Matrix (Fin n) (Fin n) K := ∑ i ∈ s, t i • Yi i
  have e2 : MvPolynomial.eval t M.det = Z.det := by
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp only [RingHom.mapMatrix_apply, map_apply, M, of_apply, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Z, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hZ : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).2 (isUnit_iff_ne_zero.2 (e2 ▸ ht))
  refine ⟨hZ.unit, fun j => ?_⟩
  rw [IsUnit.unit_spec]
  simp only [Z, Matrix.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key1]

end SemistableCompatibility.MatrixDescent
end
section

open Matrix Finset

namespace SemistableCompatibility.MinorsOfProduct
variable {R : Type} [CommRing R] {n k : ℕ}

theorem minors_mul_left (X Y : Matrix (Fin n) (Fin n) R)
    (h : ∀ r c : Fin k → Fin n, (X.submatrix r c).det = 0) (r c : Fin k → Fin n) :
    ((Y * X).submatrix r c).det = 0 := by
  have e : (Y * X).submatrix r c = Matrix.of fun i => ∑ l, Y (r i) l • fun j => X l (c j) := by
    ext i j; simp [mul_apply, Finset.sum_apply]
  rw [e]
  change (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
    (fun i => ∑ l, Y (r i) l • fun j => X l (c j)) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact (congrArg _ (h σ c : (X.submatrix σ c).det = 0)).trans (smul_zero _)

theorem minors_mul_right (X Z : Matrix (Fin n) (Fin n) R)
    (h : ∀ r c : Fin k → Fin n, (X.submatrix r c).det = 0) (r c : Fin k → Fin n) :
    ((X * Z).submatrix r c).det = 0 := by
  rw [← det_transpose, transpose_submatrix, transpose_mul]
  exact minors_mul_left Xᵀ Zᵀ (fun r c => by rw [← transpose_submatrix, det_transpose]; exact h c r) c r

end SemistableCompatibility.MinorsOfProduct
end
section

open Matrix

namespace SemistableCompatibility.NilIdealJordanConjugacy
open TameTaylorWilesSystems.TameRingJordanTypes
variable {T : Type} [CommRing T] {n : ℕ}

theorem exists_conj_of_minors_vanish [Algebra ℚ T] (I : Ideal T) (hI : ∀ t ∈ I, IsNilpotent t) (J : Matrix (Fin n) (Fin n) ℤ)
    (N : Matrix (Fin n) (Fin n) T) (hJ : IsNilpotent J)
    (hN : N.map (Ideal.Quotient.mk I) = J.map (Int.castRingHom (T ⧸ I)))
    (hr : ∀ m (r c : Fin (((J.map (Int.castRingHom ℚ)) ^ m).rank + 1) → Fin n), ((N ^ m).submatrix r c).det = 0) :
    ∃ u : GL (Fin n) T, u.val.map (Ideal.Quotient.mk I) = 1 ∧ N * u.val = u.val * J.map (Int.castRingHom T) := by
  obtain ⟨e, he⟩ := hJ
  have hq : (J.map (Int.castRingHom ℚ)) ^ e = 0 := by
    show ((Int.castRingHom ℚ).mapMatrix J) ^ e = 0
    rw [← map_pow, he, map_zero]
  obtain ⟨μ, g, hg, hc⟩ := jordan _ hq
  obtain ⟨G, rfl⟩ := hg
  let φ := (algebraMap ℚ T).mapMatrix (m := Fin n)
  let ψ := (Ideal.Quotient.mk I).mapMatrix (m := Fin n)
  let α := (algebraMap ℚ (T ⧸ I)).mapMatrix (m := Fin n)
  let GT : GL (Fin n) T := Units.map φ.toMonoidHom G
  have hGT : (GT : Matrix (Fin n) (Fin n) T) = φ G := rfl
  have hGT' : (↑GT⁻¹ : Matrix (Fin n) (Fin n) T) = φ ↑G⁻¹ := rfl
  have hJT : J.map (Int.castRingHom T) = φ (J.map (Int.castRingHom ℚ)) := by ext i j; simp [φ]
  have hψφ : ∀ M, ψ (φ M) = α M := fun M => by ext i j; simp [φ, ψ, α]
  have hJI : J.map (Int.castRingHom (T ⧸ I)) = α (J.map (Int.castRingHom ℚ)) := by ext i j; simp [α]
  have hcT : J.map (Int.castRingHom T) * GT = GT * μ.J T 1 := by
    rw [hJT, hGT, ← μ.J_map (algebraMap ℚ T)]
    change φ _ * φ _ = φ _ * φ _
    rw [← map_mul, hc, map_mul]
  let g0 : Matrix (Fin n) (Fin n) ℚ := ↑G
  let gi : Matrix (Fin n) (Fin n) ℚ := ↑G⁻¹
  let P : Matrix (Fin n) (Fin n) T := ↑GT
  let Q : Matrix (Fin n) (Fin n) T := ↑GT⁻¹
  have hgi : gi * g0 = 1 := G.inv_mul
  have hQP : Q * P = 1 := GT.inv_mul
  have hPQ : P * Q = 1 := GT.mul_inv
  have hGc : gi * J.map (Int.castRingHom ℚ) * g0 = μ.J ℚ 1 := by
    rw [mul_assoc, show J.map (Int.castRingHom ℚ) * g0 = g0 * μ.J ℚ 1 from hc, ← mul_assoc, hgi, one_mul]
  have hN' : (Q * N * P).map (Ideal.Quotient.mk I) = μ.J (T ⧸ I) 1 := by
    change ψ _ = _
    rw [map_mul, map_mul, show P = φ g0 from hGT, show Q = φ gi from hGT', hψφ, hψφ, show ψ N = _ from hN, hJI,
      ← map_mul, ← map_mul, hGc]
    exact μ.J_map (algebraMap ℚ (T ⧸ I)) 1
  have hr' : ∀ m (r c : Fin (μ.r m + 1) → Fin n), (((Q * N * P) ^ m).submatrix r c).det = 0 := by
    intro m
    rw [show (Q * N * P) ^ m = Q * N ^ m * P from Units.conj_pow' GT N m, ← (show IsConjugateToJordanModel μ (J.map (Int.castRingHom ℚ)) from ⟨G, G.isUnit, hc⟩).rank m]
    exact MinorsOfProduct.minors_mul_right _ _ (MinorsOfProduct.minors_mul_left _ _ (hr m))
  obtain ⟨u', hu', hm', hc'⟩ := FittingJordanModel.exists_unit_conj_eq_jordan_of_minors I hI μ _ hN' hr'
  refine ⟨GT * hu'.unit * GT⁻¹, ?_, ?_⟩
  · simp only [Units.val_mul, IsUnit.unit_spec]
    change ψ (P * u' * Q) = 1
    rw [map_mul, map_mul, show ψ u' = 1 from hm', mul_one, ← map_mul, hPQ, map_one]
  · simp only [Units.val_mul, IsUnit.unit_spec]
    change N * (P * u' * Q) = P * u' * Q * J.map (Int.castRingHom T)
    have h1 : μ.J T 1 * Q = Q * J.map (Int.castRingHom T) := by
      rw [← one_mul (μ.J T 1 * Q), ← hQP, mul_assoc, ← mul_assoc P, ← show J.map (Int.castRingHom T) * P = P * μ.J T 1 from hcT,
        mul_assoc, hPQ, mul_one]
    have h2 : N * P = P * (Q * N * P) := by
      rw [← mul_assoc P, ← mul_assoc P, hPQ, one_mul]
    rw [← mul_assoc, ← mul_assoc, h2, mul_assoc P, hc', mul_assoc, mul_assoc, h1]
    simp only [mul_assoc]
end SemistableCompatibility.NilIdealJordanConjugacy
end
