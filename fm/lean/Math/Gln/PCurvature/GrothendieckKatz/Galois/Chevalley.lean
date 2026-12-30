import Gln.PCurvature.GrothendieckKatz.Statement

noncomputable section

open MvPolynomial
open scoped Matrix

namespace GrothendieckKatz

namespace Chevalley

variable {L S T : Type} [Field L] [CommRing S] [Algebra L S] [CommRing T] [Algebra L T] {n : ℕ}

abbrev MatrixPolynomial (L : Type) [Field L] (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) L

def invariantDerivation (N : Matrix (Fin n) (Fin n) L) :
    Derivation L (MatrixPolynomial L n) (MatrixPolynomial L n) :=
  mkDerivation L fun ij => ∑ k, N k ij.2 • X (ij.1, k)

theorem invariantDerivation_X (N : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    invariantDerivation N (X (i, j)) = ∑ k, N k j • X (i, k) :=
  mkDerivation_X _ _ _

def IsEquivariant (c : Construction) (v : c.Index n → MatrixPolynomial L n) : Prop :=
  ∀ (N : Matrix (Fin n) (Fin n) L) (j : c.Index n),
    invariantDerivation N (v j) = ∑ k, c.lieAct N k j • v k

theorem isEquivariant_one : IsEquivariant .unit fun _ => (1 : MatrixPolynomial L n) := by
  intro N j
  simp [Construction.lieAct]

theorem isEquivariant_row (i : Fin n) :
    IsEquivariant .self fun j : Fin n => (X (i, j) : MatrixPolynomial L n) :=
  fun N j => invariantDerivation_X N i j

section Equivariant

variable {c c' : Construction} {v : c.Index n → MatrixPolynomial L n}
  {v' : c'.Index n → MatrixPolynomial L n}

theorem IsEquivariant.sum (hv : IsEquivariant c v) (hv' : IsEquivariant c' v') :
    IsEquivariant (c.sum c') (Sum.elim v v') := by
  intro N j
  refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
  rcases j with j | j
  · simp [Construction.lieAct, hv N j]
  · simp [Construction.lieAct, hv' N j]

theorem IsEquivariant.tensor (hv : IsEquivariant c v) (hv' : IsEquivariant c' v') :
    IsEquivariant (c.tensor c') fun j : c.Index n × c'.Index n => v j.1 * v' j.2 := by
  rintro N ⟨j, j'⟩
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  rw [Derivation.leibniz, add_comm, smul_eq_mul, mul_comm]
  simp [Construction.lieAct, hv N j, hv' N j', Matrix.one_apply, add_smul, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]

theorem IsEquivariant.linearCombination_mulVec (hv : IsEquivariant c v)
    (N : Matrix (Fin n) (Fin n) L) (w : c.Index n → L) :
    Fintype.linearCombination L v (c.lieAct N *ᵥ w) =
      invariantDerivation N (Fintype.linearCombination L v w) := by
  simp only [Fintype.linearCombination_apply, map_sum, Derivation.map_smul, hv N, Matrix.mulVec,
    dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Equivariant

def IsConstructionImage (U : Submodule L (MatrixPolynomial L n)) : Prop :=
  ∃ (c : Construction) (v : c.Index n → MatrixPolynomial L n),
    IsEquivariant c v ∧ Submodule.span L (Set.range v) = U

theorem IsConstructionImage.sup {U U' : Submodule L (MatrixPolynomial L n)}
    (hU : IsConstructionImage U) (hU' : IsConstructionImage U') : IsConstructionImage (U ⊔ U') := by
  obtain ⟨c, v, hv, rfl⟩ := hU
  obtain ⟨c', v', hv', rfl⟩ := hU'
  refine ⟨_, _, hv.sum hv', ?_⟩
  rw [← Submodule.span_union, ← Set.Sum.elim_range]

theorem IsConstructionImage.mul {U U' : Submodule L (MatrixPolynomial L n)}
    (hU : IsConstructionImage U) (hU' : IsConstructionImage U') : IsConstructionImage (U * U') := by
  obtain ⟨c, v, hv, rfl⟩ := hU
  obtain ⟨c', v', hv', rfl⟩ := hU'
  refine ⟨_, _, hv.tensor hv', ?_⟩
  rw [Submodule.span_mul_span, ← Set.image2_mul, Set.image2_range]

theorem exists_isConstructionImage_mem (f : MatrixPolynomial L n) :
    ∃ U : Submodule L (MatrixPolynomial L n), IsConstructionImage U ∧ f ∈ U := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, ⟨_, _, isEquivariant_one, rfl⟩, ?_⟩
    rw [C_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  | add f g hf hg =>
    obtain ⟨U, hU, hf⟩ := hf
    obtain ⟨U', hU', hg⟩ := hg
    exact ⟨_, hU.sup hU', Submodule.add_mem_sup hf hg⟩
  | mul_X f ij hf =>
    obtain ⟨U, hU, hf⟩ := hf
    exact ⟨_, hU.mul ⟨_, _, isEquivariant_row ij.1, rfl⟩,
      Submodule.mul_mem_mul hf (Submodule.subset_span ⟨ij.2, rfl⟩)⟩

theorem exists_isConstructionImage_forall_mem (s : Finset (MatrixPolynomial L n)) :
    ∃ U : Submodule L (MatrixPolynomial L n), IsConstructionImage U ∧ ∀ f ∈ s, f ∈ U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, ⟨_, _, isEquivariant_one, rfl⟩, by simp⟩
  | cons f s _ ih =>
    obtain ⟨U, hU, hf⟩ := exists_isConstructionImage_mem f
    obtain ⟨U', hU', hs⟩ := ih
    refine ⟨_, hU.sup hU', ?_⟩
    rw [Finset.forall_mem_cons]
    exact ⟨Submodule.mem_sup_left hf, fun g hg => Submodule.mem_sup_right (hs g hg)⟩

variable (L) in
def evalAt (g : GL (Fin n) S) : MatrixPolynomial L n →ₐ[L] S :=
  aeval fun ij => g.val ij.1 ij.2

theorem evalAt_X (g : GL (Fin n) S) (i j : Fin n) : evalAt L g (X (i, j)) = g.val i j :=
  aeval_X _ _

theorem evalAt_map (φ : S →ₐ[L] T) (g : GL (Fin n) S) (f : MatrixPolynomial L n) :
    evalAt L (Matrix.GeneralLinearGroup.map (φ : S →+* T) g) f = φ (evalAt L g f) :=
  (comp_aeval_apply _ φ f).symm

theorem evalAt_dualNumber (N : Matrix (Fin n) (Fin n) L) (g : GL (Fin n) S)
    (h : GL (Fin n) (DualNumber S))
    (hh : ∀ i j, (h.val i j).fst = g.val i j ∧ (h.val i j).snd = ∑ k, N k j • g.val i k)
    (f : MatrixPolynomial L n) :
    (evalAt L h f).fst = evalAt L g f ∧
      (evalAt L h f).snd = evalAt L g (invariantDerivation N f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f ij hf =>
    obtain ⟨i, j⟩ := ij
    simp only [map_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, hf, hh, evalAt_X, true_and,
      Derivation.leibniz, invariantDerivation_X, smul_eq_mul, map_add, map_sum, map_smul]
    ring

def definingIdeal (H : AlgebraicGroup L n) : Ideal (MatrixPolynomial L n) where
  carrier := {f | ∀ (S : Type) [CommRing S] [Algebra L S], ∀ g ∈ H.points S, evalAt L g f = 0}
  zero_mem' _ _ _ _ _ := map_zero _
  add_mem' hf hf' S _ _ g hg := by rw [map_add, hf S g hg, hf' S g hg, add_zero]
  smul_mem' a f hf S _ _ g hg := by rw [smul_eq_mul, map_mul, hf S g hg, mul_zero]

variable {H : AlgebraicGroup L n} {N : Matrix (Fin n) (Fin n) L}

theorem mem_points_of_le_ker {g : GL (Fin n) S} (hg : definingIdeal H ≤ RingHom.ker (evalAt L g)) :
    g ∈ H.points S := by
  obtain ⟨I, hI⟩ := H.closed
  refine (hI S g).2 fun f hf => ?_
  have hfH : f ∈ definingIdeal H := fun T _ _ h hh => (hI T h).1 hh f hf
  exact hg hfH

theorem map_mem_points (φ : S →ₐ[L] T) {g : GL (Fin n) S} (hg : g ∈ H.points S) :
    Matrix.GeneralLinearGroup.map (φ : S →+* T) g ∈ H.points T :=
  mem_points_of_le_ker fun f hf => by rw [RingHom.mem_ker, evalAt_map, hf S g hg, map_zero]

theorem exists_mem_points_dualNumber (hN : N ∈ H.lieAlgebra) {g : GL (Fin n) S}
    (hg : g ∈ H.points S) :
    ∃ h ∈ H.points (DualNumber S),
      ∀ i j, (h.val i j).fst = g.val i j ∧ (h.val i j).snd = ∑ k, N k j • g.val i k := by
  obtain ⟨u, hu, huN⟩ := hN
  obtain ⟨φ, hφ⟩ : ∃ φ : DualNumber L →ₐ[L] DualNumber S, φ DualNumber.eps = DualNumber.eps :=
    ⟨DualNumber.lift ⟨(Algebra.ofId L _, DualNumber.eps), DualNumber.eps_mul_eps,
      fun _ => Commute.all _ _⟩, DualNumber.lift_apply_eps _⟩
  refine ⟨_, mul_mem (map_mem_points (TrivSqZeroExt.inlAlgHom L S S) hg) (map_mem_points φ hu),
    fun i j => ?_⟩
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply, huN]
  simp [hφ, Matrix.one_apply, mul_add, Finset.sum_add_distrib, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.snd_sum]

theorem invariantDerivation_mem (hN : N ∈ H.lieAlgebra) {f : MatrixPolynomial L n}
    (hf : f ∈ definingIdeal H) : invariantDerivation N f ∈ definingIdeal H := by
  intro S _ _ g hg
  obtain ⟨h, hH, hh⟩ := exists_mem_points_dualNumber hN hg
  rw [← (evalAt_dualNumber N g h hh f).2, hf _ h hH, TrivSqZeroExt.snd_zero]

theorem isUnit_one_add_eps (N : Matrix (Fin n) (Fin n) L) :
    IsUnit (1 + N.map fun a => a • (DualNumber.eps : DualNumber L)) := by
  refine IsNilpotent.isUnit_one_add ⟨2, Matrix.ext fun i j => ?_⟩
  simp [pow_two, Matrix.mul_apply]

theorem mem_lieAlgebra_of_span_eq {s : Set (MatrixPolynomial L n)}
    (hs : Ideal.span s = definingIdeal H)
    (hN : ∀ f ∈ s, invariantDerivation N f ∈ definingIdeal H) : N ∈ H.lieAlgebra := by
  obtain ⟨u, hu⟩ := isUnit_one_add_eps N
  refine ⟨u, mem_points_of_le_ker ?_, hu⟩
  rw [← hs, Ideal.span_le]
  intro f hf
  have hfH : f ∈ definingIdeal H := hs.le (Ideal.subset_span hf)
  obtain ⟨hfst, hsnd⟩ := evalAt_dualNumber N (1 : GL (Fin n) L) u
    (fun i j => by by_cases hij : i = j <;> simp [hu, Matrix.one_apply, hij]) f
  exact RingHom.mem_ker.2 <|
    TrivSqZeroExt.ext (hfst.trans (hfH L 1 (one_mem _))) (hsnd.trans (hN f hf L 1 (one_mem _)))

end Chevalley

open Chevalley in
theorem AlgebraicGroup.exists_subspace {L : Type} [Field L] {n : ℕ} (H : AlgebraicGroup L n) :
    ∃ (c : Construction) (W : Submodule L (c.Index n → L)),
      H.lieAlgebra = {N | ∀ w ∈ W, c.lieAct N *ᵥ w ∈ W} := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (definingIdeal H)
  obtain ⟨_, ⟨c, v, hv, rfl⟩, hsv⟩ := exists_isConstructionImage_forall_mem s
  rw [← Fintype.range_linearCombination] at hsv
  refine ⟨c, ((definingIdeal H).restrictScalars L).comap (Fintype.linearCombination L v), ?_⟩
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, hv.linearCombination_mulVec]
  refine Set.Subset.antisymm (fun N hN w hw => invariantDerivation_mem hN hw) fun N hN => ?_
  refine mem_lieAlgebra_of_span_eq hs fun f hf => ?_
  obtain ⟨w, rfl⟩ := hsv f hf
  exact hN w (hs.le (Submodule.subset_span hf))

end GrothendieckKatz
