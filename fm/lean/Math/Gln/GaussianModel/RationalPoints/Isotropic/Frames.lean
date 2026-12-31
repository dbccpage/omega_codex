import Gln.GaussianModel.RationalPoints.Isotropic.Dimension
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open MeasureTheory Matrix Filter Set
open scoped ComplexOrder MatrixOrder
variable {I α β : Type} {d : ℕ} (A : Matrix I I ℂ) (e f : ℕ × Fin d → I)

def first : ℕ := sInf {n | (A.submatrix (e ⟨n, ·⟩) (e ⟨n, ·⟩)).det ≠ 0}
def pick (k : Fin d) : I := e (first A e, k)
def ortho : Matrix (Fin d) (Fin d) ℂ := (CFC.sqrt (A.submatrix (pick A e) (pick A e)))⁻¹

def coords : Matrix (Fin d) I ℂ := ortho A e * A.submatrix (pick A e) id

def change : Matrix (Fin d) (Fin d) ℂ := ortho A e * A.submatrix (pick A e) (pick A f) * ortho A f

open Classical in
def rotation : unitaryGroup (Fin d) ℂ := ⟨if change A e f ∈ unitary _ then change A e f else 1, by split <;> simp [*]⟩

instance instCompactSpaceSubtypeMatrixFinComplexMemSubmonoidUnitaryGroup : CompactSpace (unitaryGroup (Fin d) ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

instance instSecondCountableTopologyMatrixFinComplex : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
instance instSecondCountableTopologySubtypeMatrixFinComplexMemSubmonoidUnitaryGroup : SecondCountableTopology (unitaryGroup (Fin d) ℂ) := TopologicalSpace.Subtype.secondCountableTopology _
instance instStandardBorelSpaceMatrixComplexOfCountable [Countable I] : StandardBorelSpace (Matrix I I ℂ) := inferInstanceAs (StandardBorelSpace (_ → _ → _))
instance instStandardBorelSpaceSubtypeMatrixFinComplexMemSubmonoidUnitaryGroup : StandardBorelSpace (unitaryGroup (Fin d) ℂ) := (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ)).measurableSet.standardBorel

section
variable {T : Type} [MeasurableSpace T]

theorem measurable_first : Measurable (first · e) := by
  refine measurable_to_countable' fun n => ?_
  have (s : Set ℕ) : sInf s = n ↔ (n ∈ s ∧ ∀ k < n, k ∉ s) ∨ n = 0 ∧ ∀ k, k ∉ s := by
    obtain rfl | h := s.eq_empty_or_nonempty
    · simp [eq_comm]
    · have := Nat.sInf_mem h; have := @Nat.notMem_of_lt_sInf s; grind
  simp only [preimage, mem_singleton_iff, first, this, mem_ofPred_eq]
  have m k : Measurable fun A : Matrix I I ℂ => (A.submatrix (e ⟨k, ·⟩) (e ⟨k, ·⟩)).det ≠ 0 :=
    ((continuous_id.matrix_det.measurable.comp (measurable_submatrix ..)).eq_const 0).not
  exact (((m n).and (.forall fun k => measurable_const.imp (m k).not)).or (measurable_const.and (.forall fun k => (m k).not))).setOf

theorem measurable_pick {F : Matrix I I ℂ → (Fin d → I) → T} (m : ∀ p, Measurable (F · p)) : Measurable fun A => F A (pick A e) :=
  (measurable_from_prod_countable_left (f := fun p : _ × ℕ => F p.1 (e ⟨p.2, ·⟩)) fun n => m (e ⟨n, ·⟩)).comp (measurable_id.prodMk (measurable_first e))

theorem measurable_mul {F : T → Matrix α (Fin d) ℂ} {G : T → Matrix (Fin d) β ℂ} (m : Measurable F) (k : Measurable G) :
    Measurable fun t => F t * G t :=
  .of_eval fun a => .of_eval fun b => Finset.measurable_sum (f := fun i t => F t a i * G t i b) .univ fun i _ =>
    ((measurable_entry a i).comp m).mul ((measurable_entry i b).comp k)

open scoped Matrix.Norms.L2Operator in
theorem measurable_ortho : Measurable (ortho · e) := by
  classical
  have s : Measurable (CFC.sqrt : Matrix (Fin d) (Fin d) ℂ → _) := by
    convert (CFC.continuousOn_sqrt (A := Matrix (Fin d) (Fin d) ℂ)).measurable_piecewise (continuousOn_const (c := 0))
      CStarAlgebra.isClosed_nonneg.measurableSet using 1
    funext B; by_cases h : 0 ≤ B <;> simp [h, CFC.sqrt_of_not_nonneg]
  have i : Measurable fun B : Matrix (Fin d) (Fin d) ℂ => B⁻¹ := by
    simp only [inv_def, Ring.inverse_eq_inv']
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact i.comp (s.comp (measurable_pick e (F := fun A p => A.submatrix p p) fun _ => measurable_submatrix ..))

theorem measurable_coords : Measurable (coords · e) :=
  measurable_mul (measurable_ortho e) (measurable_pick e (F := fun A p => A.submatrix p id) fun _ => measurable_submatrix ..)

@[fun_prop] theorem measurable_rotation : Measurable (rotation · e f) :=
  have m : Measurable (change · e f) := measurable_mul (measurable_mul (measurable_ortho e) <|
    measurable_pick e (F := fun A p => A.submatrix p (pick A f)) fun p =>
      measurable_pick f (F := fun A => A.submatrix p) fun _ => measurable_submatrix ..) (measurable_ortho f)
  (Measurable.ite (m isClosed_unitary.measurableSet) m measurable_const).subtype_mk

end

variable (d) in
structure IsGram : Prop where
  psd {n : ℕ} (x : Fin n → I) : (A.submatrix x x).PosSemidef
  det (x : Fin (d + 1) → I) : (A.submatrix x x).det = 0

def Spans : Prop := ∃ n, (A.submatrix (e ⟨n, ·⟩) (e ⟨n, ·⟩)).det ≠ 0

theorem star_ortho : (ortho A e)ᴴ = ortho A e := (CFC.sqrt_nonneg _).posSemidef.1.inv

namespace IsGram
variable {A e f} (h : IsGram d A) (s : Spans A e)
include h

theorem hermitian : Aᴴ = A := Matrix.ext fun a b => (h.psd ![a, b]).1.apply 0 1

include s

theorem exists_factor : ∃ U : Matrix (Fin d) I ℂ, A.submatrix id (pick A e) * U = A := by
  suffices ∀ y, ∃ u : Fin d → ℂ, ∀ x, ∑ k, A x (pick A e k) * u k = A x y by
    choose u h using this; exact ⟨.of fun k y => u y k, Matrix.ext fun x y => h y x⟩
  intro y
  obtain ⟨v, n, z⟩ := exists_mulVec_eq_zero_iff.2 (h.det (Fin.cons y (pick A e)))
  have q x : A x y * v 0 + ∑ k, A x (pick A e k) * v k.succ = 0 := by
    have := congrFun (((h.psd (Fin.cons x (Fin.cons y (pick A e)))).dotProduct_mulVec_zero_iff (x := Fin.cons 0 v)).1 ?_) 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_succ] using this
    · simpa [mulVec, dotProduct, Fin.sum_univ_succ] using congr(star v ⬝ᵥ $z)
  have n : v 0 ≠ 0 := fun z => n <| funext <| Fin.cases z <| congrFun <|
    eq_zero_of_mulVec_eq_zero (v := Fin.tail v) (Nat.sInf_mem s) <| funext fun k => by have := q (pick A e k); rwa [z, mul_zero, zero_add] at this
  refine ⟨fun k => v k.succ * -(v 0)⁻¹, fun x => ?_⟩
  simp only [← mul_assoc, ← Finset.sum_mul, eq_neg_of_add_eq_zero_right (q x)]; field_simp

theorem ortho_spec : ortho A e * ortho A e * A.submatrix (pick A e) (pick A e) = 1 := by
  rw [ortho, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ (h.psd _).nonneg]
  exact nonsing_inv_mul _ (.mk0 _ (Nat.sInf_mem s))

theorem parseval (x : α → I) (y : β → I) :
    A.submatrix x (pick A e) * (ortho A e * (ortho A e * A.submatrix (pick A e) y)) = A.submatrix x y := by
  obtain ⟨U, q⟩ := h.exists_factor s
  have q {α} (x : α → I) : A.submatrix x (pick A e) * U.submatrix id y = A.submatrix x y := congr(Matrix.submatrix $q x y)
  rw [← q (pick A e), ← Matrix.mul_assoc (ortho A e), ← Matrix.mul_assoc (_ * _), h.ortho_spec s, Matrix.one_mul, q]

theorem coords_sq : (coords A e)ᴴ * coords A e = A := by
  simpa [coords, star_ortho, h.hermitian, Matrix.mul_assoc] using h.parseval s id id

theorem change_coords : change A f e * coords A e = coords A f := by simp only [change, coords, Matrix.mul_assoc, h.parseval s]

theorem change_mul (f') : change A f e * change A e f' = change A f f' := by
  simp only [change, ← h.parseval s (pick A f) (pick A f'), Matrix.mul_assoc]

theorem coe_rotation (t : Spans A f) : rotation A e f = change A e f := ite_eq_left <| mem_unitaryGroup_iff.2 <| by
  have : star (change A e f) = change A f e := by simp [change, star_eq_conjTranspose, star_ortho, h.hermitian, Matrix.mul_assoc]
  rw [this, h.change_mul t, change, mul_eq_one_comm, ← Matrix.mul_assoc, h.ortho_spec s]

end IsGram

theorem exists_integrals {ν : Measure (Fin d → ℂ)} (i : ∀ k, Integrable (· k) ν) (h : ∀ v, (∀ᵐ x ∂ν, v ⬝ᵥ x = 0) → v = 0) :
    ∃ V : Fin d → Set (Fin d → ℂ), (∀ j, MeasurableSet (V j)) ∧ (of fun j k => ∫ x in V j, x k ∂ν).det ≠ 0 := by
  let F (V : {V : Set (Fin d → ℂ) // MeasurableSet V}) k := ∫ x in V, x k ∂ν
  have top : Submodule.span ℂ (range F) = ⊤ := by
    by_contra n
    obtain ⟨φ, n, l⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top n)
    obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Fin d)).surjective φ
    refine n (by
      rw [h v, map_zero]
      refine (integrable_finsetSum _ fun k _ => (i k).const_mul _).ae_eq_zero_of_forall_setIntegral_eq_zero fun V m _ => ?_
      rw [integral_finsetSum _ fun k _ => (i k).integrableOn.const_mul _]
      simpa [integral_const_mul, dotProduct] using l (Submodule.subset_span ⟨⟨V, m⟩, rfl⟩))
  obtain ⟨κ, a, -, s, l⟩ := exists_linearIndependent' ℂ F
  let q := (Pi.basisFun ℂ (Fin d)).indexEquiv (Module.Basis.mk l (s.trans top).ge)
  exact ⟨fun j => a (q j), fun j => (a _).2, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (l.comp q q.injective))).ne_zero⟩

end GaussianFoundations.Points.Isotropic
