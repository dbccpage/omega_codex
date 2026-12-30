import Gln.PCurvature.GrothendieckKatz.Basic.Defs
import Gln.PCurvature.GrothendieckKatz.Fields.Connection

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace Forms

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n m d : ℕ}
  {F : Fin m → Matrix (Fin n) (Fin n) L} {g : Fin m → L}
  {x : Fin d → L} {D : Fin d → Derivation k L L}

variable (k F g) in
def nablaMatrix (E : Derivation k L L) : Matrix (Fin n) (Fin n) L := ∑ l, E (g l) • F l

theorem nabla_eq (E : Derivation k L L) :
    nabla F g E = fun v a => E (v a) + (nablaMatrix k F g E *ᵥ v) a := by
  funext v a
  simp [nabla, nablaMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, mul_comm]

theorem nabla_col (E : Derivation k L L) (Y : Matrix (Fin n) (Fin n) L) (b : Fin n) :
    nabla F g E (Y.col b) = (Y.map E + nablaMatrix k F g E * Y).col b := by
  rw [nabla_eq]
  rfl

theorem nablaMatrix_add (E E' : Derivation k L L) :
    nablaMatrix k F g (E + E') = nablaMatrix k F g E + nablaMatrix k F g E' := by
  simp [nablaMatrix, add_smul, Finset.sum_add_distrib]

theorem nablaMatrix_smul (a : L) (E : Derivation k L L) :
    nablaMatrix k F g (a • E) = a • nablaMatrix k F g E := by
  simp [nablaMatrix, mul_smul, Finset.smul_sum]

theorem nablaMatrix_dual (hD : IsDual x D) (A : Fin d → Matrix (Fin n) (Fin n) L) (i : Fin d) :
    nablaMatrix k A x (D i) = A i := by
  simp [nablaMatrix, hD i _]

theorem one_map_derivation (E : Derivation k L L) : (1 : Matrix (Fin n) (Fin n) L).map E = 0 := by
  ext a b
  simp [Matrix.one_apply, apply_ite E]

theorem mul_map_derivation (E : Derivation k L L) (Y Z : Matrix (Fin n) (Fin n) L) :
    (Y * Z).map E = Y * Z.map E + Y.map E * Z := by
  ext a b
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]

theorem iterate_single (E : L → L) (A : Matrix (Fin n) (Fin n) L) (p : ℕ) (b : Fin n) :
    (fun (v : Fin n → L) c => E (v c) + (A *ᵥ v) c)^[p] (Pi.single b 1) =
      fun a => iterMatrix E A p a b := by
  induction p with
  | zero => exact funext fun a => by simp [iterMatrix, Matrix.one_apply, Pi.single_apply]
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem isConnection_of_isIntegrable (h : IsIntegrable k F g) :
    IsConnection (nablaMatrix k F g) := by
  refine ⟨nablaMatrix_add, nablaMatrix_smul, fun E E' => Matrix.ext fun a b => ?_⟩
  have hb := h E E' ((1 : Matrix (Fin n) (Fin n) L).col b)
  simp only [nabla_col, one_map_derivation, zero_add, mul_one] at hb
  rw [sub_add_sub_comm]
  exact congrFun hb a

variable [CharZero k]

theorem nablaMatrix_comp (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    (A : Fin d → Matrix (Fin n) (Fin n) L) (E E' : Derivation k L L) :
    (nablaMatrix k A x E').map E + nablaMatrix k A x E * nablaMatrix k A x E' =
      ∑ j, E (E' (x j)) • A j +
        ∑ j, ∑ i, (E' (x j) * E (x i)) • ((A j).map (D i) + A i * A j) := by
  have hmap : (nablaMatrix k A x E').map E =
      ∑ j, (E (E' (x j)) • A j + ∑ i, (E' (x j) * E (x i)) • (A j).map (D i)) := by
    ext a b
    simp only [nablaMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chain_rule hx hD E (A j a b), Finset.mul_sum, add_comm, mul_comm (A j a b)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring)
  rw [hmap, nablaMatrix, nablaMatrix, Finset.mul_sum]
  simp only [Finset.sum_mul, smul_mul_smul_comm, smul_add, Finset.sum_add_distrib, add_assoc,
    mul_comm (E _) (E' _)]

theorem isConnection_of_commute (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    {A : Fin d → Matrix (Fin n) (Fin n) L}
    (h : ∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) :
    IsConnection (nablaMatrix k A x) := by
  refine ⟨nablaMatrix_add, nablaMatrix_smul, fun E E' => ?_⟩
  have hsymm : ∑ j, ∑ i, (E' (x j) * E (x i)) • ((A j).map (D i) + A i * A j) =
      ∑ j, ∑ i, (E (x j) * E' (x i)) • ((A j).map (D i) + A i * A j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h i j, mul_comm (E' _)]
  rw [sub_add_sub_comm, nablaMatrix_comp hx hD, nablaMatrix_comp hx hD, hsymm,
    add_sub_add_right_eq_sub]
  simp only [nablaMatrix, Derivation.commutator_apply, sub_smul, Finset.sum_sub_distrib]

theorem zeroModP_iterate_nabla (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    (h : ZeroCurvature k F g) (i : Fin d) (v : Fin n → L) (a : Fin n) :
    ZeroModP fun p => (nabla F g (D i))^[p] v a := by
  have hpow : ZeroModP fun p => nabla F g (⇑(D i))^[p] v a :=
    zeroModP_add (zeroModP_dual hx hD i (v a))
      (zeroModP_sum fun l => zeroModP_mul (zeroModP_dual hx hD i (g l)) ((F l *ᵥ v) a))
  exact zeroModP_congr (zeroModP_add (h (D i) v a) hpow) fun _ => sub_add_cancel _ _

section Extension

variable {M : Type} [Field M] [Algebra k M] [Algebra L M] {Z : Matrix (Fin n) (Fin n) M}

theorem isFundamental_of_map (N : Type) [Field N] [Algebra k N] [Algebra L N] [Algebra M N]
    [IsScalarTower k M N] [IsScalarTower L M N] [Algebra.IsAlgebraic M N]
    {A : Derivation k L L → Matrix (Fin n) (Fin n) L}
    (hZ : IsFundamental A (Z.map (algebraMap M N))) : IsFundamental A Z := by
  refine ⟨IsUnit.of_map (algebraMap M N) _ (by rw [RingHom.map_det]; exact hZ.1),
    fun E E' hE => ?_⟩
  obtain ⟨E'', hE''⟩ := exists_extension_field N E'
  have h := hZ.2 E E'' fun z => by
    rw [IsScalarTower.algebraMap_apply L M N, hE'', hE z, ← IsScalarTower.algebraMap_apply]
  refine Matrix.ext fun a b => (algebraMap M N).injective ?_
  simpa [Matrix.mul_apply, hE'', ← IsScalarTower.algebraMap_apply] using congrFun₂ h a b

omit [CharZero k] in
theorem nablaMatrix_map {E : Derivation k L L} {E' : Derivation k M M} (hE : Extends E E') :
    nablaMatrix k (fun l => (F l).map (algebraMap L M)) (fun l => algebraMap L M (g l)) E' =
      (nablaMatrix k F g E).map (algebraMap L M) := by
  ext a b
  simp only [nablaMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_sum, map_mul, hE _]

variable [IsScalarTower k L M] [FiniteDimensional L M]

theorem horizontal_inv_col (hx : IsTranscendenceBasis k x)
    (hZ : IsFundamental (nablaMatrix k F g) Z) (b : Fin n) :
    Horizontal k (fun l => (F l).map (algebraMap L M)) (fun l => algebraMap L M (g l))
      (Z⁻¹.col b) := by
  obtain ⟨D, hD⟩ := exists_dual hx
  choose D' hD' using fun i => exists_extension_field M (D i)
  have hx' : IsTranscendenceBasis k (algebraMap L M ∘ x) := hx.algebraMap_comp
  refine horizontal_of_dual hx' (hD.map (algebraMap L M) hD') fun i => ?_
  have h := mul_map_derivation (D' i) Z Z⁻¹
  rw [Z.mul_nonsing_inv hZ.1, one_map_derivation, hZ.2 (D i) (D' i) (hD' i), mul_assoc, ← mul_add,
    eq_comm, (Z.isUnit_iff_isUnit_det.2 hZ.1).mul_right_eq_zero] at h
  rw [nabla_col, nablaMatrix_map (E := D i) (hD' i), h]
  rfl

theorem isotrivial_of_finite (hx : IsTranscendenceBasis k x)
    (hZ : IsFundamental (nablaMatrix k F g) Z) : Isotrivial k F g := by
  have hspan : Submodule.span M (Set.range Z⁻¹.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact fun v => ⟨Z *ᵥ v, by simp [Z.nonsing_inv_mul hZ.1]⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 (horizontal_inv_col hx hZ))) hspan⟩

end Extension

theorem isotrivial_of_isAlgebraic {N : Type} [Field N] [Algebra k N] [Algebra L N]
    [IsScalarTower k L N] [Algebra.IsAlgebraic L N] {Z : Matrix (Fin n) (Fin n) N}
    (hx : IsTranscendenceBasis k x) (hZ : IsFundamental (nablaMatrix k F g) Z) :
    Isotrivial k F g := by
  obtain ⟨M, _, hM⟩ : ∃ M : IntermediateField L N, FiniteDimensional L M ∧ ∀ a b, Z a b ∈ M :=
    ⟨.adjoin L (Set.range fun c : Fin n × Fin n => Z c.1 c.2),
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z,
      fun a b => IntermediateField.subset_adjoin _ _ ⟨(a, b), rfl⟩⟩
  have : IsScalarTower k M N := .of_algebraMap_eq fun _ => rfl
  exact isotrivial_of_finite hx
    (isFundamental_of_map (Z := Matrix.of fun a b => (⟨Z a b, hM a b⟩ : M)) N hZ)

end Forms

open Forms

theorem CoordinateForm.inCoordinates (hG : CoordinateForm) : InCoordinates := by
  intro k L _ _ _ _ _ n d x D A hx hD hA hp
  obtain ⟨Z, hZ⟩ := hG k L (Fin n) d x D _ hx hD (isConnection_of_commute hx hD hA) fun i a b =>
    zeroModP_congr (hp i a b) fun p => by rw [nablaMatrix_dual hD, iterate_single]
  exact isotrivial_of_isAlgebraic hx hZ

theorem CoordinateForm.functionField (hG : CoordinateForm) : FunctionField := by
  intro k L _ _ _ _ _ n m F g hF
  obtain ⟨d, x, hx⟩ := exists_basis k L
  obtain ⟨D, hD⟩ := exists_dual hx
  refine ⟨fun hp => ?_, zeroCurvature_of_isotrivial hx⟩
  obtain ⟨Z, hZ⟩ := hG k L (Fin n) d x D _ hx hD (isConnection_of_isIntegrable hF) fun i a b =>
    zeroModP_congr (zeroModP_iterate_nabla hx hD hp i (Pi.single b 1) a) fun p => by
      rw [nabla_eq, iterate_single]
  exact isotrivial_of_isAlgebraic hx hZ

end GrothendieckKatz
