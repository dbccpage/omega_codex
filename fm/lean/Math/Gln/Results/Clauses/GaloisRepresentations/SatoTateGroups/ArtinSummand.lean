import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.FieldTheory.Galois.Infinite

set_option autoImplicit false

noncomputable section

open NumberField Matrix Function FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Artin

theorem exists_regular (Δ : Type) [Group Δ] [Finite Δ] : ∃ (m : ℕ) (a : Δ →* U m), ∀ g, a g = 1 → g = 1 := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Δ
  let p : Δ →* Equiv.Perm (Fin m) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Δ Δ)
  refine ⟨m, ((permMatrixHom (R := ℂ)).comp p).codRestrict (unitaryGroup (Fin m) ℂ) fun g => ?_, fun g h => ?_⟩
  · rw [mem_unitaryGroup_iff]
    show (p g)⁻¹.permMatrix ℂ * ((p g)⁻¹.permMatrix ℂ)ᴴ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  · have h₁ : (p g)⁻¹.permMatrix ℂ = 1 := congrArg Subtype.val h
    have h₂ : (p g)⁻¹ = 1 := Equiv.ext fun i => by
      have := congrFun (permMatrix_mulVec (σ := (p g)⁻¹) (v := fun j : Fin m => (j.val : ℂ))) i
      rw [h₁, one_mulVec] at this
      exact Fin.ext (Nat.cast_injective (R := ℂ) this).symm
    have h₃ : MulAction.toPermHom Δ Δ g = 1 := e.permCongrHom.injective ((inv_eq_one.1 h₂).trans (map_one _).symm)
    exact (mul_one g).symm.trans (Equiv.congr_fun h₃ 1)

theorem norm_root {m : ℕ} (u : U m) : ∀ z ∈ u.val.charpoly.roots, ‖z‖ = 1 := fun z h => by
  open scoped Matrix.Norms.L2Operator in
  exact spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) u.2 (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots h))

variable {E E' : Type} [Field E] [Field E'] {n m : ℕ}

theorem sum_one : sum (1 : Matrix (Fin n) (Fin n) E) (1 : Matrix (Fin m) (Fin m) E) = 1 := by
  rw [sum, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem sum_mul (M M' : Matrix (Fin n) (Fin n) E) (N N' : Matrix (Fin m) (Fin m) E) : sum (M * M') (N * N') = sum M N * sum M' N' := by
  simp only [sum, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem sum_map (f : E → E') (h : f 0 = 0) (M : Matrix (Fin n) (Fin n) E) (N : Matrix (Fin m) (Fin m) E) : (sum M N).map f = sum (M.map f) (N.map f) := by
  rw [sum, sum, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h]

theorem roots_sum (M : Matrix (Fin n) (Fin n) E) (N : Matrix (Fin m) (Fin m) E) : (sum M N).charpoly.roots = M.charpoly.roots + N.charpoly.roots := by
  rw [sum, charpoly_reindex, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul (M.charpoly_monic.mul N.charpoly_monic).ne_zero]

theorem exists_sum {G : Type} [Group G] (R : G →* GL (Fin n) E) (S : G →* GL (Fin m) E) : ∃ T : G →* GL (Fin (n + m)) E, ∀ g, (T g).val = sum (R g).val (S g).val :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => sum (R g).val (S g).val, by simp only [map_one, Units.val_one, sum_one]⟩,
    fun g h => by simp only [map_mul, Units.val_mul, sum_mul]⟩, fun _ => rfl⟩

theorem geometric_sum {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {R : AdicGaloisHom k ℓ n} {S : AdicGaloisHom k ℓ m} {T : AdicGaloisHom k ℓ (n + m)}
    (h : ∀ g, (T g).val = sum (R g).val (S g).val) (r : IsGeometric R) (s : IsGeometric S) : IsGeometric T := by
  refine FunctorialOperations.Galois.geometric_of_coefficient fun a b => ?_
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [h, sum, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨n, R, entryLinearMap _ _ a b, r, fun _ => rfl⟩
  · exact ⟨n, R, 0, r, fun _ => rfl⟩
  · exact ⟨n, R, 0, r, fun _ => rfl⟩
  · exact ⟨m, S, entryLinearMap _ _ a b, s, fun _ => rfl⟩

theorem exists_field {k : Type} [Field k] [CharZero k] (V : Subgroup Gal(AlgebraicClosure k/k)) (nor : V.Normal) (op : IsOpen (V : Set Gal(AlgebraicClosure k/k))) :
    ∃ K : IntermediateField k (AlgebraicClosure k), (FiniteDimensional k K ∧ IsGalois k K) ∧ K.fixingSubgroup = V := by
  have e : (IntermediateField.fixedField V).fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen op⟩
  refine ⟨_, (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).1 ?_, e⟩
  rw [e]
  exact ⟨op, nor⟩

end Artin

open Artin in
theorem s_artin : St_artin := by
  intro k _ n ℓ _ σ R geo V nor op
  obtain ⟨K, ⟨fin, gal⟩, e⟩ := exists_field V nor op
  obtain ⟨m, a, inj⟩ := exists_regular Gal(K/k)
  let b : Gal(K/k) →* GL (Fin m) (PadicAlgCl ℓ) :=
    (σ.symm.toRingHom.mapMatrix.toMonoidHom.comp ((unitaryGroup (Fin m) ℂ).subtype.comp a)).toHomUnits
  obtain ⟨c₁, c₂, c₃⟩ := (geometric_iff _).1 (geometric_artin K b)
  obtain ⟨T, t⟩ := exists_sum R (b.comp (AlgEquiv.restrictNormalHom K))
  have val (g) : (T g).val.map σ = sum ((R g).val.map σ) (a (AlgEquiv.restrictNormalHom K g)).val := by
    rw [t, sum_map _ (map_zero σ)]
    exact congrArg _ (Matrix.ext fun _ _ => σ.apply_symm_apply _)
  refine ⟨m, ⟨a.comp (AlgEquiv.restrictNormalHom K), (continuous_of_discreteTopology (f := a)).comp (InfiniteGalois.restrictNormalHom_continuous K)⟩, T,
    fun g => ?_, geometric_sum t geo ⟨c₁, c₂, c₃⟩, val, fun g => ?_⟩
  · rw [← e, ← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
    exact ⟨inj _, fun h => (congrArg a h).trans (map_one a)⟩
  · rw [phases, phases, ← charpoly_map, ← charpoly_map]
    refine (congrArg (fun M : Matrix _ _ ℂ => M.charpoly.roots.map fun α : ℂ => α / ‖α‖) (val g)).trans ?_
    rw [roots_sum, Multiset.map_add]
    refine congrArg _ ((Multiset.map_congr rfl fun z h => ?_).trans (Multiset.map_id' _))
    rw [norm_root _ z h, Complex.ofReal_one, div_one]

end MainClauses.ArithmeticGeometry.Name
