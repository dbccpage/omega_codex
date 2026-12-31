import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Topology Filter

noncomputable section
namespace SectionsAndComplements.Close.Gq.GrothendieckMonodromyTheorem
open FunctorialLifts

theorem locallyConstant {F K : Type} [Field F] [Field K] [Algebra F K] [Module.Finite F K] (t : Emb F K) : IsLocallyConstant fun g : Γ F => act g⁻¹ t := by
  have : FiniteDimensional F t.fieldRange := t.toLinearMap.finiteDimensional_range
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have c : Continuous fun g : Γ F => a * g⁻¹ := by fun_prop
  refine mem_of_superset ((t.fieldRange.fixingSubgroup_isOpen.preimage c).mem_nhds (by simp)) fun g h => AlgHom.ext fun y => ?_
  exact a.eq_symm_apply.2 (h ⟨t y, y, rfl⟩)

variable (R : Type) [Field R] (F : Type) [Field F] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)

def standard : LGroup R F E n →* Module.End R (∀ i, Emb F (E i) → Fin (n i) → R) where
  toFun a := ⟨⟨fun m i t => (a.left i t).val *ᵥ m i (act a.right⁻¹ t), fun _ _ => funext₂ fun _ _ => mulVec_add ..⟩, fun c m => funext₂ fun i t => mulVec_smul _ c (m i (act a.right⁻¹ t))⟩
  map_one' := LinearMap.ext fun _ => funext₂ fun _ _ => one_mulVec _
  map_mul' a b := LinearMap.ext fun _ => funext₂ fun i t => (mulVec_mulVec _ (a.left i t).val (b.left i (act a.right⁻¹ t)).val).symm

theorem exists_blocks [∀ i, Module.Finite F (E i)] [TopologicalSpace R] [IsTopologicalRing R] :
    ∃ (d : ℕ) (S : LGroup R F E n →* GL (Fin d) R) (P : ∀ i, Emb F (E i) → Matrix (Fin (n i)) (Fin d) R) (Q : ∀ i, Emb F (E i) → Matrix (Fin d) (Fin (n i)) R),
      (∀ i t, P i t * Q i t = 1) ∧ (∀ a i t, P i t * (S a).val = (a.left i t).val * P i (act a.right⁻¹ t) ∧ (S a).val * Q i (act a.right⁻¹ t) = Q i t * (a.left i t).val) ∧
      ∀ ρ : Admissible R F E n, (Continuous fun g => (ρ.1 g).left) → Continuous (S.comp ρ.1) := by
  classical
  let M := ∀ i, Emb F (E i) → Fin (n i) → R
  let b := Module.finBasis R M
  let c (i) := Pi.basisFun R (Fin (n i))
  let S := ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (standard R F E n)).toHomUnits
  have val (a) : (S a).val = (standard R F E n a).toMatrix b b := rfl
  have mat (i) (A : Matrix (Fin (n i)) (Fin (n i)) R) : A = A.toLin'.toMatrix (c i) (c i) := (LinearMap.toMatrix'_toLin' A).symm
  let p (i t) : M →ₗ[R] Fin (n i) → R := LinearMap.proj (φ := fun _ => Fin (n i) → R) t ∘ₗ LinearMap.proj i
  let q (i t) : (Fin (n i) → R) →ₗ[R] M := LinearMap.single R _ i ∘ₗ LinearMap.single R (fun _ => Fin (n i) → R) t
  refine ⟨_, S, fun i t => (p i t).toMatrix b (c i), fun i t => (q i t).toMatrix (c i) b, fun i t => ?_, fun a i t => ⟨?_, ?_⟩, fun ρ cont => ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (c i)]
    exact congrArg _ (LinearMap.ext fun m => by simp [p, q, M])
  · rw [val, mat i (a.left i t).val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    rfl
  · rw [val, mat i (a.left i t).val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    refine congrArg _ (LinearMap.ext fun m => funext₂ fun j u => ?_)
    show (a.left j u).val *ᵥ q i (act a.right⁻¹ t) m j (act a.right⁻¹ u) = q i t ((a.left i t).val *ᵥ m) j u
    obtain rfl | h := eq_or_ne j i
    · obtain rfl | h := eq_or_ne u t
      · simp [q, M]
      · have : act a.right⁻¹ u ≠ act a.right⁻¹ t := fun e => h (AlgHom.ext fun y => a.right⁻¹.injective (AlgHom.congr_fun e y))
        simp [q, M, h, this]
    · simp [q, M, h]
  have h : Continuous fun g => (S (ρ.1 g)).val := continuous_matrix fun k l => by
    simp only [val, LinearMap.toMatrix_apply]
    refine (IsModuleTopology.continuous_of_linearMap (b.coord k)).comp (continuous_pi fun i => continuous_pi fun t => Continuous.matrix_mulVec (B := fun g => b l i (act (ρ.1 g).right⁻¹ t))
      (Units.continuous_val.comp ((continuous_apply t).comp ((continuous_apply i).comp cont))) ?_)
    simp only [ρ.2]
    exact ((locallyConstant t).comp (b l i)).continuous
  exact Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun g => congrArg Units.val (map_inv (S.comp ρ.1) g)⟩

end SectionsAndComplements.Close.Gq.GrothendieckMonodromyTheorem
