import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Orders

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Matrix GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes
variable {K A ι ι' κ : Type} [Field K] [Ring A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ κ × ι')

def lift : Matrix κ κ A →+* Matrix ι ι A :=
  (reindexRingEquiv A e.symm).toRingHom.comp ((blockDiagonalRingHom κ ι' A).comp (Pi.constRingHom _ _))

theorem lift_apply (a : Matrix κ κ A) (i j) : lift e a i j = if (e i).2 = (e j).2 then a (e i).1 (e j).1 else 0 := rfl

def widen : Entry A κ →+* Entry A ι := MonoidAlgebra.mapRingHom _ (lift e)

@[simp] theorem widen_term (a : Matrix κ κ A) (γ t) : widen e (term a γ t) = term (lift e a) γ t := by simp [widen, term]
@[simp] theorem widen_shift (t) : widen e (shift (Matrix κ κ A) _ t) = shift _ _ t := by simp [shift]

@[simp] def restrict (r : MatFun (Entry A ι)) : MatFun (Entry A κ) := fun _ _ _ _ m => r (m.map (widen e))

theorem widen_smul {α β : Type} (t) (m : Matrix α β (Entry A κ)) :
    (shift (Matrix κ κ A) Empty t • m).map (widen e) = shift (Matrix ι ι A) Empty t • m.map (widen e) := Matrix.ext (by simp)

theorem widen_merge (a) : (merge A (Equiv.prodPUnit κ).symm a).map (widen e) = merge A e a := by
  rw [merge, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _), merge]; congr 1
  refine Matrix.ext fun x y => (widen_term ..).trans (congrArg (term · _ _) ?_)
  ext; simp [lift_apply]; grind

section
variable {O O' : Subring (Entry A ι)} {Q Q' : Subring (Entry A κ)} {r : MatFun (Entry A ι)} {e} (l : Q ≤ O.comap (widen e)) (l' : Q' ≤ O'.comap (widen e))
include l l'

theorem isWeight_restrict_for_cost (h : IsComplexityMeasure O O' r) : IsComplexityMeasure Q Q' (restrict e r) where
  nonneg _ := h.nonneg _
  one := by simpa using h.one
  left f m H := by simp only [restrict, Matrix.map_mul]; exact h.left _ _ fun i j => l (H i j)
  right f m H := by simp only [restrict, Matrix.map_mul]; exact h.right _ _ fun i j => l' (H i j)
  tri a x b := by simpa [fromBlocks_map] using h.tri ..
  add a b := by simpa [fromBlocks_map] using h.add ..
  unit z H := by simpa [fromBlocks_map] using h.unit _ H
  smul t m := by simp only [restrict, widen_smul, h.smul]
  copies n H a z := by simpa [fromBlocks_map, blockDiagonal_map, widen_smul] using h.copies n H _ _

theorem isRank_restrict (h : IsRank O O' r) (H : Orders Q Q') : IsRank Q Q' (restrict e r) where
  orders := H
  nonneg _ := h.nonneg _
  one := by simpa using h.one
  left f m H := by simp only [restrict, Matrix.map_mul]; exact h.left _ _ fun i j => l (H i j)
  right f m H := by simp only [restrict, Matrix.map_mul]; exact h.right _ _ fun i j => l' (H i j)
  tri a x b := by simpa [fromBlocks_map] using h.tri ..
  add a b := by simpa [fromBlocks_map] using h.add ..
  smul t m := by simp only [restrict, widen_smul, h.smul]
end

variable {Φ : Coeffs K A} {v : AbsoluteValue K ℝ} {T : Letters ι} {S : Letters κ} {ε q b : ℝ}

theorem small_lift {a : Matrix κ κ A} (h : ∀ i j, Φ.Small v (a i j) b) (i j) : Φ.Small v (lift e a i j) b := by
  rw [lift_apply]; split_ifs; exacts [h _ _, small_nil]

theorem left_le : leftOrder κ Φ v ε ≤ (leftOrder ι Φ v ε).comap (widen e) := Subring.closure_le.2 <| by
  rintro _ ⟨a, t, h, rfl⟩; exact Subring.subset_closure (R := Entry A ι) ⟨_, t, small_lift e h, by simp⟩

theorem sized_le : sized κ Φ v b ≤ (sized ι Φ v b).comap (widen e).toAddMonoidHom := (AddSubgroup.closure_le _).2 <| by
  rintro _ ⟨a, t, h, rfl⟩; exact AddSubgroup.subset_closure (G := Entry A ι) ⟨_, t, small_lift e h, by simp⟩

variable {e} (H : ∀ p ∈ S, (lift e p.1, p.2) ∈ T)

include H in
theorem right_le : rightOrder Φ S q v ε ≤ (rightOrder Φ T q v ε).comap (widen e) := Subring.closure_le.2 <| by
  rintro _ (⟨a, t, h, rfl⟩ | ⟨p, h, rfl⟩) <;> rw [SetLike.mem_coe, Subring.mem_comap, widen_term]
  · convert scalar_mem (T := T) h
    ext i j; simp only [lift_apply, scalar_apply, diagonal_apply, ← e.injective.eq_iff (a := i), Prod.ext_iff]; grind
  · convert letter_mem (A := A) (H p h)
    ext; simp [lift_apply]

def restrictMatrixWeightDataCost {P : Type} [Fintype P] {v : P → AbsoluteValue K ℝ} (X : MatrixWeightDataCost Φ T q v) : MatrixWeightDataCost Φ S q v where
  cost := restrict e X.cost
  costAt p ε := restrict e (X.costAt p ε)
  weightCondition₅Cost := isWeight_restrict_for_cost (left_le e) (right_le H) X.weightCondition₅Cost
  isWeightAt p ε h := isWeight_restrict_for_cost (left_le e) (right_le H) (X.isWeightAt p ε h)
  product ε _ _ _ _ _ := X.product ε _
  compare p ε _ _ _ _ m b h b0 s := (X.compare p ε _ b h b0 fun i k => sized_le e (s i k)).trans_eq (congrArg (X.cost ·) (Matrix.ext (by simp)))

end Maass.HardSubspace₂.Volume
