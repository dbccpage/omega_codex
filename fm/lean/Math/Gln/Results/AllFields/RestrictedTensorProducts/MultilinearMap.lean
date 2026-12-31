import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open Filter Module Function
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
namespace Multi

section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem eqv_lift {b : O → End ℂ Y} {a : O → End ℂ X} {f : Y →ₗ[ℂ] X} (hf : IsEquivariant₂ b a f) (α : FreeAlgebra ℂ O) :
    ∀ v, f (FreeAlgebra.lift ℂ b α v) = FreeAlgebra.lift ℂ a α (f v) := by
  induction α with
  | grade0 r => intro v; rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  | grade1 o => intro v; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact hf o v
  | mul p q hp hq => intro v; rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, hq]
  | add p q hp hq => intro v; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]

theorem commute_lift {a : O → End ℂ X} {c : End ℂ X} (h : ∀ o, Commute c (a o)) (α : FreeAlgebra ℂ O) :
    Commute c (FreeAlgebra.lift ℂ a α) :=
  LinearMap.ext (eqv_lift (b := a) (a := a) (f := c) (fun o y => LinearMap.congr_fun (h o).eq y) α)

theorem generates {b : O → End ℂ Y} (hb : Simple b) {e : Y} (he : e ≠ 0) (y : Y) :
    ∃ α : FreeAlgebra ℂ O, FreeAlgebra.lift ℂ b α e = y := by
  let L : FreeAlgebra ℂ O →ₗ[ℂ] Y := LinearMap.applyₗ e ∘ₗ (FreeAlgebra.lift ℂ b).toLinearMap
  have hL : ∀ α, L α = FreeAlgebra.lift ℂ b α e := fun _ => rfl
  rcases hb.2 (LinearMap.range L) (by
    rintro o _ ⟨α, rfl⟩
    exact ⟨FreeAlgebra.ι ℂ o * α, by rw [hL, hL, map_mul, Module.End.mul_apply, FreeAlgebra.lift_ι_apply]⟩) with h | h
  · have h1 : e ∈ LinearMap.range L := ⟨1, by rw [hL, map_one]; rfl⟩
    rw [h] at h1
    exact absurd ((Submodule.mem_bot ℂ).1 h1) he
  · have h1 : y ∈ LinearMap.range L := by rw [h]; trivial
    exact h1
end

section
variable {ι M : Type} {Y : ι → Type} [Monoid M] (T : ∀ i, Y i → M) (hT : ∀ i j, i ≠ j → ∀ u v, Commute (T i u) (T j v))

def P (S : Finset ι) (y : ∀ i, Y i) : M := S.noncommProd (fun i => T i (y i)) fun i _ j _ h => hT i j h _ _

theorem P_update {S : Finset ι} {i : ι} (hi : i ∉ S) (y : ∀ i, Y i) (v : Y i) : P T hT S (update y i v) = P T hT S y :=
  Finset.noncommProd_congr rfl (fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]) _

theorem P_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (y : ∀ i, Y i) : P T hT (insert i S) y = P T hT S y * T i (y i) :=
  Finset.noncommProd_insert_of_notMem' _ _ _ _ hi
end
end Multi
open Multi

theorem build : Build := by
  intro ι X O Y _ _ _ _ a b e ha hb x hx hf
  choose f₀ hf₀ hfe using hf
  have he : ∀ i, e i ≠ 0 := fun i h => hx (by rw [← hfe i, h, map_zero])
  choose α hα using fun i (y : Y i) => generates (hb i).1 (he i) y
  let T : ∀ i, Y i → End ℂ X := fun i y => FreeAlgebra.lift ℂ (a i) (α i y)
  have haT : ∀ i j, i ≠ j → ∀ o v, Commute (a i o) (T j v) := fun i j h o v => commute_lift (ha.1 i j h o) _
  have hT : ∀ i j, i ≠ j → ∀ u v, Commute (T i u) (T j v) := fun i j h u v =>
    commute_lift (fun o => (haT j i h.symm o u).symm) _
  have hTx : ∀ i v, T i v x = f₀ i v := fun i v => by
    have h := eqv_lift (hf₀ i) (α i v) (e i)
    rw [hα, hfe] at h
    exact h.symm
  let m : (∀ i, Y i) → X := fun y => if h : {j | y j ≠ e j}.Finite then P T hT h.toFinset y x else 0
  have hpos : ∀ y (h : {j | y j ≠ e j}.Finite), m y = P T hT h.toFinset y x := fun y h => dif_pos h
  have hneg : ∀ y, ¬ {j | y j ≠ e j}.Finite → m y = 0 := fun y h => dif_neg h
  have main : ∀ y i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ ∀ v, m (update y i v) = f v := by
    intro y i
    by_cases h : {j | j ≠ i ∧ y j ≠ e j}.Finite
    · have hi : i ∉ h.toFinset := by simp
      have hc : ∀ o, Commute (a i o) (P T hT h.toFinset y) := fun o =>
        Finset.noncommProd_commute _ _ _ _ fun j hj => haT i j (ne_of_mem_of_not_mem hj hi).symm o _
      refine ⟨P T hT h.toFinset y ∘ₗ f₀ i, fun o v => ?_, fun v => ?_⟩
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, hf₀ i o v]
        exact (LinearMap.congr_fun (hc o).eq _).symm
      · have hv : {j | update y i v j ≠ e j}.Finite := (h.insert i).subset fun j hj => by
          by_cases hji : j = i
          · exact Or.inl hji
          · refine Or.inr ⟨hji, ?_⟩
            have hj' : update y i v j ≠ e j := hj
            rwa [update_of_ne hji] at hj'
        rw [hpos _ hv, LinearMap.comp_apply]
        by_cases hve : v = e i
        · have hS : hv.toFinset = h.toFinset := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hve]
            · simp [hji]
          rw [hS, P_update T hT hi, hve, hfe]
        · have hS : hv.toFinset = insert i h.toFinset := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hve]
            · simp [hji]
          rw [hS, P_insert T hT hi, P_update T hT hi, update_self, Module.End.mul_apply, hTx]
    · refine ⟨0, fun o v => by simp, fun v => hneg _ fun hv => h (hv.subset fun j hj => ?_)⟩
      show update y i v j ≠ e j
      rw [update_of_ne hj.1]
      exact hj.2
  refine ⟨MultilinearMap.mk' m (fun y i u v => ?_) (fun y i c v => ?_), ?_, fun y i o => ?_⟩
  · obtain ⟨f, -, h⟩ := main y i
    rw [h, h, h, map_add]
  · obtain ⟨f, -, h⟩ := main y i
    rw [h, h, map_smul]
  · have h : {j | e j ≠ e j}.Finite := by simp
    have hS : h.toFinset = ∅ := by ext j; simp
    show m e = x
    rw [hpos e h, hS]
    rfl
  · obtain ⟨f, hf, h⟩ := main y i
    show m (update y i (b i o (y i))) = a i o (m y)
    rw [h, hf, ← h, update_eq_self]

end MainClauses.ArithmeticGeometry.FlathDecomposition
