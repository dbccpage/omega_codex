import Gln.GaussianModel.Varieties.Descent.Defs
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Varieties.CycleClasses.Reindex
import Gln.GaussianModel.Varieties.CycleClasses.OperationLaws

namespace GaussianVarieties.Germs
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {S : Blocks} {γ : Germs F R}
  {X : Variety Qbar} [e : Embedded X S] {x : Λ X γ}

theorem rational_le {A : Submodule ℝ (Λ X γ)}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (W : Problem S F α), ∀ a ≥ S.room, γ.RegularFrom a W → γ.IsCycle W → γ.cl X W ∈ A) : γ.rational X ≤ A := by
  classical
  exact Submodule.span_le.2 fun _ ⟨α, _, W, c, k, q⟩ => let ⟨a, r⟩ := k.exists_nat
    q ▸ h α W (max a S.room) (by simp) ⟨c, fun _ l => r _ fun k => (l k).trans' (by simp)⟩ k

theorem mem_rational_sat (h : x ∈ γ.rational X) : Λ.cast γ γ.sat x ∈ γ.sat.rational X :=
  rational_le (A := (γ.sat.rational X).comap (Λ.cast γ γ.sat).toLinearMap)
    (fun _ _ _ _ _ _ r k => (congrArg (· ∈ γ.sat.rational X) (k.cl_map X γ.toSat)).mp (((γ.toSat.isCycle_map _).2 k).mem_rational X (r.1.image _))) h

variable (X) in
theorem rational_of_var (h : γ.rational (S.var Qbar) = ⊤) : γ.rational X = ⊤ := eq_top_iff.2 fun x _ => by
  have := rational_le (A := (γ.rational X).comap (Λ.pull ((S.embedded Qbar).transport e)).toLinearMap) (fun _ _ _ W _ _ r k => by
    simpa [← k.cl_reindex (isMap_transport X (S.var Qbar)), reindex_refl] using k.mem_rational X r.1) (h.ge (Submodule.mem_top (x := Λ.pull (e.transport (S.embedded Qbar)) x)))
  simpa [e.transport_comp] using this

variable (γ X) in
theorem one_mem_rational : 1 ∈ γ.rational X :=
  (cutsOut_empty X γ).cl_eq (limCl_top X γ) ▸ IsCycle.mem_rational X (cutsOut_empty X γ).isCycle (by simp)

variable (γ X) in
theorem rational_of_isEmpty [IsEmpty S.ι] : γ.rational X = ⊤ := eq_top_iff.2 fun x _ => by
  have : ((Map.id X).pair (.id X)).comp (X.fst X) = Map.id _ := Embedded.prod.hom_ext (isEmptyElim ·.1) isEmptyElim
  rw [← Λ.app_Δ x, show Λ.Δ X γ = Λ.box (Λ.pull ((Map.id X).pair (.id X)) (Λ.Δ X γ)) 1 by simp [Λ.box_def, this], Λ.app_box]
  exact Submodule.smul_mem _ _ (γ.one_mem_rational X)

end GaussianVarieties.Germs
