import Gln.GaussianModel.Varieties.Descent.Ultrapower.Invariance
import Gln.GaussianModel.Varieties.Descent.Ultrapower.OmegaRemoval
import Gln.GaussianModel.Varieties.Descent.Ultrapower.TestTransfer
import Gln.GaussianModel.Varieties.CycleClasses.Negligible
import Gln.GaussianModel.Varieties.Relation.BoundedGeneration

namespace GaussianVarieties.Germs
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Return

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {S : Blocks} {γ : Germs F R}
  {X : Variety Qbar} [Embedded X S] {x : Λ X γ}

theorem mem_rational_of_sat [IsHard (lin F)] [γ.HasSections] (h : Λ.cast γ γ.sat x ∈ γ.sat.rational X) : x ∈ γ.rational X := by
  let A := (γ.rational X).map (Λ.cast γ γ.sat).toLinearMap
  suffices γ.sat.rational X ≤ A from (Λ.cast γ γ.sat).injective.mem_set_image.1 (this h)
  have mem {α : Type} [Fintype α] {W : Problem S F α} {a} (r : γ.RegularFrom a W) : γ.sat.cl X (W.map γ.toSat.emb) ∈ A :=
    have k : γ.IsCycle W := eventually_atTop.2 ⟨_, r.2⟩; ⟨_, k.mem_rational X r.1, (k.cl_map X γ.toSat).symm⟩
  have closed (a : ℕ) : A ≤ A.comap (.mulLeft ℝ (ray X γ.sat (-a))) := Submodule.map_le_iff_le_comap.2 <| rational_le fun α _ _ W b l r k => by
    convert mem (cl_shift X r l a).1 using 0
    rw [shift_map, (cl_shift X (regular_map γ.toSat r) l a).2, k.cl_map X γ.toSat]; rfl
  have one := And.intro (γ.sat.regular_empty S (α := Unit)) (mem (γ.regular_empty S (α := Unit)))
  rw [Problem.map, Set.image_empty] at one
  refine rational_le fun α _ _ W a₀ _ r k => ?_
  choose φ sides using fun b => exists_hom γ (tendsto_side (hyperfilter ℕ) b)
  obtain ⟨a, null, ha, gen, gen'⟩ := ((negligible (c := fun p : Bool => if p then 1 else -1) (fun p => regular_map (φ p) r) (by simp [k.cl_map (S.var Qbar)])).and_eventually
    ((eventually_ge_atTop S.room).and (r.generated.and (eventually_all.2 fun p => (regular_map (φ p) r).generated)))).exists
  obtain ⟨l, null, gen, gen'⟩ := (null.and_eventually (gen.and (eventually_all.2 gen'))).exists
  obtain ⟨g, null, hg, gen, gen'⟩ := (null.and_eventually ((eventually_ge_atTop (a₀ + 2 * S.room)).and (gen.and (eventually_all.2 gen')))).exists
  refine remove_block closed one r (a := a + a) (l := l) (by omega) hg fun d δ e m N pos W₁ s => remove closed one s.1 (by omega) le_rfl fun _ d' N₂ pos₂ W₂ s₂ =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun ℓ z => ?_
  obtain ⟨μ, t, val⟩ := exists_whole_test ℓ (2 * S.room)
  rw [val (s₂.1.mono (by omega))]
  exact smoothed_eq_zero sides t (fun W r => (val (regular_map _ r)).symm.trans ((A.mem_dualAnnihilator ℓ).1 z _ (mem r))) d' r (by simp) (by simp; omega) (by grind)
    (null d δ e m) (gen d δ e m) (gen' · d δ e m) s pos s₂ pos₂

end GaussianVarieties.Germs
