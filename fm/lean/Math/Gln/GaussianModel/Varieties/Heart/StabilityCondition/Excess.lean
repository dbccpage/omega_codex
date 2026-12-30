import Gln.GaussianModel.Varieties.Heart.StabilityCondition.GradedRightModule

namespace GaussianVarieties.Heart
open GaussianCohomology Submodule Marked
variable {R V V' ι : Type} [Ring R] [Norm R] [Neumann R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {A A' B B' : Submodule R V} {g : V →ₗ[R] V'}

theorem exc_pi_univ_eq_sum [Fintype ι] (A B : ι → Submodule R V) [∀ i, FinDim R (A i)] : exc (pi .univ A) (pi .univ B) = ∑ i, exc (A i) (B i) := by
  rw [exc, show pi .univ A ⊓ pi .univ B = pi .univ fun i => A i ⊓ B i by ext; simp [forall_and], rdim_submodule_pi_eq_sum, rdim_submodule_pi_eq_sum, ← Finset.sum_sub_distrib]; rfl

instance finDim_sup (s : Finset ι) (A : ι → Submodule R V) [∀ i, FinDim R (A i)] : FinDim R ↥(s.sup A) :=
  s.sup_induction (p := fun A : Submodule R V => FinDim R A) inferInstance (fun _ _ _ _ => inferInstance) fun _ _ => inferInstance

instance finDim_iSup [Fintype ι] (A : ι → Submodule R V) [∀ i, FinDim R (A i)] : FinDim R ↥(⨆ i, A i) := Finset.sup_univ_eq_iSup A ▸ inferInstance

variable [FinDim R A]

@[simp] theorem excess_bot_eq_realDim : exc A ⊥ = rdim R A := by simp [excess_of_ge₃ bot_le]

theorem exc_sup_le₂ [FinDim R A'] : exc (A ⊔ A') B ≤ exc A B + exc A' B := by
  rw [excess_eq_realDim_map_mkQ, excess_eq_realDim_map_mkQ, excess_eq_realDim_map_mkQ, Submodule.map_sup, ← realModuleDim_sup_add_inf]; simp

theorem exc_iSup_le₂ [Fintype ι] (A : ι → Submodule R V) [∀ i, FinDim R (A i)] : exc (⨆ i, A i) B ≤ ∑ i, exc (A i) B := by
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [excess_eq_zero_of_le₂]
  | cons _ _ _ h => grw [Finset.sup_cons, Finset.sum_cons, exc_sup_le₂, h]

theorem exc_eq_exc_add_exc_sup (h : A' ≤ A) : exc A B = exc A' B + exc A (B ⊔ A') := by
  have := finDim_of_le h
  have e := excess_inf₃ (A := A) (B := B ⊔ A') (B' := B)
  rw [inf_of_le_right le_sup_left] at e
  rw [e, add_comm, excess_eq_realDim_map_mkQ, excess_eq_realDim_map_mkQ (A := A'), le_antisymm (b := A'.map B.mkQ) ((map_mono inf_le_right).trans (by simp [Submodule.map_sup])) (map_mono (le_inf h le_sup_right))]

theorem excess_eq_add_excess_inf (h : B ≤ B') : exc A B = exc A B' + exc (A ⊓ B') B := by rw [← excess_inf₃, inf_of_le_right h]

theorem excess_homology {D} (a : A' ≤ A ⊓ g.ker) (b : B ≤ comap g D) : exc A B - exc (A.map g) D - exc A' B = exc (A ⊓ D.comap g) (B ⊔ A') := by
  rw [excess_eq_add_excess_inf b, excess_map_eq_excess_comap, exc_eq_exc_add_exc_sup (A := A ⊓ _) (a.trans (inf_le_inf_left _ (LinearMap.ker_le_comap g)))]; ring

theorem le_of_exc_nonpos₂ [Module.Projective R V] [Module.Finite R B] (h : exc A B ≤ 0) : A ≤ B := by
  rw [excess_eq_realDim_map_mkQ, ← moduleDim_eq_zero_iff_realDim_nonpos] at h
  simpa using map_le_iff_le_comap.1 (eq_bot_of_null h).le

end GaussianVarieties.Heart
