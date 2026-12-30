import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HomologyLengths

namespace FormsAsCovers.Summit.Products.Rough

open GaussianFoundations.Laurent Finset

variable {K V W ι : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (A B C : Submodule Kᵐᵒᵖ V)

noncomputable def subspaceDist : ℝ := ex A B + ex B A

theorem subspaceDist_nonneg : 0 ≤ subspaceDist A B := add_nonneg (ex_nonneg ..) (ex_nonneg ..)

theorem subspaceDist_comm : subspaceDist A B = subspaceDist B A := add_comm ..

variable [Finite' K V]

theorem subspaceDist_triangle : subspaceDist A C ≤ subspaceDist A B + subspaceDist B C := by unfold subspaceDist; linarith only [ex_triangle A B C, ex_triangle C B A]

theorem abs_length_sub_le_subspaceDist : |dm A - dm B| ≤ subspaceDist A B := by
  unfold subspaceDist; exact abs_le.2 ⟨by linarith only [ex_triangle B A ⊥, ex_nonneg A B], by linarith only [ex_triangle A B ⊥, ex_nonneg B A]⟩

theorem subspaceDist_map_le (f : V →ₗ[Kᵐᵒᵖ] W) : subspaceDist (A.map f) (B.map f) ≤ subspaceDist A B := add_le_add (ex_map_le ..) (ex_map_le ..)

theorem subspaceDist_comap_le (f : W →ₗ[Kᵐᵒᵖ] V) : subspaceDist (A.comap f) (B.comap f) ≤ subspaceDist A B := add_le_add (ex_comap_le ..) (ex_comap_le ..)

theorem subspaceDist_iSup_le [Fintype ι] (A B : ι → Submodule Kᵐᵒᵖ V) : subspaceDist (⨆ i, A i) (⨆ i, B i) ≤ ∑ i, subspaceDist (A i) (B i) :=
  have h (A B : ι → Submodule Kᵐᵒᵖ V) := (ex_iSup_le A _).trans (sum_le_sum fun i _ => ex_mono le_rfl (le_iSup B i))
  (add_le_add (h A B) (h B A)).trans sum_add_distrib.ge

theorem subspaceDist_sup_le (D) : subspaceDist (A ⊔ B) (C ⊔ D) ≤ subspaceDist A C + subspaceDist B D := by simpa [iSup_bool_eq] using subspaceDist_iSup_le (cond · A B) (cond · C D)

end FormsAsCovers.Summit.Products.Rough
