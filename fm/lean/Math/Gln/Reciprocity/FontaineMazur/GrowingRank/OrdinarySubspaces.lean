import Gln.Reciprocity.FontaineMazur.GrowingRank.DirectSumsOfCopies

noncomputable section

open ValuedModule RankModule MetricLattice Matrix Module
open Fintype (card)

namespace FontaineMazurTheory.Format

variable {J ι κ K : Type} [Fintype J] [Fintype ι] [Fintype κ] [Field K] (M : RankModule K) (U U' : Submodule K (ι → K))

theorem exists_ker_eq : ∃ t : Matrix ι ι K, LinearMap.ker t.mulVecLin = U := by
  classical
  obtain ⟨C, h⟩ := U.exists_isCompl
  refine ⟨(C.projection U h.symm).toMatrix', ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix']
  simp

def ordinary : M.Sub ι := Sub.infKer ⊤ (exists_ker_eq U).choose

variable {M}

omit [Fintype κ] in
theorem dual_comp_onTuples (t : Matrix κ ι K) (x) (φ : Dual K M.Carrier) : φ ∘ t.onTuples M.Carrier x = t *ᵥ (φ ∘ x) := by
  ext; simp [onTuples_apply, mulVec, dotProduct]

omit [Fintype ι] in
theorem forall_dual_comp {x : ι → M.Carrier} : (∀ φ : Dual K M.Carrier, φ ∘ x = 0) ↔ x = 0 := by
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply]
  rw [forall_comm]
  exact forall_congr' fun _ => forall_dual_apply_eq_zero_iff K _

variable {U} in
theorem mem_ordinary {x} : x ∈ ordinary M U ↔ ∀ φ : Dual K M.Carrier, φ ∘ x ∈ U := by
  conv_rhs => rw [← (exists_ker_eq U).choose_spec]
  simp [ordinary, ← dual_comp_onTuples, forall_dual_comp]

@[simp] theorem ordinary_bot : ordinary M (⊥ : Submodule K (ι → K)) = ⊥ := by ext; simp [mem_ordinary, forall_dual_comp]

@[simp] theorem ordinary_top : ordinary M (⊤ : Submodule K (ι → K)) = ⊤ := by ext; simp [mem_ordinary]

theorem ordinary_inf : ordinary M (U ⊓ U') = ordinary M U ⊓ ordinary M U' := by ext; simp [mem_ordinary, forall_and]

theorem ordinary_mono : Monotone (ordinary (ι := ι) M) := .of_map_inf ordinary_inf

theorem ordinary_comap (t : Matrix ι κ K) : ordinary M (U.comap t.mulVecLin) = (ordinary M U).comap t := by
  ext; simp [mem_ordinary, dual_comp_onTuples]

theorem ordinary_ker (t : Matrix κ ι K) : ordinary M (LinearMap.ker t.mulVecLin) = Sub.infKer ⊤ t := by
  ext; simp [mem_ordinary, ← dual_comp_onTuples, forall_dual_comp]

theorem ordinary_range (t : Matrix ι κ K) : ordinary M (LinearMap.range t.mulVecLin) = Sub.map t ⊤ := by
  classical
  ext x
  simp only [mem_ordinary, Sub.mem_map, Sub.mem_top, true_and]
  refine ⟨fun h => ?_, by rintro ⟨y, rfl⟩ φ; exact ⟨_, (dual_comp_onTuples ..).symm⟩⟩
  obtain ⟨s, hs⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := s.exists_extend
  refine ⟨g.toMatrix'.onTuples _ x, sub_eq_zero.1 (forall_dual_comp.1 fun φ => ?_)⟩
  rw [map_comp_sub, dual_comp_onTuples, dual_comp_onTuples, LinearMap.toMatrix'_mulVec, sub_eq_zero]
  exact congr(($hs ⟨_, h φ⟩).1)

@[simp] theorem dim_ordinary : dim (ordinary M U) = finrank K U := by
  classical
  let f := U.subtype ∘ₗ (finBasis K U).equivFun.symm.toLinearMap
  have eq : f.toMatrix'.mulVecLin = f := toLin'_toMatrix' f
  have := dim_map_of_infKer_eq_bot (M := M) (A := ⊤) (t := f.toMatrix') (by
    rw [← ordinary_ker, eq, (LinearMap.ker_eq_bot (f := f)).2 (U.injective_subtype.comp (LinearEquiv.injective _)), ordinary_bot])
  rwa [← ordinary_range, eq, dim_top, Fintype.card_fin, LinearEquiv.range_comp, U.range_subtype] at this

theorem ordinary_sup : ordinary M (U ⊔ U') = ordinary M U ⊔ ordinary M U' := by
  refine (eq_of_le_of_dim_le (ordinary_mono.le_map_sup ..) ?_).symm
  have h := ValuedLattice.val_sup_add_val_inf (ordinary M U) (ordinary M U')
  have h' := congrArg (Nat.cast (R := ℝ)) (U.finrank_sup_add_finrank_inf_eq U')
  simp only [val_eq_dim, ← ordinary_inf, dim_ordinary, Nat.cast_add] at h h' ⊢
  linarith

theorem app_ordinary (φ : M.Hom M) : φ.app (ordinary M U) = ordinary M U := by simp [ordinary, φ.app_infKer]

def copies {R : Type} [CommRing R] (e : J × ι ≃ κ) (N : Submodule R (ι → R)) : Submodule R (κ → R) :=
  ⨅ j, N.comap (.funLeft R R fun i => e (j, i))

omit [Fintype J] [Fintype ι] [Fintype κ] in
@[simp] theorem mem_copies {R : Type} [CommRing R] {e : J × ι ≃ κ} {N : Submodule R (ι → R)} {x} :
    x ∈ copies e N ↔ ∀ j, (fun i => x (e (j, i))) ∈ N := Submodule.mem_iInf _

theorem ordinary_copies (e : J × ι ≃ κ) : ordinary M (copies e U) = tile e fun _ => ordinary M U := by
  ext
  simp only [mem_ordinary, mem_copies, mem_tile]
  exact forall_comm

end FontaineMazurTheory.Format
