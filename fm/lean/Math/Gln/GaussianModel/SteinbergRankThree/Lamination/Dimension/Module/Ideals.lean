import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.AlmostInclusion

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms MulOpposite Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {I J : Submodule (Bop K)ᵐᵒᵖ (Bop K)} {a : Bop K} {X Y : K.Sub Unit}

theorem opSpan_le_iff : opSpan I ≤ X ↔ ∀ a ∈ I, (Bop.val a).range ≤ X := iSup₂_le_iff

theorem le_opSpan (h : a ∈ I) : (Bop.val a).range ≤ opSpan I := opSpan_le_iff.1 le_rfl a h

theorem opSpan_eq (I : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : opSpan I = colSpan (I.map (LinearMap.pi fun _ : Unit => .id)) :=
  eq_of_forall_ge_iff fun X => by simp [opSpan_le_iff, colSpan_le_iff]

theorem le_opSpan_iff : (Bop.val a).range ≤ opSpan I ↔ ∀ᶠ b in denominators K, op b • a ∈ I := by
  rw [opSpan_eq, ← column_unit fun _ => a, le_colSpan_iff]; simp [funext_iff]

theorem le_of_ranges (h : ∀ a, (Bop.val a).range ≤ X → (Bop.val a).range ≤ Y) : X ≤ Y := le_of_columns fun v => column_unit v ▸ h _

theorem eq_of_ranges (h : ∀ a, (Bop.val a).range ≤ X ↔ (Bop.val a).range ≤ Y) : X = Y :=
  (le_of_ranges fun a => (h a).1).antisymm (le_of_ranges fun a => (h a).2)

theorem opSpan_le_opSpan : opSpan I ≤ opSpan J ↔ Almost I J := by simp only [opSpan_le_iff, le_opSpan_iff, almost_iff_eventually]

@[gcongr] theorem opSpan_mono (h : I ≤ J) : opSpan I ≤ opSpan J := opSpan_le_opSpan.2 (.of_le h)

@[simp] theorem opSpan_bot : opSpan (K := K) ⊥ = ⊥ := by simp [opSpan_eq]

@[simp] theorem opSpan_top : opSpan (K := K) ⊤ = ⊤ := top_unique (le_of_ranges fun _ _ => le_opSpan trivial)

@[simp] theorem opSpan_span (a : Bop K) : opSpan (Submodule.span (Bop K)ᵐᵒᵖ {a}) = (Bop.val a).range := by
  refine le_antisymm ?_ (le_opSpan (Submodule.mem_span_singleton_self a))
  rw [opSpan_eq, gc_colSpan, Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem]
  exact (congrArg Lin.Map.range (column_unit _)).le

theorem opSpan_inf (I J : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : opSpan (I ⊓ J) = opSpan I ⊓ opSpan J := eq_of_ranges (by simp [le_opSpan_iff])

theorem opSpan_sup (I J : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : opSpan (I ⊔ J) = opSpan I ⊔ opSpan J := by simp [opSpan_eq, colSpan_sup]

theorem opSpan_iSup {ι : Sort*} (I : ι → Submodule (Bop K)ᵐᵒᵖ (Bop K)) : opSpan (⨆ a, I a) = ⨆ a, opSpan (I a) := by simp [opSpan_eq, colSpan_iSup]

theorem Full.mem_iff (h : Full I) : a ∈ I ↔ (Bop.val a).range ≤ opSpan I := ⟨le_opSpan, fun l => h.mem (le_opSpan_iff.1 l)⟩

theorem opSpan_iInf {ι : Sort*} {I : ι → Submodule (Bop K)ᵐᵒᵖ (Bop K)} (h : ∀ a, Full (I a)) : opSpan (⨅ a, I a) = ⨅ a, opSpan (I a) :=
  eq_of_ranges (by simp [← (Full.iInf h).mem_iff, ← (h _).mem_iff])

theorem apply_eq_mul (f : Bop K →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (a) : f a = f 1 * a := by simpa using f.map_smul (op a) 1

theorem range_apply (f : Bop K →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (a) : (Bop.val (f 1)).image (Bop.val a).range = (Bop.val (f a)).range := by
  rw [apply_eq_mul f a, map_mul, Lin.Map.mul_eq_comp]; exact (Lin.Map.image_comp ..).symm

theorem opSpan_map (f : Bop K →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (I) : opSpan (Submodule.map f I) = (Bop.val (f 1)).image (opSpan I) :=
  eq_of_forall_ge_iff fun X => by
    rw [Lin.Map.image_le_iff, opSpan_le_iff, opSpan_le_iff]; simp [← Lin.Map.image_le_iff, range_apply]

theorem opSpan_comap (f : Bop K →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (I) : opSpan (Submodule.comap f I) = (Bop.val (f 1)).preimage (opSpan I) :=
  eq_of_ranges fun a => by simp only [← Lin.Map.image_le_iff, range_apply, le_opSpan_iff, Submodule.mem_comap, map_smul]

theorem dim_eq_rk_opSpan (I : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : dim I = .ofReal (rk (opSpan I)) := by
  rw [opSpan_eq, ← dim_eq_rk_colSpan, dim_map_eq fun _ _ e => congrFun e ()]

theorem dim_span_op (a : Bop K) : dim (Submodule.span (Bop K)ᵐᵒᵖ {a}) = .ofReal a.rank := by rw [dim_eq_rk_opSpan, opSpan_span, Bop.rank]

end SteinbergRankThree.Lam
