import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

namespace SteinbergRankThree.Coordinates.Theta.Forms
open GaussianFoundations Maass RankTwoForms Lam Lin.Sub Submodule

variable {K : Lin} [Tensor K] [ValuedField K] {M N J : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N] [Fintype J]
  {W : K.Sub Unit}

theorem dim_quot_comap (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) (A : Submodule _ M) (B) : dim (A.map (comap f B).mkQ) = dim ((A.map f).map B.mkQ) := by
  rw [← Submodule.map_comp, ← dim_map_ker (B.mkQ ∘ₗ f), LinearMap.ker_comp, ker_mkQ]

theorem dim_quot_subtype {A U : Submodule (Bop K)ᵐᵒᵖ M} (l : A ≤ U) (B) : dim ((A.comap U.subtype).map (comap U.subtype B).mkQ) = dim (A.map B.mkQ) := by
  rw [dim_quot_comap, map_comap_subtype, inf_of_le_right l]

theorem dim_quot_triangle (A B C : Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map C.mkQ) ≤ dim (A.map B.mkQ) + dim (B.map C.mkQ) := by
  rw [← dim_quot_add (A.map C.mkQ) (B.map C.mkQ), ← dim_quot_comap]
  exact add_le_add (dim_quot_anti A (le_comap_map ..)) (dim_mono inf_le_right)

theorem dim_quot_iInf_le (A : Submodule (Bop K)ᵐᵒᵖ M) (B : J → Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map (⨅ a, B a).mkQ) ≤ ∑ a, dim (A.map (B a).mkQ) := by
  rw [← dim_pi]
  exact (dim_map_le_dim_map (g := LinearMap.pi fun a => (B a).mkQ) (by simp [funext_iff])).trans
    (dim_mono (Submodule.map_le_iff_le_comap.2 fun x m a _ => ⟨x, m, rfl⟩))

theorem ofReal_excess_colSpan {ι : Type} [Finite ι] (f : M →ₗ[(Bop K)ᵐᵒᵖ] ι → Bop K) (A : Submodule _ M) (X) :
    .ofReal (exc (colSpan (A.map f)) X) = dim (A.map ((columnsOf X).comap f).mkQ) := by
  rw [dim_quot_comap, dim_map_free, ker_mkQ, colSpan_columnsOf]

noncomputable def into (c : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (W : K.Sub Unit) : Submodule (Bop K)ᵐᵒᵖ M := (columnsOf W).comap (.pi fun _ => c)

@[simp] theorem mem_into {c : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {t} : t ∈ into c W ↔ (Bop.val (c t)).range ≤ W := by
  change (column _).range ≤ W ↔ _; simp

theorem ofReal_excess_opSpan (c : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (W) : .ofReal (exc (opSpan c.range) W) = dim (Submodule.map (into c W).mkQ ⊤) := by
  rw [into, ← ofReal_excess_colSpan, opSpan_eq, LinearMap.range_eq_map, ← Submodule.map_comp]; rfl

theorem range_le_iff {ι : Type} [Finite ι] {f : K.Map Unit ι} {X} : f.range ≤ X ↔ ∀ x, f x ∈ X := by simp [SetLike.le_def, Lin.Map.range]

theorem column_le_pi {v : J × Unit → Bop K} {X : J → K.Sub Unit} : (column v).range ≤ Lin.Sub.pi X ↔ ∀ a, (Bop.val (v (a, ()))).range ≤ X a := by
  simp only [range_le_iff, Lin.Sub.mem_pi, column_apply]; exact forall_comm

noncomputable def joint (c : J → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (A : Submodule (Bop K)ᵐᵒᵖ M) : K.Sub (J × Unit) := colSpan (A.map (.pi fun p => c p.1))

theorem joint_le {c : J → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {X : J → K.Sub Unit} (h : ∀ a t, (Bop.val (c a t)).range ≤ X a) (A) : joint c A ≤ .pi X :=
  colSpan_le_iff.2 fun _ ⟨t, _, e⟩ => e ▸ column_le_pi.2 (h · t)

theorem abs_excess_joint_sub_realDim_le {c : J → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {y : J → M →ₗ[(Bop K)ᵐᵒᵖ] M} {B : J → Submodule _ M} {Y : J → K.Sub Unit} {m : J → ℝ}
    (e : ∀ a, into (c a) (W ⊔ Y a) = (into (c a) W).comap (y a)) (l : ∀ a, B a ≤ into (c a) W) (p : ∀ a, 0 ≤ m a)
    (d : ∀ a, dim (Submodule.map (B a).mkQ ⊤) ≤ .ofReal (m a)) (A) :
    |exc (joint c A) (.pi fun a => W ⊔ Y a) - realModuleDim₂ (A.map (⨅ a, (B a).comap (y a)).mkQ)| ≤ ∑ a, (m a - exc (opSpan (c a).range) W) := by
  have x : .ofReal (exc (joint c A) (.pi fun a => W ⊔ Y a)) = dim (A.map (⨅ a, (into (c a) W).comap (y a)).mkQ) := by
    rw [joint, ofReal_excess_colSpan, show (columnsOf _).comap _ = ⨅ a, (into (c a) W).comap (y a) from ?_]
    ext; exact column_le_pi.trans (by simp [← e])
  have k (a) : dim ((into (c a) W).map (B a).mkQ) + .ofReal (exc (opSpan (c a).range) W) ≤ .ofReal (m a) := by
    grw [← d, ofReal_excess_opSpan, ← dim_quot_add (.map (B a).mkQ ⊤) ((into (c a) W).map (B a).mkQ), ← dim_quot_comap, comap_map_mkQ, sup_of_le_right (l a),
      inf_of_le_right (Submodule.map_mono le_top), add_comm]
  have n (a) : 0 ≤ m a - exc (opSpan (c a).range) W := sub_nonneg.2 ((ENNReal.ofReal_le_ofReal_iff (p a)).1 (le_add_self.trans (k a)))
  have s := Finset.sum_nonneg (s := .univ) fun a _ => n a
  have u : dim (A.map (⨅ a, (B a).comap (y a)).mkQ) ≤ .ofReal (exc (joint c A) (.pi fun a => W ⊔ Y a) + ∑ a, (m a - exc (opSpan (c a).range) W)) := by
    rw [ENNReal.ofReal_add (exc_nonneg ..) s, x, ENNReal.ofReal_sum_of_nonneg fun a _ => n a]
    refine (dim_quot_triangle ..).trans (add_le_add le_rfl ((dim_quot_iInf_le ..).trans (Finset.sum_le_sum fun a _ => ?_)))
    rw [dim_quot_comap, ENNReal.ofReal_sub _ (exc_nonneg ..)]
    exact (dim_mono (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (iInf_le _ a)))).trans (ENNReal.le_sub_of_add_le_right (by simp) (k a))
  have a := ENNReal.toReal_le_of_le_ofReal (add_nonneg (exc_nonneg ..) s) u
  have b := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (by simp) u)).1 (x.trans_le (dim_quot_anti A (iInf_mono fun a => Submodule.comap_mono (l a))))
  rw [abs_le, realModuleDim₂]; constructor <;> linarith

theorem range_le_sup_ker [Datum] {S : Set Site} {x y : Bop K} (w : On S W) (o : y.On Sᶜ) (e : y * y = y) :
    (Bop.val x).range ≤ W ⊔ (Bop.val y).ker ↔ (Bop.val (y * x)).range ≤ W := by
  obtain ⟨T, l, c, o⟩ := o.exists_countable
  obtain ⟨p, q, -, -, rfl⟩ := Bop.exists_proj_off c (On.mono w (Set.subset_compl_comm.1 l))
  simp only [range_le_iff]
  refine forall_congr' fun v => ⟨fun m => ?_, fun m => Lin.Sub.mem_sup.2 ⟨_, m, Bop.val (x - y * x) v, ?_, by simp⟩⟩
  · obtain ⟨a, m, b, n, f⟩ := Lin.Sub.mem_sup.1 m
    obtain ⟨a, rfl⟩ : ∃ u, Bop.val p u = a := by simpa [Lin.Map.range] using m
    refine Lin.Map.mem_image.2 ⟨Bop.val y a, by simp, congr(Bop.val $((o.commute q disjoint_compl_right).eq) a).symm.trans ?_⟩
    change Bop.val y (Bop.val p a) = Bop.val y (Bop.val x v)
    simpa [← f] using n
  · simpa [sub_eq_zero] using congr(Bop.val ($e * x) v).symm

end SteinbergRankThree.Coordinates.Theta.Forms
