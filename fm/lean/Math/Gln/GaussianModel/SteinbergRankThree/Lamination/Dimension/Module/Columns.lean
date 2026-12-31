import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Denominators

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {A B : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)} {v : ι → Bop K} {X : K.Sub ι}

def columnsOf (X : K.Sub ι) : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K) where
  carrier := {v | (column v).range ≤ X}
  zero_mem' := by simp [Lin.Map.range]
  add_mem' {v w} a b := by simp only [Set.mem_ofPred_eq, column_add]; exact (Lin.Map.image_add_le ..).trans (sup_le a b)
  smul_mem' c v a := by
    simp only [Set.mem_ofPred_eq, column_smul, Lin.Map.range, Lin.Map.image_comp]; exact (Lin.Map.image_mono _ le_top).trans a

theorem colSpan_le_iff : colSpan A ≤ X ↔ ∀ v ∈ A, (column v).range ≤ X := iSup₂_le_iff

theorem gc_colSpan : GaloisConnection (colSpan (K := K) (ι := ι)) columnsOf := fun _ _ => colSpan_le_iff

theorem le_colSpan (h : v ∈ A) : (column v).range ≤ colSpan A := colSpan_le_iff.1 le_rfl v h

@[gcongr] theorem colSpan_mono (h : A ≤ B) : colSpan A ≤ colSpan B := gc_colSpan.monotone_l h

@[simp] theorem colSpan_bot : colSpan (⊥ : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) = ⊥ := gc_colSpan.l_bot

@[simp] theorem colSpan_top : colSpan (⊤ : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) = ⊤ := top_unique (le_of_columns fun _ _ => le_colSpan trivial)

theorem colSpan_sup (A B : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) : colSpan (A ⊔ B) = colSpan A ⊔ colSpan B := gc_colSpan.l_sup

theorem colSpan_iSup {α : Sort*} (A : α → Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) : colSpan (⨆ a, A a) = ⨆ a, colSpan (A a) := gc_colSpan.l_iSup

@[simp] theorem colSpan_columnsOf (X : K.Sub ι) : colSpan (columnsOf X) = X :=
  (gc_colSpan.l_u_le X).antisymm (le_of_columns fun _ h => le_colSpan h)

theorem denominators.mem {f : K.Map Unit ι} (h : f.range ≤ colSpan A) : ∀ᶠ a in denominators K, ∃ v ∈ A, Lam.column v = f.comp (Bop.val a) := by
  rw [colSpan, iSup_subtype'] at h
  refine iSup_of_closed (p := fun Y => ∀ f : K.Map Unit ι, f.range ≤ Y → ∀ᶠ a in denominators K, ∃ v ∈ A, Lam.column v = f.comp (Bop.val a))
    (isClosed_of_closure_subset fun Y m f l => of_near fun ε p => ?_) (fun f l => .of_forall fun a => ⟨0, zero_mem _, ?_⟩)
    (fun Y Z y z f l => ?_) (fun v f l => ?_) f h
  · obtain ⟨Z, z, d⟩ := Metric.mem_closure_iff.1 m ε p
    refine ⟨f.preimage Z, ?_, fun a k => ?_⟩
    · have := f.excess_preimage_le₄ Y Z
      rw [top_unique (Lin.Map.image_le_iff.1 l), excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at this
      linarith [excess_le_dist₂ Y Z]
    · exact z (f.comp (Bop.val a)) (by rwa [Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_le_iff])
  · exact Lin.Map.ext fun x => by simpa [eq_comm] using l (Lin.Map.mem_image.2 ⟨Bop.val a x, Lin.Sub.mem_top, rfl⟩)
  · obtain ⟨⟨p, a, b, -⟩, q, c, d, -⟩ := And.intro (exists_proj_act (ball 0) Y) (exists_proj_act (ball 0) Z)
    obtain ⟨g, rfl⟩ := exists_comp_of_range_le (g := p.copair q) (l.trans (sup_le
      (fun x m => Lin.Map.mem_image.2 ⟨Sum.elim x 0, by simp [b x m]⟩) fun x m => Lin.Map.mem_image.2 ⟨Sum.elim 0 x, by simp [d x m]⟩))
    filter_upwards [y (p.comp ((Lin.Map.ofMat .fst).comp g)) (Lin.Map.image_le_iff.2 fun _ _ => by simp [a]),
      z (q.comp ((Lin.Map.ofMat .snd).comp g)) (Lin.Map.image_le_iff.2 fun _ _ => by simp [c])] with e ⟨v, m, r⟩ ⟨w, n, s⟩
    exact ⟨v + w, add_mem m n, by rw [column_add, r, s]; ext; simp⟩
  · obtain ⟨g, rfl⟩ := exists_comp_of_range_le l
    filter_upwards [bounded g] with a ⟨b, e⟩
    exact ⟨op b • v.1, A.smul_mem _ v.2, by rw [column_smul, unop_op, e]; rfl⟩

theorem le_colSpan_iff : (column v).range ≤ colSpan A ↔ ∀ᶠ a in denominators K, op a • v ∈ A := by
  refine ⟨fun h => (denominators.mem h).mono fun a ⟨w, m, e⟩ => ?_, fun h => denominators.range_le (h.mono fun a m => ?_)⟩
  · rwa [column_injective ((column_smul (op a) v).trans e.symm)]
  · simpa only [column_smul, unop_op] using le_colSpan m

theorem colSpan_inf (A B : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) : colSpan (A ⊓ B) = colSpan A ⊓ colSpan B :=
  (le_inf (colSpan_mono inf_le_left) (colSpan_mono inf_le_right)).antisymm (le_of_columns fun v => by simp [le_colSpan_iff])

theorem exists_column_map (Φ : (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] κ → Bop K) : ∃ F : K.Map ι κ, ∀ v, column (Φ v) = F.comp (column v) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∑ i, (column (Φ (Pi.single i 1))).comp (.ofMat (.pull fun _ => i)), fun v => ?_⟩
  have : v = ∑ i, op (v i) • Pi.single i (1 : Bop K) := funext fun j => by simp [Pi.single_apply]
  conv_lhs => rw [this]
  ext; simp

variable {Φ : (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] κ → Bop K} {F : K.Map ι κ} (h : ∀ v, column (Φ v) = F.comp (column v))
include h

theorem colSpan_map (A) : colSpan (Submodule.map Φ A) = F.image (colSpan A) := eq_of_forall_ge_iff fun X => by
  rw [Lin.Map.image_le_iff, colSpan_le_iff, colSpan_le_iff]
  simp [h, Lin.Map.range, ← Lin.Map.image_le_iff]

theorem colSpan_comap (B) : colSpan (Submodule.comap Φ B) = F.preimage (colSpan B) := by
  have e (v) : (column v).range ≤ colSpan (B.comap Φ) ↔ (column v).range ≤ F.preimage (colSpan B) := by
    rw [← Lin.Map.image_le_iff, ← Lin.Map.image_comp, ← h, le_colSpan_iff, le_colSpan_iff]; simp
  exact (le_of_columns fun v => (e v).1).antisymm (le_of_columns fun v => (e v).2)

end SteinbergRankThree.Lam
