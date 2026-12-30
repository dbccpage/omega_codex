import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Module
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Points.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Powers.Main

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter

variable {I κ : Type} [Finite κ] {K F : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] [∀ i, Tensor (F i)]
  [∀ i, Complete (F i)] [∀ i, IsRich (F i)] {S P : Set Site}

theorem exists_stable_copy (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (e : ∀ i, SitedFieldEmbedding (K i) (F i)) {G : ∀ i, (F i).Sub κ}
    (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (d : Disjoint S P) (o : ∀ i, On (S ∪ P) (G i))
    (h : ∀ ε > 0, ∀ᶠ i in 𝒰, Inside (e i) S P (rk (ulim 𝒰 G) + ε) (G i)) :
    ∃ (c : FlatAmalgam (SitedFieldEmbedding.uprod 𝒰 e)) (X : c.N.Sub κ), On (S ∪ P) X ∧ rk X = rk (ulim 𝒰 G) ∧ Stable P (rk X) 0 X ∧
      Keeps S (ulim 𝒰 G) X ∧      ∀ t : Test (FieldUltraproduct 𝒰 F) S P κ, t.val (.id _) (ulim 𝒰 G) ≤ t.val c.right (c.left X) := by
  have := HasLim.of_on (s.union p) o
  have o' : On (S ∪ P) (ulim 𝒰 G) := on_ultralimit (.of_forall o)
  refine exists_rises _ s p o' fun t δ pos => ?_
  obtain ⟨R, r, y⟩ := exists_on t.Y
  obtain ⟨H, Z, B, count, off, new, z, b, alike, up⟩ := exists_alike s inf p d o h (r.union (Set.countable_iUnion fun a => (s.union p).image (t.g a)))
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at new
  have := HasLim.of_on (count.union (s.union p)) b
  have hide (g : Perm Site) (h : Disjoint H (g '' (S ∪ P))) := Site.exists_glue₂ count (s.union p) 1 g off (by simpa using h)
  have pull {α ι μ : Type} [Finite α] [Finite ι] [Finite μ] {g : α → _} {k : ι → _} (t : Trial H S P g k) (f : Mat μ _) :
      rk ((copies g (copies k (ulim 𝒰 G))).comap f) ≤ rk ((copies g (copies k (ulim 𝒰 B))).comap f) := by
    simpa only [← rk_comap_inf, inf_top_eq] using add_le_add (le_refl (rk (⊤ ⊓ ker f : (FieldUltraproduct 𝒰 F).Sub μ))) (up (Y := map f ⊤) t (by in_class) (by in_class))
  have same : rk (ulim 𝒰 B) = rk (ulim 𝒰 G) := le_antisymm (le_of_forall_pos_le_add fun δ pos => rk_ultralimit_le ((alike _ (half_pos pos)).mono fun i h => by
      have u := le_of_abs_le (h.1 (α := Unit) (g := fun _ => 1) (by simp) (Class.top _))
      have v := h.2 (Class.top _)
      simp [copies] at u v; linarith))
    (by simpa [copies] using pull (α := Unit) (ι := Unit) (g := fun _ => 1) (.one off (by simp) Subsingleton.pairwise) (1 : Mat (Unit × Unit × κ) _))
  choose g fix eq using fun a => hide _ (new.2 a)
  obtain ⟨c, X, x, rank, st, keeps, le⟩ := exists_flat_point 𝒰 e count (s.union p) off Set.subset_union_right z b (same ▸ alike) (by
    obtain ⟨k, f, far⟩ := exists_copy count (s.union p) (s.union p) off
    have q (X : (FieldUltraproduct 𝒰 F).Sub κ) : X.tens (perm k X) =
        (copies (cond · k 1) (copies (fun _ : κ => 1) X)).comap (.pull fun x => cond x.1 x.2 x.2.swap) := by ext; simp [copies]
    have r := GaussianFoundations.rk_tens (On.indep o' (On.image o' k) far)
    rw [Emb.rk_eq] at r
    refine ⟨k, f, far, ?_⟩
    rw [same, sq, ← r, q, q]
    exact pull (.one off (by simpa) (by simp [Pairwise, -Set.disjoint_union_left, -Set.disjoint_union_right, far, far.symm])) _) (g := fun a : t.α × t.ι => g a.1) (fun a => fix a.1)
    (Class.reindex _ (e := (prodAssoc ..).symm) (On.compl y new.1)) pos
  refine ⟨c, X, x, rank.trans same, st, fun f k fixes rel => ?_, ?_⟩
  · obtain ⟨u, a, far⟩ := exists_perm_disjoint (s.union p) ((s.union p).image k) count off
    obtain ⟨v, fix, eq⟩ := hide (u * k) (by rwa [Perm.coe_mul, Set.image_comp])
    have iff {E : Lin} [Tensor E] {X : E.Sub κ} (x : On (S ∪ P) X) : X ≤ (perm k X).comap f ↔ X ≤ (perm v X).comap f := by
      rw [← (perm u).le_iff, Hom.map_comap, ← perm_mul, On.fixed x a, On.congr x eq]
    have q (X : (FieldUltraproduct 𝒰 F).Sub κ) : X ⊓ (perm v X).comap f =
        (copies (fun _ : Unit => 1) (copies (cond · v 1) X)).comap ((Mat.pull fun x => cond x.2.1 (.inr x.2.2) (.inl x.2.2)).comp (.pair (1 : Mat κ κ) f)) := by
      ext; simp [copies]
    refine (iff x).2 (keeps fix (inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)))
    rw [same, ← inf_eq_left.2 ((iff o').1 rel), q, q]
    have w := Set.disjoint_union_right.1 off
    have w' := Site.image_of_fix fix ▸ Set.disjoint_image_of_injective v.injective w.2
    refine pull ⟨Bool.forall_bool.2 ⟨by simp, fun s h => h.elim (fix s) fun h => ?_⟩, by simp, by simp [w, w'], Subsingleton.pairwise⟩ _
    simp [eq s (.inl h), fixes s h, a s (.inl h)]
  have q {E : Lin} [Tensor E] {X : E.Sub κ} (x : On (S ∪ P) X) : copies t.g (X.right t.ι) = copies g (copies (fun _ => 1) X) := by
    simp [copies, Lin.Sub.right, On.congr x (eq _)]
  have u {E : Lin} [Tensor E] (X : E.Sub κ) (Y) := rk_copies_copies g (fun _ : t.ι => 1) X Y ⊤
  simp only [pow_top, inf_top_eq, mul_one] at u
  rw [Lax.map_reindex, ← u, ← u] at le
  rw [Test.val, Test.val, q o', q (c.left.on x)]
  exact (up (.one off fix (by simpa only [Set.image_congr (eq _)] using t.disjoint))
    (by simpa only [Set.image_congr fun s (h : s ∈ S) => eq _ s (.inl h)] using t.off) (On.compl y new.1)).trans le

end SteinbergRankThree.Descent.Matrices
