import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {F : Lin} [Tensor F] {α κ μ : Type} [Finite κ] [Finite μ] {S P : Set Site} {X Y Z : F.Sub κ} {M : F.Sub Unit}

def Under (S : Set Site) (M : F.Sub Unit) (X Y : F.Sub κ) : Prop := ∀ ⦃Z⦄, On Sᶜ Z → rk M * rk (X ⊓ Z) ≤ rk (Y ⊓ Z ⊓ M.pow κ)

theorem rk_comap_inf (f : Mat μ κ) (X : F.Sub κ) (Z) : rk (X.comap f ⊓ Z) = rk (Z ⊓ ker f) + rk (X ⊓ Z.map f) := by
  rw [← rk_exact f, inf_comm (X.comap f), map_inf_comap, inf_comm X, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)]

theorem Under.comap (h : Under S M X Y) (m : On S M) (f : Mat μ κ) : Under S M (X.comap f) (Y.comap f) := fun Z z => by
  rw [inf_assoc, rk_comap_inf, rk_comap_inf, map_inf_pow (by sites), inf_right_comm, rk_inf_pow (by sites), ← inf_assoc]
  linarith [h (Z := Z.map f) (by sites)]

theorem Under.copy (h : Under S M X Y) (g : Perm Site) : Under (g '' S) (perm g M) (perm g X) (perm g Y) := fun Z z => by
  rw [← perm_perm_inv g Z, ← Lax.map_pow, ← Hom.map_inf, ← Hom.map_inf, ← Hom.map_inf]
  simp only [Emb.rk_eq]
  exact h (by rwa [← on_image_perm (g := g), perm_perm_inv, g.image_compl])

theorem rk_perm_inf {g : Perm Site} (s : S.Countable) (p : P.Countable) (d : Disjoint S P) (f : ∀ s ∈ P, g s = s) (x : On (S ∪ P) X) (z : On Sᶜ Z)
    (z' : On (g '' S)ᶜ Z) : rk (perm g X ⊓ Z) = rk (X ⊓ Z) := by
  obtain ⟨R, l, c, o⟩ := On.exists_countable (On.inter z z')
  have d' : Disjoint (g '' S) P := Site.image_of_fix f ▸ Set.disjoint_image_of_injective g.injective d
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ s (p.union c) g 1 (by sites) (by simp only [Perm.coe_one, Set.image_id]; sites)
  rw [← (perm k).rk_eq (X ⊓ Z), Hom.map_inf, On.fixed o fun s h => b s (.inr h), On.congr x (g := k) (h := g)]
  exact fun s h => h.elim (a s) fun h => (b s (.inl h)).trans (f s h).symm

theorem rk_finsetInf_le {X Y : α → F.Sub κ} {H : α → Set Site} (s : Finset α) (o : Pairwise fun a b => On (H a)ᶜ (X b) ∧ On (H a)ᶜ (Y b))
    (h : ∀ a, Under (H a) ⊤ (X a) (Y a)) (z : ∀ a ∈ s, On (H a)ᶜ Z) : rk (s.inf X ⊓ Z) ≤ rk (s.inf Y ⊓ Z) := by
  induction s using Finset.cons_induction generalizing Z with
  | empty => simp
  | cons a s n ih =>
    rw [Finset.forall_mem_cons] at z
    have u := h a (Class.inf _ (Class.finsetInf _ fun b m => (o (ne_of_mem_of_not_mem m n).symm).1) z.1)
    have v := ih fun b m => Class.inf _ (o (ne_of_mem_of_not_mem m n)).2 (z.2 b m)
    simp only [inf_left_comm _ (Y a)] at v
    simpa [inf_assoc] using u.trans ((rk_mono inf_le_left).trans v)

theorem rk_copies_le [Finite α] {g : α → Perm Site} {Z} (x : On (S ∪ P) X) (y : On (S ∪ P) Y) (h : ∀ Z, On Sᶜ Z → rk (X ⊓ Z) ≤ rk (Y ⊓ Z))
    (d : Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) (z : On (⋃ a, g a '' S)ᶜ Z) : rk (copies g X ⊓ Z) ≤ rk (copies g Y ⊓ Z) := by
  have r : Under S ⊤ X Y := fun Z z => by simpa using h Z z
  refine rk_finsetInf_le (H := fun a => g a '' S) _ (fun a b n => ?_) (fun a => .comap (by simpa using r.copy (g a)) (Class.top _) _)
    fun a _ => On.mono z (Set.compl_subset_compl.2 (Set.subset_iUnion (g · '' S) a))
  have k := (d n).mono_left (Set.image_mono Set.subset_union_left)
  exact ⟨Class.comap _ (On.compl (On.image x _) k), Class.comap _ (On.compl (On.image y _) k)⟩

end SteinbergRankThree.Descent.Matrices
