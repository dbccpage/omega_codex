import Gln.GaussianModel.AllRanks.Transport.CodeNearIsomorphisms

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand.Transport

variable {L : Lin} [Tensor L] {c ι κ : Type} [Fintype c] [Finite ι] [Finite κ]

theorem exc_le_exc_of_rel {A B : L.Sub κ} {X Y : L.Sub ι} (R : L.Sub (κ ⊕ ι)) (onto : ∀ x ∈ X, ∃ q ∈ A, R.Rel q x)
    (into : ∀ q ∈ A, q ∈ B → ∀ x, R.Rel q x → x ∈ Y) : exc X Y ≤ exc A B :=
  (excess_mono₃ (c := R.relImage A) (d := R.relImage (A ⊓ B)) (fun x m => mem_relImage.2 (onto x m))
    fun x m => let ⟨q, k, r⟩ := mem_relImage.1 m; into q k.1 k.2 x r).trans ((exc_relImage_le₂ R R A (A ⊓ B)).trans (by simpa using excess_inf_le₂ A A B))

theorem mem_slack {Z : L.Sub (κ ⊕ ι)} {x} : x ∈ Z.relImage ⊥ ↔ Z.Rel 0 x := by simp [mem_relImage]

theorem mem_kernel {Z : L.Sub (κ ⊕ ι)} {y} : y ∈ Z.relPreimage ⊥ ↔ Z.Rel y 0 := by simp [mem_relPreimage]

theorem rk_kernel (Z : L.Sub (κ ⊕ ι)) : rk (Z.relPreimage ⊥) + rk (Z.map .snd) = rk (Z.relImage ⊥) + rk (Z.map .fst) := by
  have a := rk_exact .fst Z
  have b := rk_exact .snd Z
  rw [← rk_map_eq (X := _ ⊓ _) (f := .snd) (by simp +contextual [funext_iff])] at a
  rw [← rk_map_eq (X := _ ⊓ _) (f := .fst) (by simp +contextual [funext_iff])] at b
  rw [show Z.relImage ⊥ = (Z ⊓ ker .fst).map .snd by ext; rw [mem_slack, mem_map_snd]; simp [Lin.Sub.Rel],
    show Z.relPreimage ⊥ = (Z ⊓ ker .snd).map .fst by ext; rw [mem_kernel, mem_map_fst]; simp [Lin.Sub.Rel]]
  linarith

variable {Z : Bool → L.Sub (c ⊕ Unit)} {P : Bool → L.Sub (Bool × c)} {g : Op L} {E : L.Sub Unit}

structure Describes (Z : L.Sub (c ⊕ Unit)) (g : Op L) (P : L.Sub (Bool × c)) : Prop where
  total {y x} : Z.Rel y x → ∃ q ∈ P, (fun v => q (false, v)) = y
  good : ∀ q ∈ P, ∃ x, Z.Rel (fun v => q (false, v)) (fun _ => x) ∧ Z.Rel (fun v => q (true, v)) fun _ => g x

variable (h : ∀ b, Describes (Z b) g (P b))
include h

theorem exc_join_projection_le (b) : exc ((Z b).map .snd) ((join Z).map (.pull fun _ : Unit => b)) ≤ exc (P b) (P !b) := by
  refine exc_le_exc_of_rel ((Z b).comap (.prod (.pull (false, ·)) 1)) (fun x m => ?_) fun q _ m x r => ?_
  · obtain ⟨y, r⟩ := mem_map_snd.1 m
    obtain ⟨q, m, rfl⟩ := (h b).total r
    exact ⟨q, m, by simpa⟩
  obtain ⟨x', r', -⟩ := (h !b).good q m
  refine ⟨fun a => if a = b then x () else x', mem_join.2 ⟨fun v => q (false, v), fun a => ?_⟩, by simp⟩
  obtain rfl | rfl := a.eq_or_eq_not b
  exacts [by simpa using r, by simpa using r']

theorem exc_image_diag_join_le (slack : ∀ b, (Z b).relImage ⊥ ≤ E) (keep : ∀ x, (fun _ => x) ∈ E → (fun _ => g x) ∈ E) :
    exc ((diag fun _ => g).image (join Z ⊔ E.pow Bool)) (join Z ⊔ E.pow Bool) ≤ exc (P true) (P false) := by
  have l : E.pow Bool ≤ (diag fun _ => g).preimage (join Z ⊔ E.pow Bool) := fun x m =>
    Lin.Map.mem_preimage.2 (le_sup_right (a := join Z) (Lin.Sub.mem_pow.2 fun b => keep _ (Lin.Sub.mem_pow.1 m b)))
  refine (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 le_rfl)).trans (((diag fun _ : Bool => g).excess_image_le₄ ..).trans ?_)
  grw [excess_sup_le₂, excess_eq_zero₂.2 l, add_zero]
  refine exc_le_exc_of_rel (inter fun b => (Z b).comap (.prod (.pull (false, ·)) (.pull fun _ => b))) (fun x m => ?_) fun q m m' x r => ?_
  · obtain ⟨y, r⟩ := mem_join.1 m
    obtain ⟨q, m, rfl⟩ := (h true).total (r true)
    exact ⟨q, m, rel_inter.2 fun b => by simpa using r b⟩
  choose z r₀ r₁ using fun b => (h b).good q (by cases b <;> assumption)
  refine Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨fun b => g (z b), mem_join.2 ⟨_, r₁⟩, fun b => g (x b - z b),
    Lin.Sub.mem_pow.2 fun b => keep _ (slack b (mem_slack.2 ?_)), by ext; simp⟩)
  simpa using! (rel_comap_prod.1 (rel_inter.1 r b)).sub (r₀ b)

end FormsAsCovers.Rate.Match
