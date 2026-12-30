import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.HybridSuccessiveReplacement

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {F N E : Lin} [Tensor F] [Tensor N] [Tensor E] {J J' : Type} {S P : Set Site} {σ : SitedFieldEmbedding F E}
  {A G : J → F.Sub Unit} {X : J → E.Sub Unit}

def Raised (σ : SitedFieldEmbedding F E) (S P : Set Site) (A : J → F.Sub Unit) (X : J → E.Sub Unit) : Prop :=
  ∀ ⦃α ι : Type⦄ [Finite α] [Finite ι] (g : α → Perm Site) (j : ι → J) ⦃Z : F.Sub ((α × ι) × Unit)⦄,
    (Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) → On (⋃ a, g a '' S)ᶜ Z →
      rk ((pi fun p : α × ι => perm (g p.1) (A (j p.2))) ⊓ Z) ≤ rk ((pi fun p : α × ι => perm (g p.1) (X (j p.2))) ⊓ σ Z)

namespace Raised

theorem comp (h : Raised σ S P A X) (f : J' → J) : Raised σ S P (A ∘ f) (X ∘ f) := fun _ _ _ _ g j => h g (f ∘ j)

theorem trans (h : Raised (.id F) S P A G) (k : Raised σ S P G X) : Raised σ S P A X := fun _ _ _ _ g j _ d o => (h g j d o).trans (k g j d o)

theorem of_single (oA : ∀ j, On (S ∪ P) (A j)) (oG : ∀ j, On (S ∪ P) (G j))
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (k : ι → J) ⦃Y⦄, On Sᶜ Y → rk (pi (A ∘ k) ⊓ Y) ≤ rk (pi (G ∘ k) ⊓ Y)) : Raised (.id F) S P A G := by
  intro α ι _ _ g j Z d o
  have e (A : J → F.Sub Unit) : (pi fun p : α × ι => perm (g p.1) (A (j p.2))) = (copies g (pi (A ∘ j))).comap (.pull fun p => ((p.1, p.2.1), p.2.2)) := by
    ext; simp [copies]
  rw [e, e, SitedFieldEmbedding.id_apply, rk_comap_inf, rk_comap_inf]
  exact add_le_add le_rfl (rk_copies_le (Class.pi _ fun _ => oA _) (Class.pi _ fun _ => oG _) (h j) d (Class.map _ o))

theorem exists_pi [Finite J] (τ : SitedFieldEmbedding N E) {X : N.Sub (J × Unit)} (r : rk X = rk (pi G)) (keeps : Keeps S (pi G) X)
    (h : ∀ t : Test F S P (J × Unit), t.val (.id F) (pi G) ≤ t.val σ (τ X)) :
    ∃ B, pi B = X ∧ (∀ j R, (S ∪ R).Countable → On (S ∪ R) (G j) → On (S ∪ R) (B j)) ∧ (∀ j, rk (B j) = rk (G j)) ∧
      (∀ j k, G j = G k → B j = B k) ∧ Raised σ S P G fun j => τ (B j) := by
  classical
  have := Fintype.ofFinite J
  have test {α ι μ : Type} [Finite α] [Finite ι] [Finite μ] (g : α → Perm Site) (f : Mat μ (α × ι × J × Unit)) {Z : F.Sub μ}
      (d : Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) (z : On (⋃ a, g a '' S)ᶜ Z) :
      rk ((copies g ((pi G).right ι)).comap f ⊓ Z) ≤ rk ((copies g ((τ X).right ι)).comap f ⊓ σ Z) := by
    rw [rk_comap_inf, rk_comap_inf, ← σ.rk_eq (Z ⊓ _)]
    simpa [Test.val] using h ⟨α, ι, g, Z.map f, d, Class.map _ z⟩
  have one {μ : Type} [Finite μ] (f : Mat μ (J × Unit)) {Z : F.Sub μ} (z : On ∅ Z) : rk ((pi G).comap f ⊓ Z) ≤ rk ((τ X).comap f ⊓ σ Z) := by
    convert test (α := Unit) (ι := Unit) 1 ((Mat.pull (·.2.2)).comp f) Subsingleton.pairwise (On.mono z (Set.empty_subset _)) using 3 <;>
      (ext; simp [copies])
  let B (j : J) : N.Sub Unit := X.map (.pull (j, ·))
  have le (j) : rk (B j) ≤ rk (G j) := by
    have a : rk (pi G ⊓ ker (.pull (j, ·))) ≤ rk (X ⊓ ker (.pull (j, ·))) := by
      rw [← τ.rk_eq]; simpa using one (1 : Mat (J × Unit) _) (Z := ker (.pull (j, ·))) (Class.comap _ (Class.bot _))
    have b : (pi G).map (.pull (j, ·)) ≤ G j := map_le_iff.2 fun x m => by simpa using mem_pi.1 m j
    linarith [rk_exact (.pull (j, ·)) X, rk_exact (.pull (j, ·)) (pi G), rk_mono b]
  have e : X = pi B := eq_of_le_of_rk_le (fun x m => mem_pi.2 fun j => mem_map.2 ⟨x, m, by simp⟩) (by
    simpa [r] using Finset.sum_le_sum fun j _ => le j)
  have eq (j) : rk (B j) = rk (G j) :=
    (Finset.sum_eq_sum_iff_of_le fun j _ => le j).1 (by rw [← rk_pi, ← e, r, rk_pi]) j (Finset.mem_univ _)
  refine ⟨B, e.symm, fun j R c o => (on_iff c).2 fun g fix => (eq_of_le_of_rk_le ?_ (by simp)).symm, eq,
    fun j k q => eq_of_le_of_rk_le ?_ (by rw [eq, eq, q]), fun α ι _ _ g j Z d z => ?_⟩
  · let f : Mat (J × Unit) (J × Unit) := .of (fun x p => if p.1 = j then x p else 0) (by intros; split <;> simp)
    have := keeps (f := f) (fun s m => fix s (.inl m)) fun x m => by
      simp only [f, mem_comap, Mat.of_app, Lax.map_pi, mem_pi]
      intro a; by_cases q : a = j <;> simp [q, On.fixed o fix, mem_pi.1 m]
    refine map_le_iff.2 fun x m => ?_
    have := this m
    rw [e, Lax.map_pi, mem_comap] at this
    simpa [f] using mem_pi.1 this j
  · let f : Mat Unit (J × Unit) := .of (fun x p => if p.1 = j ∨ p.1 = k then x p.2 else 0) (by intros; split <;> simp)
    have two {L : Lin} (A : J → L.Sub Unit) : (pi A).comap f = A j ⊓ A k := by
      ext x; simp only [f, mem_comap, Mat.of_app, mem_pi, mem_inf]
      exact ⟨fun h => ⟨by simpa using h j, by simpa using h k⟩, fun h a => by by_cases q : a = j ∨ a = k <;> simp [q]; grind⟩
    have := one f (Class.top _)
    rw [e, Lax.map_pi, two, two, ← Hom.map_inf, Lax.map_top, inf_top_eq, inf_top_eq, τ.rk_eq, ← q, inf_idem, ← eq] at this
    exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left this)
  · let f : Mat ((α × ι) × Unit) (α × ι × J × Unit) := 
      .of (fun x p => if p.2.2.1 = j p.2.1 then x ((p.1, p.2.1), p.2.2.2) else 0) (by intros; split <;> simp)
    have pick {L : Lin} [Tensor L] (A : J → L.Sub Unit) : (copies g ((pi A).right ι)).comap f = pi fun p : α × ι => perm (g p.1) (A (j p.2)) := by
      ext x; simp only [f, copies, mem_comap, Mat.of_app, mem_pi, Lax.map_right, Lax.map_pi, mem_right, Prod.forall]
      exact ⟨fun h a i => by simpa using h a i (j i), fun h a i b => by by_cases q : b = j i <;> simp [q, h]⟩
    have := test g f d z
    rwa [e, Lax.map_pi, pick, pick] at this

end Raised

end SteinbergRankThree.Descent.Matrices
