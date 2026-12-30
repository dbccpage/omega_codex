import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms ValuedField Lin.Sub Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ a b c d : Type} [Finite ι] [Finite κ] [Finite μ] [Fintype a] [Fintype b] [Fintype c] [Fintype d] {θ t : ℝ}

theorem pull_ball {x} (h : x ∈ (ball t : K.Mod ι)) (e : κ → ι) : (x <| e ·) ∈ (ball t : K.Mod κ) := mem_ball_iff.2 fun _ => mem_ball_iff.1 h _

theorem len_pull_le {M : K.Mod ι} {X : K.Mod κ} (e : κ → ι) (w : M ≲ ball 0) (h : ∀ x ∈ X, ∃ z ∈ M, (z <| e ·) = x) :
    len X (ball θ) ≤ len M ((ball θ).comap (.pull e)) := by
  have : M.map (.pull e) ≲ ball θ := by within
  rw [← len_map (.pull e) M (ball θ)]; exact len_mono (fun x k => mem_map.2 (by simpa using! h x k)) le_rfl

variable (μ) in
def op (x : Bop K) := sub.onMap (diag μ (Bop.val x))

@[simp] theorem op_mul (x y : Bop K) (z) : op μ (x * y) z = op μ x (op μ y z) := by simp [op, -Maass.Reduction.ValuationRanks.Valuations.onMap_diag]
@[simp] theorem op_sum (x : b → Bop K) (z) : op μ (∑ j, x j) z = ∑ j, op μ (x j) z := by simp [op, -Maass.Reduction.ValuationRanks.Valuations.onMap_diag]
@[simp] theorem op_zero : op μ (0 : Bop K) = 0 := by simp [op]
@[simp] theorem op_one : op μ (1 : Bop K) = 1 := by simp [op]

def image (X : b → K.Mod μ) (f : Matrix a b (Bop K)) : K.Mod (a × μ) := ((toMap f).left μ).act (inter fun j => (X j).comap (.pull (j, ·)))

variable {X : b → K.Mod μ} {Z : d → K.Mod μ} {f : Matrix a b (Bop K)}

theorem image_const (M : K.Mod μ) : image (fun _ => M) f = ((toMap f).left μ).act (M.right b) := by rw [image]; congr 1

variable [SteinbergRankThree.Datum]

theorem mem_image {z} : z ∈ image X f ↔ ∃ x : b → μ → _, (∀ j, x j ∈ X j) ∧ ∀ i, (fun k => z (i, k)) = ∑ j, op μ (f i j) (x j) := by
  simp only [image, mem_act, mem_inter, mem_comap]
  exact ⟨fun ⟨x, h, e⟩ => ⟨fun j k => x (j, k), by simpa using! h, e ▸ left_toMap_apply f x⟩,
    fun ⟨x, h, e⟩ => ⟨x.uncurry, by simpa using! h, funext fun p => congrFun ((left_toMap_apply f x.uncurry p.1).trans (e p.1).symm) p.2⟩⟩

theorem image_mono {X'} (h : X ≤ X') : image X f ≤ image X' f := fun _ k => mem_image.2 ((mem_image.1 k).imp fun _ k => ⟨fun j => h j (k.1 j), k.2⟩)

theorem image_right {g : Matrix b d (Bop K)} (h : ∀ i j, ∀ x ∈ Z j, op μ (g i j) x ∈ X i) : image Z (f * g) ≤ image X f := fun _ k =>
  have ⟨x, k, e⟩ := mem_image.1 k
  mem_image.2 ⟨fun i => ∑ j, op μ (g i j) (x j), fun _ => sum_mem fun j _ => h _ _ _ (k j), fun i => (e i).trans (by simpa [Matrix.mul_apply] using Finset.sum_comm)⟩

theorem image_within (h : ∀ j, X j ≤ ball 0) (f : Matrix a b (Bop K)) (t) : image X f ≲ ball t := by
  have : image X f ≤ columns ⊤ f := by rw [columns, lat_top, ← image_const]; exact image_mono h
  have := columns_within (V := (⊤ : K.Sub μ)) (t := t) f
  within

theorem image_left (h : ∀ j, X j ≤ ball 0) {g : Matrix c a (Bop K)} (k : ∀ i j, (g i j).lattice ≤ ball 0) : len (image X (g * f)) (ball θ) ≤ len (image X f) (ball θ) := by
  have e : image X (g * f) = ((toMap g).left μ).act (image X f) := by rw [image, image, Bop.toMap_mul, ← act_comp]; congr 1; ext; simp
  rw [e, len_act_eq _ _ _ (e ▸ image_within h ..)]
  exact len_mono le_rfl (act_le_iff.1 (by simpa using left_toMap_le (M := (ball θ : K.Mod μ)) fun i j => by simpa using diag_le_ball (k i j) le_rfl)) (image_within h ..)

theorem image_rel {X'} (l : X ≤ X') (p : ∀ j, X' j ≤ ball 0) (f : Matrix a b (Bop K)) (g : Matrix c b (Bop K)) :
    len (image X (f.fromRows g)) (ball θ) - len (image X g) (ball θ) ≤ len (image X' (f.fromRows g)) (ball θ) - len (image X' g) (ball θ) := by
  let r (x : c × μ) : (a ⊕ c) × μ := (.inr x.1, x.2)
  have le : ball θ ≤ (ball θ : K.Mod _).comap (.pull r) := fun _ h => by simpa using! pull_ball h r
  have eq {X : b → K.Mod μ} (p : ∀ j, X j ≤ ball 0) : len (image X (f.fromRows g)) (ball θ) - len (image X g) (ball θ) =
      len (image X (f.fromRows g) ⊓ (ball θ : K.Mod _).comap (.pull r)) (ball θ) := by
    have e : (image X (f.fromRows g)).map (.pull r) = image X g := le_antisymm
      (fun _ n => by obtain ⟨z, k, rfl⟩ := mem_map.1 n; exact mem_image.2 ((mem_image.1 k).imp fun _ k => ⟨k.1, fun i => by simpa [r] using k.2 (.inr i)⟩))
      fun z k => have ⟨x, k, e⟩ := mem_image.1 k; mem_map.2 ⟨(fun i => ∑ j, op μ (f.fromRows g i j) (x j)).uncurry, mem_image.2 ⟨x, k, fun _ => rfl⟩,
        funext fun p => by simpa [r] using (congrFun (e p.1) p.2).symm⟩
    have := len_inf_eq _ _ _ ((inf_of_le_right le).symm ▸ image_within p (f.fromRows g) θ)
    rw [inf_of_le_right le, ← len_map _ _ _ (e ▸ image_within p g θ), e] at this; linarith
  rw [eq p, eq fun j => (l j).trans (p j)]
  exact len_mono (inf_le_inf_right _ (image_mono l)) le_rfl (inf_le_left.trans_within (image_within p ..))

theorem image_blocks (p : ∀ j, X j ≤ ball 0) (q : ∀ j, Z j ≤ ball 0) (f : Matrix a b (Bop K)) (g : Matrix c d (Bop K)) (h) :
    len (image (Sum.elim X Z) (.fromBlocks f 0 0 g)) (ball θ) ≤ len (image X f) (ball θ) + len (image Z g) (ball θ) ∧
      len (image X f) (ball θ) + len (image Z g) (ball θ) ≤ len (image (Sum.elim X Z) (.fromBlocks f h 0 g)) (ball θ) := by
  have w h := image_within (X := Sum.elim X Z) (Sum.rec p q) (.fromBlocks f h 0 g)
  let l (x : a × μ) : (a ⊕ c) × μ := (.inl x.1, x.2)
  let r (x : c × μ) : (a ⊕ c) × μ := (.inr x.1, x.2)
  have le {κ : Type} [Finite κ] (e : κ → (a ⊕ c) × μ) : ball θ ≤ (ball θ : K.Mod κ).comap (.pull e) := fun _ h => by simpa using! pull_ball h e
  have := le l; have := le r
  constructor
  · have := w 0 θ; have := image_within p f θ; have := image_within q g θ
    have e : (ball θ : K.Mod _) = (ball θ : K.Mod _).comap (.pull l) ⊓ (ball θ : K.Mod _).comap (.pull r) := (le_inf (le l) (le r)).antisymm fun x k => mem_ball_iff.2 fun
      | (.inl i, s) => by simpa using mem_ball_iff.1 (mem_comap.1 k.1) (i, s)
      | (.inr i, s) => by simpa using mem_ball_iff.1 (mem_comap.1 k.2) (i, s)
    set M := image (Sum.elim X Z) (.fromBlocks f 0 0 g)
    refine ((congrArg _ e).trans_le (len_inf_le M _ _ (e ▸ w 0 θ))).trans ?_
    rw [← len_map (.pull l) M (ball θ), ← len_map (.pull r) M (ball θ)]
    refine add_le_add (len_mono ?_ le_rfl) (len_mono ?_ le_rfl) <;> intro _ n <;> obtain ⟨z, k, rfl⟩ := mem_map.1 n <;> obtain ⟨x, k, e⟩ := mem_image.1 k
    exacts [mem_image.2 ⟨_, (k <| .inl ·), fun i => by simpa [l] using e (.inl i)⟩, mem_image.2 ⟨_, (k <| .inr ·), fun i => by simpa [r] using e (.inr i)⟩]
  have w := w h 0
  set M := image (Sum.elim X Z) (.fromBlocks f h 0 g)
  have mem (x : _ → μ → _) k : (fun i => ∑ j, op μ (Matrix.fromBlocks f h 0 g i j) (x j)).uncurry ∈ M := mem_image.2 ⟨x, k, fun _ => rfl⟩
  have s := len_split ((ball θ : K.Mod _).comap (.pull r)) (inf_le_left (a := M) (b := ball θ))
  rw [sup_of_le_right (inf_le_right.trans (le r))] at s
  refine le_trans (add_le_add ?_ (len_pull_le r w fun z k => ?_)) (s.le.trans ((len_inf_le M M (ball θ)).trans (by simp)))
  · refine (len_pull_le (M := M ⊓ (ball θ : K.Mod _).comap (.pull r)) l (by within) fun z k => ?_).trans (len_mono le_rfl (inf_le_right.trans (le l)))
    obtain ⟨x, k, e⟩ := mem_image.1 k
    refine ⟨_, ⟨mem (Sum.elim x 0) (Sum.rec k fun _ => zero_mem _), mem_comap.2 ?_⟩, funext fun p => by simpa [l] using (congrFun (e p.1) p.2).symm⟩
    convert zero_mem (ball θ : K.Mod (c × μ)); ext; simp [r]
  · obtain ⟨x, k, e⟩ := mem_image.1 k
    exact ⟨_, mem (Sum.elim 0 x) (Sum.rec (fun _ => zero_mem _) k), funext fun p => by simpa [r] using (congrFun (e p.1) p.2).symm⟩

end SteinbergForms.Canonical.Forms
