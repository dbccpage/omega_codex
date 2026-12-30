import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Reduction
import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open MetricLattice Set

namespace FontaineMazurTheory.Format

variable {Λ : DepthSpace} {G : Ground Λ} {J : Type*} {A A' A'' B C : G.Lat} {Z Z' Z'' : J → G.Lat} {θ θ' : ℝ}

def times (A Z : G.Lat) (S : G.Sub) : G.Lat := (G.tensor.right S).cut (G.tensor.lat Z G.o) (G.tensor.lat A G.o)

variable (G J) in
inductive Expr
  | atom (j : J) (S : G.Sub)
  | sup (σ τ : Expr)
  | inf (σ τ : Expr)

def Expr.eval (A : G.Lat) (Z : J → G.Lat) : Expr G J → G.Lat
  | .atom j S => times A (Z j) S
  | .sup σ τ => σ.eval A Z ⊔ τ.eval A Z
  | .inf σ τ => σ.eval A Z ⊓ τ.eval A Z

def Similar (θ : ℝ) (A : G.Lat) (Z : J → G.Lat) (A' : G.Lat) (Z' : J → G.Lat) : Prop :=
  ∀ τ : Expr G J, val (τ.eval A' Z') - val A' = θ * (val (τ.eval A Z) - val A)

theorem Similar.trans (h : Similar θ A Z A' Z') (h' : Similar θ' A' Z' A'' Z'') : Similar (θ' * θ) A Z A'' Z'' := fun τ => by
  rw [h' τ, h τ, mul_assoc]

theorem Similar.sup' (h : Similar θ A Z A' Z') {ι : Type*} {s : Finset ι} (ne : s.Nonempty) (j : ι → J) (S : ι → G.Sub) :
    val (s.sup' ne fun i => times A' (Z' (j i)) (S i)) - val A' = θ * (val (s.sup' ne fun i => times A (Z (j i)) (S i)) - val A) := by
  obtain ⟨τ, eq⟩ : ∃ τ : Expr G J, ∀ A Z, τ.eval A Z = s.sup' ne fun i => times A (Z (j i)) (S i) := by
    induction ne using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨.atom (j i) (S i), fun _ _ => rfl⟩
    | cons i s _ ne ih => exact ⟨.sup (.atom (j i) (S i)) ih.choose, fun _ _ => by rw [Finset.sup'_cons ne, ← ih.choose_spec]; rfl⟩
  simpa only [eq] using h τ

theorem Expr.eval_mem (le : A ≤ B) (inside : ∀ j, Z j ≤ B) (τ : Expr G J) :
    τ.eval A Z ∈ Icc (G.tensor.lat A G.o) (G.tensor.lat B G.o) := by
  induction τ with
  | atom j S => exact ⟨Bundle.Sub.le_cut .., (Bundle.Sub.cut_le_sup ..).trans (sup_le (by grw [inside j]) (by grw [le]))⟩
  | sup _ _ h h' => exact ⟨le_sup_of_le_left h.1, sup_le h.2 h'.2⟩
  | inf _ _ h h' => exact ⟨le_inf h.1 h'.1, inf_le_of_left_le h.2⟩

theorem times_sup (A Z C : G.Lat) (S : G.Sub) : times (A ⊔ C) (Z ⊔ C) S = times A Z S ⊔ G.tensor.lat C G.o := by
  refine (G.tensor.swap.cut_lat_sup S G.o Z C _).trans ?_
  simp only [Tensor.swap_left, Tensor.swap_lat, times, Tensor.sup_lat]
  rw [Bundle.Sub.cut_of_le _ le_sup_right, Bundle.Sub.cut_sup, Bundle.Sub.cut_sup, sup_idem]

theorem similar_sup (h : ∀ τ : Expr G J, val (τ.eval A Z ⊔ G.tensor.lat C G.o) - val (A ⊔ C) = θ * (val (τ.eval A Z) - val A)) :
    Similar θ A Z (A ⊔ C) (Z · ⊔ C) := fun τ => by
  suffices τ.eval (A ⊔ C) (Z · ⊔ C) = τ.eval A Z ⊔ G.tensor.lat C G.o from this ▸ h τ
  induction τ with
  | atom j S => exact times_sup ..
  | sup _ _ ih ih' => simp only [Expr.eval, ih, ih', ← sup_sup_distrib_right]
  | inf σ τ ih ih' =>
    have h1 := h (.sup σ τ)
    have h2 := h (.inf σ τ)
    have h3 := ValuedLattice.val_sup_add_val_inf (σ.eval A Z ⊔ G.tensor.lat C G.o) (τ.eval A Z ⊔ G.tensor.lat C G.o)
    simp only [Expr.eval, ih, ih', ← sup_sup_distrib_right] at h1 h2 h3 ⊢
    refine (eq_of_le_of_val_le (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) (le_of_eq ?_)).symm
    linear_combination h3 - h1 - h2 + h σ + h τ - θ * ValuedLattice.val_sup_add_val_inf (σ.eval A Z) (τ.eval A Z)

theorem similar_transpose (inside : ∀ j, Z j ≤ B) : Similar 1 (B ⊓ C) Z C (Z · ⊔ C) := by
  nth_rw 2 [← sup_eq_right.2 (inf_le_right (a := B) (b := C))]
  refine similar_sup fun τ => ?_
  obtain ⟨h1, h2⟩ := τ.eval_mem (inf_le_left (b := C)) inside
  have := ValuedLattice.val_sup_add_val_inf (τ.eval (B ⊓ C) Z) (G.tensor.lat C G.o)
  rw [le_antisymm ((inf_le_inf_right _ h2).trans (G.tensor.inf_lat ..).ge) (le_inf h1 (by gcongr; exact inf_le_right))] at this
  simp only [Tensor.val_lat, G.dim_eq, Bundle.val_o] at this
  rw [sup_eq_right.2 (inf_le_right (a := B))]
  linarith

theorem Expr.eval_rename (f : ℕ ↪ ℕ) (τ : Expr G J) : τ.eval ((G.rename f).lat A) (fun j => (G.rename f).lat (Z j)) =
    (G.rename (Move.both f (.refl ℕ))).lat (τ.eval A Z) := by
  induction τ with
  | atom j S =>
    simp only [eval, times, Embedding.lat_cut, G.lat_unit, G.right_eq, G.rename_rename_lat, G.rename_rename_sub,
      Move.even_trans_both, Move.odd_trans_both]
    rfl
  | sup _ _ ih ih' => simp only [eval, ih, ih', map_sup]
  | inf _ _ ih ih' => simp only [eval, ih, ih', map_inf]

theorem similar_rename (f : ℕ ↪ ℕ) : Similar 1 A Z ((G.rename f).lat A) fun j => (G.rename f).lat (Z j) := fun τ => by
  simp only [Expr.eval_rename, Embedding.val_lat, one_mul]

theorem val_rename_sup_red {f g : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ g n) {δ : Λ} (mem : A ∈ Icc (-δ +ᵥ G.o) G.o) (T : G.Sub) :
    val ((G.rename f).lat A ⊔ ((G.rename g).sub T).red δ) = (1 - val T) * val A := by
  have h1 := (G.tensorOn f g ne).swap.val_red_inf_lat mem T
  have h2 := (G.tensorOn f g ne).swap.val_red_inf_lat (right_mem_Icc.2 (mem.1.trans mem.2)) T
  simp only [Tensor.swap_left, Tensor.swap_lat, Ground.tensorOn_right, Ground.tensorOn_lat_o, Embedding.lat_o, Bundle.val_o] at h1 h2
  rw [inf_eq_left.2 (show Bundle.Sub.red δ _ ≤ _ from Bundle.Sub.cut_le _ (mem.1.trans mem.2))] at h2
  rw [inf_comm] at h1
  linarith [ValuedLattice.val_sup_add_val_inf ((G.rename f).lat A) (((G.rename g).sub T).red δ), (G.rename f).val_lat A]

theorem similar_quotient {f g : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ g n) {δ : Λ} (mem : A ∈ Icc (-δ +ᵥ G.o) G.o) (inside : ∀ j, Z j ≤ G.o)
    (T : G.Sub) : Similar (1 - val T) A Z ((G.rename f).lat A ⊔ ((G.rename g).sub T).red δ)
      fun j => (G.rename f).lat (Z j) ⊔ ((G.rename g).sub T).red δ := by
  rw [← mul_one (1 - val T)]
  refine (similar_rename f).trans (similar_sup fun τ => ?_)
  obtain ⟨h1, h2⟩ := τ.eval_mem mem.2 inside
  rw [Expr.eval_rename, ← Tensor.red_left, G.left_eq, G.rename_rename_sub, val_rename_sup_red ne mem,
    val_rename_sup_red _ ⟨(G.tensor.swap.o_lat_mem mem).1.trans h1, h2.trans G.tensor.lat_o.le⟩, Embedding.val_lat, Embedding.val_lat, mul_sub]
  intro m n
  have := ne (m / 2) n
  change (if m % 2 = 0 then 2 * f (m / 2) else 2 * (m / 2) + 1) ≠ 2 * g n
  split_ifs <;> omega

end FontaineMazurTheory.Format
