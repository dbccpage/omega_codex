import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Chain

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces Finset

section
variable {Ω Ω' : Lin} {X U : ℕ → Ω.Sub Unit} {A N N' : Ω.Sub Unit} {R : Set Site} {m : ℕ}

def stair : ℕ → (ℕ → Ω.Sub Unit) → (ℕ → Ω.Sub Unit) → Ω.Sub Unit
  | 0, _, _ => ⊤
  | m + 1, X, U => (X 0 ⊔ U 0) ⊓ stair m (fun j => X (j + 1)) fun j => U (j + 1)

theorem stair_mem (P : Class Ω) (x : ∀ j, P (X j)) (u : ∀ j, P (U j)) : P (stair m X U) := by
  induction m generalizing X U with
  | zero => exact P.top
  | succ m h => exact Class.inf _ (Class.sup _ (x 0) (u 0)) (h (fun _ => x _) fun _ => u _)

theorem stair_mono {V} (l : ∀ j, U j ≤ V j) : stair m X U ≤ stair m X V := by
  induction m generalizing X U V with
  | zero => rfl
  | succ m h => exact inf_le_inf (sup_le_sup_left (l 0) _) (h fun _ => l _)

theorem le_stair (l : ∀ j, A ≤ X j ⊔ U j) : A ≤ stair m X U := by
  induction m generalizing X U with
  | zero => exact le_top
  | succ m h => exact le_inf (l 0) (h fun _ => l _)

theorem stair_le (t : X m = ⊤) : stair m X U ≤ X 0 ⊔ U 0 := by cases m <;> simp [stair, t]

theorem map_stair [Tensor Ω] [Tensor Ω'] (f : SitedFieldEmbedding Ω Ω') : f (stair m X U) = stair m (fun j => f (X j)) fun j => f (U j) := by
  induction m generalizing X U <;> simp [stair, *]

theorem excess_staircase₂ [Tensor Ω] (n : On R N) (n' : On Rᶜ N') (x : ∀ j, On R (X j)) (u : ∀ j, On Rᶜ (U j)) (up : ∀ j, X j ≤ X (j + 1))
    (down : ∀ j, U (j + 1) ≤ U j) (t : X m = ⊤) :
    exc (N ⊓ N') (stair m X U) = ∑ j ∈ range m, (exc N (X j) - exc N (X (j + 1))) * exc N' (U j) := by
  induction m generalizing X U with
  | zero => simp [stair]
  | succ m h =>
    rw [stair, inf_comm (X 0 ⊔ _), Hulls.excess_inf_eq_add₂, sum_range_succ', h (X := fun j => X (j + 1)) (U := fun j => U (j + 1)) (fun _ => x _) (fun _ => u _)
      (fun _ => up _) (fun _ => down _) t, add_right_inj, show exc N (X 0) - exc N (X (0 + 1)) = exc (N ⊓ X 1) (X 0) by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, up 0]]
    apply le_antisymm
    · rw [← excess_kernel_inf_sup n (x 1) (x 0) n' (u 0)]
      exact excess_mono₃ (inf_le_inf_left _ ((stair_le (X := fun j => X (j + 1)) (U := fun j => U (j + 1)) t).trans (sup_le_sup_left (down 0) _))) le_rfl
    · rw [← excess_inf_sup_of_on_compl₂ (Class.inf _ n (x 1)) (x 0) n' (u 0), inf_right_comm]
      exact excess_mono₃ (inf_le_inf_left _ (le_stair fun j => le_sup_of_le_left (monotone_nat_of_le_succ up (by simp)))) le_rfl

end

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B C A' B' Z : (Fun k).Sub Unit} {μ ν : ℝ} {R : Set Site}

variable (S) in
structure Layer (A B : (Fun k).Sub Unit) (μ : ℝ) : Prop where
  lower : S.V.Subsheaf A
  upper : S.V.Subsheaf B
  le : A ≤ B
  bound : S.SlopeBound (1, 0) A B μ

theorem _root_.SteinbergRankThree.Descent.Pieces.Gentle.layer (h : Gentle S A μ) : Layer S A ⊤ μ := ⟨h.1, Class.top _, le_top, h.2⟩

theorem height_const (c : S.V.const A) : height S A = 0 := by simp [height, Surf.Chern.const c]
theorem height_nonneg (A) : 0 ≤ height S A := (S.nef_rulings zero_le_one).dot_nonneg (Surf.nef_chern A)

namespace Layer

theorem gentle (h : Layer S A ⊤ μ) : Gentle S A μ := ⟨h.1, h.bound⟩
theorem refl (a : S.V.Subsheaf A) : Layer S A A μ := ⟨a, a, le_rfl, fun _ _ l u => by simp [u.antisymm l]⟩

theorem whole (z : 0 ≤ μ) : Layer S ⊥ ⊤ μ := ⟨Class.bot _, Class.top _, le_top, fun Y _ l _ => by
  linarith [height_const (S := S) (Class.bot _), height_nonneg (S := S) Y, mul_nonneg z (sub_nonneg.2 (rk_mono l))]⟩

variable (h : Layer S A B μ)
include h

theorem mono (l : μ ≤ ν) : Layer S A B ν :=
  { h with bound := fun _ y a t => (h.bound y a t).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono a))) }

protected theorem perm (g) : Layer S (perm g A) (perm g B) μ := ⟨by simpa using h.1, by simpa using h.2, (perm g).mono h.le, fun Y y a b => by
  simpa [← Surf.poles_eq_chern] using h.bound (Y := perm g⁻¹ Y) (by simpa) (by simpa using (perm g⁻¹).mono a) (by simpa using (perm g⁻¹).mono b)⟩

theorem inf (c : S.V.Subsheaf C) : Layer S (A ⊓ C) (B ⊓ C) μ := ⟨Class.inf _ h.1 c, Class.inf _ h.2 c, inf_le_inf_right _ h.le, fun Y y a b => by
  rw [show A ⊓ C = A ⊓ Y by order]
  linear_combination h.bound (Class.sup _ h.1 y) le_sup_left (sup_le h.le (b.trans inf_le_left)) + height_submodular h.1 y + μ * rk_sup_add_inf A Y⟩

theorem two (h' : Layer S B C ν) (z : S.V.Subsheaf Z) (a : A ≤ Z) (c : Z ≤ C) : height S A - height S Z ≤ μ * (rk Z - rk A) + (ν - μ) * exc Z B := by
  rw [exc]
  linear_combination h.bound (Class.inf _ z h.2) (le_inf a h.le) inf_le_right + h'.bound (Class.sup _ z h.2) le_sup_right (sup_le c h'.le) +
    height_submodular z h.2 + μ * rk_sup_add_inf Z B

theorem trans (h' : Layer S B C μ) : Layer S A C μ := ⟨h.1, h'.2, h.le.trans h'.le, fun _ z a c => by linarith [h.two h' z a c]⟩

theorem mul (h' : Layer S A' B' ν) (a : On R A) (b : On R B) (a' : On Rᶜ A') (b' : On Rᶜ B') : Layer S (A ⊔ A') ((A ⊔ B') ⊓ (B ⊔ A')) (μ + ν) := by
  rw [sup_inf_assoc_of_le _ (le_sup_of_le_left h.le), ← inf_sup_assoc_of_le _ h'.le, inf_comm, sup_comm (B ⊓ B'), ← sup_assoc]
  have s := Class.sup _ h.1 h'.1
  exact ⟨s, Class.sup _ s (Class.inf _ h.2 h'.2), le_sup_left, h.bound.mul h'.bound h.1 h.2 h'.1 h'.2 h.le h'.le ⟨a, b⟩ ⟨a', b'⟩⟩

theorem exists_gentle (b : S.V.const B) : ∃ C, Gentle S C μ ∧ B ⊓ C = A := by
  obtain ⟨C, c, i⟩ := S.rich.exists_isCompl (le_baseConstantPart b)
  have s := Surf.subsheaf_const c
  have eq : (A ⊔ C) ⊓ B = A := by rw [sup_inf_assoc_of_le _ h.le, i.symm.inf_eq_bot, sup_bot_eq]
  refine ⟨A ⊔ C, ⟨Class.sup _ h.1 s, fun Z z l _ => ?_⟩, by rwa [inf_comm]⟩
  have r {Z} (l : C ≤ Z) : rk (⊤ : (Fun k).Sub Unit) + rk (Z ⊓ B) = rk Z + rk B := by rw [← rk_sup_add_inf Z, (i.symm.2.mono_left l).eq_top]
  have r' := r (le_sup_right (a := A))
  rw [eq] at r'
  linear_combination h.bound (Class.inf _ z h.2) (le_inf (le_sup_left.trans l) h.le) inf_le_right + height_submodular z h.2 + height_submodular h.1 s +
    height_const b + height_const c + height_nonneg (S := S) (Z ⊔ B) + height_nonneg (S := S) (A ⊓ C) + μ * (r (le_sup_right.trans l) - r')

end Layer

theorem Layer.map {K F : RankTwoForms.Ground} {A B} (h : Layer K.S A B μ) (e : K.Hom F) : Layer F.S (Fun.map e.emb A) (Fun.map e.emb B) μ :=
  ⟨subsheaf_map e h.1, subsheaf_map e h.2, (Fun.map e.emb).mono h.le, safe_one e h.1 h.2 h.le h.bound⟩

theorem layer_stair {X U V : ℕ → _} {μ ν : ℕ → ℝ} {m c} (a : ∀ j, Layer S (X j) (X (j + 1)) (μ j)) (b : ∀ j, Layer S (U j) (V j) (ν j))
    (x : ∀ j, On R (X j)) (u : ∀ j, On Rᶜ (U j)) (v : ∀ j, On Rᶜ (V j)) (down : ∀ j, U (j + 1) ≤ U j) (t : X m = ⊤) (le : ∀ j < m, μ j + ν j ≤ c) :
    Layer S (stair m X U) (stair m X V) c := by
  induction m generalizing X U V μ ν with
  | zero => exact .refl (Class.top _)
  | succ m h =>
    replace h := h (X := fun j => X (j + 1)) (fun j => a (j + 1)) (fun j => b (j + 1)) (fun _ => x _) (fun _ => u _) (fun _ => v _) (fun _ => down _) t
      fun j l => le _ (by simpa)
    have g := (((a 0).mul (b 0) (x _) (x _) (u _) (v _)).mono (le 0 (by simp))).inf h.1
    rw [inf_assoc, inf_of_le_right ((stair_le (X := fun j => X (j + 1)) (U := fun j => U (j + 1)) t).trans (sup_le_sup_left (down 0) _))] at g
    exact g.trans (by simpa only [stair, inf_comm] using h.inf (Class.sup _ (a 0).1 (b 0).2))

end SteinbergRankThree.Descent.Graded
