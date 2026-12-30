import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace SteinbergRankThree.Constants.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {Ω Ω' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {T : Set Site} {m ε : ℝ} {K : α → Ω.Sub κ} {A B : α → Ω.Sub ι}
  {Γ Γ' : Ω.Sub (κ × ι)} {X Y : Ω.Sub ι}

noncomputable def glue (K : α → Ω.Sub κ) (A : α → Ω.Sub ι) : Ω.Sub (κ × ι) := inter fun a => (K a).left ι ⊔ (A a).right κ

variable [Tensor Ω] [Tensor Ω']

structure Cells (T : Set Site) (m : ℝ) (K : α → Ω.Sub κ) : Prop where
  pos : 0 < m
  card : Fintype.card α * m = Nat.card κ
  on (a) : On T (K a)
  rk_eq (a) : rk (K a) = Nat.card κ - m
  inter_eq : inter K = ⊥

theorem excess_inter_le₂ (A B : α → Ω.Sub ι) : exc (inter A) (inter B) ≤ ∑ a, exc (A a) (B a) := by
  classical
  have e (A : α → Ω.Sub ι) : inter A = univ.inf A := by ext; simp
  rw [e, e]
  induction (univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a s n h => rw [inf_insert, inf_insert, sum_insert n]; linarith [excess_inf_inf (A a) (s.inf A) (B a) (s.inf B)]

theorem left_sup_inf {K : Ω.Sub κ} (k : On T K) (x : On Tᶜ X) (y : On Tᶜ Y) :
    K.left ι ⊔ (X ⊓ Y).right κ = (K.left ι ⊔ X.right κ) ⊓ (K.left ι ⊔ Y.right κ) := by
  refine eq_of_le_of_rk_le (le_inf (sup_le_sup_left (fun _ => by simp +contextual) _) (sup_le_sup_left (fun _ => by simp +contextual) _)) ?_
  have := rk_sup_add_inf (K.left ι ⊔ X.right κ) (K.left ι ⊔ Y.right κ)
  have r {X : Ω.Sub ι} (x : On Tᶜ X) := rk_left_sup_right (On.indep_compl k x)
  rw [← sup_sup_distrib_left, ← right_sup, r x, r y, r ((On _).sup x y)] at this
  rw [r ((On _).inf x y)]
  linear_combination this - (Nat.card κ - rk K) * rk_sup_add_inf X Y

namespace Cells
variable (h : Cells T m K)
include h

theorem rk_glue (o : ∀ a, On Tᶜ (A a)) : rk (glue K A) = m * ∑ a, rk (A a) := by
  have r a : rk ((K a).left ι ⊔ (A a).right κ) = Nat.card ι * (Nat.card κ - m) + m * rk (A a) := by
    rw [rk_left_sup_right (On.indep_compl (h.on a) (o a)), h.rk_eq]; ring
  have bot : (inter fun a => (K a).left ι) = ⊥ := le_bot_iff.1 fun x k => mem_bot.2 <| funext fun p =>
    congrFun (mem_bot.1 (h.inter_eq.le (mem_inter.2 fun a => mem_left.1 (mem_inter.1 k a) p.2))) p.1
  have top : (inter fun _ : α => (⊤ : Ω.Sub (κ × ι))) = ⊤ := by ext; simp
  have up := excess_inter_le₂ (fun a => (K a).left ι ⊔ (A a).right κ) fun a => (K a).left ι
  have down := excess_inter_le₂ (fun _ => ⊤) fun a => (K a).left ι ⊔ (A a).right κ
  simp only [bot, excess_bot₂, excess_of_ge₂ le_sup_left, r, rk_left, h.rk_eq, add_sub_cancel_left, ← mul_sum] at up
  simp only [top, excess_of_ge₂ le_top, r, rk_top, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Nat.card_prod,
    Nat.cast_mul] at down
  exact up.antisymm (by linear_combination down + Nat.card ι * h.card)

theorem glue_inf (o : ∀ a, On Tᶜ (A a)) (o' : ∀ a, On Tᶜ (B a)) : glue K A ⊓ glue K B = glue K fun a => A a ⊓ B a := by
  ext; simp [glue, left_sup_inf (h.on _) (o _) (o' _), forall_and]

theorem glue_const (o : On Tᶜ X) : (glue K fun _ => X) = X.right κ :=
  .symm <| eq_of_le_of_rk_le (fun _ k => mem_inter.2 fun _ => SetLike.le_def.1 le_sup_right k) <| by
    rw [h.rk_glue fun _ => o, rk_right, ← h.card]; simp; linarith

theorem dist_glue (o : ∀ a, On Tᶜ (A a)) (o' : ∀ a, On Tᶜ (B a)) : dist (glue K A) (glue K B) = m * ∑ a, dist (A a) (B a) := by
  simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, h.glue_inf o o', h.glue_inf o' o, h.rk_glue o, h.rk_glue o', h.rk_glue fun a => (On _).inf (o a) (o' a),
    h.rk_glue fun a => (On _).inf (o' a) (o a), sum_add_distrib, sum_sub_distrib]
  ring

end Cells

structure Presents (T : Set Site) (m ε : ℝ) (Γ : Ω.Sub (κ × ι)) (K : α → Ω.Sub κ) (A : α → Ω.Sub ι) : Prop extends Cells T m K where
  off (a) : On Tᶜ (A a)
  near : dist Γ (glue K A) ≤ ε * Nat.card κ

namespace Presents
variable (h : Presents T m ε Γ K A)
include h

theorem map {F : SubField Ω} (ξ : PartialFieldEmb F Ω') (g : F Γ) (k : ∀ a, F (K a)) (f : ∀ a, F (A a)) :
    Presents T m ε (ξ Γ) (fun a => ξ (K a)) fun a => ξ (A a) := by
  refine ⟨⟨h.pos, h.card, fun a => ξ.on (k a) (h.on a), fun a => (ξ.rk_eq (k a)).trans (h.rk_eq a), ?_⟩, fun a => ξ.on (f a) (h.off a), ?_⟩
  · rw [← PHom.map_inter _ k, h.inter_eq]; simp
  · have : ξ (glue K A) = glue (fun a => ξ (K a)) fun a => ξ (A a) := by
      rw [glue, PHom.map_inter _ fun a => F.sup (F.left (k a)) (F.right (f a))]
      exact congrArg inter (funext fun a => by simp [F.left (k a), F.right (f a), k a, f a])
    rw [← this, ξ.dist_eq g (by unfold glue; in_class)]; exact h.near

theorem of_near {δ : ℝ} (o : ∀ a, On Tᶜ (B a)) (d : ∀ a, dist (A a) (B a) ≤ δ) : Presents T m (ε + δ) Γ K B := by
  refine ⟨h.toCells, o, (dist_triangle _ (glue K A) _).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ _ fun a _ => d a) h.pos.le
  rw [card_univ, nsmul_eq_mul] at this
  rw [h.dist_glue h.off o]; linear_combination this + h.near + δ * h.card

theorem emb (φ : Emb Ω Ω) (k : ∀ a, φ (K a) = K a) (o : ∀ a, On Tᶜ (φ (A a))) : Presents T m ε (φ Γ) K fun a => φ (A a) :=
  ⟨h.toCells, o, by simpa [glue, k] using (φ.dist_eq ..).trans_le h.near⟩

theorem abs_sum_le [Nonempty α] (o : On Tᶜ X) : |∑ a, (rk (A a ⊓ X) - rk (Γ ⊓ X.right κ) / Nat.card κ)| ≤ Fintype.card α * ε := by
  have d := (abs_rk_sub_le ..).trans (dist_inf_inf (glue K A) (glue K fun _ => X) Γ (X.right κ))
  rw [h.glue_inf h.off fun _ => o, h.rk_glue fun a => (On _).inf (h.off a) o, h.glue_const o, dist_self, add_zero, dist_comm] at d
  have p := h.pos
  refine le_of_mul_le_mul_left ?_ p
  convert d.trans h.near using 1 <;> rw [← h.card]
  · nth_rw 1 [← abs_of_pos p]; rw [← abs_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; congr 1; field_simp
  · ring

theorem exists_dist_le [Nonempty α] (h' : Presents T m ε Γ' K B) (d : dist Γ Γ' ≤ ε * Nat.card κ) : ∃ a, dist (A a) (B a) ≤ 3 * ε := by
  have := dist_triangle4 (glue K A) Γ Γ' (glue K B)
  rw [h.dist_glue h.off h'.off, dist_comm _ Γ] at this
  simpa using exists_le_of_sum_le (f := fun a => dist (A a) (B a)) (g := fun _ => 3 * ε) univ_nonempty <| le_of_mul_le_mul_left (by
    rw [sum_const, card_univ, nsmul_eq_mul]; linear_combination this + h.near + h'.near + d - 3 * ε * h.card) h.pos

end Presents

theorem Cells.presents (h : Cells T m K) (o : ∀ a, On Tᶜ (A a)) (large : m * ∑ a, rk (A a) ≤ rk Γ + ε * Nat.card κ)
    (values : ∀ a, exc Γ ((K a).left ι ⊔ (A a).right κ) ≤ ε * m) : Presents T m (3 * ε) Γ K A := by
  have := (excess_inter_le₂ (fun _ => Γ) _).trans (sum_le_card_nsmul univ _ _ fun a _ => values a)
  have l : exc Γ (glue K A) ≤ exc (inter fun _ : α => Γ) (glue K A) := excess_mono₃ (fun _ k => mem_inter.2 fun _ => k) le_rfl
  rw [card_univ, nsmul_eq_mul, ← glue] at this
  exact ⟨h, o, by rw [dist_eq_two_mul_excess, h.rk_glue o]; linear_combination 2 * this + 2 * l + large + 2 * ε * h.card⟩

end SteinbergRankThree.Constants.Points
