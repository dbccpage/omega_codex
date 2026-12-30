import Gln.GaussianModel.Foundations.CurveSquare.Factor
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A A' B B' N X X' Y Y' : L.Sub Unit} {S S' : Set Site} {J J' : C.Div} {u : ℝ}

theorem inf_sup (i : Indep X A) (j : Indep Y A) : X ⊓ Y ⊔ A = (X ⊔ A) ⊓ (Y ⊔ A) := by simpa using inf_sup_pow i j

theorem corner_eq (l : X' ≤ X) (l' : Y' ≤ Y) : (X ⊔ Y') ⊓ (X' ⊔ Y) = X ⊓ Y ⊔ (X' ⊔ Y') := by
  rw [sup_comm X, sup_inf_assoc_of_le _ (l'.trans le_sup_right), inf_comm, sup_inf_assoc_of_le _ l, inf_comm]; ac_rfl

theorem corner_inf (l : X' ≤ X) (l' : Y' ≤ Y) (i : Indep (X'.prod X) (Y'.prod Y)) : X ⊓ Y ⊓ (X' ⊔ Y') = X' ⊓ Y ⊔ X ⊓ Y' := by
  rw [inf_right_comm, inf_comm X, sup_inf_assoc_of_le _ l, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans l'), inf_comm, sup_comm]

theorem corner (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) :
    Adds X' X Y' Y (X' ⊔ Y') (X ⊓ Y ⊔ (X' ⊔ Y')) ∧ ht (X ⊓ Y) + ht (X' ⊔ Y') ≤ ht (X ⊓ Y ⊔ (X' ⊔ Y')) + ht (X ⊓ Y ⊓ (X' ⊔ Y')) := by
  have ⟨a', a, l⟩ := h; have ⟨b', b, l'⟩ := h'
  have p := adds_inf h h'
  rw [← corner_inf l l' (by indep)] at p
  have k : ht (X ⊓ Y) + ht (X' ⊔ Y') ≤ ht (X ⊓ Y ⊔ (X' ⊔ Y')) + ht (X ⊓ Y ⊓ (X' ⊔ Y')) := by
    have e₁ := (adds_sup_pow h b').ht_eq; have e₂ := (adds_pow_quot h b).ht_eq
    have e₃ := ht_sup_add_inf (X := X ⊓ Y ⊔ (X' ⊔ Y')) (by in_class) a
    rw [show X ⊓ Y ⊔ (X' ⊔ Y') ⊔ X = X ⊔ Y' by order, show (X ⊓ Y ⊔ (X' ⊔ Y')) ⊓ X = X' ⊔ X ⊓ Y by
      rw [← corner_eq l l', inf_comm X Y, ← sup_inf_assoc_of_le _ l]; order] at e₃
    simp at e₁ e₂; linarith [p.ht_eq]
  exact ⟨p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨by in_class, by in_class, le_sup_right⟩ rfl rfl (by linarith)), k⟩

variable (C) in
def Core (S : Set Site) : Class L := C.Alg ⊓ (Bdl ⊓ On S)

namespace Core

theorem alg (h : Core C S A) : C.Alg A := h.1
theorem reg (h : Core C S A) : C.Reg A := C.alg_reg h.1
theorem bundle_of_core (h : Core C S A) : Bdl A := h.2.1
theorem on (h : Core C S A) : On S A := h.2.2
theorem mono (h : Core C S A) (l : S ⊆ S') : Core C S' A := ⟨h.1, h.2.1, On.mono h.2.2 l⟩
theorem inl (h : Core C S A) (S') : Core C (S ∪ S') A := mono h Set.subset_union_left
theorem inr (h : Core C S' A) (S) : Core C (S ∪ S') A := mono h Set.subset_union_right
theorem off {x : Factor C} (h : Core C S A) (d : Disjoint S x.sites) : x.Off A := ⟨reg h, On.compl (on h) d.symm⟩
theorem indep (h : Core C S A) (h' : Core C S' B) (d : Disjoint S S') : Indep A B := On.indep (on h) (on h') d
theorem of_const (c : C.Const A) (o : On S A) : Core C S A := ⟨C.const_alg c, C.subbundle_of_const c, o⟩

end Core

theorem indep_Γ (x : Factor C) (i : Indep X A) (o : On x.sitesᶜ X) : Indep X (x.Γ A) := by
  obtain ⟨S, a, k⟩ := i.symm
  exact (On.indep_compl (x.on_Γ Set.subset_union_left (On.inr a)) (Set.compl_union .. ▸ On.inter o k)).symm

theorem rk_Γ (x : Factor C) (o : x.Off A) : x.width * rk (x.Γ A) = x.width * rk A - ht A + h1 ⊥ A x.width := by
  have := h0_sub_h1 ⊥ A x.width; rw [x.rk_Γ A o]; simp at this; linarith

theorem h0_quot_le (x : Factor C) (o : x.Off A) (b : Bdl A) (c : C.Const N) (o' : On x.sitesᶜ N) (p : 0 ≤ u) (l : u ≤ x.width) :
    h0 (A ⊓ N) A u ≤ x.width * exc ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) N + h1 ⊥ (A ⊓ N) x.width := by
  have q : IsSubbundlePair (A ⊓ N) A := ⟨by member, b, inf_le_left⟩
  have e := h0_step q (-u); have b' := bundle_step q (-u); have l₁ := le_step q (-u); have l₂ := step_le q (-u)
  have f : x.Off (step (A ⊓ N) A (-u)) := ⟨C.reg_step (by member) o.1 q _, on_step q (by member) o.2 _⟩
  generalize step (A ⊓ N) A (-u) = X at *
  have r := rk_sup_add_inf X N; have h₁ := rk_sup_add_inf (x.Γ X) (x.Γ N)
  rw [← x.Γ_inf, x.Γ_eq N] at h₁
  rw [show X ⊓ N = A ⊓ N by order] at r h₁
  have n : N ≤ x.Γ (X ⊔ N) := (x.Γ_eq N).ge.trans (x.Γ_mono le_sup_right)
  have m := x.Γ_mono (le_sup_left : X ≤ X ⊔ N); have m' := x.Γ_mono l₂
  have h₂ : exc (x.Γ X ⊔ N) (x.T u ⊔ N) ≤ exc (x.Γ (X ⊔ N)) (x.Γ (X ⊔ N) ⊓ x.T u ⊔ N) := excess_mono₃ (sup_le m n) (by gcongr; simp)
  have h₃ := rk_sup_add_inf (x.Γ (X ⊔ N) ⊓ x.T u) N
  have h₄ : rk ((x.Γ X ⊔ N) ⊓ (x.T u ⊔ N)) ≤ rk ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) := by gcongr
  rw [excess_of_ge₂ (sup_le inf_le_left n), excess_eq_rank_sub_rank_inf₂] at h₂
  rw [inf_right_comm, inf_eq_right.2 n, Indep.rk_inf (R := N) x.indep'] at h₃
  have k : rk (x.Γ X) - rk (x.Γ (A ⊓ N)) - rk (x.Γ (X ⊔ N)) + rk (x.Γ (X ⊔ N) ⊓ x.T u) + rk N * (1 - rk (x.T u)) ≤ exc ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) N := by
    rw [excess_of_ge₂ (by simp)]; linarith
  have t := x.rk_T l; rw [max_eq_left p] at t; rw [neg_neg] at e
  linarith [mul_le_mul_of_nonneg_left k x.width_pos.le, rk_Γ x f, rk_Γ x (A := A ⊓ N) (by member), x.rk_Γ (X ⊔ N), x.rk_Γ_T (X ⊔ N) l,
    h0_le_add' (X ⊔ N) l, h1_nonneg (isSubbundlePair_bot b') x.width, congrArg (rk N * ·) t, congrArg ((x.width - u) * ·) r]

theorem le_of_len (x : Factor C) (d : Disjoint S x.sites) (b : Core C S B) (c : C.Const X) (o : On S X) (h : C.len J' B X ≤ 0) (J) :
    x.Γ B ⊓ x.van J ≤ X ⊔ x.van (J + J') :=
  excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| nonpos_of_mul_nonpos_right
    ((x.excess_le_length (Core.reg b) (Core.bundle_of_core b) (Core.off b d).2 c (On.compl o d.symm) J J').trans h) x.width_pos

variable [C.Wide]

variable (C) in
theorem exists_wider (s : S.Countable) : ∃ x : ℕ → Factor C, Tendsto (fun n => (x n).width) atTop atTop ∧ ∀ n, Disjoint S (x n).sites := by
  choose x l d using fun n : ℕ => C.exists_factor s n
  exact ⟨x, tendsto_atTop_mono l tendsto_natCast_atTop_atTop, d⟩

omit [C.Wide] in
theorem len_nonpos {x : ℕ → Factor C} (t : Tendsto (fun n => (x n).width) atTop atTop) (d : ∀ n, Disjoint S (x n).sites) (b : Core C S B)
    (c : C.Const X) (o : On S X) {e : ℝ → ℝ} (z : Tendsto e atTop (𝓝 0))
    (h : ∀ n, (x n).width * exc ((x n).Γ B) (X ⊔ (x n).van J) ≤ e (x n).width) : C.len J B X ≤ 0 := by
  have := (z.add ((tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core b))).comp (tendsto_atTop_add_const_right _ (-C.degree J) tendsto_id))).comp t
  rw [add_zero] at this
  exact ge_of_tendsto' this fun n =>
    ((x n).length_le_excess (Core.reg b) (Core.bundle_of_core b) (Core.off b (d n)).2 c (On.compl o (d n).symm) J).trans (add_le_add (h n) le_rfl)

theorem len_sup (s : S.Countable) (a : Core C S A) (a' : Core C S A') (c : C.Const X) (o : On S X) (p : ht A + ht A' ≤ ht (A ⊔ A') + ht (A ⊓ A'))
    (h : ∀ x : Factor C, Disjoint S x.sites → x.Γ A ⊔ x.Γ A' ≤ X ⊔ x.van J) : C.len J (A ⊔ A') X ≤ 0 := by
  obtain ⟨x, t, d⟩ := exists_wider C s
  have u := Class.sup _ a a'; have i := Class.inf _ a a'
  have z := (tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core u))).add (tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core i)))
  rw [add_zero] at z
  refine len_nonpos t d u c o z fun n => ?_
  specialize d n; generalize x n = x at d
  refine (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl (h x d)) x.width_pos.le).trans ?_
  rw [excess_of_ge₂ (sup_le (x.Γ_mono le_sup_left) (x.Γ_mono le_sup_right))]
  linarith [congrArg (x.width * ·) (x.Γ_inf A A' ▸ rk_sup_add_inf (x.Γ A) (x.Γ A')), congrArg (x.width * ·) (rk_sup_add_inf A A'),
    rk_Γ x (Core.off a d), rk_Γ x (Core.off a' d), rk_Γ x (Core.off u d), rk_Γ x (Core.off i d),
    h1_nonneg (isSubbundlePair_bot (Core.bundle_of_core a)) x.width, h1_nonneg (isSubbundlePair_bot (Core.bundle_of_core a')) x.width]

theorem len_corner (s : S.Countable) (s' : S'.Countable) (d : Disjoint S S') (a : Core C S A) (b : Core C S' B) (b' : Core C S' B')
    (c : C.Const X) (o : On S X) (c' : C.Const Y) (o' : On S' Y) (l : B' ≤ B) (l' : B' ≤ Y) (h : C.len J A X ≤ 0) (h' : C.len J' B Y ≤ 0) :
    C.len (J + J') ((A ⊔ B') ⊓ (X ⊔ B)) (X ⊔ Y) ≤ 0 := by
  have k := Core.of_const c o; have a' := Class.inf _ a k
  have u : On (S ∪ S') (X ⊔ Y) := Class.sup _ (On.inl o) (On.inr o')
  rw [show (A ⊔ B') ⊓ (X ⊔ B) = (A ⊔ B') ⊓ (A ⊓ X ⊔ B) by rw [inf_sup (Core.indep a b d) (Core.indep k b d)]; order, corner_eq inf_le_left l]
  refine len_sup (s.union s') (Class.inf _ (Core.inl a _) (Core.inr b _)) (Class.sup _ (Core.inl a' _) (Core.inr b' _)) (by in_class) u
    (corner ⟨Core.bundle_of_core a', Core.bundle_of_core a, inf_le_left⟩ ⟨Core.bundle_of_core b', Core.bundle_of_core b, l⟩ (Core.on a') (Core.on a)
      (On.compl (Core.on b') d) (On.compl (Core.on b) d)).2 fun x e => sup_le ?_ (le_sup_of_le_left ?_)
  · rw [Set.disjoint_union_left] at e
    calc x.Γ (A ⊓ B) ≤ (x.Γ B ⊔ X) ⊓ (x.van J ⊔ X) := by
          have := le_of_len x e.1 a c o h 0; simp only [Factor.van_zero, inf_top_eq, zero_add] at this; rw [x.Γ_inf]; order
      _ = x.Γ B ⊓ x.van J ⊔ X := (inf_sup (indep_Γ x (Core.indep k b d) (Core.off k e.1).2).symm (x.indep (x.on_van J) (Core.off k e.1).2)).symm
      _ ≤ _ := by have := le_of_len x e.2 b c' o' h' J; order
  · exact (x.Γ_mono (sup_le_sup inf_le_right l')).trans (x.Γ_const (by in_class) (On.compl u e.symm)).le

end GaussianFoundations.Rules.Compose
