import Gln.GaussianModel.Foundations.Lines.Calculus.Excess

namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

structure FinRank (S : Set Λ) (X : L) : Prop where
  lies : Lies S X
  ne_top : rank S X ≠ ∞

theorem FinRank.mono' (l : X ≤ Y) (h : FinRank S Y) (hX : Lies S X) : FinRank S X :=
  ⟨hX, ne_top_of_le_ne_top h.2 (rank_mono S l hX h.1)⟩
theorem finRank_bot : FinRank S (⊥ : L) := ⟨lies_bot, by simp⟩
theorem FinRank.sup (h : FinRank S X) (k : FinRank S Y) : FinRank S (X ⊔ Y) :=
  ⟨h.1.sup k.1, ne_top_of_le_ne_top (add_ne_top.2 ⟨h.2, k.2⟩) (excess_sup_le S X Y ⊥ h.1 k.1)⟩
theorem FinRank.inf_left (h : FinRank S X) (k : Lies S Y) : FinRank S (X ⊓ Y) := h.mono' inf_le_left (h.1.inf k)
theorem FinRank.inf_right (h : FinRank S Y) (k : Lies S X) : FinRank S (X ⊓ Y) := h.mono' inf_le_right (k.inf h.1)
theorem FinRank.proj (h : IsCompl C K) (k : FinRank S X) (hC : Lies S C) (hK : Lies S K) : FinRank S (proj C K X) :=
  ⟨lies_proj hC hK k.1, ne_top_of_le_ne_top k.2 ((rank_proj S h hC hK k.1).trans_le (excess_le_rank S X K k.1))⟩
theorem FinRank.mul' (h : FinRank S X) (k : FinRank T Y) (d : Disjoint S T) (e : S ∪ T = U) : FinRank U (X ⊓ Y) := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  exact ⟨by legs, rank_mul S T d e a b ▸ mul_ne_top h k⟩
theorem FinRank.union (h : FinRank S X) (k : FinRank T Y) (d : Disjoint S T) : FinRank (S ∪ T) (X ⊓ Y) := h.mul' k d rfl
theorem FinRank.congr (h : FinRank S X) (e : S = T) : FinRank T X := e ▸ h
theorem finRank_biSup {s : Finset α} {X : α → L} (h : ∀ n ∈ s, FinRank S (X n)) : FinRank S (⨆ n ∈ s, X n) :=
  s.sup_eq_iSup X ▸ Finset.sup_induction finRank_bot (fun _ a _ b => a.sup b) h

private theorem rank_deg (A : Graded L i) (t) : rank {i} (A.deg t) = .ofReal (A.unit * t) := by
  simpa [A.flag_x.top] using A.rank_piece t le_rfl

theorem Graded.finRank_deg (A : Graded L i) (t) : FinRank {i} (A.deg t) := ⟨A.lies_deg t, rank_deg A t ▸ ofReal_ne_top⟩

theorem Graded.finRank_total (A : Graded L i) (B : Graded L j) (t) (h : i ≠ j) : FinRank {i, j} (total A.deg B.deg t) := by
  have z {i} (A : Graded L i) {s} (h : s ≤ 0) : A.deg s = ⊥ := by
    rw [← rank_eq_zero {i}, rank_deg, ofReal_eq_zero]; nlinarith [A.unit_pos]
  refine ((A.finRank_deg t).mul' (B.finRank_deg t) (by legs) (by legs)).mono' (iSup_le fun s => ?_) (by legs)
  obtain a | a := le_total s 0; · simp [z A a]
  obtain b | b := le_total (t - s) 0; · simp [z B b]
  exact inf_le_inf (A.mono (by linarith)) (B.mono (by linarith))

syntax "fin_atom" : tactic
syntax "fin_prod" : tactic
syntax "fin_search" "(" tactic ")" : tactic

macro_rules | `(tactic| fin_atom) => `(tactic| first
  | assumption | apply Graded.finRank_deg | apply Graded.finRank_total
  | solve_by_elim (maxDepth := 3) (transparency := .reducible) -exfalso -symm -intro -constructor only [*])
macro_rules | `(tactic| lies_atom) => `(tactic| (fail_if_success assumption); apply FinRank.lies; fin_atom)
macro_rules | `(tactic| fin_prod) => `(tactic| focus first
  | (with_reducible fin_atom) <;> first | with_reducible assumption | positivity | leg_sets
  | ((with_reducible apply FinRank.union); fin_prod; fin_prod; leg_sets)
  | ((with_reducible apply FinRank.inf_left); fin_prod; legs)
  | ((with_reducible apply FinRank.inf_right); fin_prod; legs))
macro_rules | `(tactic| fin_search ($t)) => `(tactic| focus first
  | with_reducible assumption
  | ((with_reducible apply FinRank.congr); fin_prod; first | with_reducible rfl | leg_sets)
  | with_reducible exact finRank_bot
  | ((with_reducible apply FinRank.sup); fin_search ($t); fin_search ($t))
  | ((with_reducible apply FinRank.inf_left); fin_search ($t); legs)
  | ((with_reducible apply FinRank.inf_right); fin_search ($t); legs)
  | ((with_reducible (apply FinRank.proj; assumption)); fin_search ($t); legs; legs)
  | ((with_reducible apply finRank_biSup); intros; fin_search ($t))
  | $t:tactic)
macro_rules | `(tactic| legs_step) => `(tactic| (with_reducible show FinRank _ _);
  fin_search (((with_reducible (apply FinRank.mono'; assumption)); fin_search (fail); legs)))

theorem FinRank.mono (h : FinRank S Y) (l : X ≤ Y) (hX : Lies S X := by legs) : FinRank S X := h.mono' l hX
theorem FinRank.mul (h : FinRank S X) (k : FinRank T Y) (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) :
    FinRank U (X ⊓ Y) := h.mul' k d e

theorem rk_of_rank {a : ℝ} (h : rank S X = .ofReal a) : rk S X = max a 0 := by rw [rk, h, toReal_ofReal']
theorem realExcess_eq_max_of_excess {a : ℝ} (h : excess S X Y = .ofReal a) : exc S X Y = max a 0 := by rw [exc, h, toReal_ofReal']
theorem finRank_of_le {a : ℝ} (h : rank S X ≤ .ofReal a) (hX : Lies S X := by legs) : FinRank S X :=
  ⟨hX, ne_top_of_le_ne_top ofReal_ne_top h⟩

variable (S)
@[simp] theorem realExcess_bot (X : L) : exc S X ⊥ = rk S X := rfl
@[simp] theorem rk_bot : rk S (⊥ : L) = 0 := by simp [rk]
theorem realExcess_nonneg (X Y : L) : 0 ≤ exc S X Y := toReal_nonneg
theorem rk_nonneg (X : L) : 0 ≤ rk S X := toReal_nonneg
theorem excess_ne_top (X Y : L) (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : excess S X Y ≠ ∞ :=
  ne_top_of_le_ne_top hX.2 (excess_le_rank S X Y)
theorem ofReal_realExcess (X Y : L) (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : .ofReal (exc S X Y) = excess S X Y :=
  ofReal_toReal (excess_ne_top S X Y)
theorem ofReal_rk (X : L) (hX : FinRank S X := by legs) : .ofReal (rk S X) = rank S X := ofReal_toReal hX.2
theorem realExcess_eq (X Y : L) (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : exc S X Y = rk S X - rk S (X ⊓ Y) := by
  rw [rk, ← excess_add_rank_inf S X Y, toReal_add (excess_ne_top S X Y) (hX.inf_left hY).2, exc, rk, add_sub_cancel_right]
theorem realExcess_of_ge (l : Y ≤ X) (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : exc S X Y = rk S X - rk S Y := by
  rw [realExcess_eq S X Y, inf_eq_right.2 l]
theorem realExcess_eq_zero (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : exc S X Y = 0 ↔ X ≤ Y := by
  rw [exc, toReal_eq_zero_iff, or_iff_left (excess_ne_top S X Y), excess_eq_zero S]
theorem realExcess_pos (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : 0 < exc S X Y ↔ ¬X ≤ Y :=
  (realExcess_nonneg S X Y).lt_iff_ne'.trans (realExcess_eq_zero S).not
theorem rk_eq_zero (hX : FinRank S X := by legs) : rk S X = 0 ↔ X = ⊥ := (realExcess_eq_zero S hX lies_bot).trans le_bot_iff
theorem rk_pos (hX : FinRank S X := by legs) : 0 < rk S X ↔ X ≠ ⊥ := (realExcess_pos S hX lies_bot).trans le_bot_iff.not
theorem rk_mono (l : X ≤ Y) (hX : Lies S X := by legs) (hY : FinRank S Y := by legs) : rk S X ≤ rk S Y :=
  toReal_mono hY.2 (rank_mono S l)
theorem realExcess_mono (l : X ≤ X') (m : Y' ≤ Y) (hX : Lies S X := by legs) (hX' : FinRank S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : exc S X Y ≤ exc S X' Y' := toReal_mono (excess_ne_top S X' Y') (excess_mono S l m)
theorem realExcess_triangle (X Y Z : L) (hX : FinRank S X := by legs) (hY : FinRank S Y := by legs) (hZ : Lies S Z := by legs) :
    exc S X Z ≤ exc S X Y + exc S Y Z :=
  toReal_le_add (excess_triangle S X Y Z) (excess_ne_top S X Y) (excess_ne_top S Y Z)
theorem rk_sup_add_rk_inf (X Y : L) (hX : FinRank S X := by legs) (hY : FinRank S Y := by legs) :
    rk S (X ⊔ Y) + rk S (X ⊓ Y) = rk S X + rk S Y := by
  unfold rk; rw [← toReal_add hX.2 hY.2, ← toReal_add (hX.sup hY).2 (hX.inf_left hY.1).2, rank_sup_add_rank_inf S X Y]
theorem rk_sup_of_disjoint (d : Disjoint X Y) (hX : FinRank S X := by legs) (hY : FinRank S Y := by legs) :
    rk S (X ⊔ Y) = rk S X + rk S Y := by simpa [d.eq_bot] using rk_sup_add_rk_inf S X Y

theorem eq_of_rk_le (l : X ≤ Y) (h : rk S Y ≤ rk S X) (hX : Lies S X := by legs) (hY : FinRank S Y := by legs) : X = Y :=
  l.antisymm ((realExcess_eq_zero S).1 (by linarith [realExcess_of_ge S l, realExcess_nonneg S Y X]))
theorem eq_of_rank_le (l : X ≤ Y) (h : rank S Y ≤ rank S X) (hX : FinRank S X := by legs) (hY : Lies S Y := by legs) : X = Y :=
  eq_of_rk_le S l (toReal_mono hX.2 h) hX.1 ⟨hY, ne_top_of_le_ne_top hX.2 h⟩
theorem eq_of_corank_le (l : X ≤ Y) (h : excess S ⊤ X ≤ excess S ⊤ Y) (f : excess S ⊤ Y ≠ ∞) (hX : Lies S X := by legs)
    (hY : Lies S Y := by legs) : X = Y := by
  rw [excess_add S le_top l] at h
  exact l.antisymm ((excess_eq_zero S).1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left f (by rwa [add_zero]))))

end GaussianFoundations.Lines
