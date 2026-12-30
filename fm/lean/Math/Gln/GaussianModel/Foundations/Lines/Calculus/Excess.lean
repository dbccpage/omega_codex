import Gln.GaussianModel.Foundations.Lines.Calculus.Elements

noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {α : Type*} {R S T U : Set Λ} {i j : Λ}
  {X Y Z X' Y' V W C K C' K' : L}
include Λ

def exc (S : Set Λ) (X Y : L) : ℝ := (excess S X Y).toReal
def rk (S : Set Λ) (X : L) : ℝ := (rank S X).toReal
def gap (S : Set Λ) (X Y : L) : ℝ≥0∞ := excess S X Y + excess S Y X

variable (S)

theorem excess_eq_zero (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S X Y = 0 ↔ X ≤ Y :=
  Legs.excess_eq_zero hX hY
theorem excess_of_le (l : X ≤ Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S X Y = 0 :=
  (excess_eq_zero S).2 l
theorem rank_eq_zero (hX : Lies S X := by legs) : rank S X = 0 ↔ X = ⊥ := (excess_eq_zero S).trans le_bot_iff
@[simp] theorem rank_bot : rank S (⊥ : L) = 0 := excess_of_le S le_rfl
theorem excess_sup_self (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S (X ⊔ Y) Y = excess S X Y :=
  Legs.excess_sup hX hY
theorem excess_self_inf (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S X (X ⊓ Y) = excess S X Y :=
  Legs.excess_inf hX hY
theorem excess_add (l : Y ≤ X) (m : Z ≤ Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S X Z = excess S X Y + excess S Y Z := Legs.excess_add hX hY hZ l m

theorem excess_split (X : L) (m : Z ≤ Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S X Z = excess S X Y + excess S (X ⊓ Y) Z := by
  rw [← excess_self_inf S hX hZ, excess_add S (inf_le_left (b := Y)) (inf_le_inf_left X m), excess_self_inf S hX hY,
    ← excess_self_inf S (hX.inf hY) hZ, inf_assoc, inf_eq_right.2 m]

theorem excess_split' (Z : L) (l : Y ≤ X) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S X Z = excess S X (Y ⊔ Z) + excess S Y Z := by
  rw [← excess_sup_self S hX hZ, excess_add S (sup_le_sup_right l Z) le_sup_right, excess_sup_self S hY hZ,
    ← excess_sup_self S hX (hY.sup hZ), ← sup_assoc, sup_eq_left.2 l]

theorem excess_add_rank_inf (X Y : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    excess S X Y + rank S (X ⊓ Y) = rank S X := (excess_split S X bot_le).symm

theorem excess_add_rank (X Y : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    excess S X Y + rank S Y = rank S (X ⊔ Y) := by
  rw [← excess_sup_self S hX hY, ← excess_add S le_sup_right bot_le]

theorem rank_sup_add_rank_inf (X Y : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    rank S (X ⊔ Y) + rank S (X ⊓ Y) = rank S X + rank S Y := by
  rw [← excess_add_rank S X Y, ← excess_add_rank_inf S X Y, add_right_comm]

theorem corank_sup_add_corank_inf (l : X ≤ Z) (m : Y ≤ Z) (hX : Lies S X := by legs) (hY : Lies S Y := by legs)
    (hZ : Lies S Z := by legs) : excess S Z (X ⊔ Y) + excess S Z (X ⊓ Y) = excess S Z X + excess S Z Y := by
  rw [excess_add S l (inf_le_left (b := Y)), excess_self_inf S, excess_split' S Y l, add_left_comm]

theorem excess_of_disjoint (d : Disjoint X Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    excess S X Y = rank S X := by rw [← excess_self_inf S hX hY, d.eq_bot]
theorem rank_sup_of_disjoint (d : Disjoint X Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) :
    rank S (X ⊔ Y) = rank S X + rank S Y := by rw [← excess_add_rank S X Y, excess_of_disjoint S d]
theorem corank_of_isCompl (h : IsCompl C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) : excess S ⊤ K = rank S C := by
  rw [← h.sup_eq_top, excess_sup_self S, excess_of_disjoint S h.disjoint]

theorem excess_mono (l : X ≤ X') (m : Y' ≤ Y) (hX : Lies S X := by legs) (hX' : Lies S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : excess S X Y ≤ excess S X' Y' :=
  (le_self_add.trans (excess_split S X m).ge).trans (le_add_self.trans (excess_split' S Y' l).ge)
theorem rank_mono (l : X ≤ Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : rank S X ≤ rank S Y :=
  excess_mono S l le_rfl
theorem excess_le_rank (X Y : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S X Y ≤ rank S X :=
  excess_mono S le_rfl bot_le

theorem excess_triangle (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S X Z ≤ excess S X Y + excess S Y Z := by
  rw [excess_split S X (le_sup_right : Z ≤ Y ⊔ Z), ← excess_sup_self S hY hZ]
  exact add_le_add (excess_mono S le_rfl le_sup_left) (excess_mono S inf_le_right le_rfl)

theorem excess_sup_sup_le (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S (X ⊔ Z) (Y ⊔ Z) ≤ excess S X Y := calc
  _ ≤ excess S (X ⊔ (Y ⊔ Z)) (Y ⊔ Z) := excess_mono S (sup_le_sup_left le_sup_right _) le_rfl
  _ = excess S X (Y ⊔ Z) := excess_sup_self S
  _ ≤ _ := excess_mono S le_rfl le_sup_left

theorem excess_inf_inf_le (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S (X ⊓ Z) (Y ⊓ Z) ≤ excess S X Y := calc
  _ ≤ excess S (X ⊓ Z) (X ⊓ Z ⊓ Y) := excess_mono S le_rfl (by order)
  _ = excess S (X ⊓ Z) Y := excess_self_inf S
  _ ≤ _ := excess_mono S inf_le_left le_rfl

theorem excess_sup_sup_le_add (X X' Y Y' : L) (hX : Lies S X := by legs) (hX' : Lies S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : excess S (X ⊔ X') (Y ⊔ Y') ≤ excess S X Y + excess S X' Y' := by
  refine (excess_triangle S _ (Y ⊔ X') _).trans (add_le_add (excess_sup_sup_le S _ _ _) ?_)
  simpa only [sup_comm Y] using excess_sup_sup_le S X' Y' Y

theorem excess_inf_inf_le_add (X X' Y Y' : L) (hX : Lies S X := by legs) (hX' : Lies S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : excess S (X ⊓ X') (Y ⊓ Y') ≤ excess S X Y + excess S X' Y' := by
  refine (excess_triangle S _ (Y ⊓ X') _).trans (add_le_add (excess_inf_inf_le S _ _ _) ?_)
  simpa only [inf_comm Y] using excess_inf_inf_le S X' Y' Y

theorem excess_sup_le (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S (X ⊔ Y) Z ≤ excess S X Z + excess S Y Z := by simpa using excess_sup_sup_le_add S X Y Z Z
theorem excess_inf_le (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    excess S X (Y ⊓ Z) ≤ excess S X Y + excess S X Z := by simpa using excess_inf_inf_le_add S X X Y Z

theorem excess_proj_le (C K X Y : L) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hX : Lies S X := by legs)
    (hY : Lies S Y := by legs) : excess S (proj C K X) (proj C K Y) ≤ excess S X Y :=
  (excess_inf_inf_le S _ _ _).trans (excess_sup_sup_le S _ _ _)

theorem excess_proj (h : IsCompl C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hX : Lies S X := by legs)
    (hZ : Lies S Z := by legs) : excess S (proj C K X) Z = excess S X (Z ⊓ C ⊔ K) := by
  have a : proj C K X ⊓ (Z ⊓ C ⊔ K) = proj C K X ⊓ Z := by
    have := proj_of_le h.disjoint (inf_le_right (a := Z))
    unfold proj at *; rw [inf_right_comm, inf_assoc, this]; ac_rfl
  have b : proj C K X ⊔ (Z ⊓ C ⊔ K) = X ⊔ (Z ⊓ C ⊔ K) := by rw [sup_left_comm, proj_sup_ker h, sup_left_comm]
  rw [← excess_self_inf S (Y := Z), ← a, excess_self_inf S, ← excess_sup_self S, b, excess_sup_self S]

theorem rank_proj' (d : Disjoint C K) (l : X ≤ C ⊔ K) (hC : Lies S C := by legs) (hK : Lies S K := by legs)
    (hX : Lies S X := by legs) : rank S (proj C K X) = excess S X K := by
  rw [← excess_of_disjoint S (d.mono_left proj_le), ← excess_sup_self S, proj_sup_ker' l, excess_sup_self S]
theorem rank_proj (h : IsCompl C K) (hC : Lies S C := by legs) (hK : Lies S K := by legs) (hX : Lies S X := by legs) :
    rank S (proj C K X) = excess S X K := rank_proj' S h.disjoint (by simp [h.sup_eq_top])

theorem excess_layers (X : L) {u : ℕ → L} (a : Antitone u) (n : ℕ) (hX : Lies S X := by legs) (hu : ∀ k, Lies S (u k) := by legs) :
    excess S X (u n) = excess S X (u 0) + ∑ k ∈ Finset.range n, excess S (X ⊓ u k) (u (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [excess_split S X (a n.le_succ), ih, Finset.sum_range_succ, add_assoc]

theorem excess_biSup_le (s : Finset α) (X : α → L) (Y : L) (hX : ∀ n ∈ s, Lies S (X n) := by legs) (hY : Lies S Y := by legs) :
    excess S (⨆ n ∈ s, X n) Y ≤ ∑ n ∈ s, excess S (X n) Y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using excess_of_le S (bot_le (a := Y))
  | insert a s n ih =>
    obtain ⟨ha, hs⟩ := (Finset.forall_mem_insert ..).1 hX
    rw [Finset.iSup_insert, Finset.sum_insert n]
    exact (excess_sup_le S _ _ _).trans (add_le_add le_rfl (ih hs))

theorem excess_biInf_le (s : Finset α) (X : L) (Y : α → L) (hX : Lies S X := by legs) (hY : ∀ n ∈ s, Lies S (Y n) := by legs) :
    excess S X (⨅ n ∈ s, Y n) ≤ ∑ n ∈ s, excess S X (Y n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using excess_of_le S (le_top (a := X))
  | insert a s n ih =>
    obtain ⟨ha, hs⟩ := (Finset.forall_mem_insert ..).1 hY
    rw [Finset.iInf_insert, Finset.sum_insert n]
    exact (excess_inf_le S _ _ _).trans (add_le_add le_rfl (ih hs))

theorem gap_comm (X Y : L) : gap S X Y = gap S Y X := add_comm ..
theorem excess_le_gap (X Y : L) : excess S X Y ≤ gap S X Y := le_self_add
theorem gap_eq_zero (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : gap S X Y = 0 ↔ X = Y := by
  rw [gap, add_eq_zero, excess_eq_zero S, excess_eq_zero S, le_antisymm_iff]
theorem gap_self (hX : Lies S X := by legs) : gap S X X = 0 := (gap_eq_zero S).2 rfl
theorem gap_of_le (l : X ≤ Y) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : gap S X Y = excess S Y X := by
  rw [gap, excess_of_le S l, zero_add]
theorem gap_triangle (X Y Z : L) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) (hZ : Lies S Z := by legs) :
    gap S X Z ≤ gap S X Y + gap S Y Z :=
  (add_le_add (excess_triangle S X Y Z) (excess_triangle S Z Y X)).trans_eq (by unfold gap; ring)
theorem gap_sup_le (X X' Y Y' : L) (hX : Lies S X := by legs) (hX' : Lies S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : gap S (X ⊔ X') (Y ⊔ Y') ≤ gap S X Y + gap S X' Y' :=
  (add_le_add (excess_sup_sup_le_add S X X' Y Y') (excess_sup_sup_le_add S Y Y' X X')).trans_eq (add_add_add_comm ..)
theorem gap_inf_le (X X' Y Y' : L) (hX : Lies S X := by legs) (hX' : Lies S X' := by legs) (hY : Lies S Y := by legs)
    (hY' : Lies S Y' := by legs) : gap S (X ⊓ X') (Y ⊓ Y') ≤ gap S X Y + gap S X' Y' :=
  (add_le_add (excess_inf_inf_le_add S X X' Y Y') (excess_inf_inf_le_add S Y Y' X X')).trans_eq (add_add_add_comm ..)

variable (T)
theorem excess_mul (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs) (hY : Lies S Y := by legs)
    (hV : Lies T V := by legs) (hW : Lies T W := by legs) : excess U (X ⊓ V) (Y ⊔ W) = excess S X Y * excess T V W :=
  e ▸ Legs.excess_mul d hX hY hV hW
theorem excess_mul_rank (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs)
    (hY : Lies S Y := by legs) (hV : Lies T V := by legs) : excess U (X ⊓ V) Y = excess S X Y * rank T V := by
  simpa using excess_mul S T d e hX hY hV lies_bot
theorem excess_mul_rank' (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs)
    (hY : Lies S Y := by legs) (hV : Lies T V := by legs) : excess U (X ⊓ V) (Y ⊓ V) = excess S X Y * rank T V := by
  rw [← excess_mul_rank S T d e, ← excess_self_inf U, ← excess_self_inf U (Y := Y)]
  congr 1; order
theorem rank_mul (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs) (hV : Lies T V := by legs) :
    rank U (X ⊓ V) = rank S X * rank T V := excess_mul_rank S T
theorem excess_mul_of_disjoint (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs) (hY : Lies S Y := by legs)
    (hV : Lies T V := by legs) (hW : Lies T W := by legs) : exc U (X ⊓ V) (Y ⊔ W) = exc S X Y * exc T V W := by
  simp only [exc, excess_mul S T d e hX hY hV hW, toReal_mul]
theorem rk_mul (d : Disjoint S T := by legs) (e : S ∪ T = U := by legs) (hX : Lies S X := by legs) (hV : Lies T V := by legs) :
    rk U (X ⊓ V) = rk S X * rk T V := by simp only [rk, rank_mul S T d e hX hV, toReal_mul]

end GaussianFoundations.Lines
