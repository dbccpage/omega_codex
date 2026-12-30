import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.LowSlopeSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

variable {L L' : Type*} [Row L] [Row L'] {w : Weight} {A B X Y : L} {e e' u v : ℝ} {ι : Type*} [Fintype ι] {M M' : ι → Type*} [∀ i, Row (M i)] [∀ i, Row (M' i)]

theorem IsSpan.id : IsSpan (id : L → L) :=
  ⟨monotone_id, fun p => ⟨1, fun _ X l => ⟨X, l, le_rfl, by simpa using p.le, fun _ _ h => ⟨X, le_rfl, le_rfl, by simpa⟩⟩⟩⟩

theorem Least.trans (h : Least (w.add u) A Y X e) (k : Least (w.add v) A B Y e') (l : u ≤ v) : Least (w.add u) A B X (e + e') := by
  refine ⟨h.left, h.right.trans k.right, fun N a b => ?_⟩
  have p := h.le (le_inf k.left a) inf_le_left
  have q := k.le (k.left.trans le_sup_left) (sup_le k.right b)
  have m := (w.add u).mod Y N
  simp only [Weight.val_add] at *
  nlinarith [len_mono (le_sup_left (a := Y) (b := N))]

theorem exists_chain {S : ∀ i, L → M i} (h : ∀ i, IsSpan (S i)) (w : Weight) {u : ℕ → ℝ} (m : Monotone u) (J : ℕ) (l : A ≤ B) (p : 0 < e) :
    ∃ X : ℕ → L, Monotone X ∧ (∀ j, A ≤ X j ∧ X j ≤ B) ∧ (∀ j ≥ J, X j = B) ∧
      ∀ j < J, Least (w.add (u j)) A B (X j) e ∧ ∀ i, Low (w.add (u j)) (S i A) (S i (X j)) e := by
  induction J generalizing B e with
  | zero => exact ⟨fun _ => B, monotone_const, by simpa, by simp, by simp⟩
  | succ J ih =>
    obtain ⟨T, t, low⟩ := exists_low h (w.add (u J)) l (half_pos p)
    obtain ⟨X, mono, le, top, x⟩ := ih t.left (half_pos p)
    refine ⟨fun j => if j ≤ J then X j else B, fun i j k => ?_, fun j => ?_, fun j k => ite_eq_right (by omega), fun j k => ?_⟩ <;> dsimp only
    · split_ifs; exacts [mono k, (le i).2.trans t.right, by omega, le_rfl]
    · split_ifs; exacts [⟨(le j).1, (le j).2.trans t.right⟩, ⟨l, le_rfl⟩]
    rw [ite_eq_left (by omega)]
    obtain k | rfl := Nat.lt_succ_iff_lt_or_eq.1 k
    · exact ⟨((x j k).1.trans t (m k.le)).mono (by simp), fun i => ((x j k).2 i).mono le_rfl (by linarith)⟩
    · rw [top j le_rfl]; exact ⟨t.mono (by linarith), fun i => (low i).mono le_rfl (by linarith)⟩

@[simps len φ wide] instance Row.pi : Row (∀ i, M i) where
  len X := ∑ i, len (X i)
  φ X := ∑ i, φ (X i)
  wide X := ∑ i, wide (X i)
  len_mono _ _ h := sum_le_sum fun i _ => len_mono (h i)
  φ_mono _ _ h := sum_le_sum fun i _ => φ_mono (h i)
  wide_mono _ _ h := sum_le_sum fun i _ => wide_mono (h i)
  len_mod _ _ := by simp only [← sum_add_distrib]; exact sum_congr rfl fun _ _ => len_mod ..
  φ_mod _ _ := by simp only [← sum_add_distrib]; exact sum_le_sum fun _ _ => φ_mod ..
  wide_mod _ _ := by simp only [← sum_add_distrib]; exact sum_le_sum fun _ _ => wide_mod ..

theorem Weight.val_pi (w : Weight) (X : ∀ i, M i) : w.val X = ∑ i, w.val (X i) := by
  simp [val, sum_add_distrib, mul_sum]

theorem Low.pi {A X : ∀ i, M i} {e : ι → ℝ} (h : ∀ i, Low w (A i) (X i) (e i)) : Low w A X (∑ i, e i) := fun N l => by
  rw [w.val_pi, w.val_pi, ← sum_sub_distrib]; exact sum_le_sum fun i _ => h i (l i)

theorem Low.apply {A X : ∀ i, M i} (h : Low w A X e) (i) : Low w (A i) (X i) e := fun N l => by
  classical
  have := h (N := Function.update (X ⊔ A) i N) (le_update_iff.2 ⟨l, fun _ _ => le_sup_right⟩)
  rw [w.val_pi, w.val_pi, ← sum_sub_distrib, sum_eq_single i (fun j _ n => by simp [n]) (by simp)] at this
  simpa using this

theorem IsSpan.pi {S : ∀ i, M i → M' i} (h : ∀ i, IsSpan (S i)) : IsSpan fun (X : ∀ i, M i) i => S i (X i) := by
  refine ⟨fun _ _ l i => (h i).mono (l i), fun {ζ} p => ?_⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (Fintype.card ι : ℝ)
  choose k c using fun i => (h i).cover q
  refine ⟨∑ i, k i, fun A X l => ?_⟩
  choose Y a b s c using fun i => c i (l i)
  refine ⟨Y, a, b, le_trans (by simpa using sum_le_sum (s := univ) fun i _ => s i) small.le, fun w e low => ?_⟩
  choose C a b c using fun i => c i (low.apply i)
  exact ⟨C, a, b, by simpa [sum_mul] using Low.pi c⟩

end FormsAsCovers.Summit.Products
