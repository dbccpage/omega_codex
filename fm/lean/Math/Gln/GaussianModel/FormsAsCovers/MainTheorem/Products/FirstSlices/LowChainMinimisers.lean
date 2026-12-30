import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.HarderNarasimhanChains
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.SemistableSteps

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open Row Finset

variable {L L' : Type*} [Row L] [Row L'] {w : Weight} {X : ℕ → L} {A B Y : L} {ω τ e : ℝ} {J : ℕ}

def deficit (w : Weight) (ω : ℝ) (J : ℕ) (X : ℕ → L) : ℝ := w.val (X 0) - w.val (X J) + ω * ∑ j ∈ range J, (len (X J) - len (X j))

theorem deficit_eq : deficit w ω J X = ∑ j ∈ range J, ((w.add ((j + 1 : ℕ) * ω)).val (X j) - (w.add ((j + 1 : ℕ) * ω)).val (X (j + 1))) := by
  induction J with
  | zero => simp [deficit]
  | succ J ih => rw [sum_range_succ, ← ih]; simp [deficit, sum_range_succ]; ring

theorem deficit_le (h : ∀ j < J, (w.add (j * ω)).val (X j) ≤ (w.add (j * ω)).val (X (j + 1)) + τ) : deficit w ω J X ≤ ω * (len (X J) - len (X 0)) + J * τ := by
  rw [deficit_eq, ← sum_range_sub (len <| X ·), mul_sum, show J * τ = ∑ _ ∈ range J, τ by simp, ← sum_add_distrib]
  exact sum_le_sum fun j m => by have := h j (mem_range.1 m); simp only [Weight.val_add] at *; push_cast; linarith

theorem least_of_low (p : 0 ≤ ω) (mono : Monotone X) (low : ∀ j ≤ J, Low (w.add (j * ω)) (X 0) (X j) τ) {j} (l : j ≤ J) :
    Least (w.add (j * ω)) (X 0) (X J) (X j) (deficit w ω J X + (J + 1) * τ) := by
  let d (j : ℕ) := (w.add ((j + 1 : ℕ) * ω)).val (X j) - (w.add ((j + 1 : ℕ) * ω)).val (X (j + 1)) + τ
  have pos i (k : i < J) : 0 ≤ d i := by linarith [(low (i + 1) k).le (mono i.zero_le) (mono i.le_succ)]
  refine Least.mono (e := ∑ i ∈ Ico j J, d i + τ) ⟨mono j.zero_le, mono l, ?_⟩ ?_
  · induction l using Nat.decreasingInduction with
    | self => exact fun Y a b => by rw [Ico_self, sum_empty]; linarith [(low J le_rfl).le a b]
    | of_succ j k ih =>
      intro Y a b
      have x := low j k.le a
      have y := ih (Y := X j ⊔ Y) (a.trans le_sup_right) (sup_le (mono k.le) b)
      rw [sum_eq_sum_Ico_succ_bot k]; generalize ∑ i ∈ Ico (j + 1) J, d i = s at *
      simp only [d, Weight.val_add] at x y ⊢; push_cast at y ⊢
      linarith [mul_le_mul_of_nonneg_left (len_mono (le_sup_left (a := X j) (b := Y))) p]
  · have := sum_le_sum_of_subset_of_nonneg (f := d) (s := Ico j J) (t := range J) (fun _ m => mem_range.2 (mem_Ico.1 m).2) fun i m _ => pos i (mem_range.1 m)
    conv_rhs at this => rw [sum_add_distrib, ← deficit_eq, sum_const, card_range, nsmul_eq_mul]
    linarith

theorem least_of_embed {ι : Type*} {A' B' Y' : L'} {η : ℝ} (f : ι → Map L L') (s : Finset ι) (h : Least w A' B' Y' e) (low : Low w A Y τ) (a : A ≤ Y) (b : Y ≤ B)
    (keeps : ∀ i, (f i).map Y ≤ Y') (top : ∀ i, (f i).map B ≤ B') (kernel : ∀ N, Y ≤ N → N ≤ B → (∀ i ∈ s, (f i).map N ≤ Y') → w.val Y ≤ w.val N + η) :
    Least w A B Y (#s * e + η + τ) := by
  classical
  induction s using Finset.induction_on generalizing η with
  | empty => exact ⟨a, b, fun N x y => by rw [card_empty, Nat.cast_zero]; linarith [low x, kernel (Y ⊔ N) le_sup_left (sup_le b y) (by simp)]⟩
  | insert i s n ih =>
    refine (ih (η := e + η) fun N x y z => ?_).mono (by rw [card_insert_of_notMem n]; push_cast; linarith)
    linarith [(f i).le w N Y', h.le (Y := (f i).map N ⊔ Y') (h.left.trans le_sup_right) (sup_le (((f i).gc.monotone_l y).trans (top i)) h.right),
      kernel (N ⊓ (f i).comap Y') (le_inf x ((f i).gc.le_u (keeps i))) (inf_le_left.trans y)
        ((forall_mem_insert ..).2 ⟨(f i).gc.l_le inf_le_right, fun j m => ((f j).gc.monotone_l inf_le_left).trans (z j m)⟩)]

theorem val_map (f : Map L L') {A' : L'} (base : f.map A ≤ A') (p : φ B - φ A ≤ φ (f.map B ⊔ A') - φ A') (q : len B - len A ≤ len (f.map B ⊔ A') - len A')
    (a : A ≤ Y) (b : Y ≤ B) : φ (f.map Y ⊔ A') - φ A' = φ Y - φ A ∧ len (f.map Y ⊔ A') - len A' = len Y - len A := by
  have key (w : Weight) (m : Monotone (w.val (L := L))) (h : w.val B - w.val A ≤ w.val (f.map B ⊔ A') - w.val A') :
      w.val (f.map Y ⊔ A') - w.val A' = w.val Y - w.val A := by
    have := f.le w B (f.map Y ⊔ A')
    rw [← sup_assoc, sup_of_le_left (f.gc.monotone_l b)] at this
    linarith [f.le w Y A', m (le_inf a (f.gc.le_u base)), m (le_inf b (f.gc.le_u (le_sup_left (b := A'))))]
  exact ⟨by simpa [Weight.val] using key ⟨1, 0, 0, zero_le_one, le_rfl⟩ (fun _ _ l => by simpa [Weight.val] using φ_mono l) (by simpa [Weight.val] using p),
    by simpa [Weight.val] using key ⟨0, 0, -1, le_rfl, le_rfl⟩ (fun _ _ l => by simpa [Weight.val] using len_mono l) (by simpa [Weight.val] using q)⟩

end FormsAsCovers.Summit.Products.First
