import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {α : Type*} (X : K.Sub ι) (A : Finset α) (Z : α → K.Sub ι)

def sections (E : α → K.Mod ι) : K.Mod ι := sub X ⊓ A.inf fun z => E z ⊔ sub (Z z)

def Free (e : ℝ) (B : Finset α) (E : α → K.Mod ι) : Prop :=
  ∀ z ∈ B, ∃ Y, twist e Y ≤ sections X A Z E ∧ (∀ y ∈ B, y ≠ z → Y ≤ sub (Z y)) ∧ E z ≤ Y ⊔ sub (Z z)

variable {X A Z} {B : Finset α} {E E' : α → K.Mod ι} {e h H D ρ : ℝ}

theorem sum_len_le {M M' : K.Mod ι} (w : M ≲ M') (l : ∀ z ∈ B, E z ≤ M) (l' : ∀ z ∈ B, M' ≤ E' z) (d : ∀ z ∈ B, ∀ y ∈ B, y ≠ z → E z ≤ E' y) :
    ∑ z ∈ B, len (E z) (E' z) ≤ len M M' := by
  induction B using Finset.cons_induction generalizing M with
  | empty => simp
  | cons z B n ih =>
    rw [sum_cons, len_eq_of_le_right M (l' z (by simp)) w]
    exact add_le_add (len_mono_left (l z (by simp)) _ (w.trans_le (l' z (by simp))))
      (ih (inf_le_left.trans_within w) (fun y m => le_inf (l y (by simp [m])) (d y (by simp [m]) z (by simp) (by grind))) (by grind) (by grind))

theorem sections_twist (t) : sections X A Z (fun z => twist t (E z)) = twist t (sections X A Z E) := by simp [sections]

theorem sections_mono (l : ∀ z, E z ≤ E' z) : sections X A Z E ≤ sections X A Z E' :=
  inf_le_inf_left _ (Finset.inf_mono_fun fun z _ => sup_le_sup_right (l z) _)

theorem sections_within (l : ∀ z, E z ≲ E' z) : sections X A Z E ≲ sections X A Z E' :=
  .inf_inf .rfl (within_finsetInf_iff.2 fun z m => (Finset.inf_le m).trans_within ((l z).sup_sup .rfl))

theorem freeRk_sections : freeRk (sections X A Z E) ≤ exc X (A.inf Z) := by
  have a : span (sections X A Z E) ≤ X := span_le_iff.2 inf_le_left
  have b : X ⊓ A.inf Z ≤ core (sections X A Z E) := by
    rw [le_core_iff, Hom.map_inf, Hom.map_finsetInf]; exact inf_le_inf_left _ (Finset.inf_mono_fun fun _ _ => le_sup_right)
  rw [freeRk, excess_eq_rank_sub_rank_inf₂]; gcongr

theorem Free.sup (f : Free X A Z e B E) (f' : Free X A Z e B E') : Free X A Z e B fun z => E z ⊔ E' z := fun z m =>
  let ⟨Y, a, b, c⟩ := f z m; let ⟨Y', a', b', c'⟩ := f' z m
  ⟨Y ⊔ Y', by simpa using ⟨a.trans (sections_mono fun _ => le_sup_left), a'.trans (sections_mono fun _ => le_sup_right)⟩,
    fun y m n => sup_le (b y m n) (b' y m n), (sup_le_sup c c').trans (sup_sup_distrib_right ..).ge⟩

theorem Free.sum_le (f : Free X A Z e B E) (s : B ⊆ A) (p : 0 ≤ e) (l : ∀ z, E' z ≤ E z) (w : ∀ z, E z ≲ E' z) (r : exc X (A.inf Z) ≤ ρ) :
    ∑ z ∈ B, len (E z) (E' z ⊔ sub (Z z)) ≤ vol (sections X A Z E) (sections X A Z E') + e * ρ := by
  choose! Y a b c using f
  have w := sections_within (X := X) (A := A) (Z := Z) w
  have l := sections_mono (X := X) (A := A) (Z := Z) l
  have le (z) (m : z ∈ B) : sections X A Z E' ≤ E' z ⊔ sub (Z z) := inf_le_of_right_le (Finset.inf_le (s m))
  calc _ ≤ ∑ z ∈ B, len (Y z) (E' z ⊔ sub (Z z)) := sum_le_sum fun z m =>
        (len_mono_left (c z m) _ (by within [a z m, le z m])).trans (len_sup_of_le le_sup_right).le
    _ ≤ len (twist (-e) (sections X A Z E)) (sections X A Z E') :=
      sum_len_le (by simpa) (fun z m => twist_le_iff.1 (a z m)) le fun z m y k n => le_sup_of_le_right (b z m y k n)
    _ ≤ _ := by
      rw [← vol_of_ge (l.trans (le_twist _ (by simpa))), vol_twist_left _ _ _ ⟨w, l.within⟩]
      nlinarith [(freeRk_sections (E := E)).trans r]

theorem len_twist_sup {M : K.Mod ι} (w : M ≋ ball 0) (p : 0 ≤ h) (Z) : len M (twist h M ⊔ sub Z) = h * exc ⊤ Z := by
  have := vol_twist_self h (M ⊔ sub Z)
  rw [vol_of_ge (twist_le _ p)] at this
  simpa [len_sup_of_le, freeRk, w.span_eq, w.core_eq, exc] using this

theorem len_twist_twist_sup {M M' : K.Mod ι} (w : M ≲ M') (t Z) : len (twist t M) (twist t M' ⊔ sub Z) = len M (M' ⊔ sub Z) := by
  simpa using len_twist t M (M' ⊔ sub Z)

theorem sum_le_sum_add {B : ℕ → Finset α} {R : ℕ} {t u : α → ℝ} (p : 0 ≤ e) (ph : 0 ≤ h) (pH : 0 ≤ H) (osc : ∀ z, u z ∈ Set.Icc 0 h) (w : ∀ z, E z ≋ ball 0)
    (l : ∀ z, E' z ∈ Set.Icc (twist H (E z)) (E z)) (s : ∀ k ≤ R, B k ⊆ A) (r : exc X (A.inf Z) ≤ ρ) (d : ∀ k ≤ R, ρ ≤ ∑ z ∈ B k, exc ⊤ (Z z) + D)
    (f : ∀ k ≤ R, Free X A Z e (B k) fun z => twist (t z + k * u z) (E z)) (f' : ∀ k ≤ R, Free X A Z e (B k) fun z => twist (t z + k * u z) (E' z)) :
    ∑ z ∈ B R, len (E z) (E' z ⊔ sub (Z z)) ≤ ∑ z ∈ B 0, len (E z) (E' z ⊔ sub (Z z)) + (H + R * h) * D + (h + 2 * (R + 2) * e) * ρ := by
  have v (z) : E z ≲ E' z := ⟨H, (l z).1⟩
  have w' (z) : E' z ≋ ball 0 := .trans ⟨(l z).2.within, v z⟩ (w z)
  let χ (E : α → K.Mod ι) (k : ℝ) := vol (sections X A Z fun _ => ball 0) (sections X A Z fun z => twist (t z + k * u z) (E z))
  have step {B} {E E' : α → K.Mod ι} {k k' c : ℝ} (w : ∀ z, E z ≋ ball 0) (w' : ∀ z, E' z ≋ ball 0) (s : B ⊆ A) (pc : 0 ≤ c)
      (f : Free X A Z e B fun z => twist (t z + k * u z) (E z)) (o : α → ℝ) (eq : ∀ z, o z = c + (k' - k) * u z) (l : ∀ z, twist (o z) (E' z) ≤ E z) :
      ∑ z ∈ B, len (E z) (twist (o z) (E' z) ⊔ sub (Z z)) ≤ χ E' k' - χ E k + (c + e) * ρ := by
    have := f.sum_le (E' := fun z => twist (t z + k * u z) (twist (o z) (E' z))) s p (fun z => twist_le_twist_iff.2 (l z))
      (fun z => by simpa using (w z).1.trans (w' z).2) r
    have comm {E : α → K.Mod ι} (w : ∀ z, E z ≋ ball 0) (k : ℝ) : (sections X A Z fun z => twist (t z + k * u z) (E z)) ≋ sections X A Z fun _ => ball 0 :=
      ⟨sections_within fun z => by simpa using (w z).1, sections_within fun z => by simpa using (w z).2⟩
    have tw (z) : twist (t z + k * u z) (twist (o z) (E' z)) = twist c (twist (t z + k' * u z) (E' z)) := by simp only [twist_twist, eq]; ring_nf
    rw [sum_congr rfl fun z _ => len_twist_twist_sup (by simpa using (w z).1.trans (w' z).2) _ _, funext tw, sections_twist,
      vol_twist_right _ _ _ ((comm w k).trans (comm w' k').symm)] at this
    nlinarith [vol_add_vol _ _ _ (comm w k).symm ((comm w k).trans (comm w' k').symm), (freeRk_sections (E := fun z => twist (t z + k * u z) (E z))).trans r]
  have back (k : ℕ) (le : k ≤ R) := step (k' := k - 1) w' w' (s k le) ph (f' k le) (h - u ·) (fun _ => by ring) fun z => twist_le _ (sub_nonneg.2 (osc z).2)
  have sum (k : ℕ) (le : k ≤ R) : χ E' (k - 1) - χ E k ≤ χ E' 0 - χ E 0 + e * ρ + k * (h * D + 2 * e * ρ) := by
    induction k with
    | zero =>
      have := step (B := ∅) (k := -1) (k' := 0) w' w' (by simp) le_rfl (by simp [Free]) u (by simp) fun z => twist_le _ (osc z).1
      simp at this ⊢; linarith
    | succ k ih =>
      have le : k ≤ R := by omega
      have a := step (k' := k + 1) w w (s k le) le_rfl (f k le) u (by simp) fun z => twist_le _ (osc z).1
      have b := back k le
      simp only [len_twist_sup (w _) (osc _).1, len_twist_sup (w' _) (sub_nonneg.2 (osc _).2), sub_mul, sum_sub_distrib, ← mul_sum] at a b
      push_cast; rw [add_sub_cancel_right]; nlinarith [ih le, d k le]
  have a := step (k' := R) w w' (s R le_rfl) le_rfl (f R le_rfl) (fun _ => 0) (by simp) fun z => by simpa using (l z).2
  have b := step (k' := 0) w' w (s 0 R.zero_le) pH (f' 0 R.zero_le) (fun _ => H) (by simp) fun z => (l z).1
  have c (z) : len (E' z) (twist H (E z) ⊔ sub (Z z)) = H * exc ⊤ (Z z) - len (E z) (E' z ⊔ sub (Z z)) := by
    rw [← len_twist_sup (w z) pH, len_eq_of_le_left (l z).2 (twist H _ ⊔ _) (.trans_le (by simp) le_sup_left), ← sup_assoc, sup_eq_left.2 (l z).1]; ring
  simp only [c, twist_zero, sum_sub_distrib, ← mul_sum, Nat.cast_zero] at a b
  nlinarith [sum R le_rfl, (sum_nonneg fun _ _ => len_nonneg _ _).trans (back R le_rfl), d 0 R.zero_le]

end RankTwoForms.Integers.Jensen
