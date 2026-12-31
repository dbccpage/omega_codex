import Mathlib.Tactic

noncomputable section

namespace FormsAsCovers.Summit.Products

structure Weight where
  (m s l : ℝ)
  m_nonneg : 0 ≤ m := by positivity
  s_nonneg : 0 ≤ s := by positivity

@[simps] def Weight.add (w : Weight) (u : ℝ) : Weight := { w with l := w.l + u }

class Row (L : Type*) extends Lattice L where
  (len φ wide : L → ℝ)
  len_mono : Monotone len
  φ_mono : Monotone φ
  wide_mono : Monotone wide
  len_mod (X Y) : len (X ⊔ Y) + len (X ⊓ Y) = len X + len Y
  φ_mod (X Y) : φ (X ⊔ Y) + φ (X ⊓ Y) ≤ φ X + φ Y
  wide_mod (X Y) : wide (X ⊔ Y) + wide (X ⊓ Y) ≤ wide X + wide Y

open Row

variable {L L' : Type*} [Row L] [Row L'] {w w' : Weight} {A B X Y N : L} {e e' u : ℝ}

def Weight.val (w : Weight) (X : L) : ℝ := w.m * φ X + w.s * wide X - w.l * len X

@[simp] theorem Weight.val_add (w : Weight) (u : ℝ) (X : L) : (w.add u).val X = w.val X - u * len X := by
  simp only [val, add]; ring

theorem Weight.mod (w : Weight) (X Y : L) : w.val (X ⊔ Y) + w.val (X ⊓ Y) ≤ w.val X + w.val Y := by
  have a := mul_le_mul_of_nonneg_left (φ_mod X Y) w.m_nonneg
  have b := mul_le_mul_of_nonneg_left (wide_mod X Y) w.s_nonneg
  have c := congrArg (w.l * ·) (len_mod X Y)
  simp only [val] at *; linarith

theorem Weight.sub_le (m : w'.m ≤ w.m) (s : w'.s ≤ w.s) (l : w.l ≤ w'.l) (h : X ≤ Y) : w'.val Y - w'.val X ≤ w.val Y - w.val X := by
  have a := mul_le_mul_of_nonneg_right m (sub_nonneg.2 (φ_mono h))
  have b := mul_le_mul_of_nonneg_right s (sub_nonneg.2 (wide_mono h))
  have c := mul_le_mul_of_nonneg_right l (sub_nonneg.2 (len_mono h))
  simp only [val]; linarith

theorem Weight.le_sub (w : Weight) (h : X ≤ Y) : -(|w.l| * (len Y - len X)) ≤ w.val Y - w.val X := by
  have := Weight.sub_le (w := w) (w' := ⟨0, 0, |w.l|, le_rfl, le_rfl⟩) w.m_nonneg w.s_nonneg (le_abs_self _) h
  simp only [val] at *; linarith

variable (L L') in
structure Map where
  map : L → L'
  comap : L' → L
  gc : GaloisConnection map comap
  le (w : Weight) (X Y) : w.val (map X ⊔ Y) + w.val (X ⊓ comap Y) ≤ w.val X + w.val Y

def Low (w : Weight) (A X : L) (e : ℝ) : Prop := ∀ ⦃N⦄, A ≤ N → w.val (X ⊔ N) - w.val N ≤ e

structure Least (w : Weight) (A B X : L) (e : ℝ) : Prop where
  left : A ≤ X
  right : X ≤ B
  le ⦃Y : L⦄ : A ≤ Y → Y ≤ B → w.val X ≤ w.val Y + e

namespace Low

theorem of_le (h : X ≤ A) : Low w A X 0 := fun N l => by simp [sup_of_le_right (h.trans l)]

theorem nonneg (h : Low w A X e) : 0 ≤ e := by simpa using h (le_sup_right (a := X))

theorem mono (h : Low w A X e) (a : A ≤ B) (l : e ≤ e') : Low w B X e' := fun _ k => (h (a.trans k)).trans l

theorem weight (h : Low w A X e) (m : w'.m ≤ w.m) (s : w'.s ≤ w.s) (l : w.l ≤ w'.l) : Low w' A X e :=
  fun _ k => (Weight.sub_le m s l le_sup_right).trans (h k)

theorem add (h : Low w A X e) (p : 0 ≤ u) : Low (w.add u) A X e := h.weight le_rfl le_rfl (by simpa)

theorem le (h : Low w A X e) (a : A ≤ N) (b : N ≤ X) : w.val X - w.val N ≤ e := by simpa [sup_of_le_left b] using h a

theorem sup (h : Low w A X e) (k : Low w A Y e') : Low w A (X ⊔ Y) (e + e') := fun N l => by
  have := h (l.trans (le_sup_right (a := Y))); have := k l
  rw [sup_assoc]; linarith

theorem map (h : Low w A X e) (f : Map L L') {A' : L'} (l : f.map A ≤ A') : Low w A' (f.map X) e := fun N k => by
  have a := f.le w (X ⊔ f.comap N) N
  rw [f.gc.l_sup, sup_assoc, sup_of_le_right (f.gc.l_u_le N), inf_of_le_right le_sup_right] at a
  linarith [h (f.gc.le_u (l.trans k))]

end Low

namespace Least

theorem nonneg (h : Least w A B X e) : 0 ≤ e := by simpa using h.le h.left h.right

theorem mono (h : Least w A B X e) (l : e ≤ e') : Least w A B X e' := ⟨h.left, h.right, fun _ a b => by linarith [h.le a b]⟩

theorem low (h : Least w A B X e) : Low w A X e := fun N l => by
  linarith [w.mod X N, h.le (le_inf h.left l) (inf_le_left.trans h.right)]

theorem sup (h : Least w A B X e) (k : Low w A Y e') (l : Y ≤ B) : Least w A B (Y ⊔ X) (e + e') :=
  ⟨h.left.trans le_sup_right, sup_le l h.right, fun _ a b => by linarith [h.le a b, k h.left]⟩

end Least

def Weight.least (w : Weight) (A B : L) : ℝ := sInf (w.val '' Set.Icc A B)

theorem Weight.least_le (w : Weight) (a : A ≤ X) (b : X ≤ B) : w.least A B ≤ w.val X :=
  csInf_le ⟨w.val A - |w.l| * (len B - len A), Set.forall_mem_image.2 fun Y h => by
    nlinarith [w.le_sub h.1, len_mono h.2, abs_nonneg w.l]⟩ ⟨X, ⟨a, b⟩, rfl⟩

theorem Weight.le_least (l : A ≤ B) (h : ∀ ⦃X⦄, A ≤ X → X ≤ B → e ≤ w.val X) : e ≤ w.least A B :=
  le_csInf ((Set.nonempty_Icc.2 l).image _) (Set.forall_mem_image.2 fun _ k => h k.1 k.2)

theorem least_iff : Least w A B X e ↔ A ≤ X ∧ X ≤ B ∧ w.val X ≤ w.least A B + e :=
  ⟨fun h => ⟨h.left, h.right, sub_le_iff_le_add.1 (w.le_least (h.left.trans h.right) fun _ a b => sub_le_iff_le_add.2 (h.le a b))⟩,
    fun h => ⟨h.1, h.2.1, fun _ a b => by linarith [w.least_le a b, h.2.2]⟩⟩

theorem exists_least (w : Weight) (l : A ≤ B) (p : 0 < e) : ∃ X, Least w A B X e := by
  obtain ⟨_, ⟨X, h, rfl⟩, k⟩ := exists_lt_of_csInf_lt ((Set.nonempty_Icc.2 l).image w.val) (lt_add_of_pos_right (w.least A B) p)
  exact ⟨X, least_iff.2 ⟨h.1, h.2, k.le⟩⟩

structure IsSpan (S : L → L') : Prop where
  mono : Monotone S
  cover {ζ : ℝ} : 0 < ζ → ∃ k : ℕ, ∀ ⦃A X⦄, A ≤ X → ∃ Y, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ ζ ∧
    ∀ ⦃w e⦄, Low w A X e → ∃ C, S Y ≤ C ∧ C ≤ S X ∧ Low w (S A) C (k * e)

theorem exists_low {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Row (M i)] {S : ∀ i, L → M i} (h : ∀ i, IsSpan (S i)) (w : Weight) (l : A ≤ B) (p : 0 < e) :
    ∃ X, Least w A B X e ∧ ∀ i, Low w (S i A) (S i X) e := by
  let v : Weight := { w with l := -|w.l| }
  have up {i} {X Y : M i} (k : X ≤ Y) : 0 ≤ v.val Y - v.val X := by
    simpa [Weight.val] using Weight.sub_le (w := v) (w' := ⟨0, 0, 0, le_rfl, le_rfl⟩) w.m_nonneg w.s_nonneg (by simp [v]) k
  let T (X : L) := ∑ i, v.val (S i X)
  have one {X Y : L} (k : X ≤ Y) i : v.val (S i Y) - v.val (S i X) ≤ T Y - T X := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f := fun i => v.val (S i Y) - v.val (S i X)) (fun i _ => up ((h i).mono k)) (Finset.mem_univ i)
  have mono : Monotone T := fun X Y k => Finset.sum_le_sum fun i _ => sub_nonneg.1 (up ((h i).mono k))
  obtain ⟨μ, μp, hμ⟩ := exists_pos_mul_lt (half_pos p) (T B - T A)
  obtain ⟨ζ, ζp, hζ⟩ := exists_pos_mul_lt (show 0 < μ * e / 4 by positivity) |w.l|
  choose k hk using fun i => (h i).cover ζp
  obtain ⟨t₀, tp, ht⟩ := exists_pos_mul_lt (half_pos p) (∑ i, (k i : ℝ))
  obtain ⟨t, tp, t₁, t₂, t₃⟩ : ∃ t, 0 < t ∧ t ≤ t₀ ∧ t ≤ e / 2 ∧ t ≤ μ * e / 4 :=
    ⟨min t₀ (min (e / 2) (μ * e / 4)), by positivity, by simp, by simp, by simp⟩
  let f (X : L) := w.val X + μ * T X
  obtain ⟨_, ⟨X, x, rfl⟩, near⟩ := exists_lt_of_csInf_lt ((Set.nonempty_Icc.2 l).image f) (lt_add_of_pos_right _ tp)
  have min {Y} (a : A ≤ Y) (b : Y ≤ B) : w.val X + μ * T X ≤ w.val Y + μ * T Y + t := by
    have := csInf_le (s := f '' Set.Icc A B) ⟨w.least A B + μ * T A, Set.forall_mem_image.2 fun Y h =>
      add_le_add (w.least_le h.1 h.2) (mul_le_mul_of_nonneg_left (mono h.1) μp.le)⟩ ⟨Y, ⟨a, b⟩, rfl⟩
    exact near.le.trans (by linarith)
  have low : Low w A X t := Least.low (B := X) ⟨x.1, le_rfl, fun Y a b => by nlinarith [min a (b.trans x.2), mono b]⟩
  refine ⟨X, ⟨x.1, x.2, fun Y a b => by nlinarith [min a b, mono x.1, mono b]⟩, fun i N n => ?_⟩
  obtain ⟨Y, a, b, small, cover⟩ := hk i x.1
  obtain ⟨C, c, d, lc⟩ := cover low
  have gap : T X - T Y ≤ e / 2 := le_of_mul_le_mul_left (by
    linarith [min a (b.trans x.2), w.le_sub b, mul_le_mul_of_nonneg_left small (abs_nonneg w.l)]) μp
  have k₁ : k i * t ≤ (∑ i, (k i : ℝ)) * t₀ :=
    mul_le_mul (Finset.single_le_sum (f := fun i => (k i : ℝ)) (by simp) (Finset.mem_univ i)) t₁ tp.le (by positivity)
  have m := v.mod (S i X) (C ⊔ N)
  rw [← sup_assoc, sup_of_le_left d] at m
  linarith [lc n, one b i, Weight.sub_le (w := v) (w' := w) le_rfl le_rfl (neg_abs_le _) (sup_le_sup_right d N),
    up (le_inf ((h i).mono b) (c.trans (le_sup_left (b := N))))]

end FormsAsCovers.Summit.Products
