import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

section Lattice

variable {ι L : Type*} [Lattice L] {N N' X : L} {s : Finset ι} {Y Z R : ι → L} {i : ι}

def supOver (N : L) (s : Finset ι) (Y : ι → L) : L := s.fold (· ⊔ ·) N Y

theorem supOver_bot [OrderBot L] : supOver ⊥ s Y = s.sup Y := rfl

@[simp] theorem supOver_empty : supOver N ∅ Y = N := rfl

theorem supOver_cons (h : i ∉ s) : supOver N (s.cons i h) Y = Y i ⊔ supOver N s Y := Finset.fold_cons h

theorem supOver_le_iff : supOver N s Y ≤ X ↔ N ≤ X ∧ ∀ i ∈ s, Y i ≤ X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [supOver_cons, sup_le_iff, ih, Finset.forall_mem_cons, and_left_comm]

theorem base_le_supOver : N ≤ supOver N s Y := (supOver_le_iff.1 le_rfl).1

theorem le_supOver (h : i ∈ s) : Y i ≤ supOver N s Y := (supOver_le_iff.1 le_rfl).2 i h

theorem supOver_mono (h : N ≤ N') (le : ∀ i ∈ s, Y i ≤ Z i) : supOver N s Y ≤ supOver N' s Z :=
  supOver_le_iff.2 ⟨h.trans base_le_supOver, fun i hi => (le i hi).trans (le_supOver hi)⟩

theorem supOver_sup : supOver (N ⊔ N') s (fun i => Y i ⊔ Z i) = supOver N s Y ⊔ supOver N' s Z :=
  Finset.fold_op_distrib

theorem sup_supOver : X ⊔ supOver N s Y = supOver (X ⊔ N) s Y :=
  eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff, supOver_le_iff, and_assoc]

theorem supOver_congr (h : ∀ i ∈ s, Y i = Z i) : supOver N s Y = supOver N s Z := Finset.fold_congr h

theorem map_supOver {L' : Type*} [Lattice L'] (f : L → L') (h : ∀ a b, f (a ⊔ b) = f a ⊔ f b) :
    f (supOver N s Y) = supOver (f N) s fun i => f (Y i) := (Finset.fold_hom h).symm

variable [ValuedLattice L]

theorem relVal_supOver_le (hN : N ≤ X) (hZ : ∀ i ∈ s, Z i ≤ X) (Y : ι → L) :
    relVal (supOver N s Y) X ≤ ∑ i ∈ s, relVal (Y i) (Z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using relVal_nonpos_iff.2 hN
  | cons i s h ih =>
    rw [Finset.forall_mem_cons] at hZ
    have := relVal_inf_add_relVal_sup_le (Y i) (Z i) (supOver N s Y) X
    rw [sup_eq_right.2 hZ.1] at this
    rw [supOver_cons, Finset.sum_cons]
    linarith [ih hZ.2, relVal_nonneg (Y i ⊓ supOver N s Y) (Z i ⊓ X)]

theorem val_supOver_le (hN : N ≤ X) (hZ : ∀ i ∈ s, Z i ≤ X) (le : ∀ i ∈ s, Z i ≤ Y i) :
    val (supOver N s Y) - val X ≤ ∑ i ∈ s, (val (Y i) - val (Z i)) := by
  have := relVal_supOver_le hN hZ Y
  rw [Finset.sum_congr rfl fun i hi => relVal_of_ge (le i hi)] at this
  linarith [val_sub_val (supOver N s Y) X, relVal_nonneg X (supOver N s Y)]

end Lattice

variable {Λ : DepthSpace} {E : Bundle Λ} {ι : Type*} {s : Finset ι} {S T R : ι → E.Sub} {δ : Λ}

namespace Overlap

open Bundle

theorem relVal_le (s : Finset ι) (S T : ι → E.Sub) : relVal (s.sup S) (s.sup T) ≤ ∑ i ∈ s, relVal (S i) (T i) :=
  relVal_supOver_le bot_le (fun _ => Finset.le_sup) S

theorem val_le (s : Finset ι) (S : ι → E.Sub) : val (s.sup S) ≤ ∑ i ∈ s, val (S i) := by
  simpa [supOver_bot] using val_supOver_le (N := ⊥) (s := s) (Y := S) (Z := fun _ => ⊥) le_rfl
    (fun _ _ => le_rfl) fun _ _ => bot_le

theorem mono (h : ∀ i ∈ s, S i ≤ R i) :
    ∑ i ∈ s, val (S i) - val (s.sup S) ≤ ∑ i ∈ s, val (R i) - val (s.sup R) := by
  have := val_supOver_le (X := s.sup S) bot_le (fun _ => Finset.le_sup) h
  rw [supOver_bot, Finset.sum_sub_distrib] at this
  linarith

def redSum (δ : Λ) (s : Finset ι) (S : ι → E.Sub) : E.Lat := supOver (-δ +ᵥ E.o) s fun i => (S i).red δ

def spanMod (δ : Λ) (s : Finset ι) (S : ι → E.Sub) : ℝ := val (redSum δ s S) + size δ * E.dim

theorem redSum_le (δ : Λ) (s : Finset ι) (S : ι → E.Sub) : redSum δ s S ≤ (s.sup S).red δ :=
  supOver_le_iff.2 ⟨Sub.le_red .., fun _ h => Sub.red_mono (Finset.le_sup h) δ⟩

theorem spanMod_le (h : 0 ≤ δ) (s : Finset ι) (S : ι → E.Sub) : spanMod δ s S ≤ size δ * val (s.sup S) := by
  have := val_mono (redSum_le δ s S)
  rw [Sub.val_red h] at this
  rw [spanMod]; linarith

theorem le_val_of_spanMod {c : ℝ} (h : ∀ δ : Λ, 0 ≤ δ → size δ * c ≤ spanMod δ s S) : c ≤ val (s.sup S) := by
  obtain ⟨δ, hδ, one⟩ := exists_size_eq Λ zero_le_one
  simpa [one] using (h δ hδ).trans (spanMod_le hδ s S)

theorem spanMod_mono (hδ : 0 ≤ δ) (h : ∀ i ∈ s, S i ≤ R i) :
    size δ * ∑ i ∈ s, val (S i) - spanMod δ s S ≤ size δ * ∑ i ∈ s, val (R i) - spanMod δ s R := by
  have := val_supOver_le (X := redSum δ s S) base_le_supOver (fun _ => le_supOver)
    fun i hi => Sub.red_mono (h i hi) δ
  simp only [Sub.val_red hδ, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  unfold spanMod redSum at *
  linarith

theorem lengthMod_le (h : 0 ≤ δ) (s : Finset ι) (S T : ι → E.Sub) :
    lengthMod δ (s.sup S) (s.sup T) ≤
      ∑ i ∈ s, lengthMod δ (S i) (T i) + (size δ * val (s.sup S) - spanMod δ s S) := by
  have h₁ := relVal_triangle ((s.sup S).red δ) (redSum δ s S) ((s.sup T).red δ)
  have h₂ : relVal (redSum δ s S) ((s.sup T).red δ) ≤ ∑ i ∈ s, lengthMod δ (S i) (T i) :=
    relVal_supOver_le (Sub.le_red ..) (fun _ h => Sub.red_mono (Finset.le_sup h) δ) _
  rw [relVal_of_ge (redSum_le δ s S), Sub.val_red h] at h₁
  rw [lengthMod, spanMod]
  linarith

theorem le_lengthMod (h : 0 ≤ δ) (hS : ∀ i ∈ s, S i ≤ R i) (hT : ∀ i ∈ s, T i ≤ R i) :
    ∑ i ∈ s, lengthMod δ (S i) (T i) - (size δ * ∑ i ∈ s, val (R i) - spanMod δ s R) ≤
      lengthMod δ (s.sup S) (s.sup T) := by
  have h₁ := val_supOver_le (N := -δ +ᵥ E.o) (X := (s.sup S).red δ ⊔ (s.sup T).red δ) (s := s)
    (Y := fun i => (R i).red δ) (Z := fun i => (S i).red δ ⊔ (T i).red δ) (le_sup_of_le_left (Sub.le_red ..))
    (fun _ hi => sup_le_sup (Sub.red_mono (Finset.le_sup hi) δ) (Sub.red_mono (Finset.le_sup hi) δ))
    fun i hi => sup_le (Sub.red_mono (hS i hi) δ) (Sub.red_mono (hT i hi) δ)
  have h₂ := mul_le_mul_of_nonneg_left (val_le s T) (size_nonneg h)
  simp only [lengthMod, relVal_eq_val_sup_sub, spanMod, redSum, Sub.val_red h, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h₁ ⊢
  linarith

theorem finDeg (h : ∀ i ∈ s, (S i).FinDeg) : (s.sup S).FinDeg :=
  Finset.sup_induction .bot (fun _ ha _ hb => ha.sup hb) h

theorem supermodular {S T : E.Sub} (hS : S.FinDeg) (hT : T.FinDeg) :
    S.deg + T.deg ≤ (S ⊔ T).deg + (S ⊓ T).deg := by simpa using liouville hS hT le_rfl

theorem degGE [E.IsNeutral] {a : ι → ℝ} (h : ∀ i ∈ s, (S i).DegGE (a i)) : (s.sup S).DegGE (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.bot, by simp⟩
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    have k := ih h.2
    rw [Finset.sup_cons, Finset.sum_cons]
    exact ⟨h.1.1.sup k.1, by linarith [supermodular h.1.1 k.1, IsNeutral.deg_nonpos (h.1.1.inf k.1), h.1.2, k.2]⟩

theorem degGE_zero [E.IsNeutral] (h : ∀ i ∈ s, (S i).DegGE 0) : (s.sup S).DegGE 0 := by
  simpa using degGE h

theorem redSum_eq [E.IsNeutral] (hδ : 0 ≤ δ) (h : ∀ i ∈ s, (S i).DegGE 0) : redSum δ s S = (s.sup S).red δ := by
  induction s using Finset.cons_induction with
  | empty => simp [redSum]
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, (contact_eq_zero_iff_sup hδ).1 (contact_eq_zero_of_degGE hδ h.1 (degGE_zero h.2)),
      ← ih h.2]
    exact supOver_cons hi

theorem deg_sup {A B X Y : E.Sub} (hA : A.FinDeg) (hB : B.FinDeg) (hX : X.FinDeg) (hY : Y.FinDeg)
    (disj : A ⊓ B = ⊥) (add : (A ⊔ B).deg ≤ A.deg + B.deg) (leA : X ≤ A) (leB : Y ≤ B) :
    (X ⊔ Y).deg = X.deg + Y.deg := by
  have bot {X Y} (h : X ≤ A) (h' : Y ≤ B) : X ⊓ Y = ⊥ := le_bot_iff.1 ((inf_le_inf h h').trans disj.le)
  have h₁ := supermodular hX hY
  have h₂ := supermodular (hX.sup hY) hA
  have h₃ := supermodular (hY.sup hA) hB
  rw [bot leA leB, Sub.deg_bot] at h₁
  rw [sup_inf_assoc_of_le _ leA, inf_comm, bot le_rfl leB, sup_bot_eq, sup_right_comm, sup_eq_right.2 leA,
    sup_comm A] at h₂
  rw [sup_inf_assoc_of_le _ leB, disj, sup_bot_eq, sup_right_comm, sup_eq_right.2 leB, sup_comm B] at h₃
  linarith

end Overlap

end FontaineMazurTheory
