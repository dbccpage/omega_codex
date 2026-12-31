import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.TightSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row

variable {L L' : Type*} [Row L] [Row L'] {A B X Y Z : L} {η : ℝ}

def ex (X Y : L) : ℝ := len (X ⊔ Y) - len Y

theorem ex_eq (X Y : L) : ex X Y = len X - len (X ⊓ Y) := by unfold ex; linarith [len_mod X Y]

theorem ex_nonneg (X Y : L) : 0 ≤ ex X Y := sub_nonneg.2 (len_mono le_sup_right)

theorem ex_of_le (h : X ≤ Y) : ex X Y = 0 := by simp [ex, h]

theorem ex_of_ge (h : Y ≤ X) : ex X Y = len X - len Y := by simp [ex, h]

theorem len_le_ex (X Y : L) : len X - len Y ≤ ex X Y := sub_le_sub_right (len_mono le_sup_left) _

theorem ex_mono (h : X ≤ Y) (k : A ≤ B) : ex X B ≤ ex Y A :=
  (show ex X B ≤ ex X A by simpa only [ex_eq] using sub_le_sub_left (len_mono (inf_le_inf_left X k)) _).trans (sub_le_sub_right (len_mono (sup_le_sup_right h A)) _)

theorem ex_sup (X Y Z : L) : ex (X ⊔ Y) Z = ex X (Y ⊔ Z) + ex Y Z := by simp [ex, sup_assoc]

theorem ex_sup_le (X Y Z : L) : ex (X ⊔ Y) Z ≤ ex X Z + ex Y Z := by linarith [ex_sup X Y Z, ex_mono (le_refl X) (le_sup_right (a := Y) (b := Z))]

theorem ex_trans (X Y Z : L) : ex X Z ≤ ex X Y + ex Y Z := by
  linarith [ex_sup X Y Z, ex_mono (le_refl X) (le_sup_left (a := Y) (b := Z)), ex_mono (le_sup_left (a := X) (b := Y)) (le_refl Z)]

namespace Map

variable (f : Map L L')

theorem mono : Monotone f.map := f.gc.monotone_l

theorem ex_eq (X Y) : ex (f.map X) Y = ex X (f.comap Y) := by rw [Products.ex_eq X, ex]; linarith [f.len_eq X Y]

theorem ex_le (X Y) : ex (f.map X) (f.map Y) ≤ ex X Y := (f.ex_eq ..).trans_le (ex_mono le_rfl (f.gc.le_u_l Y))

def Into (B : L) (η : ℝ) : Prop := ∀ ⦃X Y⦄, X ≤ B → Y ≤ B → ex X Y ≤ ex (f.map X) (f.map Y) + η

theorem le_ex {A' : L'} (a : A ≤ Y) (x : X ≤ B) (y : Y ≤ B) (k : f.map A ≤ A') : ex X Y ≤ ex (f.map X) (f.map Y ⊔ A') + ex (B ⊓ f.comap A') A := by
  have e := f.len_eq (X ⊔ Y) A'
  rw [f.gc.l_sup, sup_assoc] at e
  have := len_le_ex (B ⊓ f.comap A') A
  unfold ex at *
  linarith [f.len_eq Y A', len_mono (inf_le_inf_right (f.comap A') (sup_le x y)), len_mono (le_inf a (f.gc.le_u k))]

end Map

structure SliceHasRoof (π : Bool → Map L L) (π' : Bool → Map L' L') (x : Map L L') (Γ : L → L') (G A B : L) (η : ℝ) : Prop where
  le : A ≤ B
  split (c : Bool) (I : L) : I ≤ (π c).map I ⊔ (π !c).map I
  other (c : Bool) (I : L) : (π c).map I ≤ I ⊔ (π !c).map I
  orth (c : Bool) (I J : L) : ex ((π c).map ((π !c).map I)) J ≤ 0
  comm (c : Bool) (I : L) : (π' c).map (x.map I) = x.map ((π c).map I)
  sup (I J : L) : Γ (I ⊔ J) = Γ I ⊔ Γ J
  first (I : L) : x.map I ≤ Γ I
  port (c : Bool) : ex ((π c).map A) A ≤ η ∧ ex ((π c).map B) B ≤ η
  move : ex (Γ A) (x.map A) ≤ η ∧ ex (Γ B) (x.map B) ≤ η
  fills (c : Bool) : ex ((π c).map A) ((π c).map (G ⊓ A)) ≤ η ∧ ex ((π c).map B) ((π c).map (G ⊓ B)) ≤ η
  graph (c : Bool) : (π' c).Into (Γ G) η
  into : ex (B ⊓ x.comap (x.map A)) A ≤ η

def port (π : Map L L) (A B : L) : L := B ⊓ π.comap (π.map A)

theorem le_intermediate (π : Map L L) (l : A ≤ B) : A ≤ port π A B := le_inf l (π.gc.le_u_l A)

theorem intermediate_le (π : Map L L) (A B : L) : port π A B ≤ B := inf_le_left

theorem length_sub_length_intermediate (π : Map L L) (A B : L) : len B - len (port π A B) = ex (π.map B) (π.map A) := by rw [π.ex_eq, ex_eq, port]

namespace SliceHasRoof

variable {π : Bool → Map L L} {π' : Bool → Map L' L'} {x : Map L L'} {Γ : L → L'} {G : L} (r : SliceHasRoof π π' x Γ G A B η) (c : Bool)

include r

theorem nonneg : 0 ≤ η := (ex_nonneg ..).trans r.into

theorem mono : Monotone Γ := fun I J l => by rw [← sup_of_le_right l, r.sup]; exact le_sup_left

theorem moved_le (a : A ≤ Y) (y : Y ≤ G ⊓ B ⊔ A) : ex (Γ (G ⊓ B ⊔ A)) (x.map Y) ≤ ex ((π c).map B) ((π c).map Y) + 4 * η := by
  have g := r.graph c (r.mono (inf_le_left (b := B))) ((r.first (G ⊓ Y)).trans (r.mono inf_le_left))
  have m := ((π' c).ex_le (Γ (G ⊓ B)) (x.map B)).trans ((ex_mono (r.mono inf_le_right) le_rfl).trans r.move.2)
  have t := ex_trans ((π' c).map (Γ (G ⊓ B))) ((π' c).map (x.map B)) ((π' c).map (x.map (G ⊓ Y)))
  simp only [r.comm] at g m t
  have null : ex Y (A ⊔ G ⊓ Y) ≤ 0 := by
    have e := len_mod A (G ⊓ Y)
    rw [ex_of_ge (sup_le a inf_le_right)]
    linarith [len_mod G Y, len_mod G A, len_mono (show G ⊔ Y ≤ G ⊔ A from sup_le le_sup_left (y.trans (sup_le_sup_right inf_le_left _))),
      len_mono (show A ⊓ (G ⊓ Y) ≤ G ⊓ A from le_inf (inf_le_right.trans inf_le_left) inf_le_left)]
  have n := ((π c).ex_le ..).trans null
  rw [(π c).gc.l_sup] at n
  rw [r.sup]
  linarith [ex_sup_le (Γ (G ⊓ B)) (Γ A) (x.map Y), ex_mono (le_refl (Γ A)) (x.mono a), r.move.1, ex_mono (le_refl (Γ (G ⊓ B))) (x.mono (inf_le_right (a := G) (b := Y))),
    x.ex_le ((π c).map B) ((π c).map (G ⊓ Y)), ex_trans ((π c).map B) ((π c).map Y) ((π c).map (G ⊓ Y)),
    ex_trans ((π c).map Y) ((π c).map A ⊔ (π c).map (G ⊓ Y)) ((π c).map (G ⊓ Y)), ex_sup_le ((π c).map A) ((π c).map (G ⊓ Y)) ((π c).map (G ⊓ Y)),
    ex_of_le (le_refl ((π c).map (G ⊓ Y))), ex_mono (le_refl ((π c).map A)) ((π c).mono (inf_le_inf_left G a)), (r.fills c).1]

theorem len_le : len (G ⊓ B ⊔ A) - len A ≤ ex ((π c).map B) ((π c).map A) + 3 * η := by
  have g := r.graph c ((r.first (G ⊓ B)).trans (r.mono inf_le_left)) ((r.first (G ⊓ A)).trans (r.mono inf_le_left))
  have k := x.le_ex (X := G ⊓ B) le_rfl inf_le_right r.le le_rfl
  simp only [r.comm, sup_idem] at g k
  change ex (G ⊓ B) A ≤ _
  linarith [r.into, ex_mono (le_refl (x.map (G ⊓ B))) (x.mono (inf_le_right (a := G) (b := A))), x.ex_le ((π c).map (G ⊓ B)) ((π c).map (G ⊓ A)), (r.fills c).1,
    ex_mono ((π c).mono (inf_le_right (a := G) (b := B))) (le_refl ((π c).map (G ⊓ A))), ex_trans ((π c).map B) ((π c).map A) ((π c).map (G ⊓ A))]

theorem loss_le (y : Y ≤ G ⊓ B ⊔ A) : ex ((π c).map B) ((π c).map Y) ≤ len (G ⊓ B ⊔ A) - len Y + η := by
  linarith [ex_trans ((π c).map B) ((π c).map (G ⊓ B)) ((π c).map Y), (r.fills c).2, (π c).ex_le (G ⊓ B) Y, ex_mono (le_sup_left (a := G ⊓ B) (b := A)) (le_refl Y), ex_of_ge y]

theorem ports : |ex ((π c).map B) ((π c).map A) + ex ((π !c).map B) ((π !c).map A) - (len B - len A)| ≤ 2 * η := by
  have near {I : L} (h : ∀ c, ex ((π c).map I) I ≤ η) : len ((π c).map I ⊔ (π !c).map I) ≤ len I + 2 * η := by
    linarith [len_le_ex ((π c).map I ⊔ (π !c).map I) I, ex_sup_le ((π c).map I) ((π !c).map I) I, h c, h !c]
  have key c (J : L) : len ((π c).map B ⊔ (π !c).map J) - len ((π c).map A ⊔ (π !c).map J) = ex ((π c).map B) ((π c).map A) := by
    have null (I N : L) : ex (N ⊔ (π !c).map ((π c).map I)) N ≤ 0 := (ex_sup_le ..).trans (add_nonpos (ex_of_le le_rfl).le (by simpa using r.orth (!c) I N))
    have : ex ((π c).map B) ((π c).map A) ≤ ex ((π c).map B) ((π c).map A ⊔ (π !c).map J) := by
      have a := (ex_sup_le ..).trans (add_nonpos ((ex_mono (r.other c _) le_rfl).trans (null A ((π c).map A))) (r.orth c J _))
      rw [← (π c).gc.l_sup] at a
      exact (ex_trans ..).trans (add_le_of_nonpos_of_le ((ex_mono (r.split c _) le_rfl).trans (null B _)) ((ex_trans ..).trans (add_le_of_le_of_nonpos ((π c).ex_le ..) a)))
    rw [this.antisymm (ex_mono le_rfl le_sup_left), ex, ← sup_assoc, sup_of_le_left ((π c).mono r.le)]
  have k := key (!c) A
  rw [c.not_not, sup_comm, sup_comm ((π !c).map A)] at k
  rw [abs_le]; constructor <;> linarith [key c B, near (r.port · |>.1), near (r.port · |>.2), len_mono (r.split c A), len_mono (r.split c B)]

theorem half {δ : ℝ} (a : A ≤ Y) (y : Y ≤ G ⊓ B ⊔ A) (loss : ∀ c, ex ((π c).map B) ((π c).map Y) ≤ δ) :
    |len Y - len A - (len B - len A) / 2| ≤ δ + 4 * η ∧ |len Y + len (Products.port (π c) A B) - len A - len B| ≤ δ + 3 * η := by
  have low c : ex ((π c).map B) ((π c).map A) ≤ len Y - len A + δ := by linarith [ex_trans ((π c).map B) ((π c).map Y) ((π c).map A), loss c, (π c).ex_le Y A, ex_of_ge a]
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [low c, low !c, r.len_le c, r.len_le !c, len_mono y, abs_le.1 (r.ports c), r.nonneg, (ex_nonneg ..).trans (loss c), length_sub_length_intermediate (π c) A B]

omit r in
theorem excess_sup_intermediate (l : A ≤ Y) (k : Y ≤ B) (π : Map L L) : ex B (Y ⊔ Products.port π A B) = ex (π.map B) (π.map Y) := by
  have e := len_mod Y (Products.port π A B)
  rw [show Y ⊓ Products.port π A B = Products.port π A Y by rw [Products.port, ← inf_assoc, inf_of_le_left k]; rfl] at e
  linarith [ex_of_ge (sup_le k (intermediate_le π A B)), length_sub_length_intermediate π A B, length_sub_length_intermediate π A Y, ex_of_ge (π.mono l), ex_of_ge (π.mono k), ex_of_ge (π.mono (l.trans k))]

end SliceHasRoof

end FormsAsCovers.Summit.Products
