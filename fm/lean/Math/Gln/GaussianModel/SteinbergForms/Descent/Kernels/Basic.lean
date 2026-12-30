import Gln.GaussianModel.SteinbergForms.Descent.Kernels.Family

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Filter

variable {Ω Ω' : Lin} {J I Λ Λ' : Type} [Preorder J] [DecidableEq I]

variable (Ω I Λ) in
structure Kernel extends Test Ω I where
  move : (Λ → ℤ) → κ → κ
  box : (Λ → ℤ) → κ → Prop
  move_zero (i) : move 0 i = i
  move_add (a b i) : move (a + b) i = move a (move b i)
  deg_move (a i) : deg (move a i) = deg i
  corner_move (a i) : corner (move a i) = corner i
  d_move {M : Type} [AddCommGroup M] (a) (x : κ → M) (i) : d.app (fun i => x (move a i)) i = d.app x (move a i)
  move_mem (a) {x} : x ∈ sub → (fun i => x (move a i)) ∈ sub
  box_move {a j j' i} : 0 ≤ a → j + a ≤ j' → box j (move a i) → box j' i
  d_box {j a b} : d.row b a ≠ 0 → box j a → box j b
  box_mem (j) {x y : κ → Ω.M} : x ∈ sub → (∀ i, box j i → y i = x i) → (∀ i, ¬box j i → y i = 0) → y ∈ sub

attribute [simp] Kernel.move_zero Kernel.deg_move Kernel.corner_move

namespace Kernel

section
variable {ι κ M : Type} [AddCommGroup M] {f : Mat ι κ}

def within [Finite κ] (p : κ → Prop) : Ω.Sub κ := ker (.pull (Subtype.val : {a // ¬p a} → κ))

@[simp] theorem mem_within [Finite κ] {p : κ → Prop} {x : κ → Ω.M} : x ∈ (within p : Ω.Sub κ) ↔ ∀ a, ¬p a → x a = 0 := by simp [within, funext_iff]

theorem smul_mem (T : Test Ω I) (f : ℤ → Finset I → ℤ) {x} (h : x ∈ T.sub) : (fun a => f (T.deg a) (T.corner a) • x a) ∈ T.sub := by
  have := Fintype.ofFinite T.κ
  convert sum_mem (t := Finset.univ.image fun a => (T.deg a, T.corner a)) fun p _ => zsmul_mem (T.graded p.1 p.2 h) (f p.1 p.2) with a
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))] <;> aesop

theorem ite_mem (T : Test Ω I) (p : ℤ → Finset I → Prop) [∀ n S, Decidable (p n S)] {x} (h : x ∈ T.sub) :
    (fun a => if p (T.deg a) (T.corner a) then x a else 0) ∈ T.sub := by
  simpa using smul_mem T (fun n S => if p n S then 1 else 0) h

end

variable (K K' : Kernel Ω I Λ) (j : Λ → ℤ)

theorem box_mono {j j' i} (l : j ≤ j') (h : K.box j i) : K.box j' i := K.box_move le_rfl (by simpa using l) (by simpa using h)

abbrev twist : Test Ω I :=
  { K.toTest with
    sub := K.sub ⊓ within (K.box j)
    d_mem h := ⟨K.d_mem h.1, mem_within.2 fun _ n => app_eq_zero fun a r => mem_within.1 h.2 a (mt (K.d_box r) n)⟩
    graded n S h := ⟨K.graded n S h.1, mem_within.2 fun a m => by simp [mem_within.1 h.2 a m]⟩ }

theorem move_mem_twist {a j j' x} (h : 0 ≤ a) (l : j + a ≤ j') (m : x ∈ (K.twist j).sub) : (fun i => x (K.move a i)) ∈ (K.twist j').sub :=
  ⟨K.move_mem a m.1, mem_within.2 fun _ n => mem_within.1 m.2 _ (mt (K.box_move h l) n)⟩

abbrev act (G : Cx Ω (Finset I)) : Family Ω (Finset I) Λ where
  ι := G.ι × K.κ
  d := (K.toTest.act G).d
  sub j := ((K.twist j).act G).sub
  move a p := (p.1, K.move a p.2)
  dd := (K.toTest.act G).dd
  mono j := ((K.twist j).act G).mono
  d_mem {j} := ((K.twist j).act G).d_mem
  bounded j := ((K.twist j).act G).bounded
  move_zero := by simp
  move_add := by simp [K.move_add]
  d_move a x p := by simpa [Test.sign] using K.d_move a (fun i => x (p.1, i)) p.2
  move_mem {a _ _ _ _ _} h l m :=
    ⟨mem_right.2 fun i => K.move_mem_twist h l (mem_right.1 m.1 i), mem_inter.2 fun b => by simpa using mem_inter.1 m.2 (K.move a b)⟩

theorem twist_act (G : Cx Ω (Finset I)) : (K.act G).twist j = (K.twist j).act G := rfl

variable (J) in
abbrev spaces : Family Ω J Λ where
  ι := K.κ
  d := K.d
  sub j n _ := (K.twist j).sub ⊓ within (K.deg · = n)
  move := K.move
  dd := K.dd
  mono _ _ := monotone_const
  d_mem {j _ _ _} h := ⟨(K.twist j).d_mem h.1, mem_within.2 fun _ n => app_eq_zero fun a r => mem_within.1 h.2 a (by simpa [(K.support r).1] using n)⟩
  bounded _ := (eventually_all.2 fun a => eventually_cofinite_ne (K.deg a)).mono fun _ h _ =>
    le_bot_iff.1 fun _ m => mem_bot.2 (funext fun a => mem_within.1 m.2 a (h a).symm)
  move_zero := K.move_zero
  move_add := K.move_add
  d_move := K.d_move
  move_mem h l m := ⟨K.move_mem_twist h l m.1, mem_within.2 fun _ n => mem_within.1 m.2 _ (by simpa using n)⟩

def h [Ranked Ω] (n : ℤ) (j : Λ → ℤ) : ℝ := ((K.spaces Unit).twist j).h n ()

structure Exact [DecidableEq Λ] (l : Λ) : Prop where
  sup {i} : K.box (j + Pi.single l 1) i → K.box j i ∨ K.box j (K.move (Pi.single l 1) i)
  inf {i} : K.box (j + Pi.single l 1) i → K.box (j + Pi.single l 1) (K.move (Pi.single l 1) i) → K.box j (K.move (Pi.single l 1) i)

structure Only (L : Set Λ) : Prop where
  move {a} : (∀ l ∈ L, a l = 0) → ∀ i, K.move a i = i
  box {j j'} : (∀ l ∈ L, j l = j' l) → K.box j = K.box j'

abbrev map (φ : GaussianFoundations.Hom Ω Ω') : Kernel Ω' I Λ :=
  { K with
    toTest := K.toTest.map φ
    move_mem a _ h := by simpa using φ.le_comap (f := .pull (K.move a)) (Y := K.sub) (fun _ m => by simpa using K.move_mem a m) h
    box_mem j x y h e z := by
      classical
      have := φ.le_comap (f := keep (K.box j)) (Y := K.sub) (fun _ m => K.box_mem j m (by simp +contextual) (by simp +contextual)) h
      convert Lin.Sub.mem_comap.1 this
      ext i; by_cases b : K.box j i <;> simp [b, e, z] }

abbrev comap (f : (Λ' → ℤ) →+ Λ → ℤ) (m : Monotone f) (c : Λ → ℤ) : Kernel Ω I Λ' where
  toTest := K.toTest
  move a := K.move (f a)
  box j := K.box (c + f j)
  move_zero := by simp
  move_add := by simp [K.move_add]
  deg_move := by simp
  corner_move := by simp
  d_move _ := K.d_move _
  move_mem _ := K.move_mem _
  box_move h l := K.box_move (by simpa using m h) (by simpa [add_assoc] using m l)
  d_box := K.d_box
  box_mem _ := K.box_mem _

abbrev cone (s : Form Ω Λ) (C : Finset I) : Kernel Ω I Λ where
  κ := K.κ × s.α ⊕ K.κ
  coins := C ∪ K.coins
  deg := Sum.elim (fun p => K.deg p.1 - 1) K.deg
  corner := Sum.elim (fun p => K.corner p.1) (C ∪ K.corner ·)
  d := ((K.spaces Unit).hom s 0).cone.d
  sub := (K.sub.tens s.sub).prod K.sub
  move a := Sum.map (fun p => (K.move a p.1, p.2)) (K.move a)
  box j := Sum.elim (fun p => K.box (j - s.width) p.1) (K.box j)
  corner_subset := by
    rintro (p | i)
    exacts [(K.corner_subset _).trans Finset.subset_union_right, Finset.union_subset_union_right (K.corner_subset _)]
  dd := ((K.spaces Unit).hom s 0).cone.dd
  support {a b} r := by
    apply of_row_ne_zero (a := a) r
    intro x h
    rcases b with p | i
    · simpa using app_eq_zero (f := K.d) (b := p.1) fun a r => h (.inl (a, p.2)) (by simp [K.support r])
    · have e (c) := h (.inl (K.move (s.exp c) i, c)) (by simp)
      simpa [e] using app_eq_zero (f := K.d) (b := i) fun a r => h (.inr a) ⟨(K.support r).1, Finset.union_subset_union_right (K.support r).2⟩
  d_mem {x} h := by
    simp only [mem_prod, mem_tens] at h
    have := add_mem (sum_mem (t := Finset.univ) fun c _ => K.move_mem (s.exp c) (h.1.1 c)) (K.d_mem h.2)
    rw [Finset.sum_fn] at this
    simpa using ⟨⟨fun c => K.d_mem (h.1.1 c), app_mem K.d h.1.2⟩, this⟩
  graded {x} n S h := by
    simp only [mem_prod, mem_tens] at h ⊢
    refine ⟨⟨fun c => ite_mem K.toTest (fun m T => m - 1 = n ∧ T = S) (h.1.1 c), fun i => ?_⟩, ite_mem K.toTest (fun m T => m = n ∧ C ∪ T = S) h.2⟩
    by_cases e : K.deg i - 1 = n ∧ K.corner i = S <;> simp [e, h.1.2]
  move_zero := by simp
  move_add := by simp [K.move_add]
  deg_move := by simp
  corner_move := by simp
  d_move := ((K.spaces (Finset Unit)).coin s ()).d_move
  move_mem a x h := by
    simp only [mem_prod, mem_tens] at h ⊢
    exact ⟨⟨fun c => K.move_mem a (h.1.1 c), fun i => h.1.2 (K.move a i)⟩, K.move_mem a h.2⟩
  box_move {a j j' i} h l := by
    rcases i with p | i
    exacts [K.box_move h (by grw [← l]; rw [add_sub_right_comm]), K.box_move h l]
  d_box {j a b} r := by
    refine of_row_ne_zero r (fun a => Sum.elim (fun p => K.box (j - s.width) p.1) (K.box j) a → _) ?_
    intro x h
    rcases b with p | i
    · simpa using app_eq_zero (f := K.d) (b := p.1) fun a r => h (.inl (a, p.2)) (K.d_box r)
    · have e (c) := h (.inl (K.move (s.exp c) i, c)) (K.box_move (s.exp_nonneg c) (by grw [s.exp_le c]; simp))
      simpa [e] using app_eq_zero (f := K.d) (b := i) fun a r => h (.inr a) (K.d_box r)
  box_mem j x y h e z := by
    simp only [mem_prod, mem_tens] at h ⊢
    refine ⟨⟨fun c => K.box_mem _ (h.1.1 c) (fun i => e (.inl (i, c))) fun i => z (.inl (i, c)), fun i => ?_⟩,
      K.box_mem j h.2 (fun i => e (.inr i)) fun i => z (.inr i)⟩
    by_cases b : K.box (j - s.width) i
    · simpa only [fun c => e (.inl (i, c)) b] using h.1.2 i
    · simp [fun c => z (.inl (i, c)) b]

def test (s : I → Form Ω Λ) (l : List I) : Kernel Ω I Λ := l.foldr (fun k K => K.cone (s k) {k}) K

@[simp] theorem test_nil (s : I → Form Ω Λ) : K.test s [] = K := rfl
@[simp] theorem test_cons (s : I → Form Ω Λ) (k l) : K.test s (k :: l) = (K.test s l).cone (s k) {k} := rfl

abbrev mul : Kernel Ω I Λ where
  κ := K.κ × K'.κ
  coins := K.coins ∪ K'.coins
  deg p := K.deg p.1 + K'.deg p.2
  corner p := K.corner p.1 ∪ K'.corner p.2
  d := (K'.toTest.act ((K.spaces _).twist 0)).d
  sub := K.sub.tens K'.sub
  move a p := (K.move a p.1, K'.move a p.2)
  box j p := K.box j p.1 ∧ K'.box j p.2
  corner_subset _ := Finset.union_subset_union (K.corner_subset _) (K'.corner_subset _)
  dd := (K'.toTest.act ((K.spaces _).twist 0)).dd
  support {a b} r := by
    apply of_row_ne_zero (a := a) r
    intro x h
    have e := app_eq_zero (f := K.d) (b := b.1) fun a r => h (a, b.2)
      ⟨by simp [(K.support r).1, add_right_comm], Finset.union_subset_union_left (K.support r).2⟩
    simpa [e] using app_eq_zero (f := K'.d) (b := b.2) fun a r => h (b.1, a)
      ⟨by simp [(K'.support r).1, add_assoc], Finset.union_subset_union_right (K'.support r).2⟩
  d_mem {x} h := by
    simp only [mem_tens, Mat.of_app] at h ⊢
    exact ⟨fun b => add_mem (zsmul_mem (K.d_mem (h.1 b)) (K'.sign b)) (app_mem K'.d h.1 b),
      fun i => add_mem (smul_mem K'.toTest (fun n _ => n.negOnePow) (app_mem K.d h.2 i)) (K'.d_mem (h.2 i))⟩
  graded n S h := mem_tens.2
    ⟨fun b => ite_mem K.toTest (fun m T => m + K'.deg b = n ∧ T ∪ K'.corner b = S) ((mem_tens.1 h).1 b),
      fun a => ite_mem K'.toTest (fun m T => K.deg a + m = n ∧ K.corner a ∪ T = S) ((mem_tens.1 h).2 a)⟩
  move_zero := by simp
  move_add := by simp [Kernel.move_add]
  deg_move := by simp
  corner_move := by simp
  d_move a x p := by simp [Test.sign, K.d_move a fun i => x (i, K'.move a p.2), K'.d_move a fun i => x (K.move a p.1, i)]
  move_mem a _ h := mem_tens.2 ⟨fun i => K.move_mem a ((mem_tens.1 h).1 (K'.move a i)), fun i => K'.move_mem a ((mem_tens.1 h).2 (K.move a i))⟩
  box_move h l := And.imp (K.box_move h l) (K'.box_move h l)
  d_box {j a b} r := by
    refine of_row_ne_zero r (fun a => K.box j a.1 ∧ K'.box j a.2 → _) ?_
    intro x h
    have e := app_eq_zero (f := K.d) (b := b.1) fun a r => h (a, b.2) (.imp_left (K.d_box r))
    simpa [e] using app_eq_zero (f := K'.d) (b := b.2) fun a r => h (b.1, a) (.imp_right (K'.d_box r))
  box_mem j x y h e z := by
    refine mem_tens.2 ⟨fun b => ?_, fun a => ?_⟩
    · by_cases m : K'.box j b
      · exact K.box_mem j ((mem_tens.1 h).1 b) (fun i n => e _ ⟨n, m⟩) fun i n => z _ (n ·.1)
      · simp [fun i => z (i, b) (m ·.2)]
    · by_cases m : K.box j a
      · exact K'.box_mem j ((mem_tens.1 h).2 a) (fun i n => e _ ⟨m, n⟩) fun i n => z _ (n ·.2)
      · simp [fun i => z (a, i) (m ·.1)]

structure Iso where
  e : K'.κ ≃ K.κ
  sign : K'.κ → ℤˣ
  coins : K'.coins = K.coins
  deg (i) : K'.deg i = K.deg (e i)
  corner (i) : K'.corner i = K.corner (e i)
  box (j i) : K'.box j i ↔ K.box j (e i)
  comm {M : Type} [AddCommGroup M] (x : K.κ → M) (i) : K'.d.app (fun i => sign i • x (e i)) i = sign i • K.d.app x (e i)
  mem_iff {x : K.κ → Ω.M} : (fun i => sign i • x (e i)) ∈ K'.sub ↔ x ∈ K.sub
  e_move (a i) : e (K'.move a i) = K.move a (e i)
  sign_move (a i) : sign (K'.move a i) = sign i

end Kernel
end SteinbergForms.Descent
