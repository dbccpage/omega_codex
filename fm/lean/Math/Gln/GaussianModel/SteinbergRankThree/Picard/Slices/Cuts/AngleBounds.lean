import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.GoodFamilies

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Heart
open GaussianFoundations Lin.Map Set

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D d a b : ι → ℕ} {s : S} {R : Pencils ι S} {E : Graded R.sec D} [Complete E.L] {δ θ θ' t : ℝ}
  {H : Heart R E d δ} {A A' B B' C X : E.L.Sub Unit} {F F' : (ι → ℕ) → E.L.Sub Unit} {k : ι}

theorem low_iSup {α : Sort*} {A : α → E.L.Sub Unit} (l : a ≤ d) (x : B ≤ E.top a) (h : ∀ i, H.Low a θ (A i) B) : H.Low a θ (⨆ i, A i) B :=
  H.low_isLUB l x isLUB_iSup (forall_mem_range.2 h)

theorem low_of_le (l : a ≤ d) (x : B ≤ E.top a) (h : A ≤ B) : H.Low a θ A B :=
  H.low_mono (H.low_isLUB (θ := θ) l x isLUB_empty (by simp)) le_rfl le_rfl x (by simpa)

namespace Low

variable (h : H.Low a θ A B)
include h

theorem le : a ≤ d := (H.low_le h).1
theorem left : A ≤ E.top a := (H.low_le h).2.1
theorem right : B ≤ E.top a := (H.low_le h).2.2
theorem mono (l : θ ≤ θ') : H.Low a θ' A B := H.low_mono h l le_rfl h.right rfl
theorem quot (l : B ≤ B') (x : B' ≤ E.top a) : H.Low a θ A B' := H.low_mono h le_rfl l x rfl

theorem sup (k : H.Low a θ A' B') : H.Low a θ (A ⊔ A') (B ⊔ B') :=
  have x := sup_le h.right k.right
  H.low_isLUB h.le x isLUB_pair (by simp [h.quot le_sup_left x, k.quot le_sup_right x])

theorem trans (k : H.Low a θ B C) (m : θ ∈ Icc (-3) 1) (l : B ≤ A) : H.Low a θ A C :=
  have x := sup_le k.left k.right
  H.low_mono (H.low_trans (A := A ⊔ C) (B := B ⊔ C) m le_sup_right (by order) (H.low_mono h le_rfl le_sup_left x (by order))
    (H.low_mono k le_rfl le_rfl k.right (by simp))) le_rfl le_rfl k.right (by simp)

theorem times (m : R.Hom a b s) (l : b ≤ d) : H.Low b θ (times E a b s A) (times E a b s B) := let ⟨_, e, m⟩ := m; H.low_image e l m h

theorem raise (l : a + Pi.single k 1 ≤ d) : H.Low (a + Pi.single k 1) θ (raise E a k A) (raise E a k B) :=
  (h.times (R.hom_x ..) l).sup (h.times (R.hom_x ..) l)

theorem gen (l : b ≤ d) : H.Low b θ (gen E a b A) (gen E a b B) :=
  have x := gen_le.2 fun _ m => (h.times m l).right
  low_iSup l x fun s => (h.times s.2 l).quot s.2.le_gen x

theorem le_of_high (x : H.High a θ X) (l : B ≤ X) : A ≤ X := x.2 _ (h.quot l x.1)

omit h

theorem times_bot (h : H.Low a θ A ⊥) (m : R.Hom a b s) (l : b ≤ d) : H.Low b θ (Slices.times E a b s A) ⊥ := by simpa using h.times m l
theorem gen_bot (h : H.Low a θ A ⊥) (l : b ≤ d) : H.Low b θ (Slices.gen E a b A) ⊥ := by simpa [Slices.gen] using h.gen l
theorem sup_bot (h : H.Low a θ A ⊥) (k : H.Low a θ A' ⊥) : H.Low a θ (A ⊔ A') ⊥ := by simpa using h.sup k

end Low

theorem High.mono (h : H.High a θ X) (l : θ' ≤ θ) : H.High a θ' X := ⟨h.1, fun A k => h.2 A (k.mono l)⟩

variable (H) in
def fill (a : ι → ℕ) (θ : ℝ) (B : E.L.Sub Unit) : E.L.Sub Unit := sSup {A | H.Low a θ A B}

theorem low_fill (l : a ≤ d) (x : B ≤ E.top a) : H.Low a θ (H.fill a θ B) B := H.low_isLUB l x (isLUB_sSup _) fun _ => id
theorem le_fill (l : a ≤ d) (x : B ≤ E.top a) : B ≤ H.fill a θ B := le_sSup (low_of_le l x le_rfl)

theorem high_fill (m : θ ∈ Icc (-3) 1) (l : a ≤ d) (x : B ≤ E.top a) : H.High a θ (H.fill a θ B) :=
  ⟨(low_fill l x).left, fun A h => le_sup_left.trans <| le_sSup <|
    (H.low_mono (A' := A ⊔ H.fill a θ B) h le_rfl le_rfl h.right (by simp)).trans (low_fill l x) m le_sup_right⟩

theorem Low.fill (h : H.Low a t B ⊥) (m : t ∈ Icc (-3) 1) (l : θ ≤ t) : H.Low a t (H.fill a θ B) ⊥ :=
  ((low_fill h.le h.left).mono l).trans h m (le_fill h.le h.left)

theorem Low.exists_good (h : H.Low a t B ⊥) (l : t ≤ 1) (m : θ ∈ Icc (-3) 1) : ∃ F, H.Good F ∧ F a = H.fill a θ B :=
  H.exists_good ((h.mono l).fill (by norm_num) m.2) ((high_fill m h.le h.left).mono m.1).2

theorem Good.low (g : H.Good F) (m : t ∈ Icc (-3) 1) (l : b ≤ d) (h : H.Low a t (F a) ⊥) : H.Low b (t + δ) (F b) ⊥ :=
  H.low_twist H.good_bot g bot_le l m h

theorem Good.high [Fintype ι] (g : H.Good F) (w : d ≤ D) (m : θ - δ ∈ Icc (-3) 1) (l : a ≤ d) (h : H.High a θ (F a)) (k : H.Low b 1 (F b) ⊥) :
    H.High b (θ - δ) (F b) := by
  obtain ⟨F', g', e⟩ := k.exists_good le_rfl m
  have := H.low_twist g g' (e ▸ le_fill k.le k.left) l m (e ▸ low_fill k.le k.left)
  exact ⟨k.left, fun A x => le_trans (le_sSup (s := {A | H.Low b (θ - δ) A (F b)}) x) (e.ge.trans (g'.le g (l.trans w) (k.le.trans w) (h.2 _ (by simpa using this))))⟩

end SteinbergRankThree.Picard.Slices.Heart
