import Gln.GaussianModel.FormsAsCovers.SheafTests.DegreeNorms

noncomputable section
namespace FormsAsCovers.Tests.Space
open Filter Sheaves
open MvPolynomial (X C)
variable {P : Type} {Y : Space P} {u v D D' F F' : P → ℝ} {ζ : Poly P}

def null (Y : Space P) (D : P → ℝ) : Ideal (Poly P) where
  carrier := {ζ | ∀ G : P → ℝ, G ∈ Y.Div → (∀ p, 0 < G p → G p ≤ D p) → ∀ᶠ T : Sheaves P in Y.rich, T.Null G ζ}
  zero_mem' := by intro G _ _; exact .of_forall fun T => (T.thick_liesOn G).null.zero_mem
  add_mem' := by intro _ _ a b G d l; exact ((a G d l).and (b G d l)).mono fun T h => (T.thick_liesOn G).null.add_mem h.1 h.2
  smul_mem' := by intro ξ _ a G d l; exact (a G d l).mono fun T => (T.thick_liesOn G).null.mul_mem_left ξ

theorem eventually_null (h : ζ ∈ Y.null D) (d : D ∈ Y.Div) : ∀ᶠ T in Y.rich, T.Null D ζ := h D d fun _ _ => le_rfl

theorem null_mono (h : ζ ∈ Y.null D) (l : ∀ p, 0 < D' p → D' p ≤ D p) : ζ ∈ Y.null D' :=
  fun F d k => h F d fun p q => (k p q).trans (l p (q.trans_le (k p q)))

theorem null_inf (h : ζ ∈ Y.null D) : ζ ∈ Y.null (D ⊓ F) := null_mono h (by simp)

theorem null_of_le (h : ζ ∈ Y.null D) (c : ℝ) (l : ∀ p, 0 < D' p → D' p ≤ c * D p) (hc : 0 < c := by positivity) : ζ ∈ Y.null D' := by
  refine fun F d k => (h (c⁻¹ • F) (by divisor) fun p q => ?_).mono fun T n => ?_
  · replace q : 0 < F p := by simpa [hc] using q
    exact (inv_mul_le_iff₀ hc).2 ((k p q).trans (l p (q.trans_le (k p q))))
  · have : T.LiesOn (c⁻¹ • F) = T.LiesOn F := by ext M; exact ⟨(·.of_smul), (·.of_le c (by simp [hc.ne']))⟩
    rwa [Null, this] at n

theorem null_of_div (h : ∀ F ∈ Y.Div, 0 ≤ F → (∀ p, 0 < F p → F p ≤ D p) → ζ ∈ Y.null F) : ζ ∈ Y.null D :=
  fun F d l => h (F ⊔ 0) (by divisor) le_sup_right (fun p => by have := l p; simp only [Pi.sup_apply, Pi.zero_apply]; grind) F d (by simp)

theorem null_cover {ι : Type*} [Fintype ι] (F : ι → P → ℝ) (d : ∀ i, F i ∈ Y.Div) (c : ℝ) (l : ∀ p, 0 < D p → ∃ i, D p ≤ c * F i p)
    (h : ∀ i, ζ ∈ Y.null (D ⊓ F i)) (hc : 0 ≤ c := by positivity) : ζ ∈ Y.null D := by
  intro G g k
  filter_upwards [eventually_cover F g d c (fun p q => (l p (q.trans_le (k p q))).imp fun _ => (k p q).trans) hc,
    eventually_all.2 fun i => h i (G ⊓ F i) (by divisor) fun p q => min_le_min_right _ (k p (lt_min_iff.1 q).1)] with T a b r χ t
  exact a _ ((thick_liesOn G).additive_op t.1 ζ) fun i => b i (t.mono fun _ m => m.mono (by simp))

theorem null_two (F F' : P → ℝ) (l : ∀ p, 0 < D p → D p ≤ F p + F' p) (h : ζ ∈ Y.null (D ⊓ F)) (k : ζ ∈ Y.null (D ⊓ F'))
    (d : F ∈ Y.Div := by divisor) (d' : F' ∈ Y.Div := by divisor) : ζ ∈ Y.null D :=
  null_cover ![F, F'] (by simp [d, d']) 2 (fun p q => by have := l p q; simp; grind) (by simp [h, k])

theorem null_empty (l : ∀ p, ¬0 < D p) : ζ ∈ Y.null D := null_cover (ι := Empty) 0 (by simp) 1 (by simp [l]) (by simp)

def Chow (Y : Space P) (D : P → ℝ) : Type := Poly P ⧸ Y.null D

instance : CommRing (Y.Chow D) := inferInstanceAs (CommRing (_ ⧸ _))
instance : Algebra ℝ (Y.Chow D) := inferInstanceAs (Algebra ℝ (_ ⧸ _))

def toChow (Y : Space P) (D : P → ℝ) : Poly P →+* Y.Chow D := Ideal.Quotient.mk _

def cls (Y : Space P) (D u : P → ℝ) : Y.Chow D := Y.toChow D (X u)

@[simp] theorem mk_X : Y.toChow D (X u) = Y.cls D u := rfl
@[simp] theorem mk_C {c : ℝ} : Y.toChow D (C c) = algebraMap ℝ _ c := rfl
theorem mem_null : ζ ∈ Y.null D ↔ Y.toChow D ζ = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
theorem toChow_eq {ξ} : Y.toChow D ζ = Y.toChow D ξ ↔ ζ - ξ ∈ Y.null D := Ideal.Quotient.eq
theorem cls_eq_zero : Y.cls D u = 0 ↔ X u ∈ Y.null D := mem_null.symm

theorem cls_add (h : u ∈ Y.Div := by divisor) (k : v ∈ Y.Div := by divisor) : Y.cls D (u + v) = Y.cls D u + Y.cls D v := by
  refine (toChow_eq (ξ := X u + X v)).2 fun F _ _ => ?_
  filter_upwards [eventually_div h, eventually_div k] with T h k c χ t M m
  simp [(thick_liesOn F).op_X_add t.1 m h k]

theorem cls_smul (c : ℝ) (h : u ∈ Y.Div := by divisor) : Y.cls D (c • u) = algebraMap ℝ _ c * Y.cls D u := by
  refine (toChow_eq (ξ := C c * X u)).2 fun F _ _ => ?_
  filter_upwards [eventually_div h] with T h a χ t M m
  simp [(thick_liesOn F).op_X_smul t m h]

theorem cls_neg (h : u ∈ Y.Div := by divisor) : Y.cls D (-u) = -Y.cls D u := by simpa using cls_smul (D := D) (-1) h
@[simp] theorem cls_zero : Y.cls D 0 = 0 := by simpa using cls_smul (D := D) 0 Y.Div.zero_mem

theorem cls_sub (h : u ∈ Y.Div := by divisor) (k : v ∈ Y.Div := by divisor) : Y.cls D (u - v) = Y.cls D u - Y.cls D v := by
  rw [sub_eq_add_neg, cls_add h (neg_mem k), cls_neg k, sub_eq_add_neg]

theorem X_mul_mem (h : ζ ∈ Y.null (D ⊓ |u|)) (d : u ∈ Y.Div := by divisor) : X u * ζ ∈ Y.null D := by
  have k {v} (d : v ∈ Y.Div) (l : v ≤ |u|) : X (v ⊔ 0) * ζ ∈ Y.null D := fun F f k => by
    filter_upwards [eventually_eff d, eventually_inf f d,
      h (F ⊓ v) (by divisor) fun p q => min_le_min (k p (lt_min_iff.1 q).1) (l p)] with T e i n c χ t M m
    exact (thick_liesOn F).op_X_mul e t m fun c χ t =>
      n (t.mono fun _ m => m.mono (by simp)) (i _ ((thick_liesOn F).cone e m) (T.liesOn_sup_zero ▸ liesOn_cone e M))
  have a := k d (le_abs_self u)
  have b := k (neg_mem d) (neg_le_abs u)
  have e : Y.cls D (u ⊔ 0 - -u ⊔ 0) = _ := cls_sub
  rw [show u ⊔ 0 - -u ⊔ 0 = u from posPart_sub_negPart u] at e
  simp only [mem_null, map_mul, mk_X] at a b ⊢
  rw [e, sub_mul, a, b, sub_zero]

theorem cls_congr (e : ∀ p, 0 < D p → u p = v p) (h : u ∈ Y.Div := by divisor) (k : v ∈ Y.Div := by divisor) : Y.cls D u = Y.cls D v := by
  rw [← sub_eq_zero, ← cls_sub h k, cls_eq_zero, ← mul_one (X _)]
  exact X_mul_mem (null_empty (by simp +contextual [e]))

theorem cls_mul (e : ∀ p, 0 < D p → u p = 0 ∨ v p = 0) (h : u ∈ Y.Div := by divisor) (k : v ∈ Y.Div := by divisor) : Y.cls D u * Y.cls D v = 0 :=
  (mem_null (ζ := X u * X v)).1 <| X_mul_mem <| cls_eq_zero.1 <| (cls_congr fun p q => by simp at q; simpa [q.2] using e p q.1).trans cls_zero

theorem ConvexOn.mono {S S' : Set P} (h : Y.ConvexOn S u) (l : S' ⊆ S) : Y.ConvexOn S' u := h.imp fun _ h => ⟨h.1, h.2.mono l⟩
theorem FlatOn.mono {S S' : Set P} (h : Y.FlatOn S u) (l : S' ⊆ S) : Y.FlatOn S' u := ⟨h.1.mono l, h.2.mono l⟩

theorem cls_flat (f : Y.FlatOn {p | 0 < D p} u) (h : u ∈ Y.Div := by divisor) : Y.cls D u = 0 := by
  obtain ⟨⟨v, a, e⟩, w, b, e'⟩ := f
  rw [cls_congr e h (mem_div a), cls_eq_zero]
  intro F f l
  filter_upwards [eventually_nef a, eventually_nef b, eventually_countable_forall.2 fun n : ℕ =>
    eventually_twist f (nsmul_mem (mem_div b) n) (nsmul_mem (neg_mem (mem_div a)) n) fun p q => by
      have := q.trans_le (l p q); simp [← e this, ← e' this]] with T a b e
  refine (thick_liesOn F).X_mem (T.mem_div a) fun M m => ⟨_, fun n => e n M m ▸ T.mass_twist le_rfl ?_ ?_ (e n M m)⟩
  · simpa only [one_smul] using add_mem T.nef (nsmul_mem b n)
  · simpa only [one_smul, smul_neg, sub_neg_eq_add] using add_mem T.nef (nsmul_mem a n)

theorem null_split {ι : Type*} [Fintype ι] (u : ι → P → ℝ) (hu : ∀ i, u i ∈ Y.Div) (d : D ∈ Y.Div)
    (h : ∀ F ≤ D, (∀ i, (∀ p, 0 < F p → u i p < 2 * D p) ∨ ∀ p, 0 < F p → D p < u i p) → ζ ∈ Y.null F) : ζ ∈ Y.null D := by
  classical
  suffices ∀ s : Finset ι, ∀ F ≤ D, (∀ i ∉ s, (∀ p, 0 < F p → u i p < 2 * D p) ∨ ∀ p, 0 < F p → D p < u i p) → ζ ∈ Y.null F from
    this .univ D le_rfl (by simp)
  refine fun s => s.induction (by simpa using h) fun i s _ ih F l k => ?_
  refine null_two ((2 : ℝ) • D - u i) (u i - D) (fun p _ => by simp; linarith [l p]) (ih _ (inf_le_left.trans l) ?_) (ih _ (inf_le_left.trans l) ?_)
  all_goals
    intro j hj
    by_cases e : j = i
    · simp +contextual [e]
    · exact (k j (by simp [e, hj])).imp (by simp +contextual) (by simp +contextual)

end FormsAsCovers.Tests.Space
