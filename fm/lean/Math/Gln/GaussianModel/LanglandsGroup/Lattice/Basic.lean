import Gln.GaussianModel.LanglandsGroup.Lattice.Defs
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Sheaf Lin.Sub Filter Topology
open GaussianFoundations.Probe (Separate)

variable {L L' : Lin} [World L] [World L'] {ι α : Type} [Finite ι] {V V' : L.Div}

theorem excessLength_eq_red (p : 0 ≤ V) (X Y : L.Sub ι) : excessLength V X Y = ddeg V * exc (red V X) (red V Y) := by
  rw [excessLength, ← mul_rk_map_red p, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq, mul_sub]

theorem excessLength_nonneg (p : 0 ≤ V) (X Y : L.Sub ι) : 0 ≤ excessLength V X Y :=
  (mul_nonneg (divisor_degree_nonneg p) (exc_nonneg ..)).trans (excessLength_eq_red p X Y).ge

theorem excessLength_le (p : 0 ≤ V) (X Y : L.Sub ι) : excessLength V X Y ≤ ddeg V * exc X Y :=
  (excessLength_eq_red p X Y).trans_le (mul_le_mul_of_nonneg_left (Spec.excess_spec_le ..) (divisor_degree_nonneg p))

theorem excessLength_mono (p : 0 ≤ V) (l : V ≤ V') (X Y : L.Sub ι) : excessLength V X Y ≤ excessLength V' X Y := by
  have h := le_lenAt_add (.fst + .snd) (X.prod Y) p (sub_nonneg.2 l)
  have k := excessLength_nonneg (sub_nonneg.2 l) X Y
  simp only [excessLength, map_sub, add_sub_cancel] at h k ⊢; linarith

theorem excessLength_sub_le (p : 0 ≤ V) (l : V ≤ V') (X Y : L.Sub ι) : excessLength V' X Y - excessLength V X Y ≤ (ddeg V' - ddeg V) * exc X Y := by
  have := lenAt_sub_le (.fst + .snd) (X.prod Y) p l
  rw [← Lin.Sub.sup_eq_map] at this; simp only [excessLength, exc]; linarith

theorem excessLength_add (h : V ⊓ V' = 0) (X Y : L.Sub ι) : excessLength (V + V') X Y = excessLength V X Y + excessLength V' X Y := by
  simp only [excessLength, lenAt_add _ _ h, map_add]; ring

theorem excessLength_sup_add_inf (V V' : L.Div) (X Y : L.Sub ι) : excessLength (V ⊔ V') X Y + excessLength (V ⊓ V') X Y = excessLength V X Y + excessLength V' X Y := by
  have := congrArg ddeg (inf_add_sup V V')
  simp only [excessLength, map_add] at this ⊢; linear_combination lenAt_sup_add_inf (.fst + .snd) (X.prod Y) V V' - rk Y * this

theorem excessLength_ext (φ : Ext L L') (V : L.Div) (X Y : L.Sub ι) : excessLength (φ.div V) (φ X) (φ Y) = excessLength V X Y := by
  rw [excessLength, ← Lax.map_prod, φ.lenAt_eq, φ.divisorDegree_div, φ.rk_eq]; rfl

@[fun_prop] theorem continuous_excessLength (V : L.Div) (Y : L.Sub ι) : Continuous fun X => excessLength V X Y := by
  unfold excessLength Lin.Sub.prod; fun_prop

theorem separate_ext {J : α → L.Div} (s : Separate J) (φ : Ext L L') : Separate fun k => φ.div (J k) :=
  ⟨fun k => φ.div_nonneg (s.nonneg k), fun _ _ n => by beta_reduce; rw [← φ.div_inf, φ.divisorDegree_div]; exact s.inf n⟩

theorem excessLength_eq_len [Core L] {X Y : L.Sub ι} (p : 0 ≤ V) (x : Bdl X) (y : Bdl Y) : excessLength V X Y = len (sheaf X) (sheaf Y ⊔ (ideal V).pow ι) := by
  rw [excessLength, lenAt_eq_len p _ (Bdl.prod x y), sheaf_prod x y, ← Lin.Sub.sup_eq_map, len_sup_eq, len_reduction p y]; ring

namespace Lattices

theorem divDeg_inf_sum {J : α → L.Div} (s : Separate J) {t : Finset α} {a} (n : a ∉ t) : ddeg (J a ⊓ ∑ k ∈ t, J k) ≤ 0 := by
  induction t using Finset.cons_induction with
  | empty => simp [s.nonneg]
  | cons b t _ ih =>
    rw [Finset.mem_cons, not_or] at n
    have p : 0 ≤ ∑ k ∈ t, J k := Finset.sum_nonneg fun k _ => s.nonneg k
    have : J a ⊓ (J b + ∑ k ∈ t, J k) ≤ J a ⊓ J b + J a ⊓ ∑ k ∈ t, J k := by
      simp only [add_inf, inf_add, le_inf_iff]
      exact ⟨⟨inf_le_of_left_le (le_add_of_nonneg_left (s.nonneg a)), inf_le_of_left_le (le_add_of_nonneg_left (s.nonneg b))⟩,
        inf_le_of_left_le (le_add_of_nonneg_right p), inf_le_right⟩
    grw [Finset.sum_cons, divisor_degree_mono this, map_add, ih n.2, add_zero]; exact (s.inf n.1).le

variable [Core L] {X : L.Sub ι}

theorem len_inf {A B : L.Sheaf ι} (x : Bdl X) (p : 0 ≤ V) (p' : 0 ≤ V') (d : ddeg (V ⊓ V') ≤ 0) (a : (ideal V).pow ι ≤ A) (b : (ideal V').pow ι ≤ B) :
    len (sheaf X) (A ⊓ B) = len (sheaf X) A + len (sheaf X) B := by
  have e : sheaf X ⊓ (ideal V).pow ι ⊔ sheaf X ⊓ (ideal V').pow ι = sheaf X := by
    refine eq_of_le (by simp) (by simp) ?_
    have h := height_sup_add_inf (sheaf X ⊓ (ideal V).pow ι) (sheaf X ⊓ (ideal V').pow ι)
    have i : sheaf X ⊓ (ideal V).pow ι ⊓ (sheaf X ⊓ (ideal V').pow ι) = sheaf X ⊓ (ideal (V ⊔ V')).pow ι := by ext; simp [ideal_sup, forall_and]; tauto
    have k := congrArg ddeg (inf_add_sup V V')
    rw [i, height_inf_ideal p x, height_inf_ideal p' x, height_inf_ideal (le_sup_of_le_left p) x] at h
    simp only [map_add] at k; rw [height_sheaf x]; nlinarith [rk_nonneg X]
  have : sheaf X ⊓ A ⊔ B = sheaf X ⊔ B :=
    (sup_le_sup_right inf_le_left _).antisymm (sup_le (e.ge.trans (sup_le_sup (inf_le_inf_left _ a) (inf_le_of_right_le b))) le_sup_right)
  rw [len_inf_eq]; simp only [len, this]

theorem len_finsetInf {J : α → L.Div} {A : α → L.Sheaf ι} (x : Bdl X) (s : Separate J) (l : ∀ k, (ideal (J k)).pow ι ≤ A k) (t : Finset α) :
    len (sheaf X) (t.inf A) = ∑ k ∈ t, len (sheaf X) (A k) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t n ih =>
    rw [Finset.inf_cons, Finset.sum_cons, ← ih]
    refine len_inf x (s.nonneg a) (Finset.sum_nonneg fun k _ => s.nonneg k) (divDeg_inf_sum s n) (l a) (Finset.le_inf fun k m x h => l k ?_)
    exact mem_pow.2 fun i => ideal_anti (Finset.single_le_sum (fun k _ => s.nonneg k) m) (mem_pow.1 h i)

end Lattices

variable [Fintype α] {X : L.Sub ι} {Y : α → L.Sub ι} {J : α → L.Div}

@[simp] theorem sat_latSheaf [Core L] (Y : α → L.Sub ι) (J : α → L.Div) : sat (latSheaf Y J) = ⊤ := by simp [latSheaf]

theorem latDeg_eq [Core L] (y : ∀ k, Bdl (Y k)) (s : Separate J) (x : Bdl X) : latDeg Y J X = -height (sheaf X ⊓ latSheaf Y J) := by
  have := Lattices.len_finsetInf x s (fun k => le_sup_right (a := sheaf (Y k))) .univ
  rw [len_eq, height_sheaf x] at this
  simp only [latDeg, excessLength_eq_len (s.nonneg _) x (y _), ← this, latSheaf]; ring

theorem latDeg_ext (φ : Ext L L') (x : Bdl X) : latDeg (fun k => φ (Y k)) (fun k => φ.div (J k)) (φ X) = latDeg Y J X := by
  simp only [latDeg, excessLength_ext, φ.ht_eq x]

theorem latDeg_le (p : ∀ k, 0 ≤ J k) (X : L.Sub ι) : latDeg Y J X ≤ -ht X := sub_le_self _ (Finset.sum_nonneg fun k _ => excessLength_nonneg (p k) ..)

theorem latDeg_bot (p : ∀ k, 0 ≤ J k) : latDeg Y J ⊥ = 0 := by
  simp [latDeg, fun k => le_antisymm (by simpa [excess_eq_zero₂.2 (bot_le (a := Y k))] using excessLength_le (p k) ⊥ (Y k)) (excessLength_nonneg (p k) ⊥ (Y k))]

theorem le_latDeg_sat [Core L] (y : ∀ k, Bdl (Y k)) (s : Separate J) (G : L.Sheaf ι) :
    -height G - ∑ k, len G (sheaf (Y k) ⊔ (ideal (J k)).pow ι) ≤ latDeg Y J (sat G) := by
  have a : height (sheaf (sat G) ⊓ latSheaf Y J) ≤ height (G ⊓ latSheaf Y J) :=
    height_anti (inf_le_inf_right _ (le_sheaf_sat G)) (by simp [sat_sheaf_le])
  have b (t : Finset α) : len G (t.inf fun k => sheaf (Y k) ⊔ (ideal (J k)).pow ι) ≤ ∑ k ∈ t, len G (sheaf (Y k) ⊔ (ideal (J k)).pow ι) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t n ih => grw [Finset.inf_cons, Finset.sum_cons, ← ih]; exact len_inf_le (by simp) (by simp)
  have := b .univ
  rw [len_eq, ← latSheaf] at this; rw [latDeg_eq y s (isBundle_sat G)]; linarith

end LanglandsGroupTheory
