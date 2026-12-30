import Gln.GaussianModel.Foundations.Cube.Volumes.RiemannSums
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.PermutationLatticeDisplacement

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix MeasureTheory Set Equiv GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes
variable {A ι ι' κ X X' Y Y' : Type} [Ring A]

@[simps] def extend (E : X' ≃ X × Y) (g : Perm (X × ι)) : Perm (X' × ι) where
  toFun p := (E.symm ((g ((E p.1).1, p.2)).1, (E p.1).2), (g ((E p.1).1, p.2)).2)
  invFun p := (E.symm ((g.symm ((E p.1).1, p.2)).1, (E p.1).2), (g.symm ((E p.1).1, p.2)).2)
  left_inv _ := by simp
  right_inv _ := by simp

@[simps] def exchange (e : ι ≃ κ × ι') : Perm (κ × ι) where
  toFun p := ((e p.2).1, e.symm (p.1, (e p.2).2))
  invFun p := ((e p.2).1, e.symm (p.1, (e p.2).2))
  left_inv _ := by simp
  right_inv _ := by simp

def box (t : ℝ) : ℝ → ℝ := (Iic t).indicator fun _ => 2 * t

theorem integrable_box (t : ℝ) : IntegrableOn (box t) (Ioi 0) := by
  simpa [box, integrableOn_indicator_iff, Iic_inter_Ioi] using integrableOn_const (by simp)

theorem integral_box {t : ℝ} (h : 0 ≤ t) : ∫ a in Ioi 0, box t a = t * (2 * t) := by
  simp [box, Iic_inter_Ioi, h]

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] {O O' : Subring (Entry A ι)} {r : MatFun (Entry A ι)} {t : ℝ}

omit [Fintype κ] in
theorem merge_eq (e : ι ≃ κ × ι') (a) : merge A e a = fromCols 1 (perm A (exchange e) a) := by
  unfold merge perm; congr! 9
  simp [Equiv.eq_symm_apply, Prod.ext_iff]; grind

theorem nil_mem : term (0 : Matrix ι ι A) 1 t ∈ O' := by simp [term]

theorem len_nonneg (g : Perm (X × ι)) : 0 ≤ len r g := Real.sqrt_nonneg _

namespace Rank
variable (h : Rank O O' r) [Nonempty X] {g : Perm (X × ι)}
include h

theorem gap_le_one (g : Perm (X × ι)) : gap r g 0 ≤ 1 := by
  have := h.left (fromCols (1 : Matrix X X _) (perm A g 0)) (1 : Matrix (X ⊕ X) (X ⊕ X) _) (by simp [h.perm_mem])
  rw [gap, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  simp [h.rank_one] at this; linarith

theorem under (ht : 0 ≤ t) (m : ∀ x y, perm A g t x y ∈ O') : Under (box t) (gap r g) := by
  refine ⟨h.antitone_gap g, h.gap_nonneg g, fun a ha => ?_⟩
  rw [box, indicator]; split_ifs with l
  · have := h.le_gap g ht
    have p := h.gap_nonneg g 0
    grw [h.gap_eq_zero m, ← Real.add_one_le_exp] at this
    nlinarith [h.gap_le_one g, h.antitone_gap g ha]
  · exact (h.antitone_gap g (le_of_not_ge l)).trans (h.gap_eq_zero m).le

theorem len_le (ht : 0 ≤ t) (m : ∀ x y, perm A g t x y ∈ O') (m' : ∀ x y, perm A g⁻¹ t x y ∈ O') : len r g ≤ 2 * t := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_mono_of_nonneg (.of_forall fun a => ?_) (integrable_box t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)).trans ?_⟩
  · have := h.gap_nonneg g a; have := h.gap_nonneg g⁻¹ a; dsimp; positivity
  · linarith [(h.under ht m).2.2 a (le_of_lt ha), (h.under ht m').2.2 a (le_of_lt ha)]
  · rw [integral_box ht]; nlinarith

theorem len_local (H : ∀ x, ∃ y, ∀ i, g (x, i) = (y, i)) : len r g ≤ 0 := by
  choose w hw using H
  have (p : Prop) [Decidable p] : term (.of fun i j : ι => if p ∧ i = j then (1 : A) else 0 : Matrix ι ι A) 1 0 ∈ O' := by
    by_cases e : p <;> simp only [e, true_and, false_and, ite_false]
    exacts [one_mem O', nil_mem]
  simpa using h.len_le (g := g) le_rfl (fun x y => by simpa [perm, hw] using this _)
    fun x y => by simpa [perm, Equiv.eq_symm_apply, hw] using this _

theorem len_letter {w : Perm X} {u : Perm ι} (i : u⁻¹ = u) (ht : 0 ≤ t)
    (m : term (.of fun i j => if i = u j then 1 else 0 : Matrix ι ι A) 1 t ∈ O') : len r (w.prodCongr u) ≤ 2 * t := by
  have (w : Perm X) (x y) : perm A (w.prodCongr u) t x y ∈ O' := by
    by_cases e : x = w y <;> simp [perm, e]
    exacts [m, nil_mem]
  exact h.len_le ht (this w) (by rw [← i] at this; exact this w⁻¹)

theorem len_conj (k g : Perm (X × ι)) : len r (k * g * k) ≤ len r g + 2 * len r k := by
  grw [h.len_mul, h.len_mul]; linarith

theorem len_extend [Fintype X'] [DecidableEq X'] [Fintype Y] [Nonempty Y] (E : X' ≃ X × Y) (g : Perm (X × ι)) : len r (extend E g) = len r g := by
  classical
  have (g : Perm (X × ι)) (a) : gap r (extend E g) a = gap r g a := by
    rw [gap, h.eq (m' := blockDiagonal fun _ : Y => fromCols (1 : Matrix X X _) (perm A g a)) E ((E.sumCongr E).trans (sumProdDistrib ..).symm),
      h.sum, Fintype.card_congr E, gap]
    · simp; field_simp
    simp only [Sum.forall, E.symm.surjective.forall, Prod.forall]
    intro x y
    constructor <;> intro x' y' <;> by_cases e : y = y' <;> simp [blockDiagonal_apply, Matrix.one_apply, e, perm, Prod.ext_iff]
    exact MonoidAlgebra.single_zero _
  simp only [len, show (extend E g)⁻¹ = extend E g⁻¹ from rfl, this]

omit [Fintype κ] [DecidableEq κ] in
theorem len_le_twice [Fintype Y] [DecidableEq Y] [Nonempty Y] {σ : Perm (Y × ι)} (e : κ × ι' ≃ ι) (f : κ × Y' ≃ Y)
    (hσ : ∀ k y l j, σ (f (k, y), e (l, j)) = (f (l, y), e (k, j))) (hg : ∀ x k, ∃ x' k', ∀ j, g (x, e (k, j)) = (x', e (k', j))) :
    len r g ≤ 2 * len r σ := by
  rw [← h.len_extend (.refl (X × Y)) g, ← h.len_extend (.prodComm X Y) σ]
  set G := extend (.refl (X × Y)) g; set S := extend (.prodComm X Y) σ
  have i : S * S = 1 := Equiv.ext (by simp [e.surjective.forall, f.surjective.forall, S, hσ])
  have := h.len_conj S (S * G * S)
  rw [show S * (S * G * S) * S = (S * S) * G * (S * S) by simp only [mul_assoc], i, one_mul, mul_one] at this
  refine this.trans (add_le_of_nonpos_left (h.len_local ?_))
  rintro ⟨x, y⟩
  obtain ⟨⟨k, y⟩, rfl⟩ := f.surjective y
  obtain ⟨x', k', H⟩ := hg x k
  exact ⟨(x', f (k', y)), by simp [e.surjective.forall, S, G, hσ, H]⟩

omit [Nonempty X] [Fintype X] [DecidableEq X]

theorem len_exchange [Nonempty κ] (e : ι ≃ κ × ι') : len r (exchange e) ^ 2 = ∫ a in Ioi 0, gap r (exchange e) a := by
  simp only [len, show (exchange e)⁻¹ = exchange e from rfl, add_self_div_two]
  exact Real.sq_sqrt (integral_nonneg (h.gap_nonneg _))

end Rank

theorem exists_shift (H : Orders O O') (g : Perm (X × ι)) : ∃ t ≥ 0, ∀ x y, perm A g t x y ∈ O' := by
  have (x : Entry A ι) : x ∈ GaussianFoundations.Cube.locals _ _ := by
    induction x using induction with
    | zero => simp
    | add x y => exact add_mem ‹_› ‹_›
    | term a γ e => exact Subring.subset_closure ⟨a, 1, 1, e, by congr; subsingleton⟩
  simpa [shift_perm] using ((eventually_ge_atTop 0).and (eventually_all.2 fun x => eventually_all.2 fun y => H.bounded (this (perm A g 0 x y)))).exists

theorem Rank.le_len (h : Rank O O' r) [Nonempty κ] {e : ι ≃ κ × ι'} {c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (H : (1 + c) * Fintype.card κ ≤ r (merge A e 0)) :
    c / 3 ≤ len r (exchange e) := by
  obtain ⟨t, ht, m⟩ := exists_shift h.orders (exchange e)
  refine le_of_sq_le_sq ?_ (len_nonneg _)
  rw [h.len_exchange]
  refine le_trans ?_ (setIntegral_mono_on (integrable_box (c / 4)) ((h.under ht m).integrable (integrable_box t)) measurableSet_Ioi fun a ha => ?_)
  · rw [integral_box (by positivity)]; nlinarith
  rw [box, indicator]; split_ifs with l
  · have := h.le_gap (exchange e) (le_of_lt ha)
    rw [← le_div_iff₀ (by positivity), merge_eq] at H
    grw [gap, sub_add_cancel, ← H, ← Real.add_one_le_exp] at this
    nlinarith [mem_Iic.1 l]
  · exact h.gap_nonneg ..

end Maass.HardSubspace₂.Volume
