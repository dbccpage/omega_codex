import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Group.PiLex

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms ValuedField Lin.Sub Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {m : ℕ}

theorem len_sup_eq_sum {ι α Γ : Type} [Finite ι] [LinearOrder Γ] {φ : α → Γ} (i : φ.Injective) (X : α → K.Mod ι) (Z : K.Mod ι) (s : Finset α)
    (w : ∀ a ∈ s, X a ≲ Z) : len (s.sup X) Z = ∑ a ∈ s, len (X a) ({b ∈ s | φ a < φ b}.sup X ⊔ Z) := by
  classical
  induction s using Finset.induction_on_min_value φ with
  | empty => simp
  | insert a s n l h =>
    rw [sum_insert n, sup_insert, len_sup_eq _ _ _ (by simpa using w), h fun b m => w b (by simp [m]), filter_insert, ite_eq_right (lt_irrefl _),
      filter_true_of_mem fun b m => (l b m).lt_of_ne (i.ne (by rintro rfl; exact n m))]
    exact congrArg _ (sum_congr rfl fun b m => by rw [filter_insert, ite_eq_right (l b m).not_gt])

abbrev Mon (m : ℕ) := Fin 2 → Fin (m + 1) → ℕ

def Mon.deg : Mon m →+ Fin 2 → ℕ := ⟨⟨fun a k => ∑ i, a k i, by simp; rfl⟩, fun _ _ => funext fun _ => sum_add_distrib⟩

theorem Mon.deg_apply (a : Mon m) (k) : deg a k = ∑ i, a k i := rfl

def mons (m : ℕ) (e : Fin 2 → ℕ) : Finset (Mon m) := Fintype.piFinset fun k => piAntidiag univ (e k)

@[simp] theorem mem_monomials₃ {a : Mon m} {e} : a ∈ mons m e ↔ a.deg = e := by simp [mons, funext_iff, Mon.deg_apply]

theorem card_monomials₃ (e) : #(mons m e) = ∏ k, (e k + m).choose m := by
  rw [mons, Fintype.card_piFinset]; congr! with k
  have := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin (m + 1)))) (e k)
  rw [← Nat.choose_symm_add, add_comm (e k)]
  simpa [finsuppAntidiag, add_right_comm m 1] using this

theorem prod_pow_le_factorial_sq_mul_card_monomials (e : Fin 2 → ℕ) : (∏ k, (e k : ℝ)) ^ m ≤ m.factorial ^ 2 * #(mons m e) := by
  have h k : (e k : ℝ) ^ m ≤ (e k + m).choose m * m.factorial :=
    le_trans (by gcongr; omega) ((div_le_iff₀ (by positivity)).1 (Nat.pow_le_choose (α := ℝ) m (e k + m)))
  rw [card_monomials₃, Fin.prod_univ_two, Fin.prod_univ_two, mul_pow]; grw [h 0, h 1]; push_cast; linarith

theorem card_monomials_le₂ (e : Fin 2 → ℕ) : m.factorial ^ 2 * #(mons m e) ≤ (∏ k, (e k + m : ℝ)) ^ m := by
  have h k := (le_div_iff₀ (by positivity)).1 (Nat.choose_le_pow_div (α := ℝ) m (e k + m))
  push_cast at h
  rw [card_monomials₃, Fin.prod_univ_two, Fin.prod_univ_two, mul_pow]; grw [← h 0, ← h 1]; push_cast; linarith

theorem filter_monomials_eq_image_add (a : Mon m) (e) : {b ∈ mons m (a.deg + e) | a ≤ b} = (mons m e).image (a + ·) := by
  ext b; simp only [mem_filter, mem_monomials₃, mem_image, le_iff_exists_add]
  exact ⟨by rintro ⟨h, c, rfl⟩; exact ⟨c, by simpa using h, rfl⟩, by rintro ⟨c, rfl, rfl⟩; simp⟩

theorem card_filter_monomials_eq (a : Mon m) (e) : #{b ∈ mons m (a.deg + e) | a ≤ b} = #(mons m e) := by
  rw [filter_monomials_eq_image_add, card_image_of_injective _ (add_right_injective a)]

variable (K m) in
structure Cyclic (ι : (Fin 2 → ℕ) → Type) [∀ e, Finite (ι e)] (κ : ℝ) where
  X (e) : Mon m → K.Mod (ι e)
  S (e) : K.Mod (ι e)
  torsion {a : Mon m} {e} : a.deg = e → X e a ≲ S e
  mul (b : Mon m) (e) : ∃ f : K.Map (ι e) (ι (e + b.deg)), f.act (S e) ≤ S _ ∧ ∀ a : Mon m, a.deg = e → f.act (X e a) = X _ (a + b)
  growth (e : Fin 2 → ℕ) : κ * (∏ k, (e k : ℝ)) ^ m ≤ len ((mons m e).sup (X e)) (S e)

namespace Cyclic
variable {ι : (Fin 2 → ℕ) → Type} [∀ e, Finite (ι e)] {κ : ℝ} (Q : Cyclic K m ι κ) {e : Fin 2 → ℕ} {a : Mon m}

def key (k : Fin 2) (a : Mon m) : ℕ ×ₗ Lex (Fin (m + 1) → ℕ) ×ₗ Lex (Fin (m + 1) → ℕ) := toLex (a k 0, toLex (toLex (a 0), toLex (a 1)))

theorem key_injective (k) : (key (m := m) k).Injective := fun a b h => by
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact funext (Fin.forall_fin_two.2 h.2)

theorem key_add (k) (a b : Mon m) : key k (a + b) = key k a + key k b := rfl

def share (k : Fin 2) (e : Fin 2 → ℕ) (a : Mon m) : ℝ := len (Q.X e a) ({b ∈ mons m e | key k a < key k b}.sup (Q.X e) ⊔ Q.S e)

theorem share_add_le (k) (a b : Mon m) : Q.share k (a + b).deg (a + b) ≤ Q.share k a.deg a := by
  obtain ⟨f, s, x⟩ := Q.mul b a.deg
  have w := (Q.torsion (a := a) rfl).trans_le (le_sup_right (a := {b ∈ mons m a.deg | key k a < key k b}.sup (Q.X _)))
  rw [map_add, share, ← x a rfl]
  refine (len_mono_right _ ?_ (w.act f)).trans (len_act_le f _ _ w)
  rw [act_sup]
  refine sup_le_sup (act_le_iff.2 (Finset.sup_le fun c h => act_le_iff.1 ?_)) s
  rw [mem_filter, mem_monomials₃] at h
  rw [x c h.1]; exact le_sup (mem_filter.2 ⟨by simp [h.1], by rw [key_add, key_add]; exact add_lt_add_left h.2 _⟩)

theorem share_le (k) {b : Mon m} (l : a ≤ b) (h : b.deg = e) : Q.share k e b ≤ Q.share k a.deg a := by
  obtain ⟨c, rfl⟩ := exists_add_of_le l
  exact h ▸ Q.share_add_le k a c

theorem le_share (k) (a : Mon m) : κ * m.factorial ^ 2 ≤ Q.share k a.deg a := by
  set q := Q.share k a.deg a
  set C := Q.share k (0 : Mon m).deg 0
  have p : 0 ≤ q := len_nonneg ..
  have c : q ≤ C := Q.share_le k zero_le rfl
  have h (t : ℕ) : (κ * m.factorial ^ 2 * (∏ k, (a.deg k + t : ℝ)) ^ m) + (C - q) * (∏ _ : Fin 2, (t : ℝ)) ^ m ≤ C * (∏ k, (a.deg k + m + t : ℝ)) ^ m := by
    have g := Q.growth (a.deg + fun _ => t)
    rw [len_sup_eq_sum (key_injective k) _ _ _ fun _ h => Q.torsion (mem_monomials₃.1 h)] at g
    replace g := g.trans (sum_le_sum (g := fun b => C - if a ≤ b then C - q else 0) fun b h => by
      split_ifs with l
      exacts [(Q.share_le k l (mem_monomials₃.1 h)).trans_eq (by ring), (Q.share_le k zero_le (mem_monomials₃.1 h)).trans_eq (by ring)])
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_filter_monomials_eq] at g
    have u := card_monomials_le₂ (m := m) (a.deg + fun _ => t)
    simp only [Pi.add_apply, Nat.cast_add, nsmul_eq_mul, add_right_comm _ (t : ℝ)] at g u
    have := sub_nonneg.2 c; have := p.trans c
    linear_combination (m.factorial : ℝ) ^ 2 * g + C * u + (C - q) * prod_pow_le_factorial_sq_mul_card_monomials (m := m) fun _ => t
  have : Tendsto (fun s : ℝ => C * (∏ k, ((a.deg k + m) * s + 1)) ^ m - κ * m.factorial ^ 2 * (∏ k, (a.deg k * s + 1)) ^ m) (𝓝 0) _ :=
    Continuous.tendsto (by fun_prop) 0
  have := ge_of_tendsto (b := C - q) (this.comp tendsto_inv_atTop_nhds_zero_nat) <| (eventually_gt_atTop 0).mono fun t l => by
    have e (x : Fin 2 → ℝ) : (∏ k, (x k * (t : ℝ)⁻¹ + 1)) ^ m = (∏ k, (x k + t)) ^ m / (∏ _ : Fin 2, (t : ℝ)) ^ m := by
      rw [← div_pow, ← prod_div_distrib]; congr! 2; field_simp
    rw [Function.comp, e, e, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity)]; linarith [h t]
  simp at this; linarith

theorem le_len (k) {s t : Finset (Mon m)} (hs : s ⊆ mons m e) (l : t ⊆ s) (h : ∀ a ∈ s \ t, ∀ b ∈ t, a k 0 < b k 0) :
    κ * m.factorial ^ 2 * (#s - #t) + len (t.sup (Q.X e)) (Q.S e) ≤ len (s.sup (Q.X e)) (Q.S e) := by
  have w a (h : a ∈ s) := Q.torsion (mem_monomials₃.1 (hs h))
  rw [← Nat.cast_sub (card_le_card l), ← card_sdiff_of_subset l, mul_comm _ (#(s \ t) : ℝ), ← nsmul_eq_mul, ← sum_const]
  conv_rhs => rw [← sdiff_union_of_subset l]
  rw [sup_union, len_sup_eq _ _ _ (by rw [← sup_union, sdiff_union_of_subset l]; simpa using w),
    len_sup_eq_sum (key_injective k) _ (_ ⊔ _) _ fun a h => (w a (mem_sdiff.1 h).1).trans_le le_sup_right]
  gcongr with a n
  obtain rfl := mem_monomials₃.1 (hs (mem_sdiff.1 n).1)
  refine (Q.le_share k a).trans (len_mono_right _ ?_ ((Q.torsion rfl).trans_le (le_sup_of_le_right le_sup_right)))
  rw [← sup_assoc, ← sup_union]; gcongr
  exact union_subset (filter_subset_filter _ (sdiff_subset.trans hs)) fun b m => mem_filter.2 ⟨hs (l m), Prod.Lex.left _ _ (h a n b m)⟩

def corner (m : ℕ) (d : Fin 2 → ℕ) : Mon m := fun k => Pi.single 0 (d k)

@[simp] theorem deg_corner (d) : (corner m d).deg = d := by ext; simp [corner, Mon.deg_apply]

theorem corner_le {d} : corner m d ≤ a ↔ ∀ k, d k ≤ a k 0 :=
  ⟨fun h k => by simpa [corner] using h k 0, fun h k i => by by_cases z : i = 0 <;> simp [corner, z, h]⟩

theorem len_corner_le (d e : Fin 2 → ℕ) (p : 0 ≤ κ) :
    len ((mons m e).sup fun a => Q.X (d + e) (corner m d + a)) (Q.S _) - κ * (∏ k, (e k + m : ℝ)) ^ m ≤
      len ((mons m (d + e)).sup (Q.X (d + e))) (Q.S _) - κ * (∏ k, ((d + e) k : ℝ)) ^ m := by
  set s := mons m (d + e)
  have a := Q.le_len 0 (s := s) Subset.rfl (filter_subset (fun a => d 0 ≤ a 0 0) s) (by simp; grind)
  have b := Q.le_len 1 (filter_subset (fun a => d 0 ≤ a 0 0) s) (filter_subset (fun a => d 1 ≤ a 1 0) _) (by simp; grind)
  have f := filter_monomials_eq_image_add (corner m d) e
  have c := card_filter_monomials_eq (corner m d) e
  simp only [deg_corner, corner_le, Fin.forall_fin_two] at f c
  rw [filter_filter, c, f, sup_image] at b
  simp only [Function.comp_def] at b
  linear_combination a + b + κ * prod_pow_le_factorial_sq_mul_card_monomials (m := m) (d + e) + κ * card_monomials_le₂ (m := m) e

end Cyclic
end SteinbergForms.Canonical
