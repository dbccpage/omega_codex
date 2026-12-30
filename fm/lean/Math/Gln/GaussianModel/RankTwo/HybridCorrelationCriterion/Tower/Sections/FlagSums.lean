import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.Antidiag.Pi

noncomputable section
namespace RankTwoForms.Hybrid.Stair
open GaussianFoundations GaussianFoundations.Galois Maass Finset PowerSeries
variable {ι : Type*} {s : Finset ι} {c c' : ι → ℕ → ℝ} {r k : ℕ} {j : ι} {W δ : ℝ}

def density (c : ι → ℕ → ℝ) (s : Finset ι) : ℝ⟦X⟧ := ∏ j ∈ s, (1 - X) * PowerSeries.mk (c j)

def low (c : ι → ℕ → ℝ) (s : Finset ι) (r : ℕ) : ℝ := ∑ k ∈ range r, coeff k (density c s)

theorem coeff_mul_range (f g : ℝ⟦X⟧) (r) : coeff r (f * g) = ∑ t ∈ range (r + 1), coeff t f * coeff (r - t) g := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem sum_coeff (f : ℝ⟦X⟧) (r) : ∑ k ∈ range (r + 1), coeff k f = coeff r (f * PowerSeries.mk 1) := by simp [coeff_mul_range]

theorem sum_coeff_mul (f : ℝ⟦X⟧) (r) : ∑ k ∈ range (r + 1), coeff k ((1 - X) * f) = coeff r f := by
  rw [sum_coeff, mul_comm, ← mul_assoc, mk_one_mul_one_sub_eq_one, one_mul]

theorem coeff_nonneg {f : ℕ → ℝ} (m : Monotone f) (z : 0 ≤ f 0) (k) : 0 ≤ coeff k ((1 - X) * PowerSeries.mk f) := by
  cases k <;> simp [sub_mul, z, m (Nat.le_succ _)]

@[simp] theorem low_zero : low c s 0 = 0 := rfl

theorem low_mul (a : ι → ℝ) : low (fun j t => a j * c j t) s r = (∏ j ∈ s, a j) * low c s r := by
  have (j : ι) : (1 - X) * PowerSeries.mk (fun t => a j * c j t) = C (a j) * ((1 - X) * PowerSeries.mk (c j)) := by rw [mul_left_comm]; congr 1; ext; simp
  simp only [low, density, this, mul_sum]
  rw [prod_mul_distrib, ← map_prod]; simp only [coeff_C_mul]

theorem low_congr (h : ∀ j ∈ s, c j = c' j) : low c s r = low c' s r := by rw [low, low, density, density, prod_congr rfl fun j m => by rw [h j m]]

variable [DecidableEq ι]

theorem density_nonneg (m : ∀ j ∈ s, Monotone (c j) ∧ 0 ≤ c j 0) (k) : 0 ≤ coeff k (density c s) := by
  induction s using Finset.induction generalizing k with
  | empty => simp [density, coeff_one]; positivity
  | insert j s n h =>
    rw [forall_mem_insert] at m
    rw [density, prod_insert n, coeff_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (coeff_nonneg m.1.1 m.1.2 _) (h m.2 _)

theorem low_insert (n : j ∉ s) : low c (insert j s) (r + 1) = coeff r (density c s * PowerSeries.mk (c j)) := by
  rw [low, density, prod_insert n, mul_assoc, sum_coeff_mul, mul_comm, density]

theorem low_ite [Fintype ι] (v : ι → ℝ) : low (fun j t => if j ∈ s then c j t else v j) univ r = (∏ j ∈ sᶜ, v j) * low c s r := by
  have (j : ι) : (1 - X) * PowerSeries.mk (fun _ => v j) = C (v j) := by ext (_ | k) <;> simp [sub_mul]
  have : density (fun j t => if j ∈ s then c j t else v j) univ = C (∏ j ∈ sᶜ, v j) * density c s := by
    rw [density, ← prod_compl_mul_prod s, map_prod]
    exact congr($(prod_congr rfl fun j m => by simp [mem_compl.1 m, this]) * $(prod_congr rfl fun j m => by simp [m]))
  simp only [low, this, coeff_C_mul, mul_sum]

theorem low_le_pow (m : ∀ j ∈ s, Monotone (c j) ∧ 0 ≤ c j 0) (w : 0 ≤ W) (h : ∀ j ∈ s, ∀ t < r, c j t ≤ W) : low c s r ≤ W ^ #s := by
  obtain _ | r := r
  · exact pow_nonneg w _
  induction s using Finset.induction with
  | empty => simp [low, density, coeff_one]
  | insert j s n ih =>
    rw [forall_mem_insert] at m h
    rw [low_insert n, coeff_mul_range, card_insert_of_notMem n, pow_succ]
    grw [← ih m.2 h.2, low, sum_mul]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by simpa using h.1 _ (by omega)) (density_nonneg m.2 _)

theorem low_le_add (m : ∀ j ∈ s, Monotone (c j) ∧ 0 ≤ c j 0) (m' : ∀ j ∈ s, MonotoneOn (c' j) (.Iio r) ∧ 0 ≤ c' j 0) (w : 1 ≤ W) (d : 0 ≤ δ)
    (h : ∀ j ∈ s, ∀ t < r, c j t ≤ c' j t + δ ∧ c' j t + δ ≤ W) (l : k ≤ r) : low c s k ≤ low c' s k + #s * δ * W ^ #s := by
  have w0 : 0 ≤ W := by linarith
  induction s using Finset.induction generalizing k with
  | empty => simp [low, density]
  | insert j s n ih =>
    obtain _ | k := k
    · simp; positivity
    rw [forall_mem_insert] at m m' h
    have a : low c (insert j s) (k + 1) ≤ coeff k (density c s * PowerSeries.mk (c' j)) + low c s (k + 1) * δ := by
      simp only [low_insert n, coeff_mul_range]
      simp only [low, sum_mul, ← sum_add_distrib, ← mul_add, coeff_mk]
      exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h.1 _ (by omega)).1 (density_nonneg m.2 _)
    have e (c) : coeff k (density c s * PowerSeries.mk (c' j)) = ∑ t ∈ range (k + 1), coeff t ((1 - X) * PowerSeries.mk (c' j)) * low c s (k - t + 1) := by
      simp only [low, sum_coeff, ← coeff_mul_range]
      congr 1; linear_combination -(density c s * PowerSeries.mk (c' j)) * mk_one_mul_one_sub_eq_one ℝ
    have b : coeff k (density c s * PowerSeries.mk (c' j)) ≤ low c' (insert j s) (k + 1) + c' j k * (#s * δ * W ^ #s) := by
      rw [low_insert n, e, e, ← coeff_mk k (c' j), ← sum_coeff_mul _ k, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun t p => (mul_le_mul_of_nonneg_left (ih m.2 m'.2 h.2 (by omega)) ?_).trans_eq (mul_add ..)
      rw [mem_range] at p
      obtain _ | t := t
      · simpa [sub_mul] using m'.1.2
      · simpa [sub_mul] using m'.1.1 (show t < r by omega) (show t + 1 < r by omega) t.le_succ
    have p := low_le_pow (r := k + 1) m.2 w0 fun j x t _ => (h.2 j x t (by omega)).elim le_trans
    have q : c' j k ≤ W := by linarith [(h.1 k l).2]
    grw [a, b, p, q, card_insert_of_notMem n]
    push_cast; rw [pow_succ]; nlinarith [mul_nonneg d (pow_nonneg w0 #s)]

variable {Ω : Lin} [Tensor Ω] {F : ι → ℕ → Ω.Sub Unit} {A : ι → Ω.Sub Unit} {S : ι → Set Site}

def stair (F : ι → ℕ → Ω.Sub Unit) (s : Finset ι) (r : ℕ) : Ω.Sub Unit := (s.piAntidiag r).sup fun t => s.inf fun j => F j (t j)

omit [Tensor Ω] in
@[simp] theorem stair_zero : stair F s 0 = s.inf (F · 0) := by simp [stair]

omit [Tensor Ω] in
theorem stair_mem (P : Class Ω) (h : ∀ j ∈ s, ∀ t, P (F j t)) : P (stair F s r) := P.finsetSup fun _ _ => P.finsetInf fun j m => h j m _

omit [Tensor Ω] in
theorem stair_le (a : ∀ j, Antitone (F j)) : stair F s r ≤ s.inf (F · 0) := Finset.sup_le fun _ _ => inf_mono_fun fun j _ => a j (Nat.zero_le _)

omit [Tensor Ω] in
theorem le_stair (a : ∀ j, Antitone (F j)) {t : ι → ℕ} (l : r ≤ ∑ j ∈ s, t j) : s.inf (fun j => F j (t j)) ≤ stair F s r := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le l
  induction k generalizing t with
  | zero => exact le_sup_of_le (b := fun j => if j ∈ s then t j else 0) (by simp +contextual [e]) (inf_mono_fun fun j m => by simp [m])
  | succ k h =>
    obtain ⟨j, m, p⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne (by omega))
    have : ∑ i ∈ s, Function.update t j (t j - 1) i = r + k := by rw [sum_update_of_mem m, sdiff_singleton_eq_erase]; rw [← add_sum_erase _ _ m] at e; omega
    exact (inf_mono_fun fun i _ => a i (update_le_self_iff.2 (Nat.sub_le ..) i)).trans (h (by omega) this)

omit [Tensor Ω] in
theorem stair_anti (a : ∀ j, Antitone (F j)) : Antitone (stair F s) := fun _ _ l => Finset.sup_le fun _ m => le_stair a (l.trans (mem_piAntidiag.1 m).1.ge)

theorem inf_finsetSup {α : Type*} {T : Set Site} {Y : Ω.Sub Unit} {Z : α → Ω.Sub Unit} {t : Finset α} (y : On T Y) (z : ∀ a, On Tᶜ (Z a)) :
    Y ⊓ t.sup Z = t.sup (Y ⊓ Z ·) := by
  simpa [inf_comm] using finsetSup_inf_pow (s := t) fun a _ => (On.indep_compl y (z a)).symm

theorem excess_sup_inf_two_flags {T : Set Site} {F G : ℕ → Ω.Sub Unit} {A B} (f : Antitone F) (g : Monotone G) (o : ∀ t, On T (F t)) (o' : ∀ t, On Tᶜ (G t)) (a : On T A) (b : On Tᶜ B) (m) :
    exc ((range (m + 1)).sup fun t => F t ⊓ G t) (A ⊔ B) = exc (F 0) A * exc (G 0) B + ∑ t ∈ range m, exc (F (t + 1)) A * (exc (G (t + 1)) B - exc (G t) B) := by
  have chain (X Y K : Ω.Sub Unit) : exc (X ⊔ Y) K = exc Y K + exc X (Y ⊔ K) := by simp [exc, sup_assoc]
  induction m with
  | zero => simp [excess_inf_sup_of_on_compl₂ (o 0) a (o' 0) b]
  | succ m h =>
    rw [range_add_one, sup_insert, chain, h, sum_range_succ, add_assoc]
    congr 2
    refine le_antisymm ?_ ?_
    · have := chain (F (m + 1) ⊓ G (m + 1)) (F (m + 1) ⊓ G m) (A ⊔ B)
      rw [sup_of_le_left (inf_le_inf_left _ (g m.le_succ)), excess_inf_sup_of_on_compl₂ (o _) a (o' _) b, excess_inf_sup_of_on_compl₂ (o _) a (o' _) b] at this
      rw [mul_sub, this, add_sub_cancel_left]
      gcongr; exact le_sup_of_le (self_mem_range_succ m) (inf_le_inf_right _ (f m.le_succ))
    · have := chain (G (m + 1)) (G m) B
      rw [sup_of_le_left (g m.le_succ)] at this
      rw [this, add_sub_cancel_left, ← excess_inf_sup_of_on_compl₂ (o _) a (o' _) (Class.sup _ (o' _) b), sup_left_comm]
      gcongr; exact Finset.sup_le fun t l => inf_le_right.trans (g (mem_range_succ_iff.1 l))

theorem excess_staircase (a : ∀ j, Antitone (F j)) (d : Pairwise fun i j => Disjoint (S i) (S j)) (o : ∀ j t, On (S j) (F j t)) (o' : ∀ j, On (S j) (A j)) (s r) :
    exc (stair F s r) (s.sup A) = ∏ j ∈ s, exc (F j 0) (A j) - low (fun j t => exc (F j 0) (A j) - exc (F j (t + 1)) (A j)) s r := by
  induction s using Finset.induction generalizing r with
  | empty => cases r <;> simp [stair, low, density, coeff_one]
  | insert j s n h =>
    have off {X : Ω.Sub Unit} {i} (m : i ∈ s) (x : On (S i) X) : On (S j)ᶜ X := On.compl x (d (ne_of_mem_of_not_mem m n).symm)
    have : stair F (insert j s) r = (range (r + 1)).sup fun t => F j t ⊓ stair F s (r - t) := by
      refine le_antisymm (Finset.sup_le fun t m => ?_) (Finset.sup_le fun k m => ?_)
      · have := (mem_piAntidiag.1 m).1
        rw [sum_insert n] at this
        exact le_sup_of_le (b := t j) (by simp; omega) (inf_insert.trans_le (inf_le_inf_left _ (le_stair a (by omega))))
      rw [stair, inf_finsetSup (o j k) fun t => Class.finsetInf _ fun i m => off m (o i _)]
      refine Finset.sup_le fun t p => le_trans ?_ (le_stair a (t := Function.update t j k) ?_)
      · rw [inf_insert, Function.update_self]
        exact inf_le_inf_left _ (inf_mono_fun fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)])
      · have : ∑ i ∈ s, t i = _ := (mem_piAntidiag.1 p).1
        rw [sum_insert n, Function.update_self, sum_update_of_notMem n]; omega
    rw [this, sup_insert, excess_sup_inf_two_flags (a j) (fun _ _ l => stair_anti a (by omega)) (o j) (fun _ => stair_mem _ fun i m _ => off m (o i _)) (o' j)
      (Class.finsetSup _ fun i m => off m (o' i)), prod_insert n]
    obtain _ | r := r
    · simp only [h]; simp
    simp only [h, low_insert n]
    generalize hc : (fun j t => exc (F j 0) (A j) - exc (F j (t + 1)) (A j)) = c
    rw [coeff_mul_range, ← sum_range_reflect, Nat.sub_zero, mul_sub, sub_add, low, mul_sum, ← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun t m => ?_)
    rw [mem_range] at m
    rw [Nat.add_sub_cancel, show r + 1 - (r - t + 1) = t by omega, show r + 1 - (r - t) = t + 1 by omega]
    simp only [low, sum_range_succ, coeff_mk]; ring

end RankTwoForms.Hybrid.Stair
