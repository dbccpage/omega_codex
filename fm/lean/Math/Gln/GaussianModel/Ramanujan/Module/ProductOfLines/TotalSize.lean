import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Defs
import Gln.GaussianModel.Ramanujan.Stability.Lines.Twist
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Completeness

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Real Finset
open scoped UpperHalfPlane ENNReal

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {A E V : (lines r).Mod R} {θ θ' : ℝ} {a : Fin r → ℤ} {j : Fin r}

def sizeAt (E : (lines r).Mod R) (a : Fin r → ℤ) : ℝ := (∑' n, E.obj.hl a n).toReal

def total (E : (lines r).Mod R) : ℝ := ∑ a ∈ box r 0, sizeAt E a

def charge (I : Finset (Fin r)) (z : Fin r → ℍ) (E : (lines r).Mod R) : ℂ :=
  ∑ a ∈ box r 0, (∏ i ∈ I, if a i = 0 then 1 - (z i : ℂ) else z i) * E.obj.chi a

theorem tsum_ne_top (E : (lines r).Mod R) (a) : ∑' n, E.obj.hl a n ≠ ∞ := (Box.fin E.2 a).ne

theorem exists_sizeAt_le (a : Fin r → ℤ) : ∃ C : ℝ, ∀ (R : Type) [Ring R] [BigLength R] (E : (lines r).Mod R), sizeAt E a ≤ C * ‖E‖ := by
  obtain ⟨C, h⟩ := (lines r).exists_tsum_cohomologyLength_le a
  exact ⟨C, fun R _ _ E => (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.2.ne) (h R E.obj)).trans_eq ENNReal.toReal_mul⟩

theorem vanishes_of_box (h : ∀ a ∈ box r 0, a j = 0 → ∀ n, E.obj.hl a n = 0) : Vanishes j 0 E.obj := Box.vanishes (.inl rfl) h

theorem standard_degrees (θ θ' : ℝ) (a : Fin r → ℤ) : ∃ N : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : (lines r).Mod R),
    (standard r R).Between θ θ' E → ∀ n : ℤ, N < |n| → E.obj.hl a n = 0 := by
  induction a using Box.induction' 0 with
  | base a m =>
    refine ⟨⌊θ / π⌋.natAbs + ⌊θ' / π⌋.natAbs, fun R _ _ E h n l => ?_⟩
    obtain l | l : n ≤ ⌊θ / π⌋ ∨ ⌊θ' / π⌋ < n := by rw [lt_abs] at l; omega
    · exact standard_above.1 h.1 a m n ((le_div_iff₀ pi_pos).1 (Int.le_floor.1 l))
    · exact standard_below.1 h.2 a m n ((div_lt_iff₀ pi_pos).1 (Int.floor_lt.1 l))
  | step a b d s e p q =>
    obtain ⟨M, p⟩ := p
    obtain ⟨N, q⟩ := q
    refine ⟨M + N + s.natAbs, fun R _ _ E h n l => ?_⟩
    simpa [p R E h n (by omega), q R E h (n + s) (by rw [lt_abs] at l ⊢; omega)] using e R E.obj n

theorem standard_milnor : (standard r R).Milnor := Axes.milnor _ fun θ θ' => by
  choose N h using fun n : ℕ => standard_degrees θ θ' (n • (lines r).h)
  exact ⟨(Iic r).sup N, fun E b j l n k => h n R E b j (l.trans_le' (Nat.cast_le.2 (le_sup (mem_Iic.2 k))))⟩

theorem cohomologyLength_left_le_add₂ (t : IsExt A E V) (a n) : A.obj.hl a n ≤ V.obj.hl a (n - 1) + E.obj.hl a n := Box.le₁ (FinPart.isExt_iff.1 t) a n

theorem cohomologyLength_le_add_of_isExt (t : IsExt A E V) (a n) : E.obj.hl a n ≤ A.obj.hl a n + V.obj.hl a n := Box.le₂ (FinPart.isExt_iff.1 t) a n

theorem cohomologyLength_right_le_add₂ (t : IsExt A E V) (a n) : V.obj.hl a n ≤ E.obj.hl a n + A.obj.hl a (n + 1) := Box.le₃ (FinPart.isExt_iff.1 t) a n

theorem sizeAt_nonneg (E : (lines r).Mod R) (a) : 0 ≤ sizeAt E a := ENNReal.toReal_nonneg

theorem total_nonneg (E : (lines r).Mod R) : 0 ≤ total E := sum_nonneg fun _ _ => sizeAt_nonneg ..

theorem sizeAt_eq_zero : sizeAt E a = 0 ↔ ∀ n, E.obj.hl a n = 0 := by simp [sizeAt, ENNReal.toReal_eq_zero_iff, tsum_ne_top]

theorem sizeAt_le_add (t : IsExt A E V) (a) : sizeAt E a ≤ sizeAt A a + sizeAt V a :=
  ENNReal.toReal_le_add ((ENNReal.tsum_le_tsum (cohomologyLength_le_add_of_isExt t a)).trans ENNReal.tsum_add.le) (tsum_ne_top A a) (tsum_ne_top V a)

theorem exists_total_le (r : ℕ) : ∃ C > (0 : ℝ), ∀ (R : Type) [Ring R] [BigLength R] (E : (lines r).Mod R),
    total E ≤ C * ‖E‖ ∧ ‖E‖ ≤ C * total E := by
  choose B b using exists_sizeAt_le (r := r)
  obtain ⟨C, c⟩ := exists_esize_le r 0
  refine ⟨max 1 (max C (∑ a ∈ box r 0, B a)), by simp, fun R _ _ E => ⟨?_, ?_⟩⟩
  · refine (sum_le_sum fun a _ => b a R E).trans ?_
    rw [← sum_mul]; gcongr <;> simp
  · refine le_trans (b := C * total E) ?_ (mul_le_mul_of_nonneg_right (by simp) (total_nonneg E))
    obtain ⟨_, _, h, k⟩ := Box.exists_bounds E.2 0
    have := c R E.obj _ _ h k
    refine (ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, tsum_ne_top]) this).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun a _ => tsum_ne_top E a]; exact le_rfl

theorem total_eq_zero : total E = 0 ↔ IsZero E := by
  obtain ⟨C, -, c⟩ := exists_total_le r
  exact ⟨fun h => FinPart.isNorm.isZero (by simpa [h] using (c R E).2),
    fun h => (total_nonneg E).antisymm' (by simpa [FinPart.isNorm.zero h] using (c R E).1)⟩

theorem isZero_of_box (h : ∀ a ∈ box r 0, ∀ n, E.obj.hl a n = 0) : IsZero E :=
  total_eq_zero.1 (sum_eq_zero fun a m => sizeAt_eq_zero.2 (h a m))

theorem cohomologyLength_eq_add_of_cuts (t : (standard r R).Cuts θ A E V) (m : a ∈ box r 0) (n) : E.obj.hl a n = A.obj.hl a n + V.obj.hl a n := by
  have h := standard_below.1 t.2 a m
  have k := standard_above.1 t.3 a m
  refine (cohomologyLength_le_add_of_isExt t.1 a n).antisymm ?_
  obtain l | l := lt_or_ge θ (n * π)
  · simpa [h n l, h (n + 1) (by angles)] using cohomologyLength_right_le_add₂ t.1 a n
  · simpa [k n l, k (n - 1) (by angles)] using cohomologyLength_left_le_add₂ t.1 a n

theorem total_cuts (t : (standard r R).Cuts θ A E V) : total E = total A + total V := by
  refine (sum_congr rfl fun a m => ?_).trans sum_add_distrib
  simp only [sizeAt, cohomologyLength_eq_add_of_cuts t m, ENNReal.tsum_add, ENNReal.toReal_add (tsum_ne_top A a) (tsum_ne_top V a)]

theorem charge_heart (h : (standard r R).Between θ θ' E) (l : θ' ≤ θ + π) (p : ¬ IsZero E) (z) :
    ∃ t ∈ Set.Ioc θ θ', charge ∅ z E = total E * Complex.exp (t * Complex.I) := by
  have key {a n} (m : a ∈ box r 0) (k : E.obj.hl a n ≠ 0) : n * π ∈ Set.Ioc θ θ' :=
    ⟨not_le.1 (mt (standard_above.1 h.1 a m n) k), not_lt.1 (mt (standard_below.1 h.2 a m n) k)⟩
  obtain ⟨a, m, n, k⟩ : ∃ a ∈ box r 0, ∃ n, E.obj.hl a n ≠ 0 := by simpa using mt isZero_of_box p
  have u := key m k
  refine ⟨_, u, ?_⟩
  rw [total, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun b m => ?_
  have v (i) (ne : i ≠ n) : E.obj.hl b i = 0 := by
    by_contra k
    have w := key m k
    have : i < n + 1 := Int.cast_lt.1 (lt_of_mul_lt_mul_right (by push_cast; linarith [u.1, w.2]) pi_pos.le)
    have : n < i + 1 := Int.cast_lt.1 (lt_of_mul_lt_mul_right (by push_cast; linarith [u.2, w.1]) pi_pos.le)
    omega
  rw [chi, finsum_eq_single _ n fun i h => by simp [v i h], sizeAt, tsum_eq_single n v]
  simp [mul_assoc, Complex.exp_int_mul, mul_comm ((-1 : ℂ) ^ n)]

theorem charge_additive (I : Finset (Fin r)) (z) : TriAdditive (charge (R := R) I z) := fun _ _ _ t => by
  simp only [charge, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun a _ => congrArg _ (mod_cast (lines r).chi_additive R a t)

theorem continuous_weight (I : Finset (Fin r)) (a : Fin r → ℤ) :
    Continuous fun z : Fin r → ℍ => ∏ i ∈ I, if a i = 0 then 1 - (z i : ℂ) else z i :=
  continuous_finsetProd _ fun i _ => by split <;> fun_prop

theorem eventually_charge (I : Finset (Fin r)) (z) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ z' in nhds z, ∀ E : (lines r).Mod R, ‖charge I z E - charge I z' E‖ ≤ δ * total E := by
  filter_upwards [(box r 0).eventually_all.2 fun a _ => Metric.tendsto_nhds.1 ((continuous_weight I a).tendsto z) δ p] with z' h E
  rw [charge, charge, ← sum_sub_distrib, total, mul_sum]
  refine norm_sum_le_of_le _ fun a m => ?_
  rw [← sub_mul, norm_mul, Complex.norm_real]
  refine mul_le_mul (dist_eq_norm' (E := ℂ) .. ▸ (h a m).le) ?_ (norm_nonneg _) p.le
  classical
  rw [chi, finsum_def]
  split
  · refine (norm_sum_le_of_le _ (n := fun n => (E.obj.hl a n).toReal) (by simp)).trans ?_
    rw [← ENNReal.toReal_sum fun n _ => ENNReal.ne_top_of_tsum_ne_top (tsum_ne_top E a) n]
    exact ENNReal.toReal_mono (tsum_ne_top E a) (ENNReal.sum_le_tsum _)
  · simpa using sizeAt_nonneg E a

structure Splits (j : Fin r) (E A V : (lines r).Mod R) : Prop where
  zero₀ : Vanishes j 0 A.obj
  zero₁ : Vanishes j 0 V.obj
  eq₀ (a : Fin r → ℤ) : a j = 1 → A.obj.hl a = E.obj.hl (a - Pi.single j 1)
  eq₁ (a : Fin r → ℤ) : a j = 1 → V.obj.hl a = E.obj.hl a

theorem sub_mem_box (m : a ∈ box r 0) (h : a j = 1) : a - Pi.single j 1 ∈ box r 0 := by
  simp only [mem_box, Pi.sub_apply, Pi.single_apply] at m ⊢; grind

theorem add_mem_box (m : a ∈ box r 0) (h : a j = 0) : a + Pi.single j 1 ∈ box r 0 := by
  simp only [mem_box, Pi.add_apply, Pi.single_apply] at m ⊢; grind

theorem sum_box {M : Type*} [AddCommMonoid M] (j : Fin r) (f : (Fin r → ℤ) → M) :
    ∑ a ∈ box r 0, f a = ∑ a ∈ box r 0 with a j = 1, (f (a - Pi.single j 1) + f a) := by
  rw [sum_add_distrib, ← sum_filter_not_add_sum_filter _ (· j = 1)]
  congr 1
  refine sum_nbij' (· + Pi.single j 1) (· - Pi.single j 1) (fun a m => ?_) (fun a m => ?_) (by simp) (by simp) (by simp) <;>
    obtain ⟨m, h⟩ := mem_filter.1 m
  · have h := (mem_box.1 m j).resolve_right h
    simp [add_mem_box m h, h]
  · simp [sub_mem_box m h, h]

namespace Splits

theorem total_eq (h : Splits j E A V) : total E = total A + total V := by
  simp only [total, sum_box j, ← sum_add_distrib]
  refine sum_congr rfl fun a m => ?_
  have e := (mem_filter.1 m).2
  have z : (a - Pi.single j 1 : Fin r → ℤ) j = 0 := by simp [e]
  simp [sizeAt, h.eq₀ a e, h.eq₁ a e, h.zero₀ _ z, h.zero₁ _ z]

theorem charge_eq (h : Splits j E A V) {I : Finset (Fin r)} (i : j ∈ I) (z) :
    charge I z E = (1 - z j) * charge (I.erase j) z A + z j * charge (I.erase j) z V := by
  simp only [charge, sum_box j, mul_sum, ← sum_add_distrib, ← mul_prod_erase _ _ i]
  refine sum_congr rfl fun a m => ?_
  have e := (mem_filter.1 m).2
  have o : (a - Pi.single j 1 : Fin r → ℤ) j = 0 := by simp [e]
  rw [prod_congr rfl (g := fun i => if a i = 0 then 1 - (z i : ℂ) else z i) fun i m => by simp [ne_of_mem_erase m]]
  simp [chi, h.eq₀ a e, h.eq₁ a e, h.zero₀ _ o, h.zero₁ _ o, e, mul_assoc]

theorem zero_iff (h : Splits j E A V) (n : ℤ) :
    (∀ a ∈ box r 0, A.obj.hl a n = 0) → (∀ a ∈ box r 0, V.obj.hl a n = 0) → ∀ a ∈ box r 0, E.obj.hl a n = 0 := fun p q a m => by
  obtain e | e := mem_box.1 m j
  · simpa [h.eq₀ (a + Pi.single j 1) (by simpa)] using p _ (add_mem_box m e)
  · rw [← h.eq₁ a e, q a m]

theorem isBelow (h : Splits j E A V) (p : (standard r R).below θ A) (q : (standard r R).below θ V) : (standard r R).below θ E :=
  standard_below.2 fun a m n l => h.zero_iff n (standard_below.1 p · · n l) (standard_below.1 q · · n l) a m

theorem isAbove (h : Splits j E A V) (p : (standard r R).above θ A) (q : (standard r R).above θ V) : (standard r R).above θ E :=
  standard_above.2 fun a m n l => h.zero_iff n (standard_above.1 p · · n l) (standard_above.1 q · · n l) a m

end Splits
end RamanujanBound.Lines
