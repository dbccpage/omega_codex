import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Filter Finset
open scoped ComplexConjugate

variable {h : ℕ} {c₀ : ℝ} (w : Weil h c₀) {z : ℂ}

theorem p_pos : 0 < w.p := w.prime.pos

theorem mul_conj (hz : aeval z w.P = 0) : z * conj z = w.p := by
  rw [Complex.mul_conj']; exact_mod_cast w.ordinary.weil z hz

theorem root_ne_zero (hz : aeval z w.P = 0) : z ≠ 0 :=
  left_ne_zero_of_mul (by rw [mul_conj w hz]; exact_mod_cast w.prime.ne_zero)

theorem norm_root_le (hz : aeval z w.P = 0) : ‖z‖ ≤ w.p := by
  have : (1 : ℝ) ≤ w.p := by exact_mod_cast p_pos w
  nlinarith [w.ordinary.weil z hz, norm_nonneg z]

theorem root_conj (hz : aeval z w.P = 0) : aeval (conj z) w.P = 0 := by
  have := aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom z w.P
  rwa [hz, map_zero] at this

theorem j_sq (hz : aeval z w.P = 0) : aeval z w.j ^ 2 + 1 = 0 := by
  have := map_dvd (aeval z) w.sq
  rw [← algebraMap_int_eq, aeval_map_algebraMap, hz] at this
  simpa using this

theorem j_eq (hz : aeval z w.P = 0) : aeval z w.j = Complex.I ∨ aeval z w.j = -Complex.I :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [Complex.I_sq]; linear_combination j_sq w hz)

theorem no_real_root (x : ℝ) : aeval (x : ℂ) w.P ≠ 0 := fun hz => by
  have : (aeval (x : ℂ) w.j).im = 0 := by
    rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply]; rfl
  rcases j_eq w hz with e | e <;> simp [e] at this

theorem exists_roots : ∃ ζ : Fin (2 * h) → ℂ, Function.Injective ζ ∧ ∀ z, aeval z w.P = 0 ↔ ∃ k, ζ k = z := by
  have m := w.ordinary.monic
  have c := card_rootSet_eq_natDegree (K := ℂ) w.ordinary.separable (IsAlgClosed.splits _)
  rw [m.natDegree_map, w.degree] at c
  have mem (z : ℂ) : z ∈ (w.P.map (Int.castRingHom ℚ)).rootSet ℂ ↔ aeval z w.P = 0 := by
    rw [mem_rootSet_of_ne (m.map _).ne_zero, ← algebraMap_int_eq, aeval_map_algebraMap]
  let e := (Fintype.equivFinOfCardEq c).symm
  refine ⟨fun k => e k, Subtype.val_injective.comp e.injective, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · exact ⟨e.symm ⟨z, (mem z).2 hz⟩, by simp⟩
  · rintro ⟨k, rfl⟩; exact (mem _).1 (e k).2

def ζ : Fin (2 * h) → ℂ := (exists_roots w).choose

theorem ζ_injective : Function.Injective (ζ w) := (exists_roots w).choose_spec.1

theorem root_iff : aeval z w.P = 0 ↔ ∃ k, ζ w k = z := (exists_roots w).choose_spec.2 z

theorem root_ζ (k) : aeval (ζ w k) w.P = 0 := (root_iff w).2 ⟨k, rfl⟩

theorem coeff_top : w.P.coeff (2 * h) = 1 := by rw [← w.degree]; exact w.ordinary.monic

theorem aeval_eq {S : Type} [Ring S] (x : S) : aeval x w.P = ∑ k ∈ range (2 * h + 1), w.P.coeff k • x ^ k := by
  rw [aeval_eq_sum_range, w.degree]

theorem powers_indep (c : Fin (2 * h) → ℂ) (e : ∀ z : ℂ, aeval z w.P = 0 → ∑ k, c k * z ^ k.val = 0) : c = 0 :=
  eq_zero_of_forall_index_sum_mul_pow_eq_zero (ζ_injective w) fun k => e _ (root_ζ w k)

theorem coeff_symm {a b : ℕ} (e : a + b = h) : w.P.coeff a = w.P.coeff (h + b) * w.p ^ b := by
  have rev (x y : ℂ) (e : x * y = w.p) :
      ∑ k ∈ range (2 * h + 1), w.P.coeff (2 * h - k) * w.p ^ (2 * h - k) * x ^ k = x ^ (2 * h) * aeval y w.P := by
    rw [aeval_eq, ← sum_range_reflect (fun k => w.P.coeff k • y ^ k), Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hk)
    simp only [hd, Nat.add_sub_cancel, Nat.add_sub_cancel_left, ← e, zsmul_eq_mul]
    ring
  let c (k : ℕ) : ℂ := w.P.coeff (2 * h - k) * w.p ^ (2 * h - k) - w.P.coeff 0 * w.P.coeff k
  have sum (x y : ℂ) (e : x * y = w.p) :
      ∑ k : Fin (2 * h), c k * x ^ k.val = x ^ (2 * h) * aeval y w.P - w.P.coeff 0 * aeval x w.P := by
    rw [← rev x y e, aeval_eq, Finset.mul_sum, ← sum_sub_distrib, sum_range_succ, Finset.sum_range]
    simp [c, coeff_top, sub_mul, mul_assoc]
  have zero (k : Fin (2 * h)) : c k = 0 := congrFun (powers_indep w (fun k => c k) fun z hz => by
    rw [sum z _ (mul_conj w hz), hz, root_conj w hz]; simp) k
  have s : ((√w.p : ℝ) : ℂ) * (√w.p : ℝ) = w.p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; rfl
  have const : (w.p : ℂ) ^ h = w.P.coeff 0 := by
    have := sum _ _ s
    rw [pow_mul, sq, s] at this
    simp only [zero, zero_mul, sum_const_zero] at this
    exact mul_right_cancel₀ (no_real_root w _) (sub_eq_zero.1 this.symm)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [← e]
  have := zero ⟨a, by omega⟩
  simp only [c, ← const, show 2 * h - a = h + b by omega] at this
  have ne : (w.p : ℂ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast w.prime.ne_zero)
  have : (w.P.coeff a : ℂ) = w.P.coeff (h + b) * w.p ^ b := mul_left_cancel₀ ne (by linear_combination -this)
  exact_mod_cast this

section
variable {I : Index} {ι κ μ : Type}

variable (I) in
def moderateIntegerSequences : Subring (I → ℤ) where
  carrier := {m | I.Moderate fun i => m i}
  zero_mem' := by simpa using Index.Moderate.const 0
  one_mem' := by simpa using Index.Moderate.const 1
  add_mem' a b := by simpa using Index.Moderate.add a b
  mul_mem' a b := by simpa using Index.Moderate.mul a b
  neg_mem' a := by simpa using Index.Moderate.neg a

theorem mod_sum [Fintype κ] {m : κ → I → ℤ} (k : ∀ k, m k ∈ moderateIntegerSequences I) : (fun i => ∑ k, m k i) ∈ moderateIntegerSequences I := by
  simpa only [Finset.sum_fn] using (moderateIntegerSequences I).sum_mem (t := univ) fun a _ => k a

theorem modM_const (A : Matrix ι κ ℤ) : HasModerateEntries fun _ : I => A := fun _ _ => .const _

theorem modM_mul [Fintype κ] {A : I → Matrix ι κ ℤ} {B : I → Matrix κ μ ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) :
    HasModerateEntries fun i => A i * B i := fun x y => mod_sum fun k => (moderateIntegerSequences I).mul_mem (a x k) (b k y)

variable {A B : I → Matrix ι κ ℤ}

theorem modM_add (a : HasModerateEntries A) (b : HasModerateEntries B) : HasModerateEntries fun i => A i + B i := fun x y => (moderateIntegerSequences I).add_mem (a x y) (b x y)

theorem modM_sub (a : HasModerateEntries A) (b : HasModerateEntries B) : HasModerateEntries fun i => A i - B i := fun x y => (moderateIntegerSequences I).sub_mem (a x y) (b x y)

theorem modM_neg (a : HasModerateEntries A) : HasModerateEntries fun i => -A i := fun x y => (moderateIntegerSequences I).neg_mem (a x y)

theorem modM_transpose (a : HasModerateEntries A) : HasModerateEntries fun i => (A i)ᵀ := fun x y => a y x

theorem modM_smul {m : I → ℤ} (b : m ∈ moderateIntegerSequences I) (a : HasModerateEntries A) : HasModerateEntries fun i => m i • A i :=
  fun x y => (moderateIntegerSequences I).mul_mem b (a x y)

theorem modM_sum {s : Finset μ} {A : μ → I → Matrix ι κ ℤ} (a : ∀ k, HasModerateEntries (A k)) : HasModerateEntries fun i => ∑ k ∈ s, A k i :=
  fun x y => by simpa [Matrix.sum_apply] using Index.Moderate.sum (s := s) fun k _ => a k x y

variable [Fintype ι] [DecidableEq ι] {A : I → Matrix ι ι ℤ}

theorem modM_pow (a : HasModerateEntries A) : ∀ n : ℕ, HasModerateEntries fun i => A i ^ n
  | 0 => modM_const _
  | n + 1 => modM_mul (modM_pow a n) a

theorem exists_lift (a : HasModerateEntries A) :
    ∃ M : Matrix ι ι (moderateIntegerSequences I), ∀ i, A i = ((Pi.evalRingHom _ i).comp (moderateIntegerSequences I).subtype).mapMatrix M :=
  ⟨.of fun x y => ⟨_, a x y⟩, fun _ => rfl⟩

theorem mod_det (a : HasModerateEntries A) : (fun i => (A i).det) ∈ moderateIntegerSequences I := by
  obtain ⟨M, e⟩ := exists_lift a
  simp only [e, ← RingHom.map_det]
  exact M.det.2

theorem modM_adjugate (a : HasModerateEntries A) : HasModerateEntries fun i => (A i).adjugate := by
  obtain ⟨M, e⟩ := exists_lift a
  simp only [e, ← RingHom.map_adjugate]
  exact fun x y => (M.adjugate x y).2

end

variable (h c₀) in
def tame : Subring (Weil h c₀ → ℂ) where
  carrier := {f | ∀ ⦃I : Index⦄ ⦃w : I → Weil h c₀⦄, I.Moderate (fun i => (w i).p) → I.Moderate fun i => ‖f (w i)‖}
  zero_mem' _ _ _ := by simpa using Index.Moderate.const 0
  one_mem' _ _ _ := by simpa using Index.Moderate.const 1
  add_mem' a b _ _ m := ((a m).add (b m)).of_le (.of_forall fun _ => by simpa using norm_add_le _ _)
  mul_mem' a b _ _ m := by simpa using (a m).mul (b m)
  neg_mem' a _ _ m := by simpa using a m

theorem tame_of_le {f g : Weil h c₀ → ℂ} (a : g ∈ tame h c₀) (le : ∀ w, ‖f w‖ ≤ ‖g w‖) : f ∈ tame h c₀ :=
  fun _ _ m => (a m).of_le (.of_forall fun _ => by simpa using le _)

theorem tame_const (c : ℂ) : (fun _ => c) ∈ tame h c₀ := fun _ _ _ => Index.Moderate.const _

theorem tame_p : (fun w => w.p) ∈ tame h c₀ := fun _ _ m => by simpa using m

theorem tame_int {f : Weil h c₀ → ℤ} (a : (fun w => (f w : ℂ)) ∈ tame h c₀) {I : Index} {w : I → Weil h c₀}
    (m : I.Moderate fun i => (w i).p) : (fun i => f (w i)) ∈ moderateIntegerSequences I :=
  (a m).of_le (.of_forall fun _ => by simp)

theorem tame_ζ (k) : (fun w => ζ w k) ∈ tame h c₀ :=
  tame_of_le tame_p fun w => by simpa using norm_root_le w (root_ζ w k)

theorem tame_coeff (k : ℕ) : (fun w => (w.P.coeff k : ℂ)) ∈ tame h c₀ :=
  tame_of_le (mul_mem (pow_mem tame_p (2 * h - k)) (tame_const ((2 * h).choose k))) fun w => by
    have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := w.p) k w.ordinary.monic (IsAlgClosed.splits _)
      fun z hz => norm_root_le w (mem_aroots.1 hz).2
    simpa [w.degree] using this

theorem exists_signs (hc : 0 < c₀) (s : Weil h c₀ → ℂ → ℂ) (hs : ∀ w z, s w (conj z) = conj (s w z)) :
    ∃ η : Weil h c₀ → Fin (2 * h) → ℤ, (∀ k, (fun w => (η w k : ℂ)) ∈ tame h c₀) ∧
      ∀ w z, aeval z w.P = 0 → s w z ≠ 0 → 0 < ((∑ k, η w k * z ^ k.val) * s w z).re := by
  let Z (k) : tame h c₀ := ⟨_, tame_ζ k⟩
  have unit : IsUnit (vandermonde Z) := by
    rw [isUnit_iff_isUnit_det, det_vandermonde]
    refine IsUnit.prod_univ_iff.2 fun k => IsUnit.prod_iff.2 fun l lt => ?_
    have ne (w : Weil h c₀) := (ζ_injective w).ne (mem_Ioi.1 lt).ne'
    refine .of_mul_eq_one ⟨fun w => (ζ w l - ζ w k)⁻¹, tame_of_le (tame_const c₀⁻¹) fun w => ?_⟩
      (Subtype.ext (funext fun w => mul_inv_cancel₀ (sub_ne_zero.2 (ne w))))
    rw [norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact inv_anti₀ hc ((le_mul_of_one_le_right hc.le (Real.one_le_sqrt.2 (by exact_mod_cast p_pos w))).trans
      (w.apart _ _ (root_ζ w l) (root_ζ w k) (ne w)))
  let M (w : Weil h c₀) : ℝ := ∑ k : Fin (2 * h), (w.p : ℝ) ^ k.val + 1
  have tM : (fun w => (M w : ℂ)) ∈ tame h c₀ := by
    convert add_mem (sum_mem (t := univ) fun (k : Fin (2 * h)) _ => pow_mem (tame_p (h := h) (c₀ := c₀)) k) (one_mem _)
    simp [M]
  obtain ⟨f, hf⟩ := mulVec_surjective_iff_isUnit.2 unit fun k =>
    ⟨fun w => M w * (conj (s w (ζ w k)) / ‖s w (ζ w k)‖), mul_mem tM (tame_of_le (one_mem _) fun w => by
      simpa using div_self_le_one _)⟩
  have val (w : Weil h c₀) (z) (hz : aeval z w.P = 0) : ∑ k, z ^ k.val * (f k).1 w = M w * (conj (s w z) / ‖s w z‖) := by
    obtain ⟨k, rfl⟩ := (root_iff w).1 hz
    simpa [mulVec, dotProduct, Z] using congrArg (fun x => (x k).1 w) hf
  refine ⟨fun w k => round ((f k).1 w).re, fun k _ w m => ((f k).2 m |>.add (.const 1)).of_le (.of_forall fun i => ?_),
    fun w z hz ne => ?_⟩
  · rw [abs_norm, Complex.norm_intCast]
    have := abs_le.1 (abs_sub_round ((f k).1 (w i)).re)
    have := abs_le.1 (Complex.abs_re_le_norm ((f k).1 (w i)))
    rw [abs_le]; constructor <;> linarith
  have re : ∑ k, ((f k).1 w).re * z ^ k.val = M w * (conj (s w z) / ‖s w z‖) := by
    have b := congrArg conj (val w _ (root_conj w hz))
    simp only [map_sum, map_mul, map_pow, Complex.conj_conj, hs, map_div₀, Complex.conj_ofReal, Complex.norm_conj] at b
    have : ∑ k, ((f k).1 w).re * z ^ k.val = (∑ k, z ^ k.val * (f k).1 w + ∑ k, z ^ k.val * conj ((f k).1 w)) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun k _ => by rw [Complex.re_eq_add_conj]; ring
    rw [this, b, val w z hz]; ring
  set e : ℂ := ∑ k, (((f k).1 w).re - round ((f k).1 w).re : ℝ) * z ^ k.val with he
  have small : ‖e‖ ≤ M w - 1 := (norm_sum_le _ _).trans <| by
    simp only [M, add_sub_cancel_right]
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) ((abs_sub_round _).trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_root_le w hz) _)
  have pos := norm_pos_iff.2 ne
  have : (∑ k, round ((f k).1 w).re * z ^ k.val) * s w z = (M w * ‖s w z‖ : ℝ) - e * s w z := by
    have n : (‖s w z‖ : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have k : conj (s w z) / ‖s w z‖ * s w z = ‖s w z‖ := by rw [div_mul_eq_mul_div, Complex.conj_mul']; field_simp
    simp only [he, Complex.ofReal_sub, sub_mul, sum_sub_distrib, re, Complex.ofReal_intCast, Complex.ofReal_mul]
    linear_combination (M w : ℂ) * k
  rw [this, Complex.sub_re, Complex.ofReal_re]
  have := (Complex.re_le_norm (e * s w z)).trans_eq (norm_mul _ _)
  nlinarith

end ShtukaTheory.Abelian.Order.WeilPolynomialFrames
