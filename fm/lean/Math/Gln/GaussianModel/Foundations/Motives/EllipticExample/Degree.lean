import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k]

theorem degree_add_lt' {a b : k[X]} {d} (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree ≤ c.degree) (h' : b.degree < d.degree) (hc : c ≠ 0) :
    (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add h le_rfl).trans_lt (WithBot.add_lt_add_left (by simpa) h')

theorem degree_C_mul_le' (c : k) (a : k[X]) : (C c * a).degree ≤ a.degree := by
  rw [C_mul']; exact degree_smul_le _ _

theorem exists_factor {a b c u v : k[X]} (hu : u ≠ 0) (h : IsCoprime u v) (e : a * v ^ 2 - b * u * v + c * u ^ 2 = 0) :
    ∃ r s, a = u * r ∧ b = u * s + v * r ∧ c = v * s := by
  obtain ⟨r, rfl⟩ : u ∣ a := (h.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨b * v - c * u, by linear_combination e⟩
  have e' : (b - v * r) * v = u * c := mul_left_cancel₀ hu (by linear_combination -e)
  obtain ⟨s, hs⟩ := h.dvd_of_dvd_mul_right ⟨c, e'⟩
  exact ⟨r, s, rfl, by linear_combination hs, mul_left_cancel₀ hu (by linear_combination v * hs - e')⟩

variable {W : Affine k}

variable (W) in
theorem exists_point [IsAlgClosed k] [W.IsElliptic] (x : k) : ∃ y, W.Nonsingular x y := by
  have : (X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree = 2 := by
    generalize W.a₁ * x + W.a₃ = a, x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = b
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (this.trans_ne (by decide))
  refine ⟨y, equation_iff_nonsingular.1 ((equation_iff ..).2 ?_)⟩
  simp at hy
  linear_combination hy

variable [DecidableEq k] {φ ψ : Module.End ℤ W.Point} {u v : k[X]} {a b c : ℤ}

structure IsRep (φ : Module.End ℤ W.Point) (u v : k[X]) : Prop where
  lt : v.degree < u.degree
  eval {x y} (h : W.Nonsingular x y) : ∃ t ≠ 0, u.eval x = t * (φ (.some x y h)).xRep 0 ∧ v.eval x = t * (φ (.some x y h)).xRep 1

def HasDeg (φ : Module.End ℤ W.Point) (d : ℤ) : Prop := ∃ u v, IsRep φ u v ∧ u.natDegree = d

theorem IsRep.ne_zero (h : IsRep φ u v) : u ≠ 0 := ne_zero_of_degree_gt h.lt

theorem HasDeg.nonneg (h : HasDeg φ a) : 0 ≤ a := by
  obtain ⟨u, v, -, rfl⟩ := h; positivity

theorem HasDeg.congr (h : HasDeg φ a) (e : φ = ψ) (e' : a = b) : HasDeg ψ b := e ▸ e' ▸ h

theorem hasDeg_zero : HasDeg (0 : Module.End ℤ W.Point) 0 := ⟨1, 0, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem hasDeg_one : HasDeg (1 : Module.End ℤ W.Point) 1 := ⟨X, 1, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasDeg.eq_zero (h : HasDeg φ 0) : φ = 0 := by
  obtain ⟨u, v, h, hu⟩ := h
  obtain rfl : v = 0 := by
    by_contra hv
    have := natDegree_lt_natDegree hv h.lt
    omega
  ext (_ | ⟨x, y, hx⟩)
  · exact map_zero φ
  obtain ⟨t, ht, -, e⟩ := h.eval hx
  rcases hP : φ (.some x y hx) with _ | _
  · rfl
  · simp [hP, ht.symm] at e

theorem HasDeg.mul (hφ : HasDeg φ a) (hψ : HasDeg ψ b) : HasDeg (φ * ψ) (a * b) := by
  obtain ⟨u, v, hφ, rfl⟩ := hφ
  obtain ⟨r, s, hψ, rfl⟩ := hψ
  set d := u.natDegree
  have hr := hψ.ne_zero
  have hu : u.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hφ.ne_zero
  have hv : v.coeff d = 0 := coeff_natDegree_eq_zero_of_degree_lt hφ.lt
  let low (w : k[X]) := ∑ i ∈ .range d, C (w.coeff i) * (r ^ i * s ^ (d - i))
  have hlow (w) : (low w).degree < (r ^ d).degree := by
    refine Finset.sum_induction _ (degree · < _) (fun _ _ => degree_add_lt') (degree_zero.trans_lt
      (Ne.bot_lt (degree_ne_bot.2 (pow_ne_zero _ hr)))) fun i hi => (degree_C_mul_le' _ _).trans_lt ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show d - i = j + 1 by omega, hj, pow_succ, pow_succ, ← mul_assoc]
    refine degree_mul_lt ?_ hψ.lt (pow_ne_zero _ hr)
    simp only [pow_add, degree_mul, degree_pow]
    exact add_le_add le_rfl (nsmul_le_nsmul_right hψ.lt.le _)
  let H (w : k[X]) := low w + C (w.coeff d) * r ^ d
  have hH : (H u).degree = (r ^ d).degree := by
    rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_C_mul hu]
    exact hlow u
  refine ⟨H u, H v, ⟨?_, fun {x y} h => ?_⟩, by simp [natDegree_eq_of_degree_eq hH]⟩
  · rw [hH]; simpa only [H, hv, C_0, zero_mul, add_zero] using hlow v
  obtain ⟨t, ht, e₁, e₂⟩ := hψ.eval h
  rw [show (φ * ψ) (.some x y h) = φ (ψ (.some x y h)) from rfl]
  generalize ψ (.some x y h) = Q at e₁ e₂
  rcases Q with _ | ⟨x', y', h'⟩ <;> simp [← Point.zero_def] at e₁ e₂
  · have (w : k[X]) : (low w).eval x = 0 := by
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [e₂, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]
    exact ⟨u.coeff d * t ^ d, by simp [H, this, hu, hv, ht, e₁, ← Point.zero_def]⟩
  have (w : k[X]) (hw : w.natDegree ≤ d) : (H w).eval x = t ^ d * w.eval x' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.sum_range_succ, mul_add, Finset.mul_sum, eval_add, eval_finsetSum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp [e₁]; ring)
    rw [← pow_mul_pow_sub t (Finset.mem_range.1 hi).le]
    simp [e₁, e₂]; ring
  obtain ⟨t', ht', f₁, f₂⟩ := hφ.eval h'
  exact ⟨t ^ d * t', by simp [ht, ht'], by rw [this u le_rfl, f₁, mul_assoc],
    by rw [this v (natDegree_le_natDegree hφ.lt.le), f₂, mul_assoc]⟩

theorem sum_and_difference (P Q : W.Point) {t t' s m w : k} (ht : t ≠ 0) (ht' : t' ≠ 0) (hs : s = t * P.xRep 0 * (t' * Q.xRep 0))
    (hm : m = t * P.xRep 0 * (t' * Q.xRep 1) + t' * Q.xRep 0 * (t * P.xRep 1)) (hw : w = t * P.xRep 1 * (t' * Q.xRep 1)) :
    ∃ c ≠ 0, s * s - (W.b₄ * (s * w) + W.b₆ * (m * w) + W.b₈ * (w * w)) = c * ((P + Q).xRep 0 * (P - Q).xRep 0) ∧
      2 * (s * m) + W.b₂ * (s * w) + W.b₄ * (m * w) + W.b₆ * (w * w) =
        c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) ∧
      m * m - 4 * (s * w) = c * ((P + Q).xRep 1 * (P - Q).xRep 1) := by
  obtain ⟨c, hc, e⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [addSubMap, Point.sym2x_eq] at e₀ e₁ e₂
  subst hs hm hw
  exact ⟨(t * t') ^ 2 * c, by simp [ht, ht', hc], by linear_combination -(t * t') ^ 2 * e₀,
    by linear_combination -(t * t') ^ 2 * e₁, by linear_combination -(t * t') ^ 2 * e₂⟩

omit [DecidableEq k] in
theorem xRep_ne (P : W.Point) : P.xRep 0 ≠ 0 ∨ P.xRep 1 ≠ 0 := by cases P <;> simp [← Point.zero_def]

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.eval_ne (h : IsRep φ u v) (x : k) : u.eval x ≠ 0 ∨ v.eval x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_point W x
  obtain ⟨t, ht, e₁, e₂⟩ := h.eval hy
  simpa [e₁, e₂, ht] using xRep_ne _

theorem IsRep.isCoprime (h : IsRep φ u v) : IsCoprime u v :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k u v).2 h.eval_ne

theorem HasDeg.add (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ - ψ) c) : HasDeg (φ + ψ) (2 * a + 2 * b - c) := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := hφ
  obtain ⟨u₂, v₂, h₂, rfl⟩ := hψ
  obtain ⟨u, v, h, rfl⟩ := h
  let s := u₁ * u₂
  let m := u₁ * v₂ + u₂ * v₁
  let w := v₁ * v₂
  let A := s * s - (C W.b₄ * (s * w) + C W.b₆ * (m * w) + C W.b₈ * (w * w))
  let B := C 2 * (s * m) + C W.b₂ * (s * w) + C W.b₄ * (m * w) + C W.b₆ * (w * w)
  let D := m * m - C 4 * (s * w)
  have key {x y} (hx : W.Nonsingular x y) : let R := ((φ + ψ) (.some x y hx)).xRep
      ∃ c ≠ 0, A.eval x = c * (R 0 * u.eval x) ∧ B.eval x = c * (R 0 * v.eval x + R 1 * u.eval x) ∧ D.eval x = c * (R 1 * v.eval x) := by
    obtain ⟨t₁, ht₁, e₁, f₁⟩ := h₁.eval hx
    obtain ⟨t₂, ht₂, e₂, f₂⟩ := h₂.eval hx
    obtain ⟨t, ht, e, f⟩ := h.eval hx
    obtain ⟨c, hc, hA, hB, hD⟩ := sum_and_difference (φ (.some x y hx)) (ψ (.some x y hx)) (s := s.eval x) (m := m.eval x)
      (w := w.eval x) ht₁ ht₂ (by simp [s, e₁, e₂]) (by simp [m, e₁, e₂, f₁, f₂]) (by simp [w, f₁, f₂])
    refine ⟨c / t, div_ne_zero hc ht, ?_⟩
    simp only [A, B, D, eval_add, eval_sub, eval_mul, eval_C, hA, hB, hD, e, f,
      show ∀ P, (φ - ψ) P = φ P - ψ P from fun _ => rfl, show ∀ P, (φ + ψ) P = φ P + ψ P from fun _ => rfl]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨u', v', hA, hB, hD⟩ := exists_factor (a := A) (b := B) (c := D) h.ne_zero h.isCoprime <| Polynomial.funext fun x => by
    obtain ⟨y, hx⟩ := exists_point W x
    obtain ⟨c, -, hA, hB, hD⟩ := key hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_zero, hA, hB, hD]
    ring
  have hs : s ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  have hm : m.degree < s.degree := degree_add_lt' (degree_mul_lt le_rfl h₂.lt h₁.ne_zero)
    (by simpa only [mul_comm u₂ u₁] using degree_mul_lt le_rfl h₁.lt h₂.ne_zero)
  have hw : w.degree < s.degree := degree_mul_lt h₁.lt.le h₂.lt h₁.ne_zero
  have l {c} {a b : k[X]} (ha : a.degree ≤ s.degree) (hb : b.degree < s.degree) : (C c * (a * b)).degree < (s * s).degree :=
    (degree_C_mul_le' _ _).trans_lt (degree_mul_lt ha hb hs)
  have dA : (u * u').degree = (s * s).degree :=
    hA ▸ degree_sub_eq_left_of_degree_lt (degree_add_lt' (degree_add_lt' (l le_rfl hw) (l hm.le hw)) (l hw.le hw))
  have dB : B.degree < (s * s).degree :=
    degree_add_lt' (degree_add_lt' (degree_add_lt' (l le_rfl hm) (l le_rfl hw)) (l hm.le hw)) (l hw.le hw)
  have hu' : u' ≠ 0 := fun e => mul_ne_zero hs hs (degree_eq_bot.1 (by rw [← dA, e, mul_zero, degree_zero]))
  refine ⟨u', v', ⟨?_, fun {x y} hx => ?_⟩, ?_⟩
  · have : (u * v').degree < (u * u').degree := by
      rw [show u * v' = B + u' * -v by linear_combination -hB]
      exact degree_add_lt' (dA ▸ dB) (mul_comm u' u ▸ degree_mul_lt le_rfl (by simpa using h.lt) hu')
    rw [degree_mul, degree_mul] at this
    exact lt_of_add_lt_add_left this
  · obtain ⟨c, hc, eA, eB, eD⟩ := key hx
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [eval_add, eval_mul] at eA eB eD
    have := h.eval_ne x
    clear * - hc eA eB eD this
    exact ⟨c, hc, by grind, by grind⟩
  · have := natDegree_eq_of_degree_eq dA
    rw [natDegree_mul h.ne_zero hu', natDegree_mul hs hs, natDegree_mul h₁.ne_zero h₂.ne_zero] at this
    omega

theorem HasDeg.line (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (n : ℤ) :
    HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) := by
  suffices HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) ∧ HasDeg (φ + (n + 1) • ψ) (a + (n + 1) * c + (n + 1) ^ 2 * b) from this.1
  induction n with
  | zero => simpa using ⟨hφ, h⟩
  | succ n ih => exact ⟨ih.2, (ih.2.add hψ (ih.1.congr (by module) rfl)).congr (by module) (by ring)⟩
  | pred n ih =>
    have : HasDeg (-ψ) b := by
      obtain ⟨u, v, h, e⟩ := hψ
      exact ⟨u, v, ⟨h.lt, fun hx => by simpa only [show ∀ P, (-ψ) P = -ψ P from fun _ => rfl, Point.xRep_neg] using h.eval hx⟩, e⟩
    exact ⟨(ih.1.add this (ih.2.congr (by module) rfl)).congr (by module) (by ring), ih.1.congr (by module) (by ring)⟩

theorem HasDeg.plane (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (m n : ℤ) :
    HasDeg (m • φ + n • ψ) (m ^ 2 * a + m * n * c + n ^ 2 * b) := by
  have h₁ : HasDeg (m • φ) (m ^ 2 * a) := (hasDeg_zero.line (c := 0) hφ (by simpa) m).congr (zero_add _) (by ring)
  have h₂ := hψ.line (c := c) hφ (h.congr (add_comm _ _) (by ring)) m
  exact (h₁.line (c := m * c) hψ (h₂.congr (add_comm _ _) (by ring)) n).congr rfl (by ring)

theorem hasDeg_int (n : ℤ) : HasDeg (n : Module.End ℤ W.Point) (n ^ 2) := by
  simpa using hasDeg_zero.line (c := 0) (hasDeg_one (W := W)) (by simpa using hasDeg_one) n

theorem HasDeg.affine (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (m n : ℤ) :
    HasDeg (m • φ - n • 1) (m ^ 2 * b - m * n * a + n ^ 2) :=
  (hφ.plane (c := -a) (hasDeg_int (-1)) (h.congr (by simp [sub_eq_add_neg]) (by ring)) m n).congr (by simp [sub_eq_add_neg]) (by ring)

theorem HasDeg.sq_le (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : a ^ 2 ≤ 4 * b := by
  linarith [(hφ.affine h 2 a).nonneg]

theorem HasDeg.quadratic (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : ∃ j ≠ (0 : ℤ), j • (φ * φ - a • φ + b • 1) = 0 := by
  have H (m : ℤ) : HasDeg (φ * φ - a • φ + (m * (a - m)) • 1) ((b - m * (a - m)) ^ 2) := by
    refine ((hφ.affine h 1 m).mul (hφ.affine h 1 (a - m))).congr ?_ (by ring)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  obtain ⟨m, hm⟩ : ∃ m, m * (a - m) ≠ 0 := ⟨|a| + 1, mul_ne_zero (by positivity) (by grind)⟩
  have h₀ := H 0
  have h₁ := H m
  generalize m * (a - m) = j at hm h₁
  rw [zero_mul, zero_smul, add_zero] at h₀
  exact ⟨j, hm, ((h₀.plane (c := -2 * b * j) ((hasDeg_int j).congr (zsmul_one j).symm rfl) (h₁.congr rfl (by ring)) j b).congr
    (by module) (by ring)).eq_zero⟩

end GaussianFoundations.Motives.Example
