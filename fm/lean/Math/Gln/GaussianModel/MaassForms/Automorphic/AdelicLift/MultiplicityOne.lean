import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Newform
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Whittaker

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Series UpperHalfPlane Finset
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M p q : ℕ} {v w : H ℓ} {f g : ℍ → ℝ} {y μ ε : ℝ} {b : ℕ → ℝ}

def cf (f : ℍ → ℝ) : ℤ → ℝ → ℂ := coeff (f ·)

theorem fourierCoeff_smul₃ (c : ℝ) (f m y) : cf (c • f) m y = c * cf f m y := by simp [cf, coeff, co_mul]

theorem fourierCoeff_add (a : Continuous f) (b : Continuous g) (m y) : cf (f + g) m y = cf f m y + cf g m y := by
  simpa [cf, Pi.add_def] using coeff_add (f := (f ·)) (g := (g ·)) (by fun_prop) (by fun_prop) m y

theorem fourierCoeff_neg_index (f m y) : cf f (-m) y = star (cf f m y) := by
  simp [cf, coeff, co, intervalIntegral.integral_of_le, ← integral_conj, ex, ← Complex.exp_conj, map_ofNat]

theorem Classic.periodic (h : Classic M v f) : IsPeriodic (f ·) := ⟨by have := h.1.continuous; fun_prop, (h.2.map _).shift⟩

theorem Classic.coeff_comp_J_eq_coeff_neg (h : Classic M v f) (m) (p : 0 < y) : cf (f <| J • ·) m y = cf f (-m) y := by
  have e x : J • pt x y = pt (-x) y := by ext; simp [coe_J_smul, coe_pt p, add_comm]
  have s := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x => ex (-((-m : ℤ) * x)) * f (pt x y)) 1
  rw [sub_self, sub_zero] at s
  refine .trans (intervalIntegral.integral_congr fun x _ => ?_) s
  simp only [e, sub_eq_add_neg, ← vadd_pt, h.2.shift]
  rw [ex_congr (-m) (y := -((-m : ℤ) * (1 + -x))) (by push_cast; ring)]

theorem Classic.fourierCoeff_shiftSum (h : Classic M v f) (z : q ≠ 0) (m : ℤ) (y) : cf (shiftSum q f) m y = (if (q : ℤ) ∣ m then q else 0) * cf f m y := by
  have c := h.1.continuous
  have e (b : ℕ) : ex (m * (b / q)) = ex (m / q) ^ b := by simp only [ex, ← Complex.exp_nat_mul]; push_cast; ring_nf
  simp only [cf, coeff, shiftSum, Complex.ofReal_sum, vadd_pt]
  rw [co_sum fun _ _ => by fun_prop]
  simp only [co_shift (h.periodic.periodic y), ← sum_mul, e, ← ex_div_eq_one z]
  split_ifs with k
  · simp [k]
  · rw [geom_sum_eq k, ← e, ex_eq_one.2 ⟨m, by simp [z]⟩]; simp

def onCoeff (p : ℕ) (W : ℤ → ℝ → ℂ) (m : ℤ) (y : ℝ) : ℂ := p * W (m * p) (y / p) + if (p : ℤ) ∣ m then W (m / p) (p * y) else 0

theorem eq_of_fourierCoeff_eq (a : IsPeriodic (f ·)) (b : IsPeriodic (g ·)) (e : ∀ m, ∀ y > 0, cf f m y = cf g m y) : f = g := by
  have := IsPeriodic.eq_zero ⟨a.1.sub b.1, fun z => congr($(a.2 z) - $(b.2 z))⟩ fun m y p => (coeff_sub a.1 b.1 m y).trans (sub_eq_zero.2 (e m y p))
  simpa [funext_iff, sub_eq_zero] using this

theorem Classic.hecke_iff (h : Classic M v f) (q : p.Prime) (d : ¬p ∣ M * ℓ) {c : ℝ} : heckeOp ℓ M p v = c • v ↔ ∀ m, ∀ y > 0, onCoeff p (cf f) m y = c * cf f m y := by
  have z : (√p : ℂ) ≠ 0 := by simp [q.ne_zero]
  have e m y (l : 0 < y) : onCoeff p (cf f) m y = cf (heckeSum p f) m y := by
    have k : (fun z => ((heckeSum p f z : ℝ) : ℂ)) = (√p : ℂ) • Statement.hecke (M * ℓ) p (f ·) := by ext; simp [hecke_eq q d, heckeSum, mul_div_cancel₀ _ z]
    simp only [cf, k, coeff_smul, h.periodic.coeff_hecke_prime _ q m l, mul_div_cancel₀ _ z, d, onCoeff, not_false_eq_true, true_and]
  simp +contextual only [(h.hecke q d).eq_iff (h.1.smul c), e, ← fourierCoeff_smul₃]
  refine ⟨by simp +contextual, eq_of_fourierCoeff_eq ⟨by have := (h.hecke q d).continuous; fun_prop, fun z => ?_⟩ (h.smul c).periodic⟩
  simpa [heckeSum, mul_add, add_comm (1 : ℝ)] using congr($((h.periodic.periodic (p * z.im)).nat_mul p (p * z.re)) + $(periodic_fold (h.periodic.periodic (z.im / p)) q.ne_zero z.re))

theorem Classic.eq_zero (h : Classic M v f) (n : ¬ℓ ∣ M) (b : ∃ C, ∀ z, ‖f z‖ ≤ C) (e : ∀ m : ℤ, ¬(ℓ : ℤ) ∣ m → ∀ y > 0, cf f m y = 0) : f = 0 := by
  have z := NeZero.ne ℓ
  have s (j : ℕ) : (f <| (-(j / ℓ) : ℝ) +ᵥ ·) = f := by
    refine eq_of_fourierCoeff_eq ⟨by have := h.1.continuous; fun_prop, fun z => by rw [vadd_comm, h.2.shift]⟩ h.periodic fun m y p => (h.periodic.coeff_shift _ m y).trans ?_
    obtain ⟨m, rfl⟩ | d := em ((ℓ : ℤ) ∣ m)
    · rw [ex_eq_one.2 ⟨-(m * j), by push_cast; field_simp⟩, one_mul, cf]
    · rw [← cf, e m d y p, mul_zero]
  obtain ⟨F, o, a⟩ := h.1
  have k (j : Fin ℓ) (z : ℍ) : F ↑(real (ℓ := ℓ) z.toSL2R⁻¹ * turn ℓ true j) = f z := by
    have u (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)
    rw [turn, rat_slToRationalGL, o.eq_part n h.2 _ (mul_mem (real_mem _) ⟨_, _, mem_level.2 ⟨_, ?_, rfl⟩, rfl⟩), ← congrFun (s j) z]
    · simp only [mul_inv_rev, ← map_inv, mul_smul, fin_smul, real_smul, inv_inv, toSL2R_smul_I]
      exact congrArg f (by simp [inv_smul_eq_iff, adjacentEdgeMatrix, upper_smul])
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [adjacentEdgeMatrix, mem_box, u, IsUltrametricDist.norm_natCast_le_one]
  have c : BddAbove (.range (‖f ·‖)) := b.imp fun _ => Set.forall_mem_range.2
  have l : ⨆ z, ‖f z‖ ≤ (⨆ z, ‖f z‖) / 2 := ciSup_le fun z => by
    have t := congrFun (trace_vector a o.1 true) (real (ℓ := ℓ) z.toSL2R⁻¹)
    simp only [trace_mk, Fintype.sum_option, k, Pi.zero_apply] at t
    have := o.norm_le (le_ciSup c) ↑(real (ℓ := ℓ) z.toSL2R⁻¹ * turn ℓ true none)
    rw [eq_neg_of_add_eq_zero_left t, norm_neg, Fin.sum_const, nsmul_eq_mul, norm_mul, Real.norm_natCast] at this
    have two : (2 : ℝ) ≤ ℓ := mod_cast Nat.Prime.two_le Fact.out
    nlinarith [norm_nonneg (f z)]
  exact funext fun z => norm_le_zero_iff.1 (by linarith [le_ciSup c z])

structure Eigen (M : ℕ) (b : ℕ → ℝ) (ε : ℝ) (v : H ℓ) : Prop where
  hecke {p : ℕ} : p.Prime → ¬p ∣ M * ℓ → heckeOp ℓ M p v = b p • v
  shift {q : ℕ} : q.Prime → q ∣ M → shiftOp ℓ q v = (0 : ℝ) • v
  mirror : rep (rat (mirror ℓ)) v = ε • v

theorem Eigen.eq_zero (e : Eigen M b ε v) (n : ¬ℓ ∣ M) (h : Classic M v f) (c : ∃ C, ∀ z, ‖f z‖ ≤ C) (o : ∀ y > 0, cf f 1 y = 0) : v = 0 := by
  have k (m : ℕ) : ¬ℓ ∣ m → ∀ y > 0, cf f m y = 0 := by
    induction m using Nat.strong_induction_on with | _ m i
    intro d y l
    obtain rfl | u := eq_or_ne m 1
    · exact o y l
    obtain ⟨p, q, m, rfl⟩ := Nat.exists_prime_and_dvd u
    have z := q.pos
    by_cases a : p ∣ M
    · have s := h.fourierCoeff_shiftSum z.ne' (p * m) y
      rw [((acts_shift (fun k => n (k.trans a)) h.1).1.eq_iff (h.1.smul 0)).1 (e.shift q a), fourierCoeff_smul₃] at s
      simpa [z.ne'] using s
    have t : ¬p ∣ M * ℓ := q.not_dvd_mul a fun k => d ((Nat.prime_dvd_prime_iff_eq q Fact.out).1 k ▸ dvd_mul_right _ _)
    have j k (r : k ∣ m) := have p := (ne_zero (mt (·.mul_left p) d)).pos
      i k ((Nat.le_of_dvd p r).trans_lt (lt_mul_left p q.one_lt)) fun k => d ((k.trans r).mul_left _)
    have s := (h.hecke_iff q t).1 (e.hecke q t) m (y * p) (by positivity)
    rw [onCoeff, ← Int.natCast_div, j m dvd_rfl _ (by positivity), ite_eq_right_iff.2 fun r => j _ (Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.1 r)) _ (by positivity)] at s
    simpa [z.ne', mul_comm] using s
  refine (h.1.eq_iff .zero).2 (h.eq_zero n c fun m d y l => ?_)
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp [fourierCoeff_neg_index, k m (by simpa [Int.natCast_dvd_natCast] using d) y l]

structure BoundedLaplaceEigenfunction (M : ℕ) (μ : ℝ) (v : H ℓ) (f : ℍ → ℝ) : Prop extends Classic M v f where
  eigenvalue : HasEigenvalue μ (f ·)
  bounded : ∃ C, ∀ z, ‖f z‖ ≤ C

theorem Eigen.smul (e : Eigen M b ε v) (c : ℝ) : Eigen M b ε (c • v) :=
  ⟨fun p d => by rw [map_smul, e.hecke p d, smul_comm], fun p d => by simp [e.shift p d], by rw [map_smul, e.mirror, smul_comm]⟩

theorem Eigen.add (e : Eigen M b ε v) (k : Eigen M b ε w) : Eigen M b ε (v + w) :=
  ⟨fun p d => by simp [e.hecke p d, k.hecke p d], fun p d => by simp [e.shift p d, k.shift p d], by simp [e.mirror, k.mirror]⟩

theorem Eigen.line (e : Eigen M b ε v) (e' : Eigen M b ε w) (n : ¬ℓ ∣ M) (h : BoundedLaplaceEigenfunction M μ v f) (k : BoundedLaplaceEigenfunction M μ w g) (z : v ≠ 0) : ∃ t : ℝ, w = t • v := by
  obtain ⟨y, p, o⟩ : ∃ y > 0, cf f 1 y ≠ 0 := by contrapose! z; exact e.eq_zero n h.1 h.3 z
  have r {v : H ℓ} {f} (e : Eigen M b ε v) (h : Classic M v f) : star (cf f 1 y) = ε * cf f 1 y := by
    rw [← fourierCoeff_neg_index, ← h.coeff_comp_J_eq_coeff_neg 1 p, ← fourierCoeff_smul₃, ← ((acts_mirror h.1).1.eq_iff (h.1.smul ε)).1 e.mirror]
  obtain ⟨t, q⟩ := Complex.conj_eq_iff_real.1 <| show star (cf g 1 y / cf f 1 y) = _ by
    rw [star_div₀, r e h.1, r e' k.1, mul_div_mul_left _ _ (left_ne_zero_of_mul (r e h.1 ▸ star_ne_zero.2 o))]
  obtain ⟨A, a⟩ := h.3
  obtain ⟨C, c⟩ := k.3
  refine ⟨t, ?_⟩
  rw [← add_neg_eq_zero, ← _root_.neg_smul]
  refine (e'.add (e.smul _)).eq_zero n (k.1.add (h.1.smul _)) ⟨_, fun z => norm_add_le_of_le (c z) (norm_mul_le_of_le le_rfl (a z))⟩ fun x l => ?_
  have s : cf f 1 y * cf g 1 x = cf g 1 y * cf f 1 x := (h.2.whittaker h.periodic 1).line (k.2.whittaker k.periodic 1) one_ne_zero
    (fun _ _ => norm_coeff_le (C := A) (fun _ => by simpa using a _) 1) (fun _ _ => norm_coeff_le (C := C) (fun _ => by simpa using c _) 1) p l
  rw [fourierCoeff_add k.lift.continuous (h.lift.smul _).continuous, fourierCoeff_smul₃, Complex.ofReal_neg, ← q]
  field_simp; linear_combination s

end Maass.Automorphic.Lift
