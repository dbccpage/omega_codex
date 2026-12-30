import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.TwistLemmas
noncomputable section
namespace SteinbergRankThree.Isogeny
open scoped UpperHalfPlane Real ComplexConjugate
variable {τ : ℍ} {d : ℤ} {c : ℂ} {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {φ : ℂ → V}

def smallPeriod (τ : ℍ) (q : Fin n × Fin n) : ℂ := period τ (q.1.1, q.2.1)

def fibreMean (τ : ℍ) (n : ℕ) (d : ℤ) (c : ℂ) (φ : ℂ → V) (z : ℂ) : V :=
  ∑ p : Fin n × Fin n, ((n : ℂ) ^ 2 * multiplier τ d c (p.1.1, p.2.1) z)⁻¹ • φ ((z + smallPeriod τ p) / n)

def splitPiece (τ : ℍ) (d : ℤ) (c : ℂ) (φ : ℂ → V) (q : Fin n × Fin n) : ℂ → V :=
  fibreMean τ n d (c - smallPeriod τ q / n) fun y => expUnit τ (-smallPeriod τ q) y • φ y

def joinPieces (τ : ℍ) (ψ : Fin n × Fin n → ℂ → V) (y : ℂ) : V := ∑ q, expUnit τ (smallPeriod τ q) y • ψ q (n * y)

theorem smallPeriod_mem (q : Fin n × Fin n) : smallPeriod τ q ∈ periods τ := period_mem _

omit [Module ℂ V] in
theorem sum_shift_of_periodic {F : ℤ → V} (h : ∀ a, F (a + n) = F a) (r : ℤ) : ∑ a : Fin n, F (r + a.1) = ∑ a : Fin n, F a.1 := by
  have k : Function.Periodic (fun r => ∑ a : Fin n, F (r + a.1)) 1 := fun r => by
    have e := (Fin.sum_univ_succ fun a : Fin (n + 1) => F (r + a.1)).symm.trans (Fin.sum_univ_castSucc _)
    simpa [h, add_comm _ (F r), add_assoc, add_comm (1 : ℤ)] using e
  simpa using k.int_mul_eq r

theorem Automorphic.fibreMean (h : Automorphic τ (n ^ 2 * d) (n * c) φ) : Automorphic τ d c (fibreMean τ n d c φ) := fun r z => by
  rcases eq_zero_or_neZero n with rfl | _
  · simp [Isogeny.fibreMean]
  have nz := NeZero.ne (n : ℂ)
  let F p := ((n : ℂ) ^ 2 * multiplier τ d c p z)⁻¹ • φ ((z + period τ p) / n)
  have per (p q) : F (p + (n : ℤ) • q) = F p := by
    have e := multiplier_scale (τ := τ) (d := d) (c := c) n q ((z + period τ p) / n)
    simp only [Int.cast_natCast, mul_div_cancel₀ _ nz] at e
    simp only [F, multiplier_cocycle, e, map_add, map_zsmul]
    rw [show (z + (period τ p + (n : ℤ) • period τ q)) / n = (z + period τ p) / n + period τ q by simp; field_simp; ring, h, smul_smul]
    congr 1; field_simp [multiplier_ne_zero]
  have e : ∑ p : Fin n × Fin n, F (r.1 + p.1.1, r.2 + p.2.1) = Isogeny.fibreMean τ n d c φ z := by
    rw [Isogeny.fibreMean, Fintype.sum_prod_type, Fintype.sum_prod_type,
      sum_shift_of_periodic (F := fun a => ∑ b : Fin n, F (a, r.2 + b.1)) fun a => Fintype.sum_congr _ _ fun b => by
        simpa using per (a, r.2 + b.1) (1, 0)]
    exact Fintype.sum_congr _ _ fun a => sum_shift_of_periodic (F := fun b => F (a.1, b)) (fun b => by simpa using per (a.1, b) (0, 1)) _
  rw [← e, Finset.smul_sum]
  refine Fintype.sum_congr _ _ fun p => ?_
  change _ = _ • F (r + ((p.1.1 : ℤ), (p.2.1 : ℤ)))
  simp only [F, multiplier_cocycle, map_add, add_assoc, smul_smul, smallPeriod]
  congr 1; field_simp [multiplier_ne_zero]

def weil (p q : Fin n × Fin n) : ℂ := Complex.exp ((p.1.1 * q.2.1 - p.2.1 * q.1.1) / n * (2 * π * Complex.I))

theorem sum_exp_fin (b b' : Fin n) :
    ∑ a : Fin n, Complex.exp (a.1 * ((b.1 - b'.1) / n * (2 * π * Complex.I))) = if b = b' then (n : ℂ) else 0 := by
  split_ifs with e
  · simp [e]
  have nz : (n : ℂ) ≠ 0 := mod_cast b.pos.ne'
  simp only [Complex.exp_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (_ ^ ·), geom_sum_eq, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff.2 ⟨b.1 - b'.1, by push_cast; field_simp⟩]
  · simp
  intro k
  obtain ⟨m, k⟩ := Complex.exp_eq_one_iff.1 k
  rw [mul_left_inj' Complex.two_pi_I_ne_zero, div_eq_iff nz, mul_comm] at k
  exact e (Fin.ext ((Nat.modEq_iff_dvd.2 ⟨m, mod_cast k⟩).eq_of_lt_of_lt b'.2 b.2).symm)

theorem sum_weil (q r : Fin n × Fin n) : ∑ p, weil p q / weil p r = if q = r then (n : ℂ) ^ 2 else 0 := by
  convert congrArg₂ (· * ·) (sum_exp_fin q.2 r.2) (sum_exp_fin r.1 q.1) using 1
  · simp only [Fintype.sum_prod_type, Fintype.sum_mul_sum, weil, ← Complex.exp_sub, ← Complex.exp_add]
    congr! 3; ring
  · grind

theorem weil_eq (τ : ℍ) (d : ℤ) (c z : ℂ) (p q : Fin n × Fin n) : multiplier τ d (c - smallPeriod τ q / n) (p.1.1, p.2.1) z =
    multiplier τ d c (p.1.1, p.2.1) z / weil p q / expUnit τ (smallPeriod τ q) (smallPeriod τ p / n) := by
  simp only [multiplier_eq_exp, weil, expUnit, ← Complex.exp_sub, smallPeriod]; congr 1
  have e := period_pairing (τ := τ) (p.1.1, p.2.1) (q.1.1, q.2.1)
  push_cast at e; linear_combination -e / n

theorem splitPiece_eq (q : Fin n × Fin n) (z : ℂ) : expUnit τ (smallPeriod τ q) (z / n) • splitPiece τ d c φ q z =
    ∑ p, weil p q • ((n : ℂ) ^ 2 * multiplier τ d c (p.1.1, p.2.1) z)⁻¹ • φ ((z + smallPeriod τ p) / n) := by
  simp only [splitPiece, fibreMean, Finset.smul_sum, smul_smul, weil_eq, expUnit_neg, add_div, expUnit_at_add]
  congr! 2; field_simp [expUnit_ne_zero]

theorem Automorphic.splitPiece (h : Automorphic τ (n ^ 2 * d) (n * c) φ) (q : Fin n × Fin n) :
    Automorphic τ d (c - smallPeriod τ q / n) (splitPiece τ d c φ q) := by
  have nz : (n : ℂ) ≠ 0 := mod_cast q.1.pos.ne'
  exact .fibreMean (((expUnit_mem (neg_mem (smallPeriod_mem q))).2.smul h).cast (by ring) (by field_simp; ring))

theorem Automorphic.joinPieces {ψ : Fin n × Fin n → ℂ → V} (h : ∀ q, Automorphic τ d (c - smallPeriod τ q / n) (ψ q)) :
    Automorphic τ (n ^ 2 * d) (n * c) (joinPieces τ ψ) := .sum _ fun q _ => by
  have nz : (n : ℂ) ≠ 0 := mod_cast q.1.pos.ne'
  exact ((expUnit_mem (smallPeriod_mem q)).2.smul ((h q).scale n)).cast (by ring) (by push_cast; field_simp; ring)

theorem join_split (hn : 0 < n) (φ : ℂ → V) : joinPieces τ (splitPiece (n := n) τ d c φ) = φ := by
  have : NeZero n := ⟨hn.ne'⟩
  ext y
  have e (q : Fin n × Fin n) := splitPiece_eq (τ := τ) (d := d) (c := c) (φ := φ) q (n * y)
  have s (p : Fin n × Fin n) : ∑ q, weil p q = if 0 = p then (n : ℂ) ^ 2 else 0 := by
    simp only [← sum_weil, weil, ← Complex.exp_sub]; congr! 2; simp; ring
  rw [mul_div_cancel_left₀ _ (NeZero.ne _)] at e
  simp only [joinPieces, e]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, s, smallPeriod, Prod.mk_zero_zero, hn.ne']

theorem split_join {ψ : Fin n × Fin n → ℂ → V} (h : ∀ q, Automorphic τ d (c - smallPeriod τ q / n) (ψ q)) :
    splitPiece τ d c (joinPieces τ ψ) = ψ := by
  ext q z
  have nz : (n : ℂ) ≠ 0 := mod_cast q.1.pos.ne'
  refine smul_right_injective V (expUnit_ne_zero (τ := τ) (smallPeriod τ q) (z / n)) ?_
  trans ∑ r, (∑ p, weil p q / weil p r) • ((n : ℂ) ^ 2)⁻¹ • expUnit τ (smallPeriod τ r) (z / n) • ψ r z
  · simp only [splitPiece_eq, joinPieces, Finset.smul_sum, Finset.sum_smul, mul_div_cancel₀ _ nz]
    rw [Finset.sum_comm]; congr! 2 with r _ p
    rw [show ψ r (z + smallPeriod τ p) = _ from h r _ z]
    simp only [smul_smul, weil_eq, add_div, expUnit_at_add]
    congr 1; field_simp [expUnit_ne_zero, multiplier_ne_zero]
  · simp [sum_weil, nz]

theorem Sec.splitPiece {f : ℂ → ℂ} (h : f ∈ Sec τ (n ^ 2 * d) (n * c)) (q : Fin n × Fin n) :
    splitPiece τ d c f q ∈ Sec τ d (c - smallPeriod τ q / n) :=
  ⟨by have := h.1; unfold Isogeny.splitPiece fibreMean; fun_prop (disch := simp [q.1.pos.ne']), h.2.splitPiece q⟩

theorem Sec.joinPieces {g : Fin n × Fin n → ℂ → ℂ} (h : ∀ q, g q ∈ Sec τ d (c - smallPeriod τ q / n)) :
    joinPieces τ g ∈ Sec τ (n ^ 2 * d) (n * c) :=
  ⟨.fun_sum fun q _ => by have := (h q).1; fun_prop, .joinPieces fun q => (h q).2⟩
