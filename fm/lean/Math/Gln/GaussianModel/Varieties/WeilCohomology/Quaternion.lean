import Gln.GaussianModel.Varieties.WeilCohomology.OddClassesOfCurve
import Gln.GaussianModel.Cohomology.Weil.Cohomology

namespace GaussianVarieties.Weil
open RamanujanBound Variety GaussianFoundations.Laurent GaussianCohomology ClassSpace CorrespondenceSpace Motive Quaternion

variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E W X : Variety k} [E.Projective] [E.IsSmooth] [W.Projective] [W.IsSmooth] [X.Projective] [X.IsSmooth]
  {h : CorrespondenceSpace E E R} {x : Fin 4 → CorrespondenceSpace E E R} {j : ℍ →ₗ[ℝ] CorrespondenceSpace E E R} {o : ClassSpace E R} {d n : ℕ} {g : X.G}

theorem trace_quaternion (S : Square h x) (Q : Quaternions h j) (u) : trace (j u) = -2 * u.re := by
  have := congr(trace (j $(show u + star u = (2 * u.re) • 1 by ext <;> simp [two_mul])))
  simp only [map_add, map_smul, Q.star, Q.one, S.trace_eq, trace_transpose, smul_eq_mul] at this
  linarith

theorem fierz (S : Square h x) (Q : Quaternions h j) (p q r s : Map W E) [p.Linear] [q.Linear] [r.Linear] [s.Linear] (u v) :
    pull (p.pair q) (j u) * pull (r.pair s) (j v) = (-2⁻¹ : ℝ) • ∑ i, pull (p.pair r) (j (Theory.units i)) * pull (q.pair s) (j (v * Theory.units i * star u)) := by
  have a (i) : x i = (-2⁻¹ : ℝ) • ∑ l, (x i ⬝ j (Theory.units l)) • j (Theory.units l) := by
    obtain ⟨u, e⟩ := S.mem i ▸ Q.onto (x i)
    simp only [← e, dot_eq_trace, ← Q.star, ← Q.mul, trace_quaternion S Q, ← j.map_smul, ← map_sum j]
    congr 1; ext <;> simp [Fin.sum_univ_four] <;> simp [Theory.units]
  have b (u) : j u = -∑ i, (x i ⬝ j u) • x i := by simpa only [← Q.one, ← Q.mul, one_mul, mul_one] using S.expand (j u)
  have c : h ⊛ h = (-2⁻¹ : ℝ) • ∑ l, j (Theory.units l) ⊠ j (Theory.units l) := by
    rw [S.eq, Finset.sum_congr rfl fun i _ => congr(x i ⊠ $(a i)), Finset.sum_congr rfl fun l _ => congr($(b (Theory.units l)) ⊠ j (Theory.units l))]
    simpa [← Finset.smul_sum] using Finset.sum_comm
  have : j u ⊛ j v = (-2⁻¹ : ℝ) • ∑ l, j (Theory.units l) ⊠ j (v * Theory.units l * star u) := by
    simpa [← Q.one, ← Q.mul, ← Q.star, mul_assoc] using congr((j u ⊛ j v) ⊚ $c)
  simpa [tensor_def, Map.prodMap] using congr(pull ((p.pair r).pair (q.pair s)) $this)

variable [Infinite k] [IsHard (lin R)]

theorem hodge_even (p : X.PureDim d) (a : X.Ample g) {x : ClassSpace X R} (z : logLine g ^ (n + 1) * x = 0) :
    letI q := chi (x * (logLine g ^ n * x)); 0 ≤ (-1) ^ ((d - n) / 2) * q ∧ q = (-1) ^ (d + n) * q := by
  obtain l | l := lt_or_ge d n
  · simp [pow_eq_zero_of_le l (GaussianCohomology.Weil.logLine_pow p g)]
  have := hodge_riemann p a z
  rw [dot_def] at this
  obtain e | ⟨m, e⟩ := (d + n).even_or_odd
  · exact ⟨mod_cast this.2 ((d - n) / 2 : ℕ) (by obtain ⟨m, e⟩ := e; omega), by simp [e.neg_one_pow]⟩
  · simp [this.1 ⟨m - n, by omega⟩]

theorem hodge_odd (O : IsOrigin o) (p : X.PureDim d) (a : X.Ample g) {u} (y : pull (X.snd E) o * u = 0) (z : pull (X.fst E) (logLine g) ^ (n + 1) * u = 0) :
    letI q := -chi (u * (pull (X.fst E) (logLine g) ^ n * u)); 0 ≤ (-1) ^ ((d - n) / 2) * q ∧ -q = (-1) ^ (d + n) * q := by
  obtain l | l := lt_or_ge d n
  · simp [-pull_pow, -pull_logLine, ← pull_pow, pow_eq_zero_of_le l (GaussianCohomology.Weil.logLine_pow p g)]
  obtain ⟨e, b, c, h⟩ := O.ample
  have e (n) : logLine (X := X.prod E) (g, e) ^ n * u = pull (X.fst E) (logLine g) ^ n * u := by
    obtain ⟨v, k⟩ := sub_dvd_pow_sub_pow (logLine (X := X.prod E) (g, e)) (pull (X.fst E) (logLine g : ClassSpace X R)) n
    simp only [logLine_prod, h, cross_eq_mul, pull_one, pull_mul] at k ⊢
    linear_combination u * k + pull (X.snd E) c * v * y
  obtain ⟨s, t⟩ := hodge_even (p.prod O.dim) (a.prod b) ((e _).trans z)
  rw [e] at s t
  generalize chi (u * _) = q at s t
  rw [add_right_comm, pow_succ] at t
  refine ⟨?_, by linarith⟩
  obtain e | ⟨m, e⟩ := (d + n).even_or_odd
  · simp [show q = 0 by rw [e.neg_one_pow] at t; linarith]
  · rw [show (d + 1 - n) / 2 = (d - n) / 2 + 1 by omega, pow_succ] at s; linarith

end GaussianVarieties.Weil
