import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Quadratic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}
variable [IsImaginaryQuadratic k]

variable (k) in
theorem exists_isChar {p₀ : ℕ} (hp : p₀.Prime) : ∃ ψ : AddChar (Adele k) Circle, IsChar p₀ ψ := by
  have h0 := hp.ne_zero
  have hw := (im_intGen_pos k).ne'
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ c * (p₀ * (emb k (intGen k)).im) = 2 * Real.pi :=
    ⟨2 * Real.pi / (p₀ * (emb k (intGen k)).im), by positivity, by field_simp⟩
  have one (m n : ℚ) : Circle.exp (c * (emb k (p₀ * (m + n * intGen k))).im) = 1 ↔ ∃ j : ℤ, n = j := by
    have : c * (emb k (p₀ * (m + n * intGen k))).im = n * (2 * Real.pi) := by rw [← hc]; simp; ring
    rw [this, Circle.exp_eq_one]
    exact exists_congr fun j => by rw [mul_left_inj' (by positivity)]; norm_cast
  choose r hr using exists_sub_isMul (k := k) h0
  have key (x : Adele k) (a : k) (h : IsMul p₀ (x - principal k a)) :
      Circle.exp (c * (x.1 - emb k (r x)).im) = Circle.exp (c * (x.1 - emb k a).im) := by
    obtain ⟨b, hb⟩ := (isMul_principal_iff h0 (a := r x - a)).1 (by simpa using h.sub (hr x))
    obtain ⟨m, n, rfl⟩ := exists_int_coords b
    have : Circle.exp (c * (emb k (r x - a)).im) = 1 := by simpa [hb] using (one m n).2 ⟨n, rfl⟩
    rw [← mul_one (Circle.exp _), ← this, ← Circle.exp_add]; congr 1; simp; ring
  let ψ : AddChar (Adele k) Circle :=
    { toFun x := Circle.exp (c * (x.1 - emb k (r x)).im)
      map_zero_eq_one' := by rw [key 0 0 (by simp)]; simp
      map_add_eq_mul' x y := by
        rw [key (x + y) (r x + r y) (by convert (hr x).add (hr y) using 1; rw [map_add]; ring), ← Circle.exp_add]
        congr 1; simp; ring }
  replace key (x a h) : ψ x = _ := key x a h
  have small (x : Adele k) (h : IsMul p₀ x) : ψ x = Circle.exp (c * x.1.im) := by rw [key x 0 (by simpa)]; simp
  clear_value ψ
  refine ⟨ψ, hp, continuous_iff_continuousAt.2 fun x => ?_, fun a => by rw [key _ a (by simp)]; simp, fun x h => ?_,
    ⟨c, c0, fun z => small _ (isMul_zero (k := k) p₀)⟩, fun x hx => ⟨fun h y hy => by simp [small _ (h.mul_right hy), hx], fun h => ?_⟩⟩
  · refine ContinuousAt.congr (f := fun y : Adele k => Circle.exp (c * (y.1 - emb k (r x)).im)) (by fun_prop) ?_
    exact mem_of_superset (((isClopen_isMul h0).2.preimage (continuous_sub_right _)).mem_nhds (hr x)) fun y h => (key y _ h).symm
  · obtain ⟨a, ha⟩ := (mem_realAdeles_iff.1 h).2 _ h0
    simp [key x a ha, (mem_realAdeles_iff.1 h).1]
  · have e (b : 𝓞 k) : Circle.exp (c * (emb k (-r x * b)).im) = 1 := by
      rw [← h _ (isInt_principal b), key _ (r x * b) (by simpa [sub_mul] using (hr x).mul_right (isInt_principal b))]
      simp [hx]
    obtain ⟨m, n, hmn⟩ := exists_rat_coords (-r x / p₀)
    rw [div_eq_iff (by simpa)] at hmn
    obtain ⟨s, t, hst⟩ := exists_int_coords (intGen k ^ 2)
    replace hst : (intGen k : k) ^ 2 = s + t * intGen k := by simpa using congr(($hst : k))
    obtain ⟨n, rfl⟩ := (one m n).1 (by rw [← e 1, hmn, mul_comm (p₀ : k)]; simp)
    obtain ⟨j, hj⟩ := (one (n * s) (m + n * t)).1 (by
      rw [← e (intGen k), hmn]; congr 4; push_cast; linear_combination -(p₀ * n) * hst)
    have := (isMul_principal_iff h0 (a := -r x)).2 ⟨j - n * t + n * intGen k, by
      rw [hmn, eq_sub_of_add_eq hj, mul_comm]; simp⟩
    simpa using (hr x).sub this

variable {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

omit [IsImaginaryQuadratic k] in
theorem IsChar.eq_one (hψ : IsChar p₀ ψ) (h : IsMul p₀ x) (h' : x.1.im = 0) : ψ x = 1 := by
  obtain ⟨c, -, hc⟩ := hψ.infinite
  have := (hψ.conductor (0, x.2) rfl).1 h 1 isInt_one
  rw [mul_one] at this
  rw [show x = (x.1, 0) + (0, x.2) by simp, ψ.map_add_eq_mul, this, hc, h']; simp

omit [IsImaginaryQuadratic k] in
theorem IsChar.exists_ne_one (hψ : IsChar p₀ ψ) {a : k} (h : a ≠ 0) : ∃ z : ℂ, ψ (principal k a * (z, 0)) ≠ 1 := by
  obtain ⟨c, c0, hc⟩ := hψ.infinite
  refine ⟨(emb k a)⁻¹ * ⟨0, Real.pi / c⟩, ?_⟩
  rw [Prod.mul_def, mul_zero, hc, principal_fst, mul_inv_cancel_left₀ (by simpa), mul_div_cancel₀ _ c0]
  exact Circle.exp_pi_ne_one

theorem IsChar.exists_real_ne_one (hψ : IsChar p₀ ψ) {a : k} (h : ∀ m : ℚ, a ≠ m) :
    ∃ z : ℝ, ψ (principal k a * ((z : ℂ), 0)) ≠ 1 := by
  obtain ⟨c, c0, hc⟩ := hψ.infinite
  have : (emb k a).im ≠ 0 := mt emb_im_eq_zero_iff.1 (not_exists.2 h)
  refine ⟨(emb k a).im⁻¹ * (Real.pi / c), ?_⟩
  rw [Prod.mul_def, mul_zero, hc, principal_fst, Complex.im_mul_ofReal, mul_inv_cancel_left₀ this, mul_div_cancel₀ _ c0]
  exact Circle.exp_pi_ne_one

omit [IsImaginaryQuadratic k] in
theorem IsChar.local (hψ : IsChar p₀ ψ) (a : v.adicCompletion k) :
    Valued.v a ≤ Valued.v ((p₀ : Adele k).2 v) ↔ ∀ b, Valued.v b ≤ 1 → ψ (singleAt v (a * b)) = 1 := by
  have e (y : Adele k) : singleAt v a * y = singleAt v (a * y.2 v) :=
    adele_ext (by simp) fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*]
  rw [← isMul_singleAt_iff, hψ.conductor _ rfl]
  refine ⟨fun h b hb => ?_, fun h y hy => e y ▸ h _ (hy v)⟩
  simpa [e] using h (singleAt v b) (isMul_one_iff.1 (isMul_singleAt_iff.2 (by simpa)))

end AutomorphicGLn.Family
