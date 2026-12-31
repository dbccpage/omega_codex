import Gln.Reciprocity.LocalLanglands.Compatibility.Interface

open Complex
open scoped ComplexConjugate

namespace LocalLanglandsTheory.Inf

theorem sub_conj' (w : ℂ) : w - conj w = ((2 * w.im : ℝ) : ℂ) * I := Complex.sub_conj w

theorem ex_eq (z ζ : ℂ) : z * ζ - conj z * conj ζ = ((2 * (z * ζ).im : ℝ) : ℂ) * I := by
  rw [← map_mul, sub_conj']

theorem cos_one (l : Multiset ℂ) (f : ℂ → ℝ) (h : (l.map fun z => exp (f z * I)).sum = (l.map fun _ => (1 : ℂ)).sum) :
    ∀ z ∈ l, Real.cos (f z) = 1 := by
  have h1 : ∀ l : Multiset ℂ, (l.map fun z => 1 - Real.cos (f z)).sum =
      ((l.map fun _ => (1 : ℂ)).sum - (l.map fun z => exp (f z * I)).sum).re := by
    intro l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, sub_re, add_re, exp_ofReal_mul_I_re, one_re]; ring
  intro z hz
  have h2 := Multiset.single_le_sum (s := l.map fun z => 1 - Real.cos (f z))
    (fun x hx => by obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx; linarith [Real.cos_le_one (f y)]) _ (Multiset.mem_map_of_mem _ hz)
  rw [h1, h, sub_self, zero_re] at h2
  linarith [Real.cos_le_one (f z)]

theorem half (l : Multiset ℂ) (h : (l.map fun z => exp (z * (2 * Real.pi * I) - conj z * conj (2 * Real.pi * I))).sum =
    (l.map fun z => exp (z * 0 - conj z * conj 0)).sum) : ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m := by
  intro z hz
  have := cos_one l (fun z => 2 * (z * (2 * Real.pi * I)).im) (by
    simp only [← ex_eq]; rw [h]; simp) z hz
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 this
  refine ⟨m, ?_⟩
  have e : (z * (2 * Real.pi * I)).im = z.re * (2 * Real.pi) := by simp
  rw [e] at hm
  exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith)

theorem small {x : ℝ} {h m : ℤ} (hx : |x| < 1 / 2) (e : 2 * x + h = m) : x = 0 := by
  obtain ⟨a, b⟩ := abs_lt.1 hx
  have c : (-1 : ℝ) < ((m - h : ℤ) : ℝ) := by push_cast; linarith
  have d : ((m - h : ℤ) : ℝ) < 1 := by push_cast; linarith
  have c' : -1 < m - h := by exact_mod_cast c
  have d' : m - h < 1 := by exact_mod_cast d
  have : m = h := by omega
  subst this; linarith

theorem norm_cpow (s : ℝ) (v : ℂ) : ((Real.exp s : ℝ) : ℂ) ^ v = exp (s * v) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero s)), ← ofReal_log (Real.exp_pos s).le, Real.log_exp]

theorem bounded_character_exp (k : ℤ) (v ζ : ℂ) (hv : v.re = 0) : (exp ζ / (‖exp ζ‖ : ℂ)) ^ k * (‖exp ζ‖ : ℂ) ^ (2 * v) =
    exp ((v + k / 2) * ζ - conj (v + k / 2) * conj ζ) := by
  rw [norm_exp, norm_cpow, ofReal_exp, ← exp_sub, ← exp_int_mul, ← exp_add, ex_eq]
  congr 1
  apply Complex.ext <;> simp [hv] <;> ring

theorem ex_inj (z z' : ℂ) (h : ∀ ζ, exp (z * ζ - conj z * conj ζ) = exp (z' * ζ - conj z' * conj ζ)) : z = z' := by
  by_contra n
  have d : z - z' ≠ 0 := sub_ne_zero.2 n
  have a := h (Real.pi / 2 * I / (z - z'))
  set ζ := Real.pi / 2 * I / (z - z') with hζ
  have b : (z - z') * ζ = Real.pi / 2 * I := by rw [hζ]; field_simp
  have c : z * ζ - conj z * conj ζ = (z' * ζ - conj z' * conj ζ) + Real.pi * I := by
    have : (z - z') * ζ - conj (z - z') * conj ζ = Real.pi * I := by
      rw [ex_eq, b]; congr 1; simp; ring
    rw [← this, map_sub]; ring
  rw [c, exp_add, exp_pi_mul_I] at a
  exact exp_ne_zero (z' * ζ - conj z' * conj ζ) (by linear_combination (-1 / 2 : ℂ) * a)

theorem eq_zero_of_vandermonde_exp_sum {ι : Type} [Fintype ι] (t : ι → ℝ) (ht : Function.Injective t) (Δ : ι → ℝ → ℂ) (hc : ∀ i, Continuous (Δ i))
    (h : ∀ (m : ℕ) s, ∑ i, Δ i s * exp ((t i * s : ℝ) * I) ^ m = 0) (i : ι) : Δ i = 0 := by
  let S : Set ℝ := Set.range fun p : ι × ι × ℤ => p.2.2 * (2 * Real.pi) / (t p.1 - t p.2.1)
  have hS : Dense Sᶜ := (Set.countable_range _).dense_compl ℝ
  refine Continuous.ext_on hS (hc i) continuous_const fun s hs => ?_
  let e := (Fintype.equivFin ι).symm
  have inj : Function.Injective fun i => exp ((t i * s : ℝ) * I) := by
    intro a b hab
    by_contra n
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hab
    have := congrArg im hm
    simp at this
    have d : t a - t b ≠ 0 := sub_ne_zero.2 (ht.ne n)
    exact hs ⟨(a, b, m), by simp only []; field_simp; linarith⟩
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => Δ (e j) s) (inj.comp e.injective) fun m => by
    rw [← h m s]; exact e.sum_comp fun i => Δ i s * exp ((t i * s : ℝ) * I) ^ (m : ℕ)
  simpa using congrFun this (e.symm i)

theorem ray (u : ℂˣ) : ∃ f : ℝ → ℂˣ, Continuous f ∧ (∀ s, ‖(f s : ℂ)‖ = Real.exp s) ∧ ∃ s, f s = u := by
  have p : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
  let g : ℝ → ℂˣ := fun s => ⟨exp s, exp (-s), by rw [← exp_add]; simp, by rw [← exp_add]; simp⟩
  have gc : Continuous g := Units.continuous_iff.2 ⟨by show Continuous fun s : ℝ => exp s; fun_prop, by show Continuous fun s : ℝ => exp (-s); fun_prop⟩
  refine ⟨fun s => u * g (s - Real.log ‖(u : ℂ)‖), by fun_prop, fun s => ?_, Real.log ‖(u : ℂ)‖, ?_⟩
  · show ‖(u : ℂ) * exp ((s - Real.log ‖(u : ℂ)‖ : ℝ) : ℂ)‖ = _
    rw [norm_mul, norm_exp_ofReal, Real.exp_sub, Real.exp_log p]; field_simp
  · ext; simp [g]

theorem tr_sq {n : ℕ} (hn : n = 1) (M : Mat n) : (M * M).trace = M.trace ^ 2 := by
  subst hn; simp [Matrix.trace, Matrix.mul_apply, sq]

theorem j_sq (D : Datum) (x : D.Z) (u : ℂˣ) (s : ℝ) (hs : ‖(u : ℂ)‖ = Real.exp s) : ∃ u' : ℂˣ, (u' : ℂ) = exp (2 * s + Real.pi * I) ∧
    x⁻¹ * (D.j * D.ι u) * x * (x⁻¹ * (D.j * D.ι u) * x) = x⁻¹ * D.ι u' * x := by
  let v : ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom u
  refine ⟨v * -1 * u, ?_, ?_⟩
  · have : ((v * -1 * u : ℂˣ) : ℂ) = -(conj (u : ℂ) * u) := by simp [v]
    rw [this, conj_mul', hs, exp_add, exp_pi_mul_I, ofReal_exp, two_mul, exp_add]; ring
  · have a := D.j_conj u v rfl
    calc _ = x⁻¹ * ((D.j * D.ι u) * (D.j * D.ι u)) * x := by group
      _ = x⁻¹ * (D.ι v * (D.j * D.j) * D.ι u) * x := by nth_rw 1 [a]; group
      _ = _ := by rw [D.j_sq, map_mul, map_mul]

theorem H_j (D : Datum) {K : Type} [Field K] (ε : K →+* Qb) (x : D.Z) (u : ℂˣ) (h : D.H ε (x⁻¹ * D.j * x)) : D.H ε (x⁻¹ * (D.j * D.ι u) * x) := by
  intro a
  have := h a
  simp only [map_mul, D.ι_gal, mul_one] at this ⊢
  exact this

theorem H_i (D : Datum) {K : Type} [Field K] (ε : K →+* Qb) (x : D.Z) (u : ℂˣ) : D.H ε (x⁻¹ * D.ι u * x) := by
  intro a
  simp [map_mul, D.ι_gal]

end LocalLanglandsTheory.Inf
