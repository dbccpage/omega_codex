import Gln.Results.Clauses.EllipticCurves.SatoTate.MeasureSteps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.Law

namespace Grp

section Pairs

variable {P : ℂ → ℂ → Prop}

theorem exists_unit {a a' : ℂ} (h : normSq a' = normSq a) : ∃ u, normSq u = 1 ∧ a' = u * a := by
  by_cases h0 : a = 0
  · subst h0
    exact ⟨1, by simp, by simpa using h⟩
  · exact ⟨a' / a, by rw [map_div₀, h, div_self (by simpa using h0)], by field_simp⟩

theorem mul_conj_one {w : ℂ} (h : normSq w = 1) : w * conj w = 1 := by rw [mul_conj, h]; simp

theorem coset (mul : ∀ a b c d, P a b → P c d → P (a * c - b * conj d) (a * d + b * conj c)) (torus : ∀ z, normSq z = 1 → P z 0)
    {a b a' b' : ℂ} (h : P a b) (ha : normSq a' = normSq a) (hb : normSq b' = normSq b) : P a' b' := by
  obtain ⟨u, hu, rfl⟩ := exists_unit ha
  obtain ⟨v, hv, rfl⟩ := exists_unit hb
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (u * conj v)
  have h1 : normSq w = 1 := by
    have := congrArg normSq hw
    rw [map_mul, map_mul, normSq_conj, hu, hv] at this
    nlinarith [normSq_nonneg w]
  have := mul _ _ _ _ (mul _ _ _ _ (torus (v * w) (by rw [map_mul, hv, h1, one_mul])) h) (torus w h1)
  convert this using 1
  · rw [map_zero]
    linear_combination (a * v) * hw - (a * u) * mul_conj_one hv
  · linear_combination (-(v * b)) * mul_conj_one h1

theorem all (norm : ∀ a b, P a b → normSq a + normSq b = 1)
    (mul : ∀ a b c d, P a b → P c d → P (a * c - b * conj d) (a * d + b * conj c)) (torus : ∀ z, normSq z = 1 → P z 0)
    {a b : ℂ} (h : P a b) (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℂ) (hcd : normSq c + normSq d = 1) : P c d := by
  have step : ∀ a b t, P a b → 0 ≤ t → t ≤ 4 * normSq a * normSq b → ∃ c d, P c d ∧ normSq d = t := by
    intro a b t h h0 h1
    obtain ⟨y, y0, y1, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ 4 * normSq a * normSq b * y = t := by
      rcases (h0.trans h1).eq_or_lt with e | e
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
      · exact ⟨t / (4 * normSq a * normSq b), div_nonneg h0 e.le, (div_le_one e).2 h1, mul_div_cancel₀ _ e.ne'⟩
    have hz : normSq (⟨√(1 - y), √y⟩ : ℂ) = 1 := by
      rw [normSq_mk, Real.mul_self_sqrt y0, Real.mul_self_sqrt (by linarith)]; ring
    refine ⟨_, _, mul _ _ _ _ (mul _ _ _ _ h (torus _ hz)) (coset mul torus h (normSq_conj a) (normSq_neg b)), ?_⟩
    have e : ∀ z : ℂ, (a * z - b * conj 0) * -b + (a * 0 + b * conj z) * conj (conj a) = -(a * b * (z - conj z)) := fun z => by
      rw [map_zero, conj_conj]; ring
    rw [e, sub_conj, normSq_neg, map_mul, map_mul, map_mul, normSq_I, normSq_ofReal]
    have := Real.mul_self_sqrt y0
    change _ * (2 * √y * (2 * √y) * 1) = t
    linear_combination hy + 4 * normSq a * normSq b * this
  have ind : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ 1 → t ≤ 2 ^ n * (4 * normSq a * normSq b) → ∃ c d, P c d ∧ normSq d = t := by
    intro n
    induction n with
    | zero => exact fun t h0 _ h2 => step a b t h h0 (by simpa using h2)
    | succ n ih =>
      intro t h0 h1 h2
      obtain ⟨c, d, hp, e⟩ := ih (t / 2) (by linarith) (by linarith) (by rw [pow_succ] at h2; linarith)
      refine step c d t hp h0 ?_
      have : normSq c = 1 - t / 2 := by linarith [norm c d hp]
      rw [this, e]
      nlinarith
  have pos : 0 < 4 * normSq a * normSq b := mul_pos (mul_pos four_pos (normSq_pos.2 ha)) (normSq_pos.2 hb)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (4 * normSq a * normSq b)) (one_lt_two (α := ℝ))
  have d1 : normSq d ≤ 1 := by linarith [normSq_nonneg c]
  obtain ⟨c', d', hp, e⟩ := ind n (normSq d) (normSq_nonneg d) d1 (d1.trans ((div_lt_iff₀ pos).1 hn).le)
  exact coset mul torus hp (by linarith [norm c' d' hp]) e.symm

end Pairs

def M (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -conj b, conj a]

theorem M_mul (a b c d : ℂ) : M a b * M c d = M (a * c - b * conj d) (a * d + b * conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, mul_apply, Fin.sum_univ_two] <;> ring

theorem M_one : M 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

theorem M_star (a b : ℂ) : star (M a b) = M (conj a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

theorem M_det (a b : ℂ) : (M a b).det = ((normSq a + normSq b : ℝ) : ℂ) := by
  simp [M, det_fin_two, mul_conj]

theorem M_trace (a b : ℂ) : (M a b).trace.re / 2 = a.re := by
  simp [M, trace_fin_two]

theorem M_mem {a b : ℂ} (h : normSq a + normSq b = 1) : M a b ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, by rw [M_det, h]; simp⟩
  rw [M_star, M_mul, ← M_one]
  congr 1
  · rw [map_neg, mul_neg, sub_neg_eq_add, mul_conj, mul_conj, ← ofReal_add, h]; simp
  · rw [conj_conj]; ring

theorem eq_M {x : Matrix (Fin 2) (Fin 2) ℂ} (h : x ∈ specialUnitaryGroup (Fin 2) ℂ) :
    x = M (x 0 0) (x 0 1) ∧ normSq (x 0 0) + normSq (x 0 1) = 1 := by
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 h
  have h3 : star x = adjugate x := by
    rw [← mul_one (star x), ← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ← h2, ← mul_adjugate, ← mul_assoc,
      mem_unitaryGroup_iff'.1 h1, one_mul]
  rw [adjugate_fin_two] at h3
  have e0 : conj (x 0 0) = x 1 1 := by simpa using congrFun (congrFun h3 0) 0
  have e1 : conj (x 0 1) = -x 1 0 := by simpa using congrFun (congrFun h3 1) 0
  have e : x = M (x 0 0) (x 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, e0, e1]
  refine ⟨e, ofReal_injective ?_⟩
  rw [← M_det, ← e, h2]; simp

theorem M_isDiag (a b : ℂ) : (M a b).IsDiag ↔ b = 0 := by
  refine ⟨fun h => h (show (0 : Fin 2) ≠ 1 by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [M]

theorem M_diag (a b : ℂ) : (M a b).diag = 0 ↔ a = 0 := by
  refine ⟨fun h => congrFun h 0, fun h => ?_⟩
  ext i
  fin_cases i <;> simp [M, h]

theorem exists_diagonal {a b e : ℂ} (h : normSq a + normSq b = 1) (he : normSq e = 1) (hr : a.re = e.re) :
    ∃ c d, normSq c + normSq d = 1 ∧ M c d * M a b = M e 0 * M c d := by
  obtain ⟨c, d, h0, h1, h2⟩ : ∃ c d : ℂ, 0 < normSq c + normSq d ∧ c * a - d * conj b = e * c ∧ c * b + d * conj a = e * d := by
    rw [normSq_apply a, normSq_apply b] at h
    rw [normSq_apply, ← hr] at he
    by_cases h0 : a.im + e.im = 0 ∧ b = 0
    · refine ⟨0, 1, by simp, by simp [h0.2], Complex.ext (by simpa using hr) ?_⟩
      simp
      linarith [h0.1]
    · refine ⟨⟨0, a.im + e.im⟩, b, ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
      · rcases not_and_or.1 h0 with h0 | h0
        · exact add_pos_of_pos_of_nonneg (normSq_pos.2 fun h' => h0 (congrArg im h')) (normSq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 h0)
      all_goals
        simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, conj_re, conj_im, ← hr]
        first | ring1 | linear_combination he - h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r * (normSq c + normSq d) = 1 :=
    ⟨√(normSq c + normSq d)⁻¹, by rw [Real.mul_self_sqrt (inv_pos.2 h0).le, inv_mul_cancel₀ h0.ne']⟩
  refine ⟨r * c, r * d, by rw [map_mul, map_mul, normSq_ofReal]; linarith, ?_⟩
  rw [M_mul, M_mul]
  congr 1
  · linear_combination r * h1
  · linear_combination r * h2

section Mean

variable {G : Type} [MeasurableSpace G] {ν : Measure G}

def Mean (ν : Measure G) (f : G → ℝ) (r : ℝ) : Prop := Integrable f ν ∧ ∫ x, f x ∂ν = r

theorem Mean.add {f g : G → ℝ} {r s : ℝ} (h : Mean ν f r) (h' : Mean ν g s) : Mean ν (fun x => f x + g x) (r + s) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

theorem Mean.mul {f : G → ℝ} {r : ℝ} (h : Mean ν f r) (c : ℝ) : Mean ν (fun x => c * f x) (c * r) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

theorem Mean.congr {f g : G → ℝ} {r s : ℝ} (h : Mean ν f r) (e : ∀ x, f x = g x) (e' : r = s) : Mean ν g s :=
  e' ▸ (funext e : f = g) ▸ h

theorem Mean.const [IsProbabilityMeasure ν] {f : G → ℝ} {r : ℝ} (h : Mean ν f r) (c : ℝ) (e : ∀ x, f x = c) : r = c := by
  rw [← h.2]; simp [e]

theorem Mean.circle {x y : G → ℝ} {m : ℝ} (h : ∀ s t : ℝ, s * s + t * t = 1 → Mean ν (fun k => (s * x k + t * y k) ^ 4) m) :
    Mean ν (fun k => (x k * x k + y k * y k) ^ 2) (8 / 3 * m) :=
  ((((((h 1 0 (by norm_num)).add (h 0 1 (by norm_num))).mul (1054 / 625)).add
    ((h (3 / 5) (4 / 5) (by norm_num)).add (h (3 / 5) (-4 / 5) (by norm_num)))).add
    ((h (4 / 5) (3 / 5) (by norm_num)).add (h (4 / 5) (-3 / 5) (by norm_num)))).mul (625 / 1728)).congr (fun _ => by ring) (by ring)

theorem Mean.sphere {x y z w : G → ℝ} {m : ℝ}
    (h : ∀ s t u v : ℝ, s * s + t * t + (u * u + v * v) = 1 → Mean ν (fun k => (s * x k + t * y k + u * z k + v * w k) ^ 4) m) :
    Mean ν (fun k => (x k * x k + y k * y k + (z k * z k + w k * w k)) ^ 2) (8 * m) :=
  (((((h 1 0 0 0 (by norm_num)).add (h 0 1 0 0 (by norm_num))).add ((h 0 0 1 0 (by norm_num)).add (h 0 0 0 1 (by norm_num)))).add
    ((((h (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by norm_num)).add (h (1 / 2) (1 / 2) (1 / 2) (-1 / 2) (by norm_num))).add
    ((h (1 / 2) (1 / 2) (-1 / 2) (1 / 2) (by norm_num)).add (h (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) (by norm_num)))).add
    (((h (1 / 2) (-1 / 2) (1 / 2) (1 / 2) (by norm_num)).add (h (1 / 2) (-1 / 2) (1 / 2) (-1 / 2) (by norm_num))).add
    ((h (1 / 2) (-1 / 2) (-1 / 2) (1 / 2) (by norm_num)).add (h (1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (by norm_num)))))).mul (2 / 3)).congr
    (fun _ => by ring) (by ring)

end Mean

theorem three {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (ρ : G →* GL (Fin 2) ℂ) (cont : Continuous fun k => (ρ k).val)
    (su : ∀ k, ρ k ∈ SU2) (gen : ∃ k, (ρ k).val = M (exp I) 0) (m : ℝ) (hm : ∫ k, ((ρ k).val.trace.re / 2) ^ 4 ∂ν = m) :
    (Set.range ρ = SU2 ∧ m = 1 / 8) ∨ (Set.range ρ = U1 ∧ m = 3 / 8) ∨ (Set.range ρ = NormaliserU1 ∧ m = 3 / 16) := by
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → Prop, ∀ a b, P a b ↔ ∃ k, (ρ k).val = M a b := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : G → ℂ, a = fun k => (ρ k).val 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : G → ℂ, b = fun k => (ρ k).val 0 1 := ⟨_, rfl⟩
  have ca : Continuous a := ha ▸ cont.matrix_elem 0 0
  have cb : Continuous b := hb ▸ cont.matrix_elem 0 1
  have val (k : G) : (ρ k).val = M (a k) (b k) := by subst ha hb; exact (eq_M (su k)).1
  have pk (k : G) : P (a k) (b k) := (hP _ _).2 ⟨k, val k⟩
  have norm : ∀ c d, P c d → normSq c + normSq d = 1 := fun c d h => by
    obtain ⟨k, e⟩ := (hP _ _).1 h
    have := (eq_M (su k)).2
    rw [e] at this
    exact this
  have mul : ∀ a b c d, P a b → P c d → P (a * c - b * conj d) (a * d + b * conj c) := fun a b c d h h' => by
    obtain ⟨k, e⟩ := (hP _ _).1 h
    obtain ⟨k', e'⟩ := (hP _ _).1 h'
    exact (hP _ _).2 ⟨k * k', by rw [map_mul, Units.val_mul, e, e', M_mul]⟩
  have one : P 1 0 := (hP _ _).2 ⟨1, by rw [map_one, Units.val_one, M_one]⟩
  have torus : ∀ z, normSq z = 1 → P z 0 := by
    let A : AddSubgroup ℝ :=
      { carrier := {θ | P (exp (θ * I)) 0}
        zero_mem' := by simpa using one
        add_mem' := fun {s t} hs ht => by
          have := mul _ _ _ _ hs ht
          simpa [add_mul, exp_add] using this
        neg_mem' := fun {s} hs => by
          obtain ⟨k, e⟩ := (hP _ _).1 hs
          refine (hP _ _).2 ⟨k⁻¹, ?_⟩
          rw [map_inv]
          refine Units.inv_eq_of_mul_eq_one_right ?_
          rw [e, M_mul, ← M_one, ← exp_add]
          simp }
    have closed : IsClosed (A : Set ℝ) := by
      have c : Continuous fun θ : ℝ => M (exp (θ * I)) 0 := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> simp [M] <;> fun_prop
      convert (isCompact_range cont).isClosed.preimage c using 1
      ext θ
      exact hP _ _
    have dense : Dense (A : Set ℝ) := by
      have : Dense (AddSubgroup.closure {2 * Real.pi, 1} : Set ℝ) := by
        rw [dense_addSubgroupClosure_pair_iff, div_one]
        simpa using irrational_pi.natCast_mul (m := 2) two_ne_zero
      refine this.mono ((AddSubgroup.closure_le A).2 ?_)
      rintro _ (rfl | rfl)
      · change P (exp (((2 * Real.pi : ℝ) : ℂ) * I)) 0
        simpa using one
      · change P (exp (((1 : ℝ) : ℂ) * I)) 0
        simpa using (hP _ _).2 gen
    intro z hz
    have h1 : ‖z‖ = 1 := by rw [Complex.norm_def, hz, Real.sqrt_one]
    obtain ⟨θ, rfl⟩ := (norm_eq_one_iff z).1 h1
    have : θ ∈ (A : Set ℝ) := closed.closure_eq ▸ dense θ
    exact this
  have mean : ∀ s t u v : ℝ, P ⟨s, -t⟩ ⟨-u, -v⟩ →
      Mean ν (fun k => (s * (a k).re + t * (a k).im + u * (b k).re + v * (b k).im) ^ 4) m := fun s t u v h => by
    obtain ⟨k, e⟩ := (hP _ _).1 h
    refine ⟨(BoundedContinuousFunction.mkOfCompact ⟨_, Continuous.pow (by fun_prop) 4⟩).integrable ν, ?_⟩
    rw [← hm, ← integral_mul_left_eq_self (fun k => ((ρ k).val.trace.re / 2) ^ 4) k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Units.val_mul, e, val x, M_mul, M_trace, sub_re, mul_re, conj_re, conj_im]
    ring
  have nk (k : G) : (a k).re * (a k).re + (a k).im * (a k).im + ((b k).re * (b k).re + (b k).im * (b k).im) = 1 := norm _ _ (pk k)
  have back (x : GL (Fin 2) ℂ) (hx : x ∈ SU2) (h : P (x.val 0 0) (x.val 0 1)) : x ∈ Set.range ρ := by
    obtain ⟨k, e⟩ := (hP _ _).1 h
    exact ⟨k, Units.ext (e.trans (eq_M hx).1.symm)⟩
  have backU (x : GL (Fin 2) ℂ) (hx : x ∈ SU2) (h : x.val.IsDiag) : x ∈ Set.range ρ := by
    obtain ⟨e, n⟩ := eq_M hx
    rw [e, M_isDiag] at h
    refine back x hx ?_
    rw [h] at n ⊢
    exact torus _ (by simpa using n)
  have first : Mean ν (fun k => ((a k).re * (a k).re + (a k).im * (a k).im) ^ 2) (8 / 3 * m) := Mean.circle fun s t h =>
    (mean s t 0 0 (coset mul torus one (by simp [normSq_mk, h]) (by simp [normSq_mk]))).congr (fun _ => by ring) rfl
  by_cases h1 : ∃ k, a k ≠ 0 ∧ b k ≠ 0
  · obtain ⟨k, h1, h2⟩ := h1
    have every := all norm mul torus (pk k) h1 h2
    refine Or.inl ⟨(Set.range_subset_iff.2 su).antisymm fun x hx => back x hx (every _ _ (eq_M hx).2), ?_⟩
    have := (Mean.sphere fun s t u v h => mean s t u v (every _ _ (by simp [normSq_mk, h]))).const 1 fun k => by rw [nk, one_pow]
    linarith
  by_cases h2 : ∀ k, b k = 0
  · refine Or.inr (Or.inl ⟨Set.Subset.antisymm (Set.range_subset_iff.2 fun k => ⟨su k, ?_⟩) fun x hx => backU x hx.1 hx.2, ?_⟩)
    · rw [val, M_isDiag, h2]
    · have := first.const 1 fun k => by
        have := nk k
        rw [h2, zero_re, zero_im, mul_zero, add_zero, add_zero] at this
        rw [this, one_pow]
      linarith
  obtain ⟨k, hk⟩ := not_forall.1 h2
  have either (k : G) : b k = 0 ∨ a k = 0 := by
    by_contra h
    exact h1 ⟨k, fun e => h (Or.inr e), fun e => h (Or.inl e)⟩
  have anti (c d : ℂ) (hc : normSq c = 0) (hd : normSq d = 1) : P c d := by
    have e := (either k).resolve_left hk
    have n := norm _ _ (pk k)
    rw [e, map_zero, zero_add] at n
    exact coset mul torus (pk k) (by rw [hc, e, map_zero]) (by rw [hd, n])
  refine Or.inr (Or.inr ⟨Set.Subset.antisymm (Set.range_subset_iff.2 fun k => ⟨su k, ?_⟩) fun x hx => hx.2.elim (backU x hx.1) fun h => ?_, ?_⟩)
  · rw [val, M_isDiag, M_diag]
    exact either k
  · obtain ⟨e, n⟩ := eq_M hx.1
    rw [e, M_diag] at h
    refine back x hx.1 ?_
    rw [h] at n ⊢
    exact anti _ _ (map_zero _) (by simpa using n)
  · have second : Mean ν (fun k => ((b k).re * (b k).re + (b k).im * (b k).im) ^ 2) (8 / 3 * m) := Mean.circle fun s t h =>
      (mean 0 0 s t (anti _ _ (by simp [normSq_mk]) (by simp [normSq_mk, h]))).congr (fun _ => by ring) rfl
    have := (first.add second).const 1 fun k => by
      have := nk k
      rcases either k with e | e
      · rw [e, zero_re, zero_im, mul_zero, add_zero] at this ⊢
        rw [add_zero] at this
        rw [this]; norm_num
      · rw [e, zero_re, zero_im, mul_zero, add_zero] at this ⊢
        rw [zero_add] at this
        rw [this]; norm_num
    linarith

theorem trace_conj (g k : GL (Fin 2) ℂ) : (g * k * g⁻¹).val.trace = k.val.trace := by
  rw [Units.val_mul, trace_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem exists_conj_mem_SU2 (G : Subgroup (GL (Fin 2) ℂ)) [CompactSpace G] (det : ∀ k ∈ G, k.val.det = 1) :
    ∃ g : GL (Fin 2) ℂ, ∀ k : G, g * k.val * g⁻¹ ∈ SU2 := by
  have cont : Continuous fun k : G => k.val.val := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨q, pos, fix⟩ := SatoTateMaximalCompact.Compact.exists_form ((Units.coeHom _).comp G.subtype) cont
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  refine ⟨g, fun k => mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩⟩
  · have e : star k.val.val * (star g.val * g.val) * k.val.val = star g.val * g.val := fix k
    rw [mem_unitaryGroup_iff', Units.val_mul, Units.val_mul, star_mul, star_mul]
    calc _ = star g⁻¹.val * (star k.val.val * (star g.val * g.val) * k.val.val) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  · rw [Units.val_mul, det_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul, det _ k.2]

theorem named (G : Subgroup (GL (Fin 2) ℂ)) [CompactSpace G] (det : ∀ k ∈ G, k.val.det = 1) [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (μ : Measure ℝ) (law : ν.map (fun k => k.val.val.trace.re / 2) = μ)
    (full : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → μ (Set.Ioo a b) ≠ 0) (m : ℝ) (hm : ∫ t, t ^ 4 ∂μ = m) :
    ∃ (g : GL (Fin 2) ℂ) (S : Set (GL (Fin 2) ℂ)), (∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ S) ∧
      ((S = SU2 ∧ m = 1 / 8) ∨ (S = U1 ∧ m = 3 / 8) ∨ (S = NormaliserU1 ∧ m = 3 / 16)) := by
  have cont : Continuous fun k : G => k.val.val := Units.continuous_val.comp continuous_subtype_val
  have ct : Continuous fun k : G => k.val.val.trace.re / 2 := (continuous_re.comp cont.matrix_trace).div_const 2
  obtain ⟨k, hk⟩ : Real.cos 1 ∈ Set.range fun k : G => k.val.val.trace.re / 2 := by
    by_contra h
    obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.1 (isCompact_range ct).isClosed.isOpen_compl _ h
    refine full (Real.cos 1) (min (Real.cos 1 + ε) 1) (Real.neg_one_le_cos 1)
      (lt_min (by linarith) (by linarith [Real.cos_one_le])) (min_le_right _ _) ?_
    rw [← law, Measure.map_apply ct.measurable measurableSet_Ioo]
    convert measure_empty (μ := ν)
    refine Set.eq_empty_of_forall_notMem fun x hx => sub ?_ ⟨x, rfl⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨(sub_lt_self _ pos).trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
  obtain ⟨g, hg⟩ := exists_conj_mem_SU2 G det
  obtain ⟨e, n⟩ := eq_M (hg k)
  obtain ⟨c, d, hcd, hu⟩ := exists_diagonal (e := exp I) n
    (by rw [normSq_eq_norm_sq, norm_exp]; simp)
    (by rw [← M_trace _ ((g * k.val * g⁻¹).val 0 1), ← e, trace_conj, exp_re]; simpa using hk)
  have mem := M_mem hcd
  have un := (mem_specialUnitaryGroup_iff.1 mem).1
  let u : GL (Fin 2) ℂ := ⟨M c d, star (M c d), mem_unitaryGroup_iff.1 un, mem_unitaryGroup_iff'.1 un⟩
  let ρ : G →* GL (Fin 2) ℂ := (MulAut.conj (u * g)).toMonoidHom.comp G.subtype
  have hρ (x : G) : ρ x = u * g * x.val * (u * g)⁻¹ := rfl
  have hv (x : G) : (ρ x).val = M c d * (g * x.val * g⁻¹).val * star (M c d) := by
    have : ρ x = u * (g * x.val * g⁻¹) * u⁻¹ := by rw [hρ]; group
    rw [this]; rfl
  refine ⟨u * g, Set.range ρ, fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩, three ν ρ ((continuous_const.mul cont).mul continuous_const)
    (fun x => ?_) ⟨k, ?_⟩ m ?_⟩
  · rintro ⟨y, hy⟩
    rw [hρ, mul_left_inj, mul_right_inj] at hy
    exact hy ▸ y.2
  · change (ρ x).val ∈ specialUnitaryGroup (Fin 2) ℂ
    rw [hv, M_star]
    exact mul_mem (mul_mem mem (hg x)) (M_mem (by rw [normSq_conj, normSq_neg, hcd]))
  · rw [hv, e, hu, mul_assoc, mem_unitaryGroup_iff.1 un, mul_one]
  · rw [← hm, ← law, integral_map ct.aemeasurable (continuous_pow 4).aestronglyMeasurable]
    simp only [hρ, trace_conj]

end Grp

theorem st_group : St_group := by
  rintro ⟨-, -, -, -, -, -, ⟨m1, m2, m3⟩, full, -⟩ G compact det _ _ ν _ _ μ law
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at law
  · obtain ⟨g, S, h, ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := Grp.named G det ν _ law (fun a b h1 h2 h3 => (full a b h1 h2 h3).1) _ m1
    exacts [⟨g, h⟩, by norm_num at e, by norm_num at e]
  · obtain ⟨g, S, h, ⟨-, e⟩ | ⟨rfl, -⟩ | ⟨-, e⟩⟩ := Grp.named G det ν _ law (fun a b h1 h2 h3 => (full a b h1 h2 h3).2.1) _ m2
    exacts [by norm_num at e, ⟨g, h⟩, by norm_num at e]
  · obtain ⟨g, S, h, ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, -⟩⟩ := Grp.named G det ν _ law (fun a b h1 h2 h3 => (full a b h1 h2 h3).2.2) _ m3
    exacts [by norm_num at e, by norm_num at e, ⟨g, h⟩]

end MainClauses.ArithmeticGeometry.Law
