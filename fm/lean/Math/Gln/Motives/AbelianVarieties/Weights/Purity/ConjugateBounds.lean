import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.Purity
open Weights.Statement Polynomial

variable {k k' : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] {x y z : k} {r s : ℝ} {c : ℂ}

def Conj (z : k) (P : ℂ → Prop) : Prop := IsAlgebraic ℚ z ∧ ∀ c : ℂ, aeval c (minpoly ℚ z) = 0 → P c

variable {P P' R : ℂ → Prop}

theorem Conj.mono (h : Conj z P) (hP : ∀ c, P c → P' c) : Conj z P' := ⟨h.1, fun c hc => hP c (h.2 c hc)⟩

theorem Conj.and (h : Conj z P) (h' : Conj z P') : Conj z fun c => P c ∧ P' c :=
  ⟨h.1, fun c hc => ⟨h.2 c hc, h'.2 c hc⟩⟩

theorem conj_map (f : k →+* k') : Conj (f z) P ↔ Conj z P := by
  have h1 : minpoly ℚ (f z) = minpoly ℚ z := minpoly.algHom_eq f.toRatAlgHom f.injective z
  have h2 : IsAlgebraic ℚ (f z) ↔ IsAlgebraic ℚ z := isAlgebraic_algHom_iff f.toRatAlgHom f.injective
  rw [Conj, Conj, h1, h2]

theorem conj_iff [Algebra.IsAlgebraic ℚ k] : Conj z P ↔ ∀ e : k →+* ℂ, P (e z) := by
  refine ⟨fun h e => h.2 _ (minpoly.aeval_algHom ℚ e.toRatAlgHom z),
    fun h => ⟨Algebra.IsAlgebraic.isAlgebraic z, fun c hc => ?_⟩⟩
  have : c ∈ (minpoly ℚ z).rootSet ℂ := mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), hc⟩
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨e, rfl⟩ := this
  exact h e.toRingHom

theorem exists_algebraic (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ (A : Type) (_ : Field A) (_ : CharZero A) (_ : Algebra.IsAlgebraic ℚ A) (f : A →+* k) (a b : A),
      f a = x ∧ f b = y := by
  refine ⟨algebraicClosure ℚ k, inferInstance, inferInstance, ?_, (algebraicClosure ℚ k).val.toRingHom,
    ⟨x, mem_algebraicClosure_iff.2 hx⟩, ⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl, rfl⟩
  convert algebraicClosure.isAlgebraic ℚ k

theorem Conj.mul (hx : Conj x P) (hy : Conj y P') (h : ∀ a b, P a → P' b → R (a * b)) : Conj (x * y) R := by
  obtain ⟨A, _, _, _, f, a, b, rfl, rfl⟩ := exists_algebraic hx.1 hy.1
  rw [← map_mul]
  rw [conj_map, conj_iff] at *
  exact fun e => by rw [map_mul]; exact h _ _ (hx e) (hy e)

theorem Conj.inv (hx : Conj x P) : Conj x⁻¹ fun c => P c⁻¹ := by
  obtain ⟨A, _, _, _, f, a, b, rfl, -⟩ := exists_algebraic hx.1 hx.1
  rw [← map_inv₀]
  rw [conj_map, conj_iff] at *
  exact fun e => by simpa using hx e

theorem conj_rat {q : ℚ} (h : P q) : Conj (q : k) P :=
  (conj_map (Rat.castHom k) (z := q)).2 (conj_iff.2 fun e => by simpa using h)

theorem Conj.exists (h : Conj z P) : ∃ c, P c :=
  (IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ z) (minpoly.degree_pos h.1.isIntegral).ne').imp h.2

theorem conj_of_root {Q : ℤ[X]} (h0 : Q ≠ 0) (hz : aeval z Q = 0) : Conj z fun c => aeval c Q = 0 := by
  have e : aeval z (Q.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
  refine ⟨⟨_, (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 h0, e⟩, fun c hc => ?_⟩
  have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z e) hc
  rwa [aeval_map_algebraMap] at this

theorem Conj.norm_eq (hr : 0 < r) (z0 : z ≠ 0) (h : Conj z (‖·‖ ≤ r)) (h' : Conj z⁻¹ (‖·‖ ≤ r⁻¹)) :
    Conj z (‖·‖ = r) := by
  obtain ⟨A, _, _, _, f, a, b, rfl, -⟩ := exists_algebraic h.1 h.1
  rw [← map_inv₀] at h'
  rw [conj_map, conj_iff] at *
  refine fun e => (h e).antisymm ?_
  have : 0 < ‖e a‖ := by simpa using z0
  exact (inv_le_inv₀ this hr).1 (by simpa using h' e)

theorem one_le_norm_root {Q : ℤ[X]} (hQ : Q.Monic) (h0 : Q.coeff 0 ≠ 0) (h : ∀ c : ℂ, aeval c Q = 0 → ‖c‖ ≤ 1)
    (hc : aeval c Q = 0) : 1 ≤ ‖c‖ := by
  have mem (c : ℂ) : c ∈ Q.aroots ℂ ↔ aeval c Q = 0 := by simp [hQ.ne_zero, - mem_roots', mem_aroots]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((mem c).2 hc)
  have e := congrArg (‖·‖) ((IsAlgClosed.splits (Q.map (algebraMap ℤ ℂ))).coeff_zero_eq_prod_roots_of_monic (hQ.map _))
  have le : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ (1 : ℝ)) t
    (fun a b ha hb => by simp only [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]) (by simp)
    fun a ha => h a ((mem a).1 (ht ▸ Multiset.mem_cons_of_mem ha))
  rw [← aroots_def, ht] at e
  simp only [coeff_map, eq_intCast, Complex.norm_intCast, Multiset.prod_cons, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] at e
  have : (1 : ℝ) ≤ |(Q.coeff 0 : ℝ)| := mod_cast Int.one_le_abs h0
  nlinarith [norm_nonneg c]

end Weights.Purity
