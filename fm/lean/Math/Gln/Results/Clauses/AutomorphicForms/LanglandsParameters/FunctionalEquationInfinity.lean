import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonSteps

set_option autoImplicit false

open NumberField Filter Matrix Complex RamanujanSelberg
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric OverField IsCompletion WeilReal HasShifts phase logNorm)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

namespace Infinity
variable {L : Langlands} {D : Datum} {θ : L.Z ≃ₜ* D.Z} {K : Type} [Field K] [NumberField K] {n : ℕ} {ρ : D.Z → Mat n} {P : Isobaric K}

omit [NumberField K] in
theorem mem_sub_iff (h : Identifies L D θ) (ε : K →+* Qb) (z : L.Z) : z ∈ L.sub ε ↔ D.H ε (θ z) := by
  simp only [Langlands.sub, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, Datum.H, h.gal]
  rfl

theorem trace_conj (h : Identifies L D θ) {ε : K →+* Qb} (b : L.Bijection ε) (d : IsDual θ ε ρ P) (x : D.Z) (z : L.Z) (m : D.H ε (x⁻¹ * θ z * x)) :
    (ρ (x⁻¹ * θ z * x)).trace = conj (L.χ ((D.gal x : Qb →+* Qb).comp ε) P z) := by
  obtain ⟨y, rfl⟩ := θ.surjective x
  have e : θ (y⁻¹ * z * y) = (θ y)⁻¹ * θ z * θ y := by simp
  have k := b.move P y (y⁻¹ * z * y)
  rw [show y * (y⁻¹ * z * y) * y⁻¹ = z by group] at k
  rw [← e] at m ⊢
  rw [d _ ((mem_sub_iff h ε _).2 m), h.gal, k]

theorem shifts_off {χ : WeilReal → ℂ} {μ : Multiset ℂ} (h : HasShifts χ μ) (w : WeilReal) (t : ℝ) (p : phase w = 0) (l : logNorm w = 2 * t) :
    conj (χ w) = (μ.map fun y => exp ((Real.pi * y.re + 2 * t * y.im : ℝ) * I)).sum := by
  induction h with
  | zero => simp
  | add _ _ a b => simp only [Pi.add_apply, map_add, a, b, Multiset.map_add, Multiset.sum_add]
  | even β =>
    simp only [Multiset.map_singleton, Multiset.sum_singleton, l, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
    ring
  | odd β =>
    simp only [Multiset.map_singleton, Multiset.sum_singleton, l, p, ite_true, map_mul, ← Complex.exp_conj, map_neg, map_one]
    rw [← exp_pi_mul_I, ← exp_add]
    congr 1
    simp [map_ofNat]
    ring
  | @induced β k hk =>
    have a : ((k : ℂ) / 2 - β * I).re = k / 2 := by simp
    have a' : ((k : ℂ) / 2 - β * I).im = -β := by simp
    have b : ((k : ℂ) / 2 + 1 - β * I).re = k / 2 + 1 := by simp
    have b' : ((k : ℂ) / 2 + 1 - β * I).im = -β := by simp
    have c : ((Real.pi * ((k : ℝ) / 2 + 1) + 2 * t * -β : ℝ) : ℂ) * I = ((Real.pi * ((k : ℝ) / 2) + 2 * t * -β : ℝ) : ℂ) * I + Real.pi * I := by
      push_cast
      ring
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, a, a', b, b', c, exp_add,
      exp_pi_mul_I, p, zero_pow hk.ne']
    simp

theorem level_pos (P : Isobaric K) : 0 < P.level := by
  refine mul_pos (pow_pos (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))) _) (finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun v => pow_pos ?_ _)
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))

theorem completes {μ T Λ} (c : IsCompletion P μ T Λ) : ∃ η, Completes (fun v s => eulerFactorPolynomial (P.roots v) (qs v s)) μ T P.level η Λ := by
  obtain ⟨k, -, e⟩ := c.equation
  generalize I ^ (k - P.rank * InfinitePlace.nrComplexPlaces K) * (∏ᶠ v, P.rootNumber v) = η at e
  refine ⟨η, c.shifts.2, level_pos P, ?_, c.entire.1, e, c.euler⟩
  have z : ‖Λ 0‖ ≠ 0 := fun z => by simpa using c.zeros 0 (norm_eq_zero.1 z)
  have a : ‖Λ 0‖ = ‖η‖ * ‖Λ 1‖ := by simpa using congrArg norm (e 0)
  have b : ‖Λ 1‖ = ‖η‖ * ‖Λ 0‖ := by simpa using congrArg norm (e 1)
  have s : ‖η‖ ^ 2 = 1 := mul_right_cancel₀ z (by rw [sq, mul_assoc, ← b, ← a, one_mul])
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 s

theorem signs (W : WeilFacts D) (h : Identifies L D θ) {ε : K →+* Qb} (b : ∀ ε : K →+* Qb, L.Bijection ε) (d : IsDual θ ε ρ P) {μ : Multiset ℂ}
    (s : HasShifts (fun w => ∑ ε : K →+* Qb, L.χ ε P (L.inf w)) μ) : D.Signs ε ρ μ := by
  intro r x hx all u t ht
  obtain ⟨j, hj, ej⟩ := h.j
  obtain ⟨w, hw, ew⟩ := h.inf u
  have e : θ (L.inf (j * w)) = D.j * D.ι u := by rw [map_mul, map_mul, ej, ew]
  have v : (j * w).1.val = j.1.val * w.1.val := rfl
  have p : phase (j * w) = 0 := by simp [phase, hj, hw]
  have l : logNorm (j * w) = 2 * t := by
    have : ‖(j * w).1.val‖ ^ 2 = ‖(u : ℂ)‖ ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, v, hj, hw, Complex.sq_norm, Complex.normSq_apply]
      simp [Quaternion.normSq_def']
      ring
    rw [logNorm, this, ht, Real.log_pow, Real.log_exp]
    norm_num
  have cmp : ∀ y z : D.Z, D.H ε (y⁻¹ * z) ↔ (D.gal y : Qb →+* Qb).comp ε = (D.gal z : Qb →+* Qb).comp ε := fun y z =>
    (W.embEq K ε y z).trans (RingHom.cancel_left (g := D.e) (f₁ := (D.gal y : Qb →+* Qb).comp ε) (f₂ := (D.gal z : Qb →+* Qb).comp ε) D.e.injective)
  have drop : ∀ y : D.Z, D.H ε (y⁻¹ * (D.j * D.ι u) * y) ↔ D.H ε (y⁻¹ * D.j * y) := fun y => by simp only [Datum.H, map_mul, D.ι_gal, mul_one]
  rw [← shifts_off s _ t p l, map_sum]
  refine Fintype.sum_of_injective (fun i => (D.gal (x i) : Qb →+* Qb).comp ε) (fun i i' m => ?_) _ _ (fun ε' m => ?_) fun i => ?_
  · exact (all _ (hx i')).unique ((cmp _ _).2 m) ((cmp _ _).2 rfl)
  · obtain ⟨y, hy⟩ := W.embAll K ε (D.e.comp ε')
    obtain rfl : (D.gal y : Qb →+* Qb).comp ε = ε' := (RingHom.cancel_left (g := D.e) D.e.injective).1 hy
    rw [(b _).off P _ fun k => ?_, map_zero]
    rw [mem_sub_iff h, e] at k
    have k' : D.H ε (y⁻¹ * (D.j * D.ι u * y)) := (cmp _ _).2 (RingHom.ext fun a => by rw [map_mul]; exact (k a).symm)
    rw [← mul_assoc] at k'
    obtain ⟨i, hi, -⟩ := all y ((drop y).1 k')
    exact m ⟨i, (cmp _ _).1 hi⟩
  · have := trace_conj h (b ε) d (x i) (L.inf (j * w)) (by rw [e]; exact (drop _).2 (hx i))
    rwa [e] at this

theorem rank_eq {ε : K →+* Qb} (b : L.Bijection ε) (r : D.IsRep ε ρ) (d : IsDual θ ε ρ P) : n = P.rank := by
  obtain ⟨σ, hσ⟩ := b.parameter P
  have a := d 1 (one_mem _)
  have c : L.χ ε P 1 = (σ 1).val.trace := hσ 1
  rw [map_one, r.one, c, map_one] at a
  simpa using a
end Infinity

open Infinity in
theorem s_infinity : St_infinity := by
  intro W R L D θ h K _ _ ε laws o n ρ P r d
  refine ⟨fun x u ζ hu => ?_, ?_, fun one ex => ?_⟩
  · obtain ⟨w, hw, ew⟩ := h.inf u
    have a := trace_conj h (laws.bijection ε) d x (L.inf w) (fun a => by simp [ew, D.ι_gal])
    rw [ew, (laws.infinite P).exponents _ w (conj ζ) (by rw [hw, hu, Complex.exp_conj]), ← h.complex] at a
    rw [a, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
    simp [← Complex.exp_conj]
  · obtain ⟨μ, T, Λ, c, s⟩ := (laws.infinite P).gamma
    obtain ⟨η, hη⟩ := completes c
    exact ⟨μ, T, _, η, Λ, signs (W D) h laws.bijection d s, hη, c.zeros⟩
  · have k := rank_eq (laws.bijection ε) r d
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 one
    have k' : n = π.n := by simpa [Isobaric.rank] using k
    obtain ⟨a, ha⟩ := o.artinType π fun τ => by simpa [Isobaric.exponents, k'] using ex τ
    obtain ⟨e, he⟩ : ∃ e : a.N →+* Qb, e.comp (algebraMap K a.N) = ε := by
      let := ε.toAlgebra
      exact ⟨(IsAlgClosed.lift : a.N →ₐ[K] Qb).toRingHom, RingHom.ext (IsAlgClosed.lift : a.N →ₐ[K] Qb).commutes⟩
    classical
    refine ⟨Finset.univ.image fun i => e (Module.finBasis ℚ a.N i), fun g hg hA => (R D K ε).ker n ρ g r hg ?_⟩
    obtain ⟨z, rfl⟩ := θ.surjective g
    have fix : e.toRatAlgHom.toLinearMap = ((L.gal z : Qb →+* Qb).comp e).toRatAlgHom.toLinearMap :=
      (Module.finBasis ℚ a.N).ext fun i => (h.gal z ▸ hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
    have t := laws.transfers.artin a e {π} z 1 ha fun y => LinearMap.congr_fun fix y
    rw [he, map_one] at t
    rw [d z ((mem_sub_iff h ε z).2 hg), t, k, ha.rank]
    simp

end MainClauses.ArithmeticGeometry.Param
