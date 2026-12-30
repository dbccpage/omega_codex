import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.DividedPowersEnvelope

set_option autoImplicit false

noncomputable section

open PadicHodge PadicHodge.G Finset
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

namespace Envelope

variable {p : ℕ} [Fact p.Prime]

theorem xi_pow_cancel (k : ℕ) (y : AinfP p) (h : algebraMap (Ainf p) _ (xi p) ^ k * y = 0) : y = 0 := by
  obtain ⟨n, r, e⟩ := ainfP_exists_p_pow_mul_eq_algebraMap y
  have : xi p ^ k * r = 0 := algebraMap_ainf_ainfP_injective (by rw [map_mul, map_pow, ← e, mul_left_comm, h, mul_zero, map_zero])
  rw [(mul_eq_zero.1 this).resolve_left (pow_ne_zero k xi_ne), map_zero] at e
  exact (isUnit_p_ainfP.pow n).mul_right_eq_zero.1 e

theorem gamma_val (n : ℕ) : (n ! : AinfP p) * (gamma p n).val = algebraMap _ _ (xi p) ^ n :=
  congrArg Subtype.val (gamma_spec (p := p) n)

theorem dvd_gamma (n : ℕ) : algebraMap (Ainf p) (AinfP p) (xi p) ^ n ∣ (gamma p n).val :=
  (isUnit_factorial n).dvd_mul_left.1 (gamma_val (p := p) n).symm.dvd

theorem xi_gamma (n : ℕ) : xi p • gamma p n = ((n + 1 : ℕ) : Ainf p) • gamma p (n + 1) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← gamma_one, gamma_mul, Nat.choose_one_right, add_comm, map_natCast]

theorem relations {M : Type} [AddCommGroup M] [Module (Ainf p) M] (d : ℕ → M)
    (hd : ∀ n, xi p • d n = ((n + 1 : ℕ) : Ainf p) • d (n + 1)) (m : ℕ) : ∀ (k : ℕ) (c : Ainf p) (a : ℕ → Ainf p),
    c • gamma p k + ∑ i ∈ range m, a i • gamma p (k + (i + 1)) = 0 → c • d k + ∑ i ∈ range m, a i • d (k + (i + 1)) = 0 := by
  induction m with
  | zero =>
    intro k c a h
    rw [sum_range_zero, add_zero] at h ⊢
    have e : algebraMap (Ainf p) (AinfP p) c * (gamma p k).val = 0 := by
      rw [Algebra.smul_def] at h
      exact congrArg Subtype.val h
    have : algebraMap (Ainf p) (AinfP p) c = 0 := xi_pow_cancel k _ (by rw [← gamma_val]; linear_combination (k ! : AinfP p) * e)
    rw [algebraMap_ainf_ainfP_injective (this.trans (map_zero _).symm), zero_smul]
  | succ m ih =>
    intro k c a h
    obtain ⟨w, hw⟩ : algebraMap (Ainf p) (AinfP p) (xi p) ^ (k + 1) ∣
        (Acris0 p).val (∑ i ∈ range (m + 1), a i • gamma p (k + (i + 1))) := by
      rw [map_sum]
      refine dvd_sum fun i _ => ?_
      rw [map_smul, Algebra.smul_def]
      exact ((pow_dvd_pow _ (by omega)).trans (dvd_gamma _)).mul_left _
    have e := congrArg (Acris0 p).val h
    rw [map_add, hw, map_smul, Algebra.smul_def, map_zero] at e
    have e' : algebraMap (Ainf p) (AinfP p) c + algebraMap _ _ (xi p) * (k ! * w) = 0 := xi_pow_cancel k _ (by
      have := gamma_val (p := p) k
      change _ * (gamma p k).val + _ = _ at e
      linear_combination (k ! : AinfP p) * e - algebraMap (Ainf p) (AinfP p) c * this)
    have e'' := congrArg (thP p) e'
    rw [map_add, map_mul, thetaAinfP_algebraMap, thetaAinfP_algebraMap, θ_xi, map_zero] at e''
    obtain ⟨b, rfl⟩ := (xi_dvd c).2 (Subtype.ext (by simpa using e''))
    have key : ∀ {N : Type} [AddCommGroup N] [Module (Ainf p) N] (g : ℕ → N),
        (∀ n, xi p • g n = ((n + 1 : ℕ) : Ainf p) • g (n + 1)) →
        (xi p * b) • g k + ∑ i ∈ range (m + 1), a i • g (k + (i + 1)) =
          (b * (k + 1 : ℕ) + a 0) • g (k + 1) + ∑ i ∈ range m, a (i + 1) • g (k + 1 + (i + 1)) := by
      intro N _ _ g hg
      rw [sum_range_succ', mul_comm, mul_smul, hg, add_smul, mul_smul, add_assoc, zero_add, add_comm (a 0 • _)]
      congr 2
      exact sum_congr rfl fun i _ => by rw [show k + (i + 1 + 1) = k + 1 + (i + 1) by omega]
    rw [key _ xi_gamma] at h
    rw [key _ hd]
    exact ih _ _ (fun i => a (i + 1)) h

theorem exists_linear {M : Type} [AddCommGroup M] [Module (Ainf p) M] (d : ℕ → M)
    (hd : ∀ n, xi p • d n = ((n + 1 : ℕ) : Ainf p) • d (n + 1)) : ∃ F : Acris0 p →ₗ[Ainf p] M, ∀ n, F (gamma p n) = d n := by
  let T := Finsupp.linearCombination (Ainf p) (gamma p)
  let U := Finsupp.linearCombination (Ainf p) d
  have hT : Function.Surjective T := fun s => exists_sum_gamma s
  have le : LinearMap.ker T ≤ LinearMap.ker U := by
    intro c hc
    obtain ⟨m, hm⟩ := c.support.exists_nat_subset_range
    have hm' : c.support ⊆ range (m + 1) := hm.trans (range_mono m.le_succ)
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hm' _ (by simp),
      sum_range_succ', add_comm] at hc ⊢
    simpa only [zero_add] using relations d hd m 0 (c 0) (fun i => c (i + 1)) (by simpa only [zero_add] using hc)
  refine ⟨((LinearMap.ker T).liftQ U le).comp (T.quotKerEquivOfSurjective hT).symm.toLinearMap, fun n => ?_⟩
  have : (T.quotKerEquivOfSurjective hT).symm (gamma p n) = Submodule.Quotient.mk (Finsupp.single n 1) := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = T _
    simp [T]
  simp [this, U]

end Envelope

open Envelope EnvelopeA

theorem envelope (p : ℕ) [Fact p.Prime] : Envelope p := by
  obtain ⟨γ⟩ := nonempty_dividedPowers (p := p)
  have hξ : algebraMap _ _ (xi p) ∈ RingHom.ker (thetaEnv p) := thetaEnv_xi
  have hγ : ∀ n, γ.dpow n (algebraMap _ _ (xi p)) = gamma p n := fun n =>
    fac_cancel ((γ.factorial_mul_dpow_eq_pow hξ).trans (gamma_spec n).symm)
  refine ⟨γ, fun R _ I δ f hf => ?_⟩
  have hx : f (xi p) ∈ I := hf _ θ_xi
  let _ := f.toAlgebra
  obtain ⟨L, hL⟩ := exists_linear (p := p) (fun n => δ.dpow n (f (xi p))) fun n => by
    have := δ.mul_dpow (m := 1) (n := n) hx
    rw [δ.dpow_one hx, Nat.choose_one_right, add_comm] at this
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast]
    exact this
  have hl : ∀ a s, L (algebraMap _ _ a * s) = f a * L s := fun a s => by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]; rfl
  have h1 : L 1 = 1 := by rw [← gamma_zero, hL, δ.dpow_zero hx]
  have hm : ∀ x y, L (x * y) = L x * L y := by
    refine gamma_induction (fun a m => gamma_induction (fun b n => ?_) ?_) ?_
    · rw [mul_mul_mul_comm, gamma_mul, ← map_mul, hl, hl, hl, ← nsmul_eq_mul, map_nsmul, hL, hL, hL, mul_mul_mul_comm,
        δ.mul_dpow hx, map_mul, nsmul_eq_mul]
    · intro x y hx hy
      rw [mul_add, map_add, map_add, hx, hy, mul_add]
    · intro x y hx hy z
      rw [add_mul, map_add, map_add, hx, hy, add_mul]
  let F : Acris0 p →+* R := (AlgHom.ofLinearMap L h1 hm).toRingHom
  have hF : ∀ n, F (gamma p n) = δ.dpow n (f (xi p)) := hL
  have ha : ∀ a, F (algebraMap _ _ a) = f a := (AlgHom.ofLinearMap L h1 hm).commutes
  refine ⟨F, ⟨DividedPowers.IsDPMorphism.on_span γ δ ker_thetaEnv ?_ ?_, ha⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [hF]
    exact δ.dpow_mem n.succ_ne_zero hx
  · rintro m _ ⟨n, rfl⟩
    beta_reduce
    rw [hF, ← hγ, γ.dpow_comp n.succ_ne_zero hξ, δ.dpow_comp n.succ_ne_zero hx, hγ, map_mul, map_natCast, hF]
  · rintro G ⟨hG, hGa⟩
    refine RingHom.ext (gamma_induction (fun a n => ?_) fun x y hx hy => by rw [map_add, map_add, hx, hy])
    rw [map_mul, map_mul, ha, hGa, hF, ← hγ, hG.map_dpow hξ, hGa]

end MainClauses.ArithmeticGeometry.Ring
