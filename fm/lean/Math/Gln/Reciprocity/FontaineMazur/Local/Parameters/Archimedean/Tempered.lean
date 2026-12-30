import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.GammaFactors
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.GaussianCharacter
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilKernel
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Product
import Gln.Reciprocity.FontaineMazur.Local.Parameters.TraceHypotheses

open Filter FontaineMazurTheory.Character FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Local.Parameters

open Arch

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
  {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P Q R : Parameter 𝔔} {bad bad' : Finset ℕ} {w w' : ℕ}
  {τ τ' Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem Arch.trace_pow {R : Type} [CommRing R] (f : R →+* ℂ) {A : Matrix (Fin 2) (Fin 2) R} {α β : ℂ} (sum : f A.trace = α + β)
    (prod : f A.det = α * β) (j : ℕ) : f (A ^ j).trace = α ^ j + β ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [map_ofNat]
  | one => simpa
  | more j a b =>
    rw [pow_add, sq, Tate.mul_self_eq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, map_sub, map_mul, a, b, sum, prod]
    ring

variable (σ) in
theorem Arch.IsGaussian.exists_belongs (h : IsGaussian bad Ψ) (sys : IsSystem 𝒮) :
    ∃ P, Belongs σ 𝒮 1 (ind (gaussian Ω) Ψ) P ∧ P.real = {(.induced 1, 0)} := by
  obtain ⟨W, ρ, Δ, curve, eq⟩ := h.curve
  obtain ⟨P, mem, real, traces, -⟩ := sys.curves W Δ
  obtain ⟨bad, ar, values⟩ := curve.exists_bad
  refine ⟨P, ⟨AddSubmonoid.subset_closure mem, ?_⟩, real⟩
  filter_upwards [traces, Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually bad.eventually_cofinite_notMem]
    with p ⟨α, β, prod, sum, e⟩ good j φ deg
  obtain ⟨F, one⟩ := (𝔔 p).exists_degree 1
  have values := values (one.isGoodFrobenius good)
  have same := ar.unramified _ (((one.pow j).inv_mul (j := 0) (ψ := φ) (by simpa using deg)).mem_inertiaOutside good) (F.val ^ j)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_inv_cancel_left, map_pow] at same
  simp only [e j φ deg, eq, same, mul_one]
  rw [← Arch.trace_pow (σ.comp (algebraMap ℤ_[ℓ] _)) (A := ρ F) (by simp [values.1, sum]) (by simp [values.2, prod])]; rfl

theorem IsSystem.gamma_mul (sys : IsSystem 𝒮) (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w' τ' Q)
    (c : Belongs σ 𝒮 (w + w') (τ * τ') R) (tempered : Tempered Q.real) : gammaOf R.real = gammaOf (tensorOf P.real Q.real) := by
  refine (sys.sameFactors_tensor a b c).gamma_eq (sys.exists_equation c.mem).choose_spec
    (sys.exists_equation_tensor a.mem b.mem).choose_spec (sys.isBounded c.mem) ((sys.isBounded a.mem).tensor (sys.isBounded b.mem))
    fun μ m => (Multiset.mem_add.1 m).elim (lt_re_of_mem (sys.isBounded c.mem).shift_real) (lt_re_of_mem fun x hx => ?_)
  obtain ⟨y, hy, z, hz, A, -, rfl⟩ := mem_tensorOf.1 hx
  simpa only [Complex.add_re, tempered z hz, add_zero] using (sys.isBounded a.mem).shift_real y hy

theorem IsSystem.classOf_mul (sys : IsSystem 𝒮) (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w' τ' Q)
    (c : Belongs σ 𝒮 (w + w') (τ * τ') R) (hP : Tempered P.real) (hQ : Tempered Q.real) :
    Tempered R.real ∧ classOf R.real = classOf P.real * classOf Q.real :=
  have eq := sys.gamma_mul a b c hQ
  have hR := (hP.tensor hQ).of_gamma (sys.isBounded c.mem).shift_real eq
  ⟨hR, (hR.classOf_eq (hP.tensor hQ) eq).trans (classOf_tensor ..)⟩

theorem Arch.gammaOf_eq {R S : Rep} (h : classOf R = classOf S) : gammaOf R = gammaOf S :=
  eq_of_expSum fun u _ => by rw [← term_classOf, h, term_classOf]

@[simp] theorem Arch.classOf_curvePower (n : ℕ) : classOf (curvePower n) = classOf {(.induced 1, 0)} ^ n := by
  induction n with
  | zero => simp [curvePower]; rfl
  | succ n ih => rw [curvePower, classOf_tensor, ih, pow_succ]

theorem IsComplete.tempered (sys : IsComplete σ 𝒮) (hΨ : IsGaussian bad' Ψ) (ar : IsArithmetic bad ⊤ w τ)
    (b : Belongs σ 𝒮 w τ P) : Tempered P.real := by
  obtain ⟨E, bE, real⟩ := hΨ.exists_belongs σ sys.toIsSystem
  have tE : Tempered E.real := real ▸ tempered_singleton _
  have aE := hΨ.toIsArithmetic.induce.mono (Finset.subset_union_right (s₁ := bad))
  have powers (n : ℕ) : ∃ w τ Q, IsArithmetic (bad ∪ bad') ⊤ w τ ∧ Belongs σ 𝒮 w τ Q ∧ Tempered Q.real ∧
      classOf Q.real = classOf E.real ^ (n + 1) := by
    induction n with
    | zero => exact ⟨_, _, E, aE, bE, tE, (pow_one _).symm⟩
    | succ n ih =>
      obtain ⟨w, τ, Q, aQ, bQ, tQ, e⟩ := ih
      obtain ⟨R, bR⟩ := sys.exists_belongs (aQ.mul aE)
      exact ⟨_, _, R, aQ.mul aE, bR, by rw [pow_succ, ← e]; exact sys.classOf_mul bQ bE bR tQ tE⟩
  have nonneg a (m : a ∈ P.real) : 0 ≤ a.2.re := by
    obtain ⟨_ | n, mem⟩ := exists_shift_mem m
    · rw [gammaOf_eq (S := P.real) (by rw [classOf_tensor, classOf_curvePower, pow_zero, mul_one])] at mem
      exact sys.re_gamma_nonneg ar b _ mem
    obtain ⟨w', τ', Q, aQ, bQ, tQ, e⟩ := powers n
    have aR := (ar.mono Finset.subset_union_left).mul aQ
    obtain ⟨R, bR⟩ := sys.exists_belongs aR
    rw [gammaOf_eq (S := tensorOf P.real Q.real) (by rw [classOf_tensor, classOf_tensor, classOf_curvePower, e, real]),
      ← sys.gamma_mul b bQ bR tQ] at mem
    exact sys.re_gamma_nonneg aR bR _ mem
  intro a m
  have := Multiset.mem_map_of_mem (fun a : RealType × ℂ => (a.1, -(starRingEnd ℂ) a.2)) m
  rw [(sys.isBounded b.mem).mirror_real] at this
  exact le_antisymm (by simpa using nonneg _ this) (nonneg a m)

end FontaineMazurTheory.Local.Parameters
