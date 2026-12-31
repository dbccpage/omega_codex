import Gln.Reciprocity.FontaineMazur.WittVectors.IdealsOverAlgebraicClosure
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Character.Lattice.AdicCompletion
import Gln.Reciprocity.FontaineMazur.Local.Level
import Gln.ForMathlib.NumberField.Prime.Weight

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

open FontaineMazurTheory.Character

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {E : Type} [Field E] [NumberField E] (j : E →+* PadicAlgCl ℓ)

theorem ord_pos_of_norm_lt {z : E} (ne : z ≠ 0) (lt : ‖j z‖ < 1) : 0 < (Adic.prime j).ord z := by
  obtain ⟨a, b, hb, eq⟩ := Adic.exists_fraction lt.le
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have a0 : a ≠ 0 := by rintro rfl; simp [ne, b0] at eq
  have h1 := ((Adic.prime j).one_le_ord_algebraMap_iff (K := E) a0).2 (Adic.mem_prime.2 (by
    grw [← eq, map_mul, norm_mul, Adic.norm_integer_le j b, mul_one]; exact lt))
  have h2 := mt ((Adic.prime j).one_le_ord_algebraMap_iff (K := E) b0).1 hb
  simp only [← RingOfIntegers.coe_eq_algebraMap, ← eq, (Adic.prime j).ord_mul ne (RingOfIntegers.coe_ne_zero_iff.2 b0)] at h1 h2
  omega

theorem ord_ell_pos : (0 : ℝ) < (Adic.prime j).ord (ℓ : E) :=
  Int.cast_pos.2 (ord_pos_of_norm_lt j (Nat.cast_ne_zero.2 hℓ.out.ne_zero) (by simpa using Adic.norm_prime_lt ℓ))

theorem norm_eq_rpow {z : E} (ne : z ≠ 0) : ‖j z‖ = (ℓ : ℝ) ^ (-((Adic.prime j).ord z / (Adic.prime j).ord (ℓ : E) : ℝ)) := by
  have l0 : (ℓ : E) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  have l1 := one_lt_ell (ℓ := ℓ)
  have pos : 0 < ‖j z‖ := by simpa
  have zpow (x : E) (n : ℤ) : (Adic.prime j).ord (x ^ n) = n * (Adic.prime j).ord x := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
  have key (n : ℤ) : 0 ≤ n * ((Adic.prime j).ord (ℓ : E) * Real.log ‖j z‖ + (Adic.prime j).ord z * Real.log ℓ) := by
    have := Real.log_nonneg (not_lt.1 (mt (ord_pos_of_norm_lt j (mul_ne_zero (zpow_ne_zero (n * (Adic.prime j).ord (ℓ : E)) ne)
      (zpow_ne_zero (-n * (Adic.prime j).ord z) l0))) (by
        rw [HeightOneSpectrum.ord_mul _ (zpow_ne_zero _ ne) (zpow_ne_zero _ l0), zpow, zpow]
        linarith)))
    rw [map_mul, map_zpow₀, map_zpow₀, map_natCast, norm_mul, norm_zpow, norm_zpow, norm_ell, Real.log_mul (by positivity) (by positivity)] at this
    simp at this
    linarith
  have := ord_ell_pos j
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_log pos, Real.exp_eq_exp]
  field_simp
  have h1 := key 1
  have h2 := key (-1)
  push_cast at h1 h2
  linarith

theorem ringOfIntegersToZbar_mem_ball {a : 𝓞 E} (ne : a ≠ 0) {κ : ℝ} :
    ringOfIntegersToZbar j a ∈ ball ℓ κ ↔ κ * (Adic.prime j).ord (ℓ : E) ≤ (Adic.prime j).ord (a : E) := by
  rw [mem_ball, coe_ringOfIntegersToZbar, norm_eq_rpow j (RingOfIntegers.coe_ne_zero_iff.2 ne), Real.rpow_le_rpow_left_iff one_lt_ell, neg_le_neg_iff,
    le_div_iff₀ (ord_ell_pos j)]

variable {j} in
open Polynomial in
theorem exists_galois_comp {j' : E →+* PadicAlgCl ℓ} (eq : Adic.prime j = Adic.prime j') : ∃ g : PeriodRingTheory.GalK ℚ_[ℓ], ∀ z, g (j z) = j' z := by
  have same (z) : ‖j z‖ = ‖j' z‖ := by
    obtain rfl | ne := eq_or_ne z 0
    · simp
    rw [norm_eq_rpow j ne, norm_eq_rpow j' ne, eq]
  let B := Field.powerBasisOfFiniteOfSeparable ℚ E
  have norms (f : ℚ_[ℓ][X]) : ‖aeval (j B.gen) f‖ = ‖aeval (j' B.gen) f‖ := by
    simp only [aeval_eq_sum_range]
    generalize f.coeff = c
    refine (DenseRange.piMap fun _ : ℕ => Padic.denseRange_ratCast ℓ).induction_on c (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
    simpa [Algebra.smul_def] using same (∑ i ∈ .range (f.natDegree + 1), c i * B.gen ^ i)
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[ℓ]) (x := j' B.gen) (Algebra.IsAlgebraic.isAlgebraic (j B.gen))
    (by rw [← norm_eq_zero, ← norms]; simp)
  exact ⟨g, AlgHom.congr_fun (B.algHom_ext (f := (RingHom.comp (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ) j).toRatAlgHom) (g := j'.toRatAlgHom) hg)⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ)

variable (E) in
def turned [Algebra E Ω] (γ : Gal(Ω/ℚ)) : E →+* PadicAlgCl ℓ := e.comp ((γ : Ω →+* Ω).comp (algebraMap E Ω))

open scoped Pointwise in
theorem exists_prime_turned [Algebra E Ω] [IsGalois ℚ E] {𝔓 : HeightOneSpectrum (𝓞 E)} (mem : (ℓ : 𝓞 E) ∈ 𝔓.asIdeal) :
    ∃ γ, Adic.prime (turned E e γ) = 𝔓 := by
  have under {𝔓 : HeightOneSpectrum (𝓞 E)} (mem : (ℓ : 𝓞 E) ∈ 𝔓.asIdeal) : .span {(ℓ : ℤ)} = 𝔓.asIdeal.under ℤ :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' (by simpa [Ideal.span_singleton_le_iff_mem] using mem)
  obtain ⟨τ, eq⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 E) Gal(E/ℚ) _ _ ((under mem).symm.trans
    (under (𝔓 := Adic.prime (turned E e 1)) (Adic.mem_prime.2 (by simpa using Adic.norm_prime_lt ℓ))))
  refine ⟨τ.liftNormal Ω, HeightOneSpectrum.ext (Ideal.ext fun a => ?_)⟩
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := τ) (S := 𝔓.asIdeal), ← eq, Adic.mem_prime, Adic.mem_prime]
  exact (congrArg (‖e ·‖ < 1) (τ.liftNormal_commutes Ω a)).to_iff

theorem mem_range_integers {N : Level Ω} {a : 𝓞 Ω} : (∃ b : 𝓞 N.Fixed, algebraMap _ _ b = a) ↔ ∀ γ ∈ N, γ • a = a := by
  refine ⟨fun ⟨b, eq⟩ γ hγ => eq ▸ RingOfIntegers.ext (N.mem_range.1 ⟨b, rfl⟩ γ hγ), fun h => ?_⟩
  obtain ⟨b, hb⟩ := (N.mem_range (x := a)).2 fun γ hγ => congrArg RingOfIntegers.val (h γ hγ)
  exact ⟨⟨b, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap N.Fixed Ω).injective).1 (hb ▸ a.isIntegral_coe)⟩, RingOfIntegers.ext hb⟩

theorem smul_fixed {N : Level Ω} {a : 𝓞 Ω} (h : ∀ ν ∈ N, ν • a = a) (γ : Gal(Ω/ℚ)) : ∀ ν ∈ N, ν • γ • a = γ • a := fun ν hν => by
  simpa [mul_smul] using congrArg (γ • ·) (h _ (N.isNormal'.conj_mem' ν hν γ))

theorem exists_interpolation {ι : Type} (N : Level Ω) (t : Gal(Ω/ℚ) → ι → 𝓞 Ω) (fixed : ∀ γ i, ∀ ν ∈ N, ν • t γ i = t γ i)
    (level : ∀ γ, ∀ ν ∈ N, t (γ * ν) = t γ) : ∃ x : ι → 𝓞 Ω, (∀ i, ∀ ν ∈ N, ν • x i = x i) ∧
      ∀ γ, ∃ g, ∀ i, ringOfIntegersToZbar e ((Periods.restrict e g * γ) • x i - t (Periods.restrict e g * γ) i) ∈ ball ℓ 1 := by
  let P (γ) := Adic.prime (turned N.Fixed e γ)
  choose y hy using fun γ i => mem_range_integers.2 (smul_fixed (fixed γ i) γ⁻¹)
  choose x hx using fun i => IsDedekindDomain.exists_forall_sub_mem_ideal (s := primeSupport (ℓ : 𝓞 N.Fixed)) (·.asIdeal)
    (fun 𝔭 => (𝔭.ord (ℓ : N.Fixed)).toNat) (fun 𝔭 _ => 𝔭.prime) (fun _ _ _ _ => mt HeightOneSpectrum.ext) fun 𝔭 => y (P.invFun 𝔭) i
  refine ⟨fun i => algebraMap _ _ (x i), fun i => mem_range_integers.1 ⟨_, rfl⟩, fun γ => ?_⟩
  have eq : P (P.invFun (P γ)) = P γ := Function.invFun_eq ⟨γ, rfl⟩
  replace hx (i) := hx i (P γ) (mem_primeSupport.2 (Int.cast_pos.1 (ord_ell_pos _)).ne')
  dsimp only at hx
  generalize P.invFun (P γ) = γ₀ at eq hx
  obtain ⟨g, hg⟩ := exists_galois_comp eq.symm
  obtain ⟨ν, hν⟩ := mul_left_surjective γ₀ (Periods.restrict e g * γ)
  have mem : ν ∈ N := N.res_eq_one.1 <| restrict_eq_one_iff.2 fun z => γ₀.injective <| e.injective <|
    (congrArg (fun τ : Gal(Ω/ℚ) => e (τ (algebraMap _ Ω z))) hν).trans ((Periods.restrict_apply ..).trans (hg z))
  refine ⟨g, fun i => ?_⟩
  simp only [← hν]
  rw [level _ _ mem, mul_smul, mem_range_integers.1 ⟨_, rfl⟩ ν mem, ← smul_inv_smul γ₀ (t γ₀ i), ← hy, ← smul_sub, ← map_sub]
  obtain zero | ne := eq_or_ne (x i - y γ₀ i) 0
  · simp [zero]
  refine (ringOfIntegersToZbar_mem_ball (turned N.Fixed e γ₀) ne).2 ?_
  rw [one_mul, Int.cast_le]
  exact (Int.self_le_toNat _).trans (((P γ₀).natCast_le_ord_algebraMap_iff (n := ((P γ₀).ord (ℓ : N.Fixed)).toNat) ne).2 (eq ▸ hx i))

end FontaineMazurTheory.Witt
