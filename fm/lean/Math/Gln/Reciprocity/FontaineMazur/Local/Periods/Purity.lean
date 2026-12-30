import Gln.Reciprocity.FontaineMazur.Local.Periods.FrobeniusBound
import Gln.Reciprocity.FontaineMazur.Local.Periods.Module
import Gln.Reciprocity.FontaineMazur.Local.Periods.Statement

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois
open scoped Kronecker

namespace FontaineMazurTheory.Local.Periods

open Range (chi polynomialGaloisAction polynomialGaloisAction_C derivative_polynomialGaloisAction₂)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {e : Ω →+* PadicAlgCl ℓ}
  {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup Gal(Ω/ℚ)} {ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} {w M M' : ℕ}

local notation "𝕜" => PadicAlgCl ℓ

def Constants.calculus (k : Constants ℓ) : Calculus ℚ_[ℓ] k.K (Bmax ℓ)[X] where
  c := k.c
  φ := frX ℓ k.degree
  d := (derivative (R := Bmax ℓ)).restrictScalars ℚ_[ℓ]
  leibniz _ _ := derivative_mul
  φ_c x := by rw [k.c_apply, polynomialFrobenius_C₂, k.fr_eq]
  d_c _ := derivative_C

variable {k : Constants ℓ} {A A' : Matrix n n (Bmax ℓ)[X]} {Φ N : Matrix n n k.K} (ι : k.K →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
  {v : n → PadicAlgCl ℓ} {α : PadicAlgCl ℓ}

theorem C_twoPiI_pow_ne_zero (M : ℕ) : C (twoPiI ℓ ^ M) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ (twoPiI_ne_zero (ℓ := ℓ)))

theorem IsPeriodMatrix.exists_isModule (h : IsDeRhamRep H ρ) (hA : IsPeriodMatrix e ρ M A)
    (hA' : IsPeriodMatrix e (twistedDual w ρ) M' A') : ∃ (k : Constants ℓ) (Φ N Φ' N' G : Matrix n n k.K),
      k.calculus.IsModule A Φ N ∧ k.calculus.IsModule A' Φ' N' ∧ IsUnit G ∧
        Φᵀ * G * Φ' = ((ℓ : ℚ_[ℓ]) ^ k.degree) ^ (w + (M + M')) • G ∧ G * N' = -Nᵀ * G := by
  obtain ⟨k, hk⟩ := exists_constants (ℓ := ℓ) ((h.eventually_mem e).and (hA.moves.and hA'.moves))
  have pair (f f' : (Bmax ℓ)[X] →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X]) (hf : ∀ g p, polynomialGaloisAction (ℓ := ℓ) g (f p) = f (polynomialGaloisAction g p))
      (hf' : ∀ g p, polynomialGaloisAction (ℓ := ℓ) g (f' p) = f' (polynomialGaloisAction g p)) :
      ∃ Z, (A'.map f')ᵀ * A.map f = C (twoPiI ℓ ^ (w + (M + M'))) • k.calculus.mat Z ∧
        (A.map f)ᵀ * A'.map f' = C (twoPiI ℓ ^ (w + (M + M'))) • k.calculus.mat Zᵀ := by
    choose Z hZ using fun i j => hk (m := w + (M + M')) (p := ((A'.map f')ᵀ * A.map f) i j) fun g ⟨mem, a, b⟩ => by
      simpa only [one_mul, pow_add] using (a.map (d := 1) f fun p => by rw [hf, one_smul]).pair
        (b.map (d := 1) f' fun p => by rw [hf', one_smul]) (h.dual_mul e w mem) i j
    have : (A'.map f')ᵀ * A.map f = C (twoPiI ℓ ^ (w + (M + M'))) • k.calculus.mat (.of Z) :=
      Matrix.ext fun i j => (hZ i j).trans C_mul
    exact ⟨_, this, by rw [← Calculus.mat_transpose, ← transpose_smul, ← this, transpose_mul, transpose_transpose]⟩
  obtain ⟨G, hG, hG'⟩ := pair .id .id (fun _ _ => rfl) fun _ _ => rfl
  have each (f : (Bmax ℓ)[X] →ₗ[ℚ_[ℓ]] (Bmax ℓ)[X]) (hf : ∀ g p, polynomialGaloisAction (ℓ := ℓ) g (f p) = f (polynomialGaloisAction g p)) :
      (∃ Z, A.map f = A * k.calculus.mat Z) ∧ ∃ Z, A'.map f = A' * k.calculus.mat Z := by
    obtain ⟨_, a, -⟩ := pair f .id hf fun _ _ => rfl
    obtain ⟨_, -, b⟩ := pair .id f (fun _ _ => rfl) hf
    exact ⟨Calculus.exists_eq_mul hA.det hA'.det hG a, Calculus.exists_eq_mul hA'.det hA.det hG' b⟩
  obtain ⟨⟨Φ, hΦ⟩, Φ', hΦ'⟩ := each k.calculus.φ.toLinearMap fun g p => polynomialGaloisAction_polynomialFrobenius g p k.degree
  obtain ⟨⟨N, hN⟩, N', hN'⟩ := each k.calculus.d fun g p => (derivative_polynomialGaloisAction₂ g p).symm
  have m : k.calculus.IsModule A Φ N := ⟨hΦ, hN⟩
  have m' : k.calculus.IsModule A' Φ' N' := ⟨hΦ', hN'⟩
  exact ⟨k, Φ, N, Φ', N', Gᵀ, m, m', Calculus.isUnit_of_mul_eq hA'.det hA.det hG',
    m.dual m' (C_twoPiI_pow_ne_zero (ℓ := ℓ) _) (polynomialFrobenius_twoPiI_pow (ℓ := ℓ) k.degree _) derivative_C hG'⟩

theorem IsPeriodMatrix.twist (hA : IsPeriodMatrix e ρ M A) (d : ℕ) : IsPeriodMatrix e ρ (d + M) (C (twoPiI ℓ ^ d) • A) :=
  ⟨by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (C_twoPiI_pow_ne_zero (ℓ := ℓ) d)) hA.det,
    hA.moves.mono fun _ h => h.twist (ℓ := ℓ) d⟩

theorem IsPeriodMatrix.square (hA : IsPeriodMatrix e ρ M A) : IsPeriodMatrix e (fun g => ρ g ⊗ₖ ρ g) (M + M) (A ⊗ₖ A) :=
  ⟨by rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ hA.det) (pow_ne_zero _ hA.det),
    hA.moves.mono fun _ h => by rw [pow_add]; exact h.square⟩

section

variable (h : IsGeometric H w ρ) (hA : IsPeriodMatrix e ρ M A) (m : k.calculus.IsModule A Φ N)
include hA m

theorem IsPeriodMatrix.shifts : Monodromy.Shifts (Φ.map ι) (N.map ι) ((ℓ ^ k.degree : ℕ) : 𝕜)⁻¹ := by
  have := congrArg ι.mapMatrix (m.mul_eq hA.det fun p => derivative_polynomialFrobenius (ℓ := ℓ) p k.degree)
  simp only [map_smul, map_mul] at this
  rw [Monodromy.Shifts, eq_inv_smul_iff₀ (NeZero.ne _)]
  rw [← Nat.cast_pow] at this
  rw [Nat.cast_smul_eq_nsmul] at this ⊢
  exact this.symm

include h

theorem IsGeometric.isBounded_kernel (ne : v ≠ 0) (eigen : Φ.map ι *ᵥ v = α • v) (zero : N.map ι *ᵥ v = 0) :
    IsBounded ((ℓ ^ k.degree : ℕ) ^ (w + 2 * M)) α := by
  obtain ⟨D, ⟨x, ne⟩, frob, const, galois⟩ := m.exists_form hA.det ι ne eigen zero
  obtain ⟨D', hD⟩ : ∃ D' : (n → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ x, D x = C (D' x) :=
    ⟨(lcoeff (Bmax ℓ) 0).restrictScalars ℚ_[ℓ] ∘ₗ D, fun x => eq_C_of_derivative_eq_zero (const x)⟩
  simp only [hD] at ne frob galois
  rw [Nat.cast_pow, pow_right_comm]
  refine h.dual.isBounded e D' k.pos (C_ne_zero.1 ne) ?_ fun x => C_injective ((polynomialFrobenius_C₂ (ℓ := ℓ) _ _).symm.trans (frob x))
  filter_upwards [hA.moves, k.fixed, h.eventually_mem e] with g moves fixed mem x
  have := galois _ _ _ _ _ (fun y => (polynomialGaloisAction_C g _).trans (congrArg C (fixed y))) moves (h.dual_mul e w mem) x
  rwa [polynomialGaloisAction_C, smul_C, C_inj, ← pow_add] at this

theorem IsGeometric.upper {j : ℕ} (ne : v ≠ 0) (eq : Φ.map ι *ᵥ v = α • v) (zero : N.map ι ^ j *ᵥ v = 0) (σ : 𝕜 →+* ℂ) :
    ‖σ α‖ ^ 2 ≤ ((ℓ ^ k.degree : ℕ) : ℝ) ^ ((w + 2 * M : ℕ) + j - 1 : ℤ) := by
  have pos := NeZero.pos (ℓ ^ k.degree)
  induction j with
  | zero => simp [ne] at zero
  | succ j ih =>
  by_cases short : N.map ι ^ j *ᵥ v = 0
  · exact (ih short).trans (zpow_le_zpow_right₀ (mod_cast pos) (by omega))
  obtain ⟨B, hB, killed, eigen⟩ := (hA.shifts ι m).exists_square eq zero short
  have prod (X Y : Matrix n n k.K) : (X ⊗ₖ Y).map ι = X.map ι ⊗ₖ Y.map ι := Matrix.ext fun _ _ => map_mul ι ..
  have small := (h.square.isBounded_kernel ι hA.square m.square (v := B.vec) (by simpa using hB)
    (by rw [prod, kronecker_mulVec_vec, eigen, vec_smul])
    (by simp [Matrix.map_add, prod, add_mulVec, kronecker_mulVec_vec, killed, vec_neg])).2 σ
  rw [show w + w + 2 * (M + M) = (w + 2 * M) * 2 by ring] at small
  generalize ℓ ^ k.degree = Q, w + 2 * M = u at pos small
  rw [pow_mul, sq_le_sq₀ (by positivity) (by positivity)] at small
  rw [show (u + (j + 1 : ℕ) - 1 : ℤ) = (j + u : ℕ) by omega, zpow_natCast, pow_add _ j, ← inv_mul_le_iff₀ (by positivity)]
  simpa using small

theorem IsGeometric.exists_integral : ∃ d : ℕ, ∀ {α v}, v ≠ 0 → Φ.map ι *ᵥ v = α • v → N.map ι *ᵥ v = 0 →
    IsIntegral ℤ (((ℓ ^ k.degree : ℕ) : 𝕜) ^ d * α) := by
  have finite : {α : 𝕜 | ∃ v, v ≠ 0 ∧ Φ.map ι *ᵥ v = α • v ∧ N.map ι *ᵥ v = 0}.Finite :=
    (Module.End.finite_hasEigenvalue (Φ.map ι).mulVecLin).subset fun α ⟨v, ne, eq, _⟩ =>
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 eq, ne⟩
  obtain ⟨d, hd⟩ := (finite.eventually_all (l := atTop) (p := fun α (d : ℕ) => IsIntegral ℤ (((ℓ ^ k.degree : ℕ) : 𝕜) ^ d * α)) |>.2
    fun α ⟨v, ne, eq, zero⟩ => by
      obtain ⟨d₀, int⟩ := (h.isBounded_kernel ι hA m ne eq zero).1
      filter_upwards [eventually_ge_atTop d₀] with d le
      rw [Nat.cast_pow, ← pow_mul, ← pow_sub_mul_pow _ (le.trans (Nat.le_mul_of_pos_left d k.pos)), mul_assoc]
      exact ((isIntegral_natCast ℓ).pow _).mul int).exists
  exact ⟨d, fun ne eq zero => hd _ ⟨_, ne, eq, zero⟩⟩

end

theorem lower_of_dual {Φ N Φ' N' G : Matrix n n 𝕜} {Q u u' s : ℕ} (pos : 0 < Q) (sum : u + u' = 2 * s) (unit : IsUnit G)
    (hΦ : Φᵀ * G * Φ' = (Q : 𝕜) ^ s • G) (hN : G * N' = -Nᵀ * G)
    (upper : ∀ {v α} {j : ℕ}, v ≠ 0 → Φ' *ᵥ v = α • v → N' ^ j *ᵥ v = 0 → ∀ σ : 𝕜 →+* ℂ, ‖σ α‖ ^ 2 ≤ (Q : ℝ) ^ (u' + j - 1 : ℤ)) :
    IsUnit Φ ∧ ∀ {α v} {j : ℕ}, v ≠ 0 → Φᵀ *ᵥ v = α • v → Nᵀ ^ j *ᵥ v = 0 → ∀ σ : 𝕜 →+* ℂ, (Q : ℝ) ^ (u - j + 1 : ℤ) ≤ ‖σ α‖ ^ 2 := by
  have both : IsUnit (Φᵀ * G) := isUnit_of_mul_isUnit_left (y := Φ') <| by
    rw [hΦ, Algebra.smul_def]; exact ((pow_ne_zero s (Nat.cast_ne_zero.2 pos.ne' : (Q : 𝕜) ≠ 0)).isUnit.map _).mul unit
  have first := isUnit_of_mul_isUnit_left both
  refine ⟨(isUnit_transpose _).1 first, fun {α v j} ne eq zero σ => ?_⟩
  have hα : α ≠ 0 := by rintro rfl; exact ne (mulVec_injective_of_isUnit first (by simpa using eq))
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 unit v
  rw [mulVec_mulVec] at eq
  have bound := upper (v := v) (α := (Q : 𝕜) ^ s / α) (j := j) (by rintro rfl; simp at ne)
    (mulVec_injective_of_isUnit both (by rw [mulVec_mulVec, hΦ, mulVec_smul, eq, smul_smul, div_mul_cancel₀ _ hα, smul_mulVec]))
    (mulVec_injective_of_isUnit unit (by
      rw [mulVec_mulVec, (SemiconjBy.pow_right hN j).eq, neg_pow, ← mulVec_mulVec, ← mulVec_mulVec, zero]; simp)) σ
  have : 0 < ‖σ α‖ := by simpa
  rw [map_div₀, norm_div, div_pow, div_le_comm₀ (by positivity) (by positivity), map_pow, map_natCast, norm_pow, Complex.norm_natCast,
    ← pow_mul, ← zpow_natCast, ← zpow_sub₀ (by positivity)] at bound
  exact bound.trans_eq' (by congr 1; omega)

variable (e) in
theorem IsGeometric.exists_hasBounds (h : IsGeometric H w ρ) : ∃ (k : Constants ℓ) (ι : k.K →ₐ[ℚ_[ℓ]] 𝕜) (M A Φ N : _),
    IsPeriodMatrix e ρ M A ∧ k.calculus.IsModule A Φ N ∧ Monodromy.HasBounds (Φ.map ι) (N.map ι) (ℓ ^ k.degree) (w + 2 * M) := by
  obtain ⟨M, A, hA⟩ := h.exists_isPeriodMatrix e
  obtain ⟨M', A', hA'⟩ := h.dual.exists_isPeriodMatrix e
  obtain ⟨k, Φ, N, Φ', N', G, m, m', unit, hΦ, hN⟩ := hA.exists_isModule h.toIsDeRhamRep hA'
  have ι : k.K →ₐ[ℚ_[ℓ]] 𝕜 := IsAlgClosed.lift
  obtain ⟨d, int⟩ := h.exists_integral ι hA m
  have m₁ := m.twist (polynomialFrobenius_twoPiI_pow (ℓ := ℓ) k.degree d) derivative_C
  have scale (d : ℕ) (X : Matrix n n k.K) : (((ℓ : ℚ_[ℓ]) ^ k.degree) ^ d • X).map ι = ((ℓ ^ k.degree : ℕ) : 𝕜) ^ d • X.map ι := by
    ext; simp [Algebra.smul_def (A := k.K)]
  have mul (X Y : Matrix n n k.K) : X.map ι * Y.map ι = (X * Y).map ι := (map_mul ι.mapMatrix X Y).symm
  obtain ⟨isUnit, lower⟩ := lower_of_dual (Φ := (((ℓ : ℚ_[ℓ]) ^ k.degree) ^ d • Φ).map ι) (N := N.map ι) (Φ' := Φ'.map ι) (N' := N'.map ι)
    (G := G.map ι) (u := w + 2 * (d + M)) (u' := w + 2 * M') (s := d + (w + (M + M'))) (NeZero.pos (ℓ ^ k.degree)) (by ring)
    (unit.map ι.mapMatrix)
    (by rw [← transpose_map, mul, mul, transpose_smul, smul_mul_assoc, smul_mul_assoc, hΦ, smul_smul, ← pow_add, scale])
    (by rw [mul, hN, ← mul, Matrix.map_neg _ (map_neg ι), transpose_map]) (h.dual.upper ι hA' m')
  refine ⟨k, ι, _, _, _, _, hA.twist d, m₁, Nat.one_lt_pow k.pos.ne' (Fact.out : ℓ.Prime).one_lt, isUnit, (hA.twist d).shifts ι m₁,
    fun {α v} ne eq zero => ?_, h.upper ι (hA.twist d) m₁, lower⟩
  have unit : ((ℓ ^ k.degree : ℕ) : 𝕜) ^ d ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  rw [scale, smul_mulVec, ← eq_inv_smul_iff₀ unit, smul_smul] at eq
  simpa only [mul_inv_cancel_left₀ unit] using! int ne eq zero

set_option synthInstance.maxHeartbeats 100000 in
theorem isGeometric_extend {F : Type} [Field F] [NumberField F] [Algebra F Ω] {r : ℕ} {ρ : Gal(Ω/F) →* GL (Fin r) ℚ_[ℓ]} (cont : Continuous ρ)
    (ar : Monodromy.IsArithmeticRep (inclusion Ω F) w ((Units.coeHom _).comp ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] 𝕜)).comp ρ)))
    (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] 𝕜)).comp ρ)) :
    ∃ R, IsGeometric (inclusion Ω F).range w R ∧ ∀ σ, R (inclusion Ω F σ) = (ρ σ).val := by
  have hi := isOpenEmbedding_inclusion (Ω := Ω) (K := F)
  obtain ⟨R, inside, outside⟩ : ∃ R : Gal(Ω/ℚ) → Matrix (Fin r) (Fin r) ℚ_[ℓ], (∀ σ, R (inclusion Ω F σ) = (ρ σ).val) ∧
      ∀ g ∉ (inclusion Ω F).range, R g = 0 :=
    ⟨Function.extend (inclusion Ω F) (fun σ => (ρ σ).val) 0, hi.injective.extend_apply _ _, Function.extend_apply' _ _⟩
  obtain ⟨bad, τ, ar, trace⟩ := ar
  refine ⟨R, ⟨⟨⟨by simpa only [map_one, Units.val_one] using inside 1, ?_, outside _⟩, ar.isOpen, continuous_iff_continuousAt.2 fun g => ?_, fun a b i j => ?_⟩, bad, ?_⟩, inside⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; rw [← map_mul, inside, inside, inside, map_mul]; rfl
  · by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨σ, rfl⟩ := mem
      exact hi.continuousAt_iff.1 ((Units.continuous_val.comp cont).congr fun σ => (inside σ).symm).continuousAt
    · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset ((Subgroup.isClosed_of_isOpen _ ar.isOpen).compl_mem_nhds mem) outside)
  · obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (one_ne_zero (α := 𝕜))
    have := DeRham.Kummer.conj_mem_deRham (dR.extend_mem le_top (l ∘ₗ .proj i) (Pi.single j 1) (f := (R · i j))
      (fun σ => by rw [inside]; simp [Algebra.algebraMap_eq_smul_one, hl]) (fun g h => by rw [outside g h]; rfl) (a * b)) a⁻¹
    simpa only [inv_inv, mul_assoc, inv_mul_cancel_left] using this
  · convert ar with g
    by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨σ, rfl⟩ := mem
      rw [inside, trace, AddMonoidHom.map_trace]; rfl
    · simp [outside g mem, ar.isTrace.zero g mem]

theorem _root_.FontaineMazurTheory.crystallineWeightMonodromy : CrystallineWeightMonodromy := by
  intro F E _ _ _ _ ℓ hℓ j w r ρ₀ S P ρ cont polynomials integral pure dR e
  let _ : Algebra ℚ (AlgebraicClosure F) := DivisionRing.toRatAlgebra
  have := Monodromy.isGalois_rat F (AlgebraicClosure F)
  have hρ : Continuous ρ := (Continuous.units_map _ (continuous_id.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)))).comp cont
  have ar : Monodromy.IsArithmeticRep (inclusion _ F) w ((Units.coeHom _).comp ρ) :=
    ⟨_, _, HasPolynomials.isArithmetic polynomials hρ integral fun 𝔭 out e α root => by
      rw [pure 𝔭 out e α root, ← pow_residueDegree, Real.sqrt_eq_rpow, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1; push_cast; ring, extendedTrace_inclusion ρ⟩
  obtain ⟨R, h, inside⟩ := isGeometric_extend cont ar dR.coefficientsIn
  obtain ⟨k, ι, M, A, Φ, N, hA, m, bounds⟩ := h.exists_hasBounds e
  refine ⟨k, ι, M, A, Φ, N, hA.det, ?_, m.frobenius, m.monodromy, ?_⟩
  · filter_upwards [hA.moves, h.eventually_mem e] with g moves ⟨σ, hσ⟩
    rw [← hσ, inside] at moves
    exact ⟨σ, fun x => by rw [← restrict_apply, ← hσ]; rfl, moves⟩
  · simp only [Monodromy.weightSpace_eq]
    exact ⟨bounds.iSup_eq_top, bounds.bijOn (nonempty_complexEmbedding ℓ).some⟩

end FontaineMazurTheory.Local.Periods
