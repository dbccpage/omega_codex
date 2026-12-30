import Gln.Reciprocity.FontaineMazur.Local.Periods.Invariants
import Gln.Reciprocity.FontaineMazur.Local.Periods.DeRhamExtension
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Semistable
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.SemistableNoPoles

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix

namespace FontaineMazurTheory.Local.Periods

open Range (chi polynomialGaloisAction polynomialGaloisAction_C chi_ne_zero)
open DeRham.Kummer (action mem_admissibleAlong)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem exists_det_submatrix_ne_zero {L : Type} [Field L] (V : Matrix n m L) (h : ∀ y, y ᵥ* V = 0 → y = 0) :
    ∃ f : n → m, (V.submatrix id f).det ≠ 0 := by
  have rank := (vecMul_injective_iff.1 ((injective_iff_map_eq_zero V.vecMulLinear).2 h)).rank_matrix
  rw [rank_eq_finrank_span_cols] at rank
  obtain ⟨κ, f, -, span, ind⟩ := exists_linearIndependent' L V.col
  have e := (Pi.basisFun L n).indexEquiv (.mk ind (span.trans (Submodule.eq_top_of_finrank_eq (by simpa using rank))).ge)
  exact ⟨f ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (ind.comp e e.injective))).ne_zero⟩

theorem mul_left_cancel_of_det {R : Type} [CommRing R] [IsDomain R] {A : Matrix n n R} (det : A.det ≠ 0) {X Y : Matrix n m R}
    (h : A * X = A * Y) : X = Y := by
  have := congrArg (A.adjugate * ·) h
  simp only [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul] at this
  exact Matrix.ext fun i j => mul_left_cancel₀ det (congrFun₂ this i j)

section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (σ : R →ₐ[k] R)

def Moves (ρ : Matrix n n k) (c : k) (A : Matrix n m R) : Prop := ρ.map (algebraMap k R) * A.map σ = c • A

variable {σ} {ρ ρ' : Matrix n n k} {c c' d : k} {A : Matrix n m R} {A' : Matrix n n R}

theorem moves_iff : Moves σ ρ c A ↔ ∀ a j, ∑ b, ρ a b • σ (A b j) = c • A a j := by
  simp only [Moves, ← Matrix.ext_iff, mul_apply, map_apply, Matrix.smul_apply, ← Algebra.smul_def]

theorem Moves.map (h : Moves σ ρ c A) (f : R →ₗ[k] R) (comm : ∀ x, σ (f x) = d • f (σ x)) : Moves σ ρ (d * c) (A.map f) :=
  moves_iff.2 fun a j => by
    simp only [map_apply, comm, smul_comm _ d, mul_smul]
    rw [← Finset.smul_sum, ← f.map_smul c, ← moves_iff.1 h]; simp

theorem Moves.mul_left {l : Type} [Fintype l] [DecidableEq l] (h : Moves σ ρ c A) {π : Matrix l n k} {τ} (eq : π * ρ = τ * π) :
    Moves σ τ c (π.map (algebraMap k R) * A) := by
  have : (π.map (algebraMap k R) * A).map σ = π.map (algebraMap k R) * A.map σ := by ext; simp [mul_apply]
  rw [Moves, this, ← Matrix.mul_assoc, ← Matrix.map_mul, ← eq, Matrix.map_mul, Matrix.mul_assoc, h, Matrix.mul_smul]

theorem Moves.pair (h : Moves σ ρ c A) (h' : Moves σ ρ' c' A') (dual : d • (ρ'ᵀ * ρ) = 1) (i j) :
    σ ((A'ᵀ * A) i j) = (d * (c * c')) • (A'ᵀ * A) i j := by
  have one : d • ((ρ'.map (algebraMap k R))ᵀ * ρ.map (algebraMap k R)) = 1 := by
    simpa only [map_smul, map_mul, map_one] using! congrArg (Algebra.ofId k R).mapMatrix dual
  have : (A'.map σ)ᵀ * A.map σ = d • ((c' • A')ᵀ * c • A) := by
    rw [← h, ← h', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, one, Matrix.one_mul]
  rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul c, smul_smul] at this
  exact Eq.trans (by simp [mul_apply]) (congrFun₂ this i j)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl ℓ)
  {H : Subgroup Gal(Ω/ℚ)} {ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} {M : ℕ}

structure IsPeriodMatrix (ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]) (M : ℕ) (A : Matrix n n (Bmax ℓ)[X]) : Prop where
  det : A.det ≠ 0
  moves : ∀ᶠ g in 𝓝 1, Moves (polynomialGaloisAction (ℓ := ℓ) g) (ρ (restrict e g)) (chi g ^ M) A

theorem Moves.twist {g : GalK ℚ_[ℓ]} {ρ : Matrix n n ℚ_[ℓ]} {A : Matrix n m (Bmax ℓ)[X]} (h : Moves (R := (Bmax ℓ)[X]) (polynomialGaloisAction (ℓ := ℓ) g) ρ (chi g ^ M) A) (d : ℕ) :
    Moves (R := (Bmax ℓ)[X]) (polynomialGaloisAction (ℓ := ℓ) g) ρ (chi g ^ (d + M)) (C (twoPiI ℓ ^ d) • A) := by
  rw [pow_add]; exact h.map (.mulLeft _ (C (twoPiI ℓ ^ d))) fun p => polynomialGaloisAction_twoPiI_pow_mul g p d

theorem tate_restrict (g : GalK ℚ_[ℓ]) : tate ℓ Ω (restrict e g) = (chi g)⁻¹ :=
  (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective (Range.inverseCyclotomic_restrict e g)

theorem IsDeRhamRep.eventually_mem (h : IsDeRhamRep H ρ) : ∀ᶠ g in 𝓝 1, restrict e g ∈ H :=
  (h.isOpen.preimage (Range.isInducing_restrict e).continuous).mem_nhds (by simp)

theorem IsDeRhamRep.dual_mul (h : IsDeRhamRep H ρ) (w : ℕ) {g} (hg : restrict e g ∈ H) :
    chi g ^ w • ((twistedDual w ρ (restrict e g))ᵀ * ρ (restrict e g)) = 1 := by
  rw [twistedDual, transpose_smul, transpose_transpose, Matrix.smul_mul, h.inv_mul hg, tate_restrict, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ (chi_ne_zero g))]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem IsDeRhamRep.exists_isPeriodMatrix (h : IsDeRhamRep H ρ) : ∃ M A, IsPeriodMatrix e ρ M A := by
  have := h.finiteIndex
  obtain ⟨m, R, π, s, corner, comm, entry, -⟩ := h.exists_induced
  have mem (p q) : (R.comp (restrict e) · p q) ∈ Range.deRhamFunctions ℓ := by
    obtain ⟨a, b, i, j, eq⟩ := entry p q
    have := (Range.isInducing_restrict e).continuous
    simp only [Range.mem_deRhamFunctions, MonoidHom.comp_apply, eq]
    have cont : Continuous fun g => a * restrict e g * b := by fun_prop
    have mem := h.mem a b i j
    simp only [DeRham.Kummer.mem_deRham, mem_admissibleAlong] at mem
    refine ⟨(h.continuous.comp cont).matrix_elem i j, ?_⟩
    rw [show restrict e = DeRham.Kummer.decomposition e from rfl]
    exact mem e
  have periods := DeRham.Kummer.exists_periodMatrix (α := action ℓ) (A := ⊤) (DeRham.Kummer.exists_of_fixed_action (ℓ := ℓ))
    (R.comp (restrict e))
  obtain ⟨U, -, det, hU⟩ := periods fun p q => by
    have := mem p q
    rw [Range.mem_deRhamFunctions] at this
    exact this.2
  choose N A c _ eq moves using fun q => Range.exists_semistable (ℓ := ℓ) (R.comp (restrict e)) mem (u := (U · q))
    fun g a => by simpa only [mul_apply, map_apply, ← Algebra.smul_def] using congrFun₂ (hU g) a q
  obtain ⟨M, le⟩ := Finite.exists_le N
  let W (q) : Matrix n (Fin m) (Bmax ℓ)[X] := π.map (algebraMap _ (Bmax ℓ)[X]) * C (twoPiI ℓ ^ (M - N q)) • Matrix.of (A q)
  have ne := Range.deRhamFontainePeriod_ne_zero (ℓ := ℓ)
  obtain ⟨f, hf⟩ := exists_det_submatrix_ne_zero (L := DeRhamPeriods ℓ)
      (.of fun a (q : Fin m × Fin m) => Range.toDeRham ℓ (W q.1 a q.2)) fun y zero => by
    have : y ᵥ* π.map (algebraMap _ (DeRhamPeriods ℓ)) = 0 := eq_zero_of_vecMul_eq_zero det <| funext fun q => by
      have z : y ᵥ* (W q).map (Range.toDeRham ℓ) = 0 := funext fun j => congrFun zero (q, j)
      have w : (W q).map (Range.toDeRham ℓ) =
          π.map (algebraMap _ (DeRhamPeriods ℓ)) * Range.deRhamFontainePeriod ℓ ^ (M - N q) • (Matrix.of (A q)).map (Range.toDeRham ℓ) :=
        Matrix.ext fun _ _ => by
          simp only [W, map_apply, mul_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes, Range.toDeRham_twoPiI]
      rw [w, ← vecMul_vecMul, vecMul_smul, smul_eq_zero_iff_right (pow_ne_zero _ ne)] at z
      have u : Range.deRhamFontainePeriod ℓ ^ N q • (U · q) = (Matrix.of (A q)).map (Range.toDeRham ℓ) *ᵥ c q := funext (eq q)
      refine (smul_eq_zero_iff_right (pow_ne_zero (N q) ne)).1 ((dotProduct_smul _ _ (U · q)).symm.trans ?_)
      rw [u, dotProduct_mulVec, z, zero_dotProduct]
    have inv : π * s = 1 := by simpa [h.one] using corner 1
    simpa [← Matrix.map_mul, inv] using congrArg (· ᵥ* s.map (algebraMap _ (DeRhamPeriods ℓ))) this
  refine ⟨M, .of fun a j => W (f j).1 a (f j).2, fun zero => hf ?_, ?_⟩
  · have := congrArg (Range.toDeRham ℓ) zero
    rwa [AlgHom.map_det, map_zero] at this
  filter_upwards [eventually_all.2 moves, h.eventually_mem e] with g moves hg
  refine moves_iff.2 fun a j => ?_
  have := (Moves.twist (ℓ := ℓ) (g := g) (A := .of (A (f j).1)) (moves_iff.2 (moves _)) (M - N (f j).1)).mul_left (comm _ hg)
  rw [Nat.sub_add_cancel (le _)] at this
  exact moves_iff.1 this a (f j).2

theorem IsPeriod.linearIndependent {ρ : GalK ℚ_[ℓ] → Matrix n n ℤ_[ℓ]} {w} {Ψ : m → n → Bmax ℓ} (h : ∀ i, IsPeriod ρ w (Ψ i))
    (ind : LinearIndependent ℚ_[ℓ] Ψ) : LinearIndependent (BdR ℓ (PadicAlgClosureIntegers₄ ℓ)) fun i a => toDeRham ℓ (Ψ i a) := by
  obtain ⟨κ, f, inj, span, ind'⟩ := exists_linearIndependent' (BdR ℓ (PadicAlgClosureIntegers₄ ℓ)) fun i a => toDeRham ℓ (Ψ i a)
  have := Fintype.ofInjective f inj
  refine (linearIndependent_equiv (.ofBijective f ⟨inj, fun i => ?_⟩)).1 ind'
  by_contra out
  refine ind.notMem_span_image (s := .range f) out ?_
  rw [← Set.range_comp]
  exact (h i).mem_span (v := Ψ ∘ f) (fun _ => h _) ind' (span.ge (Submodule.subset_span ⟨i, rfl⟩))

def Constants.c (k : Constants ℓ) : k.K →ₐ[ℚ_[ℓ]] (Bmax ℓ)[X] := CAlgHom.comp k.j

theorem Constants.c_apply (k : Constants ℓ) (x) : k.c x = C (k.j x) := rfl

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_left_inverse {R : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]} (cont : Continuous R) (dR : DeRham.Kummer.HasPeriodsIn (ℓ := ℓ) ⊤ R)
    {Ψ : m → n → Bmax ℓ} (period : ∀ i, IsPeriod (R ∘ restrict e) 0 (Ψ i)) (ind : LinearIndependent ℚ_[ℓ] Ψ) :
    ∃ (N : ℕ) (Ψ' : m → n → Bmax ℓ), ∀ i i', ∑ a, Ψ' i a * Ψ i' a = if i = i' then twoPiI ℓ ^ N else 0 := by
  let ρ := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix.toMonoidHom.comp R
  have h := isDeRhamRep_of_hom ρ (cont.matrix_map continuous_subtype_val) dR
  obtain ⟨M, A, hA⟩ := (h.dual 0).exists_isPeriodMatrix e
  obtain ⟨k, hk⟩ := exists_constants hA.moves
  let P : Matrix n m (Bmax ℓ)[X] := .of fun a i => C (Ψ i a)
  have moves (g) : Moves (polynomialGaloisAction (ℓ := ℓ) g) (ρ (restrict e g)) 1 P := moves_iff.2 fun a i => by
    simp only [P, of_apply, polynomialGaloisAction_C, smul_C, ← map_sum]
    exact congrArg C ((period i g a).trans (by rw [pow_zero, one_smul, one_smul]))
  choose Y hY using fun a i => hk (m := M) (p := (Aᵀ * P) a i) fun g hg => by
    simpa only [pow_zero, one_mul] using (moves g).pair hg (h.dual_mul e 0 trivial) a i
  have eq : Aᵀ * P = C (twoPiI ℓ ^ M) • (Matrix.of Y).map k.c.toRingHom := Matrix.ext fun a i => (hY a i).trans C_mul
  obtain ⟨Y', inv⟩ := (Matrix.of Y).toLin'.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun u zero => by
    have z : (Matrix.of Y).map k.c.toRingHom *ᵥ (k.c.toRingHom ∘ u) = 0 := funext fun a => by
      rw [← RingHom.map_mulVec, ← toLin'_apply, zero]; exact map_zero _
    have : P *ᵥ (k.c.toRingHom ∘ u) = 0 := eq_zero_of_mulVec_eq_zero (M := Aᵀ) (by rw [det_transpose]; exact hA.det) <| by
      rw [mulVec_mulVec, eq, smul_mulVec, z, smul_zero]
    refine funext fun i => (map_eq_zero ((toDeRham ℓ).comp k.j.toRingHom)).1 <| Fintype.linearIndependent_iff.1
      (IsPeriod.linearIndependent (ℓ := ℓ) period ind) (fun i => toDeRham ℓ (k.j (u i))) (funext fun a => ?_) i
    have : ∑ i, C (Ψ i a) * C (k.j (u i)) = 0 := congrFun this a
    simp only [← C_mul, ← map_sum (C (R := Bmax ℓ)), C_eq_zero, mul_comm (Ψ _ a)] at this
    have := congrArg (toDeRham ℓ) this
    rw [map_sum, RingHom.map_zero] at this
    rw [Finset.sum_apply]
    exact Eq.trans (Finset.sum_congr rfl fun _ _ => ((toDeRham ℓ).map_mul ..).symm) this
  have inv : Y'.toMatrix' * Matrix.of Y = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' inv
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix m n (Bmax ℓ)[X], Q * P = C (twoPiI ℓ ^ M) • 1 := ⟨Y'.toMatrix'.map k.c.toRingHom * Aᵀ, by
    rw [Matrix.mul_assoc, eq, Matrix.mul_smul, ← Matrix.map_mul, inv, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  refine ⟨M, fun i a => (Q i a).coeff 0, fun i i' => ?_⟩
  have := congrArg (coeff · 0) (congrFun₂ hQ i i')
  by_cases same : i = i' <;> simpa [mul_apply, P, same, -map_pow] using this

end FontaineMazurTheory.Local.Periods
