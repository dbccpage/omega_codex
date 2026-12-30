import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.DeRhamCoefficients

noncomputable section

open PeriodRingTheory Filter Topology Matrix FontaineMazurTheory.Local.Periods
open FontaineMazurTheory.Local.Periods.Range (chi polynomialGaloisAction)

namespace FontaineMazurTheory.Local.Parameters.AtEll

theorem exists_summand (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K] :
    ∃ (d : ℕ) (Φ : K →ₐ[k] Matrix (Fin d) (Fin d) k) (u v : Fin d → K), ∑ x, u x * v x = 1 ∧
      (∀ z y, ∑ x, Φ z x y • u x = z * u y) ∧ ∀ z x, ∑ y, Φ z x y • v y = z * v x := by
  let b := Module.finBasis k K
  have ne : ∑ x, b x * b.traceDual x ≠ 0 := fun h => by
    simpa [(Module.finrank_pos (R := k) (M := K)).ne'] using congrArg (Algebra.trace k K) h
  refine ⟨_, Algebra.leftMulMatrix b, b, fun x => b.traceDual x * (∑ x, b x * b.traceDual x)⁻¹, ?_, fun z y => ?_, fun z x => ?_⟩
  · simp only [← mul_assoc, ← Finset.sum_mul, mul_inv_cancel₀ ne]
  · simp only [Algebra.leftMulMatrix_eq_repr_mul, b.sum_repr]
  · have e y : Algebra.leftMulMatrix b z x y = b.traceDual.repr (z * b.traceDual x) y := by
      have := b.traceDual.traceDual_repr_apply (z * b y) x
      rw [b.traceDual_traceDual] at this
      rw [Algebra.leftMulMatrix_eq_repr_mul, this, b.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, mul_right_comm]
    simp only [e, ← smul_mul_assoc, ← Finset.sum_mul, Module.Basis.sum_repr, mul_assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype n] [DecidableEq n]
  {ρ : Gal(Ω/ℚ) →* Matrix n n (PadicAlgCl ℓ)} (e : Ω →+* PadicAlgCl ℓ)

local notation "𝕜" => PadicAlgCl ℓ

theorem isUnit_det {R : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} (h : IsDeRhamRep ⊤ R) {M A} (hA : IsPeriodMatrix e R M A) : IsUnit (ofPoly ℓ A.det) := by
  obtain ⟨M', A', hA'⟩ := (h.dual 0).exists_isPeriodMatrix e
  have near : ∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, polynomialGaloisAction (ℓ := ℓ) g (A'ᵀ * A).det = chi g ^ ((M + M') * Fintype.card n) • (A'ᵀ * A).det := by
    filter_upwards [hA.moves, hA'.moves] with g a b
    rw [AlgHom.map_det, pow_mul, ← det_smul_of_tower]
    refine congrArg det (Matrix.ext fun i j => (a.pair b (h.dual_mul e 0 trivial) i j).trans ?_)
    rw [pow_zero, one_mul, pow_add, Matrix.smul_apply]
  obtain ⟨k, hk⟩ := exists_constants near
  obtain ⟨c, eq⟩ := hk fun _ m => m
  rw [det_mul, det_transpose] at eq
  have ne : c ≠ 0 := fun zero => mul_ne_zero hA'.det hA.det (by rw [eq, zero, map_zero, mul_zero, map_zero])
  refine isUnit_of_mul_isUnit_right (x := ofPoly ℓ A'.det) ?_
  rw [← map_mul, eq, ← ofMax_apply, map_mul, ← tt_pow]
  exact (isUnit_tt.pow _).mul ((ne.isUnit.map k.j).map _)

theorem nonempty_frame_base {R : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]} (h : IsDeRhamRep ⊤ R) :
    Nonempty (Frame fun g => (R (Periods.restrict e g)).map (algebraMap _ 𝕜)) := by
  obtain ⟨M, A, hA⟩ := h.exists_isPeriodMatrix e
  obtain ⟨u, inv⟩ := ((isUnit_tt (ℓ := ℓ)).pow M).exists_left_inv
  refine ⟨.ofUnit (u • (ofPoly ℓ).mapMatrix A) ?_ (hA.moves.mono fun g moves => ?_)⟩
  · rw [det_smul, ← RingHom.map_det]; exact ((IsUnit.of_mul_eq_one _ inv).pow _).mul (isUnit_det e h hA)
  have hu : cyc g ^ M • act g u = u := (isUnit_tt.pow M).mul_right_cancel <| by
    rw [smul_mul_assoc, ← mul_smul_comm, ← smul_pow, ← act_tt, ← map_pow, ← map_mul, inv, map_one]
  rw [Fixes, map_smul_alg, Matrix.mul_smul]
  conv_rhs => rw [← hu, smul_assoc, smul_comm]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  have := congrArg (ofPoly ℓ) (moves_iff.1 moves a b)
  simp only [map_sum, ofPoly_smul, ← act_ofPoly, map_pow] at this
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => (Algebra.smul_def (R := 𝕜) ..).symm) this

omit [IsAlgClosed Ω] in
theorem IsAdmissible.exists_field (h : IsAdmissible ρ) : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ_[ℓ] K) (_ : FiniteDimensional ℚ_[ℓ] K)
    (ι : K →ₐ[ℚ_[ℓ]] 𝕜), ∀ g i j, ∃ z, ι z = ρ g i j := by
  obtain ⟨s, mem⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem_adjoin (h i j)).exists
  exact ⟨IntermediateField.adjoin ℚ_[ℓ] (s : Set 𝕜), _, _, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    IntermediateField.val _, fun g i j => ⟨⟨_, mem i j g⟩, rfl⟩⟩

theorem IsAdmissible.nonempty_frame (h : IsAdmissible ρ) : Nonempty (Frame (ρ.comp (Periods.restrict e))) := by
  obtain ⟨K, _, _, _, ι, mem⟩ := h.exists_field
  obtain ⟨S, hS⟩ : ∃ S : Gal(Ω/ℚ) →* Matrix n n K, ∀ g i j, ι (S g i j) = ρ g i j := by
    choose S hS using mem
    have eq g : ι.mapMatrix (.of (S g)) = ρ g := Matrix.ext (hS g)
    have inj : Function.Injective (ι.mapMatrix (m := n)) := Matrix.map_injective ι.injective
    exact ⟨⟨⟨fun g => .of (S g), inj (by simp only [eq, map_one])⟩, fun _ _ => inj (by simp only [map_mul, eq])⟩, hS⟩
  obtain ⟨d, Φ, u, v, one, hu, hv⟩ := exists_summand ℚ_[ℓ] K
  obtain ⟨R, hR⟩ : ∃ R : Gal(Ω/ℚ) →* Matrix (n × Fin d) (n × Fin d) ℚ_[ℓ], ∀ g a b, R g a b = Φ (S g a.1 b.1) a.2 b.2 :=
    ⟨(compRingEquiv n (Fin d) ℚ_[ℓ]).toMonoidHom.comp (Φ.mapMatrix.toMonoidHom.comp S), fun _ _ _ => rfl⟩
  obtain ⟨back, hb⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective ι.injective)
  have form a b : ∃ l : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ g, R g a b = l (ρ g a.1 b.1) :=
    ⟨entryLinearMap ℚ_[ℓ] ℚ_[ℓ] a.2 b.2 ∘ₗ Φ.toLinearMap ∘ₗ back, fun g => by
      rw [hR, ← hS]; exact congrArg (Φ · a.2 b.2) (LinearMap.congr_fun hb _).symm⟩
  choose l hl using form
  obtain ⟨F⟩ := nonempty_frame_base e <| isDeRhamRep_of_hom R
    (continuous_matrix fun a b => by simpa only [hl] using continuous_form (h a.1 b.1) _)
    fun a b => by simpa only [hl] using mem_deRhamAlgClosure (h a.1 b.1) _
  refine ⟨F.retract (.of fun i a => if i = a.1 then ι (u a.2) else 0) (.of fun a i => if a.1 = i then ι (v a.2) else 0) ?_ (fun g => ?_) fun g => ?_⟩
  · ext i j
    have : ∑ x, ι (u x) * ι (v x) = 1 := by simpa using congrArg ι one
    simp [mul_apply, Fintype.sum_prod_type, one_apply, this]
  · ext i a
    simpa [mul_apply, Fintype.sum_prod_type, hR, hS, Algebra.smul_def, mul_comm] using congrArg ι (hu (S (Periods.restrict e g) i a.1) a.2)
  · ext a i
    simpa [mul_apply, Fintype.sum_prod_type, hR, hS, Algebra.smul_def, mul_comm] using congrArg ι (hv (S (Periods.restrict e g) a.1 i) a.2)

end FontaineMazurTheory.Local.Parameters.AtEll
