import Gln.Reciprocity.FontaineMazur.DeRham.StatementNonnegativeWeights
import Gln.Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Filtration
import Gln.Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.ResidueField

open TensorProduct Matrix FontaineMazurTheory.Checks.DeRhamExamples
open FontaineMazurTheory.Checks.TateTwistExamples (chi)

noncomputable section

namespace FontaineMazurTheory.Checks.NonnegWeightExamples

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {F : Type} [Field F] [NumberField F] {r : ℕ}
  (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def IsWeight (k : ℤ) : Prop :=
  ∃ x ∈ invariants (fun g : (localField e).fixingSubgroup => completedAction g.1) (localRep e (twist ρ k)), x ≠ 0

abbrev localChi (g : (localField e).fixingSubgroup) : ℚ_[ℓ] := (chi F ℓ (restrict e g)).val

theorem localRep_twist (k : ℤ) : localRep e (twist ρ k) = fun g => localChi e g ^ k • localRep e ρ g :=
  funext fun g => LinearMap.ext fun v => by
    simp only [localRep, twist_val, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
      mulVecLin_apply, Matrix.smul_mulVec]

omit [NumberField F] in
theorem iff_positive : HasNonnegativeWeights ρ ↔ ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ,
    Positive (Plus ℓ) (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ) := by
  refine forall_congr' fun e => Eq.congr_left (congrArg _ (Set.ext fun d =>
    and_congr (mem_plus_iff_sum (R := Plus ℓ) (d := d)).symm ⟨fun h g => ?_, ?_⟩))
  · exact h g.1 _ _ (restrict_spec e g) ((isLift_iff _ _).2 rfl)
  · intro h g σ φ hσ hφ
    obtain ⟨hg, rfl⟩ := exists_eq_restrict e hσ
    rw [(isLift_iff _ _).1 hφ]
    exact h ⟨g, hg⟩

theorem iff_fil_zero : HasNonnegativeWeights ρ ↔ IsDeRham ρ ∧ ∀ e : AlgebraicClosure F →+* PadicAlgCl ℓ,
    invariants (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ) ⊆
      (plus ℚ_[ℓ] (Plus ℓ) (DeRhamPeriods ℓ) (Fin r → PadicAlgCl ℓ)).carrier := by
  rw [iff_positive, isDeRham_iff, ← forall_and]
  refine forall_congr' fun e => positive_iff (B := DeRhamPeriods ℓ) fun b hb => ?_
  obtain ⟨y, rfl⟩ := PeriodRingTheory.fixed_BdR (p := ℓ) (O := ℤ_[ℓ]) (localField e).fixingSubgroup
    (localField e).fixingSubgroup_isOpen (x := b) fun g hg => hb ⟨g, hg⟩
  exact ⟨_, rfl⟩

theorem iff_jumps {t : Plus ℓ} (ht : Irreducible t) : HasNonnegativeWeights ρ ↔ IsDeRham ρ ∧
    ∀ (e : AlgebraicClosure F →+* PadicAlgCl ℓ) k, IsJump (B := DeRhamPeriods ℓ) t
      (fun g : (localField e).fixingSubgroup => action g.1) (localRep e ρ) k → 0 ≤ k :=
  (iff_fil_zero ρ).trans (and_congr_right' (forall_congr' fun _ => subset_plus_iff (B := DeRhamPeriods ℓ) ht))

theorem exists_reduction : ∃ t, Reduction (B := DeRhamPeriods ℓ)
    (fun g : (localField e).fixingSubgroup => action g.1) (fun g => completedAction g.1) (localChi e) (theta ℓ) t := by
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  refine ⟨t, ht, hg, PeriodRingTheory.thetaP_surjective, fun x => ?_, fun q => ⟨PeriodRingTheory.qp ℓ _ q, rfl, theta_padic_eq_algebraMap q⟩,
    fun g x => ⟨_, (PeriodRingTheory.act_toB g.1 x).symm, theta_galoisAction g.1 x⟩⟩
  rw [← Ideal.mem_span_singleton, ← ht.maximalIdeal_eq,
    ← IsLocalRing.ker_eq_maximalIdeal (theta ℓ) PeriodRingTheory.thetaP_surjective]
  rfl

theorem tate {j : ℤ} (hj : j ≠ 0) (z : ℂ_[ℓ])
    (hz : ∀ g, algebraMap ℚ_[ℓ] ℂ_[ℓ] (localChi e g ^ j) * completedAction g.1 z = z) : z = 0 := by
  obtain ⟨t, ht, hg⟩ := exists_cyclotomic_period e
  obtain ⟨χ, s, hχ, -, hfil, hs, hinf⟩ := PeriodRingTheory.exists_chi ℓ ℤ_[ℓ] ℚ_[ℓ]
  have hirr := PeriodRingTheory.irreducible_of_fil hfil
  obtain ⟨u, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible _ hirr ht
  have hu (g : (localField e).fixingSubgroup) :
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (χ g.1).val * completedAction g.1 (theta ℓ u) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (localChi e g) * theta ℓ u := by
    have h0 := hg g
    have hq (q : ℚ_[ℓ]) : algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) q =
      PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.qp ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) q) := rfl
    rw [action_apply, PeriodRingTheory.act_toB, hq, ← map_mul] at h0
    have h1 := IsFractionRing.injective (Plus ℓ) (DeRhamPeriods ℓ) h0
    rw [map_mul, hs] at h1
    have cancel {A : Type} [CommRing A] [IsDomain A] {s a b c d : A} (hs : s ≠ 0)
      (h : a * s * b = c * (s * d)) : a * b = c * d := mul_left_cancel₀ hs (by linear_combination h)
    have h2 := cancel (A := Plus ℓ) hirr.ne_zero h1
    have h3 := congrArg (theta ℓ) h2
    rw [map_mul, map_mul, theta_galoisAction, theta_padic_eq_algebraMap, theta_padic_eq_algebraMap] at h3
    exact h3
  by_contra h0
  obtain ⟨U, hU, h⟩ := sen (localField e).fixingSubgroup
    (localField e).fixingSubgroup_isOpen (PeriodRingTheory.unitsQ.comp χ ^ j) ((PeriodRingTheory.continuous_unitsQ.comp hχ).zpow j)
    (c := theta ℓ u ^ j * z) (mul_ne_zero (zpow_ne_zero _ (u.isUnit.map _).ne_zero) h0) fun g hmem => by
      rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val]
      change algebraMap ℚ_[ℓ] ℂ_[ℓ] (((χ g).val : ℚ_[ℓ]) ^ j) * completedAction g _ = _
      conv_rhs => rw [← hz ⟨g, hmem⟩]
      simp only [map_mul, map_zpow₀]
      rw [← mul_assoc, ← mul_zpow, hu ⟨g, hmem⟩, mul_zpow]
      ring
  exact hj (hinf U j hU fun g a b => PeriodRingTheory.unitsQ_injective (by simpa using h g a b))

theorem iff_weights : HasNonnegativeWeights ρ ↔ IsDeRham ρ ∧ ∀ e k, IsWeight e ρ k → 0 ≤ k := by
  simp only [IsWeight, localRep_twist]
  refine ⟨fun h => ⟨((iff_fil_zero ρ).1 h).1, fun e k ⟨x, hx, h0⟩ => ?_⟩,
    fun ⟨h1, h2⟩ => (iff_fil_zero ρ).2 ⟨h1, fun e => ?_⟩⟩ <;> obtain ⟨t, H⟩ := exists_reduction e
  · exact not_lt.1 fun hk => h0 (H.eq_zero (fun j hj => tate e hj.ne) ((iff_positive ρ).1 h e) hk hx)
  · exact (subset_plus_iff (B := DeRhamPeriods ℓ) H.irreducible).2 fun k hk => h2 e k (H.exists_invariant hk)

end FontaineMazurTheory.Checks.NonnegWeightExamples
