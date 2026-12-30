import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Local

open Filter Topology Matrix PeriodRingTheory

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy.Serre.Tate
open FontaineMazurTheory.DeRham.Kummer (decomposition decomposition_apply)

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem continuous_of_unitBall_iff {K L : Type} [NontriviallyNormedField K] [NormedField L] (f : K ≃+* L) (ball : ∀ x, ‖x‖ ≤ 1 ↔ ‖f x‖ ≤ 1) :
    Continuous f := by
  obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
  let _ : NontriviallyNormedField L := ⟨⟨f x, not_le.1 (mt (ball x).2 hx.not_ge)⟩⟩
  exact continuous_of_unitBall f fun y => (ball y).1

variable (ℓ) in
theorem exists_fromComplex : ∃ f : ℂ_[ℓ] →+* CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ], (∀ x, f (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) = toC ℤ_[ℓ] ℚ_[ℓ] x) ∧
    ∀ (g : GalK ℚ_[ℓ]) c, f (UniformSpace.Completion.map (α := PadicAlgCl ℓ) (β := PadicAlgCl ℓ) g c) = g • f c := by
  have cont := continuous_of_unitBall_iff (K := PadicAlgCl ℓ) (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm fun _ =>
    Witt.isIntegral_iff_norm_le.symm.trans (absValue_le_one_iff_isIntegral ℤ_[ℓ] ℚ_[ℓ]).symm
  obtain ⟨f, cont, eq⟩ : ∃ f : ℂ_[ℓ] →+* CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ], Continuous f ∧ ∀ x, f (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) = toC ℤ_[ℓ] ℚ_[ℓ] x :=
    ⟨UniformSpace.Completion.mapRingHom (α := PadicAlgCl ℓ) (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm.toRingHom cont,
      UniformSpace.Completion.continuous_map,
      fun x => UniformSpace.Completion.mapRingHom_coe (α := PadicAlgCl ℓ) (f := (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm.toRingHom) cont x⟩
  refine ⟨f, eq, fun g c => UniformSpace.Completion.induction_on (α := PadicAlgCl ℓ)
    (p := fun c => f (UniformSpace.Completion.map (α := PadicAlgCl ℓ) (β := PadicAlgCl ℓ) g c) = g • f c) c (isClosed_eq
    (cont.comp UniformSpace.Completion.continuous_map)
    ((AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ (CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) g) (norm_gal g)).continuous.comp cont)) fun x => ?_⟩
  have step := UniformSpace.Completion.map_coe
    (AddMonoidHomClass.isometry_of_norm g fun x : PadicAlgCl ℓ => (spectralNorm_eq_of_equiv g x).symm).uniformContinuous x
  refine (congrArg f step).trans ((eq (g x)).trans (.trans ?_ (congrArg (g • ·) (eq x).symm)))
  beta_reduce
  rw [smul_toCompletion]

theorem det_map_ne_zero {C C' : Type} [Field C] [Field C'] (f : C →+* C') (x : Module.Basis (Fin r) C (Fin r → C)) :
    (Matrix.of fun j i => f (x j i)).det ≠ 0 := by
  have unit : IsUnit (Matrix.of fun j i => x j i) := linearIndependent_rows_iff_isUnit.1 x.linearIndependent
  exact ((isUnit_iff_isUnit_det _).1 (unit.map f.mapMatrix)).ne_zero

theorem HasWeights.hasWeightsAt {a : Multiset ℤ} (h : HasWeights R e a) : HasWeightsAt (Character.Euler.extendedTrace R) e a := by
  obtain ⟨x, a, rfl, near⟩ := h
  obtain ⟨f, eq, act⟩ := exists_fromComplex ℓ
  obtain ⟨s, near⟩ := near.choice
  have splits : Splits (tateCharacter ℓ) (fun g => (R (s g)).val.map (toC ℤ_[ℓ] ℚ_[ℓ])) a := by
    refine ⟨_, det_map_ne_zero f x, fun j => near.mono fun g k i => ?_⟩
    have key := congrArg f (congrFun (k.2 j) i)
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_zpow₀, map_inv₀, IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ], eq, mulVec, dotProduct,
      map_sum] at key
    rw [tateCharacter_apply, map_units_inv, map_inv₀, map_inv₀]
    refine .trans (Finset.sum_congr rfl fun l _ => ?_) key
    rw [map_mul, act]
    exact congrArg (· * _) (eq _).symm
  refine splits.hasTraceWeights.congr (near.mono fun g k => ?_)
  have same : Traces.Galois.inclusion CharactersWithLocalConditions.Qb F (s g) = decomposition e g :=
    AlgEquiv.ext fun y => e.injective ((k.1 y).trans (decomposition_apply e g y).symm)
  rw [← same, Character.Euler.extendedTrace_inclusion]
  exact (AddMonoidHom.map_trace (toC ℤ_[ℓ] ℚ_[ℓ]) _).symm

theorem HasWeights.unique {a b : Multiset ℤ} (h : HasWeights R e a) (k : HasWeights R e b) : a = b := h.hasWeightsAt.unique k.hasWeightsAt

theorem hasWeights_of_hasTateWeights {a : Multiset ℕ} (k : HasTateWeights R e a) : HasWeights R e (a.map (↑)) := by
  obtain ⟨x, a, rfl, near⟩ := k
  exact ⟨x, fun j => a j, (Multiset.map_map (Nat.cast : ℕ → ℤ) a _).symm,
    near.mono fun g k => k.imp fun s k => ⟨k.1, fun j => by rw [zpow_natCast]; exact k.2 j⟩⟩

theorem IsTwist.hasWeights (h : IsTwist m R R') {a : Multiset ℤ} (k : HasWeights R e a) : HasWeights R' e (a.map (· + m)) := by
  obtain ⟨x, a, rfl, near⟩ := k
  refine ⟨x, fun j => a j + m, (Multiset.map_map (· + m) a _).symm, near.mono fun g k => k.imp fun s k => ⟨k.1, fun j => ?_⟩⟩
  have value : algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (kappa ℓ (s.restrictScalars ℚ)) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val := by
    rw [Character.cyclotomicCharacter_eq_of_comm e (g := (s.restrictScalars ℚ).toRingEquiv) (g' := g.toRingEquiv) fun y => (k.1 y).symm,
      IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]]
    rfl
  have ne : (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ≠ 0 :=
    inv_ne_zero ((map_ne_zero _).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _)))
  have scale : (R' s).val.map (algebraMap _ ℂ_[ℓ]) =
      (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ^ m • (R s).val.map (algebraMap _ ℂ_[ℓ]) := by
    ext p q
    rw [h s, map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀, map_inv₀, value, map_apply]
  rw [scale, smul_mulVec, k.2 j, smul_smul, zpow_add₀ ne, mul_comm]

end ReciprocityAllWeights.LocalGlobalCompatibility
