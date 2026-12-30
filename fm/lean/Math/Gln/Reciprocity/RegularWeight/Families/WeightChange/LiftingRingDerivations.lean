import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.SquareZeroDerivations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DilatedPowerSeries
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Derivations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace LocalDerivationLattice
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

abbrev IntegersModPPow (E : PadicCoeffField p) (K : ℕ) : Type := LocalLiftingRing.OE E ⧸ Ideal.span {(p : LocalLiftingRing.OE E) ^ K}

theorem p_ne_zero : (p : LocalLiftingRing.OE E) ≠ 0 := fun h => by
  have := congrArg (fun o : LocalLiftingRing.OE E => (o : Qp p)) h
  simp only [ZeroMemClass.coe_zero] at this
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (by exact_mod_cast this)

theorem p_not_unit : ¬ IsUnit (p : LocalLiftingRing.OE E) := fun h => by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have e := congrArg (fun o : LocalLiftingRing.OE E => ‖(o : Qp p)‖) hv
  simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at e
  have h1 : ‖((p : LocalLiftingRing.OE E) : Qp p)‖ < 1 := LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have h2 := LocalLiftingRing.nle v
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((p : LocalLiftingRing.OE E) : Qp p))
  linarith

theorem nontrivial_Lk {K : ℕ} (hK : 1 ≤ K) : Nontrivial (IntegersModPPow E K) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
  rw [Ideal.span_singleton_eq_top, isUnit_pow_iff (by omega)] at h
  exact p_not_unit h

theorem finite_integersModPPow (fd : FiniteDimensional ℚ_[p] E) (K : ℕ) : Finite (IntegersModPPow E K) :=
  NormFunctor.FiniteLevelQuotient.fin_quot fd (pow_ne_zero K p_ne_zero)

variable [FiniteDimensional ℚ_[p] E] {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)

theorem dvd_all {m : ℕ} {pol : Prop} {L : Fld} {a : G → LocalLiftingRing.OE E} {r₀ : G → FramedDeformation.BlockMatrix₃ m (LocalLiftingRing.OE E)} {ι : Type}
    {Dv : ι → Subgroup G} {ρ : ι → G → FramedDeformation.BlockMatrix₃ m R.R} (hL : FramedDeformation.IsLoc pol L a r₀ Dv R ρ)
    (δ : R.R → LocalLiftingRing.OE E) (hadd : ∀ x y, δ (x + y) = δ x + δ y)
    (hmul : ∀ x y, δ (x * y) = d x * δ y + d y * δ x) (halg : ∀ o, δ (algebraMap (LocalLiftingRing.OE E) R.R o) = 0)
    (hρ : ∀ v, ∀ g ∈ Dv v, ∀ s t, δ (ρ v g s t) = 0) (K : ℕ) (x : R.R) :
    (p : LocalLiftingRing.OE E) ^ K ∣ δ x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have : Nontrivial (IntegersModPPow E K) := nontrivial_Lk hK
  have : Finite (IntegersModPPow E K) := finite_integersModPPow inferInstance K
  let xk : R.R →ₐ[LocalLiftingRing.OE E] IntegersModPPow E K := (Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) _).comp d
  let δk : R.R → IntegersModPPow E K := fun y => Ideal.Quotient.mk _ (δ y)
  have hadd' : ∀ y z, δk (y + z) = δk y + δk z := fun y z => by simp [δk, hadd]
  have hmul' : ∀ y z, δk (y * z) = xk (AlgHom.id (LocalLiftingRing.OE E) R.R y) • δk z + xk (AlgHom.id (LocalLiftingRing.OE E) R.R z) • δk y := fun y z => by
    simp [δk, xk, hmul]
  have halg' : ∀ o, δk (algebraMap (LocalLiftingRing.OE E) R.R o) = 0 := fun o => by simp [δk, halg]
  let f1 := ChangeOfWeight.SquareZeroExtensionPoint.sqLift (x := xk) (D := IntegersModPPow E K) (AlgHom.id (LocalLiftingRing.OE E) R.R) δk hadd' hmul' halg'
  let f0 := ChangeOfWeight.SquareZeroExtensionPoint.sqLift (x := xk) (D := IntegersModPPow E K) (AlgHom.id (LocalLiftingRing.OE E) R.R) (fun _ => 0) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ => rfl)
  obtain ⟨f, -, huniq⟩ := hL.2 _ (fun v g => (ρ v g).map f0) (fun v => FramedDeformation.CiA1.isContinuousLift_map₂ (hL.1 v) f0)
  have e1 := huniq f1 (fun v g hg => by
    ext s t
    simp only [Matrix.map_apply]
    exact ChangeOfWeight.SquareZeroExtensionPoint.sq_ext rfl (by show δk _ = 0; simp [δk, hρ v g hg s t]))
  have e0 := huniq f0 (fun v g hg => rfl)
  have h0 : δk x = 0 := congrArg (fun h : R.R →ₐ[LocalLiftingRing.OE E] (ChangeOfWeight.SquareZeroExtensionPoint.squareZeroCompleteLocal xk (IntegersModPPow E K)).R =>
    ChangeOfWeight.SquareZeroExtensionPoint.sqSnd (x := xk) (D := IntegersModPPow E K) (h x)) (e1.trans e0.symm)
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)

end
end LocalDerivationLattice
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace DerivationTangentVector
open TorsionFreeQuotientRing DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem eq_zero_of_dvd {o : LocalLiftingRing.OE E} (h : ∀ K : ℕ, (p : LocalLiftingRing.OE E) ^ K ∣ o) : o = 0 := by
  by_contra ho
  have ho' : 0 < ‖((o : LocalLiftingRing.OE E) : Qp p)‖ :=
    norm_pos_iff.2 fun h0 => ho (Subtype.ext h0)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one ho' (LocalLiftingRing.norm_l (l := p))
  obtain ⟨c, hc⟩ := h K
  have e := congrArg (fun o : LocalLiftingRing.OE E => ‖(o : Qp p)‖) hc
  simp only [MulMemClass.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow] at e
  have h1 : ‖((p : LocalLiftingRing.OE E) : Qp p)‖ = ‖(p : Qp p)‖ := by simp
  rw [h1] at e
  have h2 := mul_le_mul_of_nonneg_left (LocalLiftingRing.nle c) (pow_nonneg (norm_nonneg (p : Qp p)) K)
  linarith

theorem tan_of {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : R.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : DerAt d D) :
    D ∈ PolarisedDeformation.Tan R ⊥ (pt0 R d) :=
  ⟨fun a b => hD a b, fun a ha => by rw [Ideal.mem_bot.1 ha, map_zero]⟩

end
end DerivationTangentVector

open TorsionFreeQuotientRing DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DerivationTangentVector in
theorem locDerHolds (p : ℕ) [Fact p.Prime] : LocDer p := by
  intro E _ m pol L a r₀ ι Dv R ρ d D hL hD hρ
  let Ds : Unit → PolarisedDeformation.Tan R ⊥ (pt0 R d) := fun _ => ⟨D, tan_of hD⟩
  obtain ⟨r, v, hv, hc⟩ := gens R d
  obtain ⟨N, hN⟩ := exists_N Ds v hv hc
  have key : ∀ s y, dI Ds v hv hc N hN () s y = 0 := by
    intro s y
    have h := fun K => LocalDerivationLattice.dvd_all d hL (fun z => (eqv E).symm (dI Ds v hv hc N hN () s z))
      (fun z w => by rw [integralDerivation_add, map_add])
      (fun z w => by rw [dI_leibniz, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      (fun o => by rw [integralDerivation_algebraMap, map_zero])
      (fun w g hg s' t => by rw [dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN () s _ (hρ w g hg s' t), map_zero]) K y
    have := eq_zero_of_dvd h
    simpa using this
  ext y
  rw [LinearMap.zero_apply, show D y = (Ds () : R.R →ₗ[LocalLiftingRing.OE E] Qp p) y from rfl, derivation_eq_sum_coord Ds v hv hc () y]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 := congrArg (fun o : OE E => (o : Qp p)) (key s y)
  simp only [coe_dI_eq_prime_pow_mul_crd, ZeroMemClass.coe_zero] at h1
  have hp : (p : Qp p) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [(mul_eq_zero.1 h1).resolve_left hp, zero_mul]

end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace DerivationOnGenerators
open TorsionFreeQuotientRing DerivationFiniteGenerators DerivationCoordinates DerivationCoordinateBound IntegralDualNumberPoint DerivationTangentVector
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}

theorem dvd_gen (d : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (T : Set R.R)
    (hu : ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : R.R →ₐ[LocalLiftingRing.OE E] C.R), (∀ t ∈ T, v t = v' t) → v = v')
    (δ : R.R → LocalLiftingRing.OE E) (hadd : ∀ x y, δ (x + y) = δ x + δ y)
    (hmul : ∀ x y, δ (x * y) = d x * δ y + d y * δ x) (halg : ∀ o, δ (algebraMap (LocalLiftingRing.OE E) R.R o) = 0)
    (hT : ∀ t ∈ T, δ t = 0) (K : ℕ) (x : R.R) :
    (p : LocalLiftingRing.OE E) ^ K ∣ δ x := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have : Nontrivial (LocalDerivationLattice.IntegersModPPow E K) := LocalDerivationLattice.nontrivial_Lk hK
  have : Finite (LocalDerivationLattice.IntegersModPPow E K) := LocalDerivationLattice.finite_integersModPPow inferInstance K
  let xk : R.R →ₐ[LocalLiftingRing.OE E] LocalDerivationLattice.IntegersModPPow E K := (Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) _).comp d
  let δk : R.R → LocalDerivationLattice.IntegersModPPow E K := fun y => Ideal.Quotient.mk _ (δ y)
  have hadd' : ∀ y z, δk (y + z) = δk y + δk z := fun y z => by simp [δk, hadd]
  have hmul' : ∀ y z, δk (y * z) = xk (AlgHom.id (LocalLiftingRing.OE E) R.R y) • δk z + xk (AlgHom.id (LocalLiftingRing.OE E) R.R z) • δk y :=
    fun y z => by simp [δk, xk, hmul]
  have halg' : ∀ o, δk (algebraMap (LocalLiftingRing.OE E) R.R o) = 0 := fun o => by simp [δk, halg]
  let f1 := ChangeOfWeight.SquareZeroExtensionPoint.sqLift (x := xk) (D := LocalDerivationLattice.IntegersModPPow E K) (AlgHom.id (LocalLiftingRing.OE E) R.R) δk hadd' hmul' halg'
  let f0 := ChangeOfWeight.SquareZeroExtensionPoint.sqLift (x := xk) (D := LocalDerivationLattice.IntegersModPPow E K) (AlgHom.id (LocalLiftingRing.OE E) R.R) (fun _ => 0) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ => rfl)
  have e := hu _ f1 f0 fun t ht => ChangeOfWeight.SquareZeroExtensionPoint.sq_ext rfl (by show δk _ = 0; simp [δk, hT t ht])
  have h0 : δk x = 0 := congrArg (fun h : R.R →ₐ[LocalLiftingRing.OE E] (ChangeOfWeight.SquareZeroExtensionPoint.squareZeroCompleteLocal xk (LocalDerivationLattice.IntegersModPPow E K)).R =>
    ChangeOfWeight.SquareZeroExtensionPoint.sqSnd (x := xk) (D := LocalDerivationLattice.IntegersModPPow E K) (h x)) e
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)

theorem der_gen (d : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (T : Set R.R)
    (hu : ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : R.R →ₐ[LocalLiftingRing.OE E] C.R), (∀ t ∈ T, v t = v' t) → v = v')
    (D : R.R →ₗ[LocalLiftingRing.OE E] Qp p) (hD : DerAt d D) (hT : ∀ t ∈ T, D t = 0) : D = 0 := by
  let Ds : Unit → PolarisedDeformation.Tan R ⊥ (pt0 R d) := fun _ => ⟨D, tan_of hD⟩
  obtain ⟨r, v, hv, hc⟩ := gens R d
  obtain ⟨N, hN⟩ := exists_N Ds v hv hc
  have key : ∀ s y, dI Ds v hv hc N hN () s y = 0 := by
    intro s y
    have h := fun K => dvd_gen d T hu (fun z => (eqv E).symm (dI Ds v hv hc N hN () s z))
      (fun z w => by rw [integralDerivation_add, map_add])
      (fun z w => by rw [dI_leibniz, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      (fun o => by rw [integralDerivation_algebraMap, map_zero])
      (fun t ht => by rw [dI_eq_zero_of_derivation_eq_zero Ds v hv hc N hN () s _ (hT t ht), map_zero]) K y
    have := eq_zero_of_dvd h
    simpa using this
  ext y
  rw [LinearMap.zero_apply, show D y = (Ds () : R.R →ₗ[LocalLiftingRing.OE E] Qp p) y from rfl, derivation_eq_sum_coord Ds v hv hc () y]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 := congrArg (fun o : OE E => (o : Qp p)) (key s y)
  simp only [coe_dI_eq_prime_pow_mul_crd, ZeroMemClass.coe_zero] at h1
  have hp : (p : Qp p) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [(mul_eq_zero.1 h1).resolve_left hp, zero_mul]

end
end DerivationOnGenerators
end PeriodModule
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace PointDerivationLinearity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem unif_ne {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) : ϖ ≠ 0 := by
  rintro rfl
  obtain ⟨q, hq⟩ := hϖ.2 (p : LocalLiftingRing.OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  exact LocalDerivationLattice.p_ne_zero (by rw [hq, zero_mul])

theorem coe_ne {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) : ((ϖ : LocalLiftingRing.OE E) : Qp p) ≠ 0 := fun h =>
  unif_ne hϖ (Subtype.ext h)

theorem exists_eq_mul_of_mem_uniformizerMulMaximal {ϖ : LocalLiftingRing.OE E} {C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {y : C.R} (h : y ∈ pwM ϖ C) :
    ∃ z ∈ maximalIdeal C.R, y = algebraMap (LocalLiftingRing.OE E) C.R ϖ * z := by
  unfold pwM FramedDeformation.spanAlgebraMapPow at h
  obtain ⟨z, hz, e⟩ := Ideal.mem_span_singleton_mul.1 h
  exact ⟨z, hz, by rw [← e, pow_one]⟩

theorem mul_mem_uniformizerMulMaximal {ϖ : LocalLiftingRing.OE E} {C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {z : C.R} (h : z ∈ maximalIdeal C.R) :
    algebraMap (LocalLiftingRing.OE E) C.R ϖ * z ∈ pwM ϖ C :=
  Ideal.mul_mem_mul (by simp [FramedDeformation.spanAlgebraMapPow]) h

theorem cancel {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (hp : ∀ b : C.R, (p : C.R) * b = 0 → b = 0)
    {b b' : C.R} (h : algebraMap (LocalLiftingRing.OE E) C.R ϖ * b = algebraMap (LocalLiftingRing.OE E) C.R ϖ * b') : b = b' := by
  obtain ⟨q, hq⟩ := hϖ.2 (p : LocalLiftingRing.OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  refine sub_eq_zero.1 (hp _ ?_)
  have e : (p : C.R) = algebraMap (LocalLiftingRing.OE E) C.R (p : LocalLiftingRing.OE E) := (map_natCast _ p).symm
  have h0 : algebraMap (LocalLiftingRing.OE E) C.R ϖ * (b - b') = 0 := by rw [mul_sub, h, sub_self]
  rw [e, hq, map_mul, mul_comm (algebraMap (LocalLiftingRing.OE E) C.R ϖ), mul_assoc, h0, mul_zero]

theorem pt_mul {Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : Rs.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (o : LocalLiftingRing.OE E) (y : Rs.R) :
    d (algebraMap (LocalLiftingRing.OE E) Rs.R o * y) = o * d y := by
  rw [map_mul, AlgHom.commutes]
  rfl

theorem der_mul {Rs : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (D : Rs.R →ₗ[LocalLiftingRing.OE E] Qp p) (o : LocalLiftingRing.OE E) (y : Rs.R) :
    D (algebraMap (LocalLiftingRing.OE E) Rs.R o * y) = (o : Qp p) * D y := by
  rw [← Algebra.smul_def, LinearMap.map_smul]
  rfl

end
end PointDerivationLinearity

open PointDerivationLinearity in
theorem jDil_of (p : ℕ) [Fact p.Prime] (h : DilationExists p) : DepthOneDilationExists p := by
  intro E _ A 𝒮 κ _ ϖ hϖ h𝒮
  obtain ⟨n, a, Rs, ι, X', ξ, hspan, haS, hξ, hξm, hXm, hext, hex⟩ := h E A 𝒮 κ ϖ 1 hϖ h𝒮
  have hξ' : ∀ i, ι (a i) = algebraMap (LocalLiftingRing.OE E) Rs.R ϖ * ξ i := fun i => by rw [← hξ i, pow_one]
  refine ⟨Rs, ι, fun k => algebraMap (LocalLiftingRing.OE E) Rs.R ϖ * X' k,
    { memS := ?_, memX := fun k => mul_mem_uniformizerMulMaximal (hXm k), ex := ?_, un := ?_, der := ?_, triv := ?_ }⟩
  · intro s hs
    have hs' : s ∈ Ideal.span (Set.range a) := hspan ▸ Ideal.subset_span hs
    have hle : Ideal.span (Set.range a) ≤ (pwM ϖ Rs).comap ι :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Ideal.mem_comap.2 (by rw [hξ' i]; exact mul_mem_uniformizerMulMaximal (hξm i)))
    exact Ideal.mem_comap.1 (hle hs')
  · intro C φ x hφ hx
    choose w hw hwe using fun i => exists_eq_mul_of_mem_uniformizerMulMaximal (hφ (a i) (haS i))
    choose x' hx' hxe using fun k => exists_eq_mul_of_mem_uniformizerMulMaximal (hx k)
    obtain ⟨v, hv1, hv2, -⟩ := hex C φ x' w hx' hw (fun i => by rw [pow_one]; exact hwe i)
    exact ⟨v, hv1, fun k => by rw [map_mul, AlgHom.commutes, hv2, hxe k]⟩
  · intro C v v' hp hι hX
    refine hext C v v' hι (fun k => cancel hϖ hp ?_) (fun i => cancel hϖ hp ?_)
    · have := hX k
      simp only [map_mul, AlgHom.commutes] at this
      exact this
    · have := congrArg (fun f => f (a i)) hι
      simp only [AlgHom.comp_apply, hξ' i, map_mul, AlgHom.commutes] at this
      exact this
  · intro d D hD hι hX
    refine DerivationOnGenerators.der_gen d (Set.range ι ∪ Set.range X' ∪ Set.range ξ) (fun C v v' hvv => hext C v v'
      (AlgHom.ext fun y => hvv _ (Or.inl (Or.inl ⟨y, rfl⟩))) (fun k => hvv _ (Or.inl (Or.inr ⟨k, rfl⟩)))
      (fun i => hvv _ (Or.inr ⟨i, rfl⟩))) D hD ?_
    rintro t ((⟨y, rfl⟩ | ⟨k, rfl⟩) | ⟨i, rfl⟩)
    · exact hι y
    · have := hX k
      rw [der_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (coe_ne hϖ)
    · have := hι (a i)
      rw [hξ' i, der_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (coe_ne hϖ)
  · intro B x hx
    obtain ⟨v, hv1, hv2, hv3⟩ := hex B x 0 0 (fun _ => zero_mem _) (fun _ => zero_mem _)
      (fun i => by rw [hx _ (haS i), Pi.zero_apply, mul_zero])
    refine ⟨v, hv1, fun d hdX hdS C s hs => hext C _ _ ?_ (fun k => ?_) (fun i => ?_)⟩
    · refine AlgHom.ext fun y => ?_
      show s (v (ι y)) = Algebra.ofId (LocalLiftingRing.OE E) C.R (d (ι y))
      rw [← AlgHom.comp_apply v ι, hv1]
      exact congrArg (fun f => f y) hs
    · have h0 : d (X' k) = 0 := by
        have := hdX k
        rw [pt_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (unif_ne hϖ)
      show s (v (X' k)) = Algebra.ofId (LocalLiftingRing.OE E) C.R (d (X' k))
      rw [hv2, h0, Pi.zero_apply, map_zero, map_zero]
    · have h0 : d (ξ i) = 0 := by
        have := hdS (a i) (haS i)
        rw [hξ' i, pt_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (unif_ne hϖ)
      show s (v (ξ i)) = Algebra.ofId (LocalLiftingRing.OE E) C.R (d (ξ i))
      rw [hv3, h0, Pi.zero_apply, map_zero, map_zero]

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace PrincipalUnitNormBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem pre {j : Qb →+* Qp p} {P : Ideal Zb} {k : Fld} (hj : PadicHodge.Ind j P) {g : G} (hg : g ∈ loc k P) :
    ∃ γ ∈ PadicHodge.localGaloisComap j k P, PadicHodge.res j γ = g := by
  have : g ∈ (PadicHodge.res j).range := by rw [(PadicHodge.trans p).range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := this
  exact ⟨γ, hg, rfl⟩

theorem mem_of_norm {ϖ o : LocalLiftingRing.OE E} (hU : FramedDeformation.Unif ϖ) {n : ℕ}
    (h : ‖(o : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ n) : o ∈ FramedDeformation.spanAlgebraMapPow ϖ n (LocalLiftingRing.OE E) := by
  rw [FramedDeformation.spanAlgebraMapPow, Ideal.mem_span_singleton]
  refine LocalLiftingRing.dvd_of_norm ?_ ?_
  · simpa using pow_ne_zero n (fun e : ((ϖ : LocalLiftingRing.OE E) : Qp p) = 0 =>
      CongruentPairPoints.unifNe hU (Subtype.ext (by simpa using e)))
  · simpa [norm_pow] using h

theorem norm_le_of_mem {ϖ o : LocalLiftingRing.OE E} {n : ℕ} (h : o ∈ FramedDeformation.spanAlgebraMapPow ϖ n (LocalLiftingRing.OE E)) :
    ‖(o : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ n := by
  rw [FramedDeformation.spanAlgebraMapPow, Ideal.mem_span_singleton] at h
  simpa [norm_pow] using LocalLiftingRing.norm_of_dvd h

theorem nb {θ r δ : Qp p} {B : ℝ} (hθ : ‖θ‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) (h1 : ‖r - δ‖ ≤ B) (h2 : ‖θ - 1‖ ≤ B) :
    ‖θ * r - δ‖ ≤ B := by
  rw [show θ * r - δ = θ * (r - δ) + (θ - 1) * δ by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans h1
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hδ).trans h2

theorem ent_mem {n : Type} [Fintype n] {R : Type} [CommRing R] (I : Ideal R) (A M B : Matrix n n R)
    (h : ∀ i j, M i j ∈ I) (i j : n) : (A * M * B) i j ∈ I := by
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l k)

theorem frame_mem {m : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (Y : GL (Fin m) (LocalLiftingRing.OE E)) (b : Bool) (M : FramedDeformation.BlockMatrix₃ m A.R)
    (y : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (I : Ideal (LocalLiftingRing.OE E)) (h : ∀ s t, y ((frB A Y b M - 1) s t) ∈ I) (s t : Fin m) :
    y (((if b then M.toBlocks₁₁ else M.toBlocks₂₂) - 1) s t) ∈ I := by
  set N := (if b then M.toBlocks₁₁ else M.toBlocks₂₂) with hN
  set Ym := Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R) with hYm
  set Yi := (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) with hYi
  have e1 : Ym * Yi = 1 := by
    rw [hYm, hYi, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hF : frB A Y b M = Yi * N * Ym := rfl
  have eN : N - 1 = Ym * (frB A Y b M - 1) * Yi := by
    rw [hF]
    calc N - 1 = (Ym * Yi) * N * (Ym * Yi) - Ym * Yi := by rw [e1]; simp
      _ = Ym * (Yi * N * Ym - 1) * Yi := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have ey : ∀ X : Matrix (Fin m) (Fin m) A.R, y ((Ym * X * Yi) s t) =
      (Y.val * X.map y * (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val) s t := by
    intro X
    have := congrFun (congrFun (Matrix.map_mul (L := Ym * X) (M := Yi) (f := (y : A.R →+* LocalLiftingRing.OE E))) s) t
    rw [Matrix.map_mul (L := Ym) (M := X) (f := (y : A.R →+* LocalLiftingRing.OE E))] at this
    have a1 : Ym.map (y : A.R →+* LocalLiftingRing.OE E) = Y.val := by
      ext i j; simp [hYm]
    have a2 : Yi.map (y : A.R →+* LocalLiftingRing.OE E) = (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val := by
      ext i j; simp [hYi]
    rw [a1, a2] at this
    simpa using this
  rw [eN, ey]
  exact ent_mem I _ _ _ (fun i j => by simpa using h i j) s t

theorem sub_inl {m : ℕ} {R : Type} [CommRing R] (M : FramedDeformation.BlockMatrix₃ m R) (i j : Fin m) :
    (M - 1) (Sum.inl i) (Sum.inl j) = (M.toBlocks₁₁ - 1) i j := by
  by_cases e : i = j <;> simp [Matrix.toBlocks₁₁, e]

theorem sub_inr {m : ℕ} {R : Type} [CommRing R] (M : FramedDeformation.BlockMatrix₃ m R) (i j : Fin m) :
    (M - 1) (Sum.inr i) (Sum.inr j) = (M.toBlocks₂₂ - 1) i j := by
  by_cases e : i = j <;> simp [Matrix.toBlocks₂₂, e]

theorem norm_coe_integer_le_one₁₀ (o : PadicHodge.OE E) : ‖(o : Qp p)‖ ≤ 1 := o.2.2

theorem th_bd {θ : PadicHodge.OE E} {a : ℕ} (h : (p : PadicHodge.OE E) ^ (a + 2) ∣ θ - 1) : ‖(θ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ a := by
  obtain ⟨u, hu⟩ := h
  have e : (θ : Qp p) - 1 = (p : Qp p) ^ (a + 2) * (u : Qp p) := by
    have := congrArg (fun o : PadicHodge.OE E => (o : Qp p)) hu
    simpa using this
  have hp1 : ‖(p : Qp p)‖ ≤ 1 := by
    have : (p : Qp p) = ((p : ℚ_[p]) : Qp p) := by simp
    rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one.le
  rw [e, norm_mul, norm_pow]
  calc ‖(p : Qp p)‖ ^ (a + 2) * ‖(u : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ (a + 2) :=
        mul_le_of_le_one_right (by positivity) (norm_coe_integer_le_one₁₀ u)
    _ ≤ ‖(p : Qp p)‖ ^ a := pow_le_pow_of_le_one (norm_nonneg _) hp1 (by omega)

theorem norm_p_pow_le_norm_pow_of_dvd {ϖ sc : LocalLiftingRing.OE E} {a n : ℕ} (h1 : sc ∣ (p : LocalLiftingRing.OE E) ^ a) (h2 : sc ∈ FramedDeformation.spanAlgebraMapPow ϖ n (LocalLiftingRing.OE E)) :
    ‖(p : Qp p)‖ ^ a ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ n := by
  have := LocalLiftingRing.norm_of_dvd h1
  have e : (((p : LocalLiftingRing.OE E) ^ a : LocalLiftingRing.OE E) : Qp p) = (p : Qp p) ^ a := by simp
  rw [e, norm_pow] at this
  exact this.trans (norm_le_of_mem h2)

end
end PrincipalUnitNormBound
end PeriodModule
end
section

open IsLocalRing

namespace PeriodModule
namespace PowerIdealLeMaximal
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem spanAlgebraMapPow_le_maximalIdeal (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ϖ : LocalLiftingRing.OE E) (c : ℕ) (hϖ : FramedDeformation.Unif ϖ) (hc : c ≠ 0) :
    FramedDeformation.spanAlgebraMapPow ϖ c B.R ≤ maximalIdeal B.R := by
  unfold FramedDeformation.spanAlgebraMapPow
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.pow_mem_of_mem _ (B.lam ϖ hϖ.1) c (Nat.pos_of_ne_zero hc)

end PowerIdealLeMaximal

theorem discResHolds (p : ℕ) [Fact p.Prime] : DiscRes p := by
  intro E _ B t ϖ c hD hϖ
  have ht : t ∈ maximalIdeal B.R := hD.mem 0
  have hm : algebraMap (LocalLiftingRing.OE E) B.R (ϖ ^ c) * t ∈ maximalIdeal B.R := Ideal.mul_mem_left _ _ ht
  obtain ⟨ψ, -, hψ⟩ := (hD.up B (fun v => v.elim) (fun _ => algebraMap (LocalLiftingRing.OE E) B.R (ϖ ^ c) * t)
    (fun _ => hm)).exists
  refine ⟨ψ, hψ 0, fun b₀ hb₀ x => ?_⟩
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have : FramedDeformation.spanAlgebraMapPow ϖ 0 B.R = ⊤ := by
      unfold FramedDeformation.spanAlgebraMapPow; rw [pow_zero, Ideal.span_singleton_one]
    rw [this]; exact Submodule.mem_top
  have hJ := PowerIdealLeMaximal.spanAlgebraMapPow_le_maximalIdeal B ϖ c hϖ hc.ne'
  let Q := LocalLiftingRing.A.quotientCompleteLocal B (FramedDeformation.spanAlgebraMapPow ϖ c B.R) hJ
  let π : B.R →ₐ[LocalLiftingRing.OE E] Q.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (FramedDeformation.spanAlgebraMapPow ϖ c B.R)
  have h0 : (0 : Q.R) ∈ maximalIdeal Q.R := Ideal.zero_mem _
  have e1 : π.comp ψ = π.comp ((Algebra.ofId (LocalLiftingRing.OE E) B.R).comp b₀) := by
    refine (hD.up Q (fun v => v.elim) (fun _ => 0) (fun _ => h0)).unique ⟨fun v => v.elim, fun i => ?_⟩ ⟨fun v => v.elim, fun i => ?_⟩
    · show π (ψ t) = 0
      rw [hψ 0]
      refine (Ideal.Quotient.eq_zero_iff_mem (I := FramedDeformation.spanAlgebraMapPow ϖ c B.R)).2 ?_
      rw [map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · show π (algebraMap (LocalLiftingRing.OE E) B.R (b₀ t)) = 0
      rw [hb₀, map_zero, map_zero]
  have e2 := congrArg (fun f : B.R →ₐ[LocalLiftingRing.OE E] Q.R => f x) e1
  simp only [AlgHom.comp_apply] at e2
  have e3 : (Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ c B.R)) (ψ x) =
      (Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ c B.R)) (algebraMap (LocalLiftingRing.OE E) B.R (b₀ x)) := e2
  exact Ideal.Quotient.eq.1 e3

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule

open PrincipalUnitNormBound in
theorem jCg_holds (p : ℕ) [Fact p.Prime] : JCg p := by
  intro E _ m D Em Tp Pd eV Yc ϖ sc a c nB blk θ ρe y₀ y₁ yS hD hU hPd hk hP hρ hsc hsc2 hc hθ hρe0 hρe1 hmap
    hout hyS hySr hAt
  obtain ⟨Rp, ρp, f, hA⟩ := hAt
  have hpa := norm_p_pow_le_norm_pow_of_dvd hsc hsc2
  have s1 : ∀ v, ∀ g ∈ loc D.L (Pd.P v), ∀ s t,
      y₁ ((Pd.ρ v g - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) := by
    intro v g hg s t
    rw [← hk] at hg
    obtain ⟨γ, hγ, rfl⟩ := pre (hPd.ind v) hg
    apply mem_of_norm hU
    have e1 := congrFun (congrFun (hmap 1 v γ hγ) s) t
    simp only [Matrix.map_apply, one_ne_zero, if_false] at e1
    have eq : ((y₁ ((Pd.ρ v (res (Pd.j v) γ) - 1) s t) : LocalLiftingRing.OE E) : Qp p) =
        (((θ v (blk v s) γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v γ).val s t : PadicHodge.OE E) : Qp p) -
          (if s = t then 1 else 0) := by
      rw [← hρe1 v γ hγ s t, ← e1]
      by_cases h : s = t <;> simp [h]
    have e0 : ((((ρe 0 v γ).val - 1) s t : PadicHodge.OE E) : Qp p) =
        (((ρe 0 v γ).val s t : PadicHodge.OE E) : Qp p) - (if s = t then 1 else 0) := by
      by_cases h : s = t <;> simp [h]
    rw [eq]
    refine nb (norm_coe_integer_le_one₁₀ _) (by split_ifs <;> simp) (by rw [← e0]; exact hρe0 v γ hγ s t) ?_
    exact (th_bd (hθ v (blk v s) γ hγ)).trans hpa
  have hL : ∀ P : D.PlacesAboveResidueChar₂, AutomorphyLiftingStatement.loc D.L P.1.1 ≤ Gal D.L := fun _ => inf_le_right
  have s2 : ∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t,
      y₁ ((D.ρ (Sum.inl P.1) h - 1) s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) := by
    intro P h hh s t
    have hbk : ∀ b : Bool, ∀ i j, y₁ (((if b then (D.ρ (Sum.inl P.1) h).toBlocks₁₁ else
        (D.ρ (Sum.inl P.1) h).toBlocks₂₂) - 1) i j) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) := by
      intro b i j
      set v := eV.symm (P, b) with hv
      have ev : eV v = (P, b) := by simp [hv]
      have hPv : Pd.P v = P.1.1 := by rw [hP v, ev]
      have hh' : h ∈ loc D.L (Pd.P v) := by rw [hPv]; exact hh
      have hf := hρ v h hh'
      rw [ev] at hf
      exact frame_mem (Yc v) b (D.ρ (Sum.inl P.1) h) y₁ _ (fun s t => by rw [← hf]; exact s1 v h hh' s t) i j
    have hev := (hA.1.1 P).gh.ev h hh (hL P hh)
    have hD2 := hA.2 P h hh
    rcases s with i | i <;> rcases t with j | j
    · have := hbk true i j
      simp only [if_true] at this
      rw [sub_inl]; exact this
    · have e : (D.ρ (Sum.inl P.1) h - 1) (Sum.inl i) (Sum.inr j) = 0 := by
        rw [← hD2]
        have := congrFun (congrFun hev.1 i) j
        simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this
        simp [this]
      rw [e, map_zero]; exact Ideal.zero_mem _
    · have e : (D.ρ (Sum.inl P.1) h - 1) (Sum.inr i) (Sum.inl j) = 0 := by
        rw [← hD2]
        have := congrFun (congrFun hev.2 i) j
        simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this
        simp [this]
      rw [e, map_zero]; exact Ideal.zero_mem _
    · have := hbk false i j
      simp only [Bool.false_eq_true, if_false] at this
      rw [sub_inr]; exact this
  have s3 : ∀ x, y₁ x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := by
    let S := LocalLiftingRing.integersCompleteLocal E hD.fd
    have hJ : FramedDeformation.spanAlgebraMapPow ϖ (c + 1) S.R ≤ maximalIdeal S.R := PowerIdealLeMaximal.spanAlgebraMapPow_le_maximalIdeal S ϖ (c + 1) hU (by omega)
    let Q := LocalLiftingRing.A.quotientCompleteLocal S (FramedDeformation.spanAlgebraMapPow ϖ (c + 1) S.R) hJ
    let π : S.R →ₐ[LocalLiftingRing.OE E] Q.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (FramedDeformation.spanAlgebraMapPow ϖ (c + 1) S.R)
    have hσ := fun w => FramedDeformation.CiA1.isContinuousLift_map₂ (B := Q) (hD.locR.1 w) (π.comp y₀)
    obtain ⟨F, -, hu⟩ := hD.locR.2 Q _ hσ
    have e0 := hu (π.comp y₀) (fun w g hg => rfl)
    have key : ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, ∀ s t,
        y₁ (D.ρ w g s t) - y₀ (D.ρ w g s t) ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E) := by
      intro w g hg s t
      rcases w with P | v
      · by_cases hp : (p : Zb) ∈ P.1
        · have hg' : g ∈ loc D.L P.1 := ⟨hg.1, hD.split P.1 P.2 hg⟩
          have h1 := s2 ⟨P, hp⟩ g hg' s t
          have h2 := hyS ((D.ρ (Sum.inl P) g - 1 : FramedDeformation.BlockMatrix₃ m D.R₀.R) s t)
          have h3 := hySr ⟨P, hp⟩ g hg' s t
          have h4 : y₁ ((1 : FramedDeformation.BlockMatrix₃ m D.R₀.R) s t) = y₀ ((1 : FramedDeformation.BlockMatrix₃ m D.R₀.R) s t) := by
            by_cases h : s = t <;> simp [Matrix.one_apply, h]
          have e : y₁ (D.ρ (Sum.inl P) g s t) - y₀ (D.ρ (Sum.inl P) g s t) =
              y₁ ((D.ρ (Sum.inl P) g - 1) s t) + (yS ((D.ρ (Sum.inl P) g - 1) s t) -
                y₀ ((D.ρ (Sum.inl P) g - 1) s t)) - yS ((D.ρ (Sum.inl P) g - 1) s t) := by
            simp only [Matrix.sub_apply, map_sub, h4]; ring
          rw [e]
          refine Ideal.sub_mem _ (Ideal.add_mem _ (CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) h1) h2) ?_
          simp only at h3
          rw [h3]; exact Ideal.zero_mem _
        · have := congrFun (congrFun (hout (Sum.inl P) (fun P' e => by cases e; exact hp) g hg) s) t
          simp only [Matrix.map_apply] at this
          rw [this, sub_self]; exact Ideal.zero_mem _
      · have := congrFun (congrFun (hout (Sum.inr v) (fun P' e => by cases e) g hg) s) t
        simp only [Matrix.map_apply] at this
        rw [this, sub_self]; exact Ideal.zero_mem _
    have e1 := hu (π.comp y₁) (fun w g hg => by
      ext s t
      simp only [Matrix.map_apply]
      exact Ideal.Quotient.eq.2 (key w g hg s t))
    intro x
    exact Ideal.Quotient.eq.1 (congrArg (fun φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] Q.R => φ x) (e1.trans e0.symm))
  refine ⟨fun P h hh s t => CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (s2 P h hh s t), fun x => ?_⟩
  have e : y₁ x - yS x = (y₁ x - y₀ x) - (yS x - y₀ x) := by ring
  rw [e]
  exact CongruentPairPoints.spanAlgebraMapPow_le_of_le₃ ϖ (by omega) (Ideal.sub_mem _ (s3 x) (hyS x))

end PeriodModule
end
section

open PadicHodge IsLocalRing

namespace PeriodModule
namespace DerivationOfProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_sub_one_mem {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ} (W : Fin r → Rˣ)
    (h : ∀ l, ((W l : Rˣ) : R) - 1 ∈ I) : (((∏ l, W l : Rˣ)) : R) - 1 ∈ I := by
  rw [Units.coe_prod, ← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun l _ => (Ideal.Quotient.eq.mpr (h l)).trans (map_one _)

theorem der_one {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p}
    (h : DerAt d D) : D 1 = 0 := by
  have := h 1 1
  rw [mul_one, map_one d] at this
  simp only [OneMemClass.coe_one, one_mul] at this
  linear_combination -this

theorem der_prod {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p}
    (h : DerAt d D) {ι : Type*} (s : Finset ι) (f : ι → A.R) (hf : ∀ i ∈ s, D (f i) = 0) :
    D (∏ i ∈ s, f i) = 0 :=
  Finset.prod_induction _ (fun t => D t = 0) (fun a b ha hb => by rw [h, ha, hb]; simp) (der_one h) hf

end
end DerivationOfProducts
end PeriodModule
end
