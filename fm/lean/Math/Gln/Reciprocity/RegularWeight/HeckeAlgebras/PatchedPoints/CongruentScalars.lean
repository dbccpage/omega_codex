import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.OccurrenceTransport
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviOccurrence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearPoint
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LevelIdealCongruence
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] (J : Ideal A)
theorem alg_eq (n : ℕ) {a b : A} (h : a - b ∈ J ^ Λ.κ n) : algebraMap A (𝒬.WeylInvariantLevelRing J n) a = algebraMap A (𝒬.WeylInvariantLevelRing J n) b :=
  DiagonalFamilyEquivariance.inv_inj _ _ ((TwistedFamilyEquivariance.val_alg J n a).trans ((ZeroFamilyPoint.o_eq J n h).trans (TwistedFamilyEquivariance.val_alg J n b).symm))
variable {O : Type} [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) {σ K : Type} [CommRing K]
theorem al_eq_C_algebraMap (a : A) : Pk.𝒟.al σ a = fun n => MvPolynomial.C (algebraMap A (𝒬.WeylInvariantLevelRing J n) a) := by
  funext n
  show MvPolynomial.C (Pk.𝒟.s n a) = _
  rw [TwistedFamilyEquivariance.s_eq]
theorem al_eq_cR (a : A) : Pk.𝒟.al σ a = cR σ fun n => Pk.𝒟.s n a := rfl
theorem split (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K) (d : ℕ → A) (θ : A) (hd : ∀ n, d n - θ ∈ J ^ Λ.κ n) (y : ∀ n, 𝒬.WeylInvariantLevelRing J n) :
    ζ (fun n => MvPolynomial.C (algebraMap A (𝒬.WeylInvariantLevelRing J n) (d n) * y n)) = ζ (Pk.𝒟.al σ θ) * ζ (fun n => MvPolynomial.C (y n)) := by
  rw [← map_mul, al_eq_C_algebraMap]
  congr 1
  funext n
  rw [Pi.mul_apply, ← map_mul, alg_eq J n (hd n)]
omit Pk in
theorem map_C_eq_one_of_isE_zero (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K) (i : Fin q) (y : ∀ n, 𝒬.WeylInvariantLevelRing J n) (hy : ∀ n, 𝒬.IsElementarySymmetricInvariant J n i 0 (y n)) :
    ζ (fun n => MvPolynomial.C (y n)) = 1 := by
  have : (fun n => (MvPolynomial.C (y n) : MvPolynomial σ (𝒬.WeylInvariantLevelRing J n))) = 1 := by
    funext n
    have e : y n = 1 := DiagonalFamilyEquivariance.inv_inj _ _ ((hy n).trans (by rw [map_one]; simp only [NormFunctor.elementarySymmetricValue, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]))
    rw [e, map_one, Pi.one_apply]
  rw [this, map_one]
omit Pk in
theorem map_C_eq_zero_of_isE_of_lt (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K) (i : Fin q) (k : ℕ) (hk : m < k) (y : ∀ n, 𝒬.WeylInvariantLevelRing J n)
    (hy : ∀ n, 𝒬.IsElementarySymmetricInvariant J n i k (y n)) : ζ (fun n => MvPolynomial.C (y n)) = 0 := by
  have h0 : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ := Finset.powersetCard_eq_empty.2 (by simpa using hk)
  have : (fun n => (MvPolynomial.C (y n) : MvPolynomial σ (𝒬.WeylInvariantLevelRing J n))) = 0 := by
    funext n
    have e : y n = 0 := DiagonalFamilyEquivariance.inv_inj _ _ ((hy n).trans (by rw [map_zero]; simp only [NormFunctor.elementarySymmetricValue, h0, Finset.sum_empty]))
    rw [e, map_zero, Pi.zero_apply]
  rw [this, map_zero]
end
theorem esymm_zero_eq_one₂ {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) : NormFunctor.elementarySymmetricValue t 0 = 1 := by
  simp only [NormFunctor.elementarySymmetricValue, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
theorem esymm_eq_zero_of_lt₂ {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (k : ℕ) (hk : m < k) : NormFunctor.elementarySymmetricValue t k = 0 := by
  have h0 : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ := Finset.powersetCard_eq_empty.2 (by simpa using hk)
  simp only [NormFunctor.elementarySymmetricValue, h0, Finset.sum_empty]
theorem esy_unit_mul {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (θ : (OE E)ˣ) (t : Fin m → (OE E)ˣ) (k : ℕ) :
    NormFunctor.elementarySymmetricValue (fun a => (((θ * t a : (OE E)ˣ) : OE E) : Ql l)) k =
      (((θ : OE E) ^ k : OE E) : Ql l) * NormFunctor.elementarySymmetricValue (fun a => ((t a : OE E) : Ql l)) k := by
  rw [Subring.coe_pow, ← TwistedFamilyEquivariance.esymm_const_mul]
  simp only [Units.val_mul, Subring.coe_mul]
theorem mem_pow {A : Type} [CommRing A] {p a : A} {k : ℕ} (h : p ^ k ∣ a) : a ∈ Ideal.span {p} ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h
theorem inv_cong {A : Type} [CommRing A] {p : A} {a b : Aˣ} (h : p ∣ (a : A) - b) : p ∣ ((a⁻¹ : Aˣ) : A) - ((b⁻¹ : Aˣ) : A) := by
  have : ((a⁻¹ : Aˣ) : A) - ((b⁻¹ : Aˣ) : A) = ((a : A) - b) * -(((a⁻¹ : Aˣ) : A) * ((b⁻¹ : Aˣ) : A)) := by
    have h1 := a.mul_inv
    have h2 := b.mul_inv
    linear_combination ((b⁻¹ : Aˣ) : A) * h1 - ((a⁻¹ : Aˣ) : A) * h2
  rw [this]
  exact dvd_mul_of_dvd_left h _
end LevelIdealCongruence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TwoWeightOccurrence
theorem modAt (hMono : T.MonomialModuleProperties) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hO : CoefficientRingConditions l (OE E) E ϖ) (Lc : LocalDataAtPrime l (OE E) E) (N c : ℕ) (Δ : Submonoid (Lc.G N)) (hΔ : Δ = Lc.IwahoriDominantMonoid N) (β η : Lc.Emb → Fin N → ℤ)
    (H : ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (Lc.IwahoriDominantMonoid N) (Lc.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c, LocalDataAtPrime.Pts β η 𝔞) :
    ∃ (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) Δ (Lc.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c) (M : ProfiniteCoefficientModule (OE E) Δ), LocalDataAtPrime.Pts β η 𝔟 ∧
      IsMono 𝔟 PowerSeries.constantCoeff Set.univ M := by
  subst hΔ
  obtain ⟨𝔟, h𝔟⟩ := H
  have hG : CompleteLocalCoefficient (OE E) (PowerSeries.constantCoeff (PowerSeries.C ϖ)) := by
    rw [PowerSeries.constantCoeff_C]
    exact ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩
  obtain ⟨⟨M, hM⟩, -⟩ := hMono _ (OE E) _ _ _ _ _ 𝔟 PowerSeries.constantCoeff hG
  exact ⟨𝔟, M, h𝔟, hM⟩
theorem dvd_unitaryWeight {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (η : Emb × Bool → Fin m → ℤ) (d : ℤ) (h : ∀ e i, d ∣ η e i)
    (e : Emb) (x : Fin (2 * m)) : d ∣ wtU pl o η 0 e x := by
  unfold wtU
  simp only [add_zero, sub_zero]
  split_ifs <;> exact h _ _
theorem small_mem {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : CoefficientRingConditions l (OE E) E ϖ) (o : OE E)
    (h : ‖(o : Ql l)‖ < 1) : algebraMap _ (OE E) o ∈ Ideal.span {ϖ} := EsymmSmallMembership.small_mem hO.irr o h
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem mods (hMod : T.ModEx) (hMono : T.MonomialModuleProperties) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (hok : X.Ok J) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∃ c : ℕ, ∀ η : X.Lc.dbl.Emb → Fin Rank.r → ℤ, (∀ e i, (M₀ : ℤ) ∣ η e i) →
      (∀ β : X.Lc.dbl.Emb → Fin Rank.r → ℤ,
        ∃ (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c) (M : ProfiniteCoefficientModule (OE E) X.PG.Δ),
          LocalDataAtPrime.Pts β η 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M) ∧
      ∀ (β : X.Lc.dbl.Emb → Fin Rank.r → ℤ) (o : X.Lc.V → Bool),
        ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (X.Lc.IwahoriDominantMonoid (2 * Rank.r)) (X.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c,
          LocalDataAtPrime.Pts (wtU X.Lc.pl o β Rank.r) (wtU X.Lc.pl o η 0) 𝔞 := by
  obtain ⟨C₁, M₁, h₁, H₁⟩ := hMod l (OE E) E X.ϖ X.Lc.dbl hok.coefficientConditions Rank.r
  obtain ⟨C₂, M₂, h₂, H₂⟩ := hMod l (OE E) E X.ϖ X.Lc hok.coefficientConditions (2 * Rank.r)
  refine ⟨M₁ * M₂, Nat.mul_pos h₁ h₂, max C₁ C₂, fun η hη => ⟨fun β => ?_, fun β o => ?_⟩⟩
  · exact modAt hMono hok.coefficientConditions X.Lc.dbl Rank.r _ X.PG.Δ hok.kg.2 β η
      (H₁ _ (le_max_left _ _) β η fun e i => dvd_trans (by push_cast; exact dvd_mul_right _ _) (hη e i))
  · exact H₂ _ (le_max_right _ _) _ _
      (dvd_unitaryWeight X.Lc.pl o η _ fun e i => dvd_trans (by push_cast; exact dvd_mul_left _ _) (hη e i))
theorem nonvanishing_of_occurrence (hFib : T.FibreTowerFinite) (hExt : T.ExtPt) (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) (hMC : T.LimitIndependentOfConstant) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r)
    (hok : X.Ok J) {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) (GLq L Rank.r) U R) (D : ℕ) (hI : 𝒳.I = Ideal.span {X.ϖ})
    (hF : FinAll (Y := GLLines L Rank.r) 𝒳 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D) (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (R n)) →+* Ql l)
    (hcon : ∀ o, ζ (𝒳.al _ o) = o) {c c' : ℕ} (β η η' : X.Lc.dbl.Emb → Fin Rank.r → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c)
    (𝔟' : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c') (M M' : ProfiniteCoefficientModule (OE E) X.PG.Δ)
    (hp : LocalDataAtPrime.Pts β η 𝔟) (hp' : LocalDataAtPrime.Pts β η' 𝔟') (hm : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M)
    (hm' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M') (u₀ : (OE E)ˣ) :
    (((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th (.inl ()) (X.ϖ ^ X.h * u₀))).OccursInCohomology U (RingHom.ker ζ) →
      ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M').cone (𝒳.th (.inl ()) (X.ϖ ^ X.h * u₀))).L U j)) ∧
    ((∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th (.inl ()) (X.ϖ ^ X.h * u₀))).L U j)) →
      ((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M').cone (𝒳.th (.inl ()) (X.ϖ ^ X.h * u₀))).OccursInCohomology U (RingHom.ker ζ)) := by
  obtain ⟨hd, hv⟩ := DiagonalOccurrence.matrix_diagonal_and_dvd hIw hPts X J hok β η 𝔟 hp
  obtain ⟨hd', hv'⟩ := DiagonalOccurrence.matrix_diagonal_and_dvd hIw hPts X J hok β η' 𝔟' hp'
  have e := fun j => hMC l (OE E) E X.ϖ X.Lc.dbl hok.coefficientConditions Rank.r (GLq L Rank.r) (IxG X.Lc.V Rank.r) (GLLines L Rank.r) X.PG U R 𝒳
    IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp c c' β η η' 𝔟 𝔟' M M' (𝒳.th (.inl ()) (X.ϖ ^ X.h * u₀)) j hp hp' hm hm'
  refine ⟨fun ho => ?_, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨j, hj⟩ := (DiagonalOccurrence.occurs_iff_limit_nonvanishing hFib hExt hok.coefficientConditions 𝒳 X.PG _ _ D _ _ 𝔟 M _ X.h u₀ hI hF hm hd hv ζ hcon).1 ho
    obtain ⟨f⟩ := e j
    exact ⟨j, OccurrenceTransport.nz_equiv _ f hj⟩
  · obtain ⟨f⟩ := e j
    exact (DiagonalOccurrence.occurs_iff_limit_nonvanishing hFib hExt hok.coefficientConditions 𝒳 X.PG _ _ D _ _ 𝔟' M' _ X.h u₀ hI hF hm' hd' hv' ζ hcon).2 ⟨j, OccurrenceTransport.nz_equiv _ f hj⟩
end TwoWeightOccurrence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ShiftedWeightPoint
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
structure ShiftedWeightPoint₂ (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (S' : Finset (Pl L)) (J' : LvJ L Rank.r)
    (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (θ₀ : Fin q → (OE E)ˣ) (τ : PlaceRankIndex q Rank.r → (OE E)ˣ)
    (M' : ProfiniteCoefficientModule (OE E) X.PG.Δ) : Type 1 where
  𝒬₁ : GlobalLevelData Λ Rank.r (GLa L Rank.r)
  ix₁ : ∀ n, 𝒬₁.I n → Pl L × ℕ × Bool
  x : ℕ → Fin q → (OE E)ˣ
  Pk : CochainPackage 𝒬₁ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (TwistedFamilyEquivariance.cTw q Rank.r x)
  ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) →+* Ql l
  generalLinearData : GeneralLinearGlobalData 𝒬₁ J' ix₁
  all : ∀ n w k b, w ∉ S' → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix₁ n i = (w, k, b)
  hx : ∀ n i, X.ϖ ^ Λ.κ n ∣ (x n i : OE E) - θ₀ i
  occ : ((Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M').cone
    (Pk.𝒟.th (.inl ()) (χp (X.PG.t (.inl ())) * (X.ϖ ^ X.h * X.u₀)))).OccursInCohomology U (RingHom.ker ζ)
  con : ∀ o, ζ (Pk.𝒟.al _ o) = o
  val : ∀ b, ζ b ∈ OE E
  vU : ∀ a, ζ (fun _ => MvPolynomial.X a) = ((χp (X.PG.t a) : OE E) : Ql l) * X.ζ fun _ => MvPolynomial.X a
  vT : ∀ (i : ∀ n, 𝒬.I n) (i₁ : ∀ n, 𝒬₁.I n), (∀ n, ix n (i n) = ix₁ n (i₁ n)) →
    ζ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) ((χ (heckeLocalElement (ix₁ n (i₁ n))))⁻¹ : (OE E)ˣ) *
      𝒬₁.tW X.I n (MvPolynomial.X (i₁ n)))) = X.vT i
  vE : ∀ (i : Fin q) k, ζ (fun n => MvPolynomial.C (EsymmPermutationInvariance.ek 𝒬₁ X.I n i k)) =
    NormFunctor.elementarySymmetricValue (fun a => (((θ₀ i * τ (i, a) : (OE E)ˣ) : OE E) : Ql l)) k
set_option maxHeartbeats 1000000 in
theorem pt3 (hQgl : T.AuxiliaryLevelDataExists) (hLev : T.LevelChange) (hKer : T.KerMap) (hOP : T.OccurrenceForPoints) (hOR : T.OccurrenceTransferCorrespondence) (hSN : T.SemilinearNatMapKilling) (hTw : T.Twist)
    (hMT : T.ModTw) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) (hr : 0 < Rank.r) (hok : X.Ok J) (hgl : GeneralLinearGlobalData 𝒬 J ix) (hg : IsHyperspecialOutsideLevel l J S)
    (hpk : HasPackages Λ (OE E) X.I X.η) (hval : ∀ b, X.ζ b ∈ OE E) (norms_le_uniformBound : HasAllSplitOperators X ix S τ τc)
    (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (hsub : S ⊆ S') (hoffQ : ∀ n i, Λ.w n i ∉ S') (hg' : IsHyperspecialOutsideLevel l J' S') (hle : ∀ w, J' w ≤ J w)
    (hatl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r ∧ J' w = J w) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ)
    (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ) (htw : TwistingCharacterData X J' χ χp sh θ₀ θ₁) {c : ℕ} (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ)
    (𝔟 𝔟' : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c)
    (M M' : ProfiniteCoefficientModule (OE E) X.PG.Δ) (hp : LocalDataAtPrime.Pts X.β η 𝔟) (hp' : LocalDataAtPrime.Pts (fun e i => X.β e i - sh e) η 𝔟')
    (hm : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M) (hm' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M')
    (ho : ((X.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (X.Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * X.u₀))).OccursInCohomology U
      (RingHom.ker X.ζ)) : Nonempty (ShiftedWeightPoint₂ X ix S' J' χ χp θ₀ τ M') := by
  obtain ⟨𝒬₁, ix₁, Pk₁, ζ₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    LimitNonvanishingStepOne.k1 hQgl hLev hKer hOP hOR hSN X J S ix τ τc hr hok hgl hg hpk norms_le_uniformBound S' J' hsub hoffQ hg' hle hatl M _ ho
  haveI := (hQgl.1 L Rank.r l q U Λ J' S' hg' fun n => ⟨hgl.inj n, hoffQ n⟩).2.2.1
  obtain ⟨x, Pk₂, ζ₂, b1, b2, b3, b4, b5, b6, b7⟩ := LimitNonvanishingStepTwo.k2 hTw X J hok hr hpk 𝒬₁ ix₁ Pk₁ J' S' a1 a2 hg'
    (DiagonalFamilyEquivariance.generalLinearAtP_of_le hok.generalLinearAtP₂ hle fun w hw => (hatl w hw).2) χ χp htw.lev htw.rat ζ₁ M _ a5
  obtain ⟨ζ₃, c1, c2, c3, c4⟩ := LimitNonvanishingStepThree.k3 hMT X J hok Pk₂.𝒟 χp sh htw.alg η 𝔟 𝔟' M M' hp hp' hm hm' _ ζ₂ b2
  have d1 : ∀ o, ζ₁ (Pk₁.𝒟.al _ o) = o := fun o => (a7 o).trans (hok.con o)
  have d2 : ∀ o, ζ₂ (Pk₂.𝒟.al _ o) = o := fun o => (b4 o).trans (d1 o)
  have hx : ∀ n i, X.ϖ ^ Λ.κ n ∣ (x n i : OE E) - θ₀ i := fun n i => b1 n i ⟨0, hr⟩ ▸ htw.atQ n i ⟨0, hr⟩
  refine ⟨⟨𝒬₁, ix₁, x, Pk₂, ζ₃, a1, a3, hx, c1, fun o => ?_, fun b => ?_, fun a => ?_, fun i i₁ h => ?_, fun i k => ?_⟩⟩
  · exact (c3 fun n => Pk₂.𝒟.s n o).trans (d2 o)
  · obtain ⟨b', e1⟩ := c2 b
    obtain ⟨b'', e2⟩ := b3 b'
    obtain ⟨b''', e3⟩ := a6 b''
    rw [e1, e2, e3]
    exact hval _
  · rw [c4 a, d2, b5, a8]
  · exact (c3 _).trans ((b6 i₁).trans (a9 i i₁ h))
  · refine (c3 _).trans ((b7 _ i k fun n => EsymmPermutationInvariance.isE_ek 𝒬₁ X.I n i k).trans ?_)
    rw [LevelIdealCongruence.split X.I Pk₁ ζ₁ (fun n => (x n i : OE E) ^ k) ((θ₀ i : OE E) ^ k)
      (fun n => LevelIdealCongruence.mem_pow (dvd_trans (hx n i) (sub_dvd_pow_sub_pow _ _ k))), d1, LevelIdealCongruence.esy_unit_mul]
    refine congrArg _ ?_
    refine (a10 (fun _ => NormFunctor.elementarySymmetricValue (fun a => AddMonoidAlgebra.single (Pi.single (i, a) 1) (1 : OE E)) k) (fun n => EsymmPermutationInvariance.ek 𝒬 X.I n i k) _
      (fun n => (EsymmPermutationInvariance.laurent_esy_single 𝒬 X.I n i k).symm) (fun n => (EsymmPermutationInvariance.laurent_esy_single 𝒬₁ X.I n i k).symm)).trans ?_
    exact norms_le_uniformBound.rt i k _ fun n => EsymmPermutationInvariance.isE_ek 𝒬 X.I n i k
end ShiftedWeightPoint
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ElementarySymmetricValues
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem val_c (hChi : FrameSplitStatements.HeckeCharacterCongruence) (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) (norms_le_uniformBound : HasAllSplitOperators X ix S τ τc) (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (hsub : S ⊆ S')
    (hg' : IsHyperspecialOutsideLevel l J' S') (hc : ∀ n i, Λ.w n i ∉ S' ∧ cP (Λ.w n i) ∉ S' ∧ cP (Λ.w n i) ≠ Λ.w n i) (hQ : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j)
    (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ)
    (htw : TwistingCharacterData X J' χ χp sh θ₀ θ₁) (M' : ProfiniteCoefficientModule (OE E) X.PG.Δ) (P : ShiftedWeightPoint.ShiftedWeightPoint₂ X ix S' J' χ χp θ₀ τ M') (i : Fin q) (k : ℕ) (h0 : 0 < k)
    (hk : k ≤ Rank.r) (j : ∀ n, P.𝒬₁.I n) (hj : ∀ n, P.ix₁ n (j n) = (cP (Λ.w n i), k, true)) :
    P.ζ (fun n => MvPolynomial.C (P.𝒬₁.tW X.I n (MvPolynomial.X (j n)))) =
      NormFunctor.elementarySymmetricValue (fun a => (((θ₁ i * τc (i, a) : (OE E)ˣ) : OE E) : Ql l)) k := by
  have hex := fun n => norms_le_uniformBound.all n (cP (Λ.w n i)) k true (fun h => (hc n i).2.1 (hsub h))
    (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact (hc n i).2.2.symm) (hQ n i) hk
  choose j₀ hj₀ using hex
  have e1 := (P.vT j₀ j fun n => (hj₀ n).trans (hj n).symm).trans (norms_le_uniformBound.rc i k j₀ h0 hj₀)
  have e2 := LevelIdealCongruence.split X.I P.Pk P.ζ (fun n => (((χ (heckeLocalElement (P.ix₁ n (j n))))⁻¹ : (OE E)ˣ) : OE E)) (((θ₁ i ^ k)⁻¹ : (OE E)ˣ) : OE E)
    (fun n => LevelIdealCongruence.mem_pow (LevelIdealCongruence.inv_cong (by rw [hj n]; exact hChi l E L q U Λ 𝒬 X J' S' χ χp sh θ₀ θ₁ htw hg' hc n i k hk)))
    (fun n => P.𝒬₁.tW X.I n (MvPolynomial.X (j n)))
  rw [LevelIdealCongruence.esy_unit_mul, ← e1, e2, P.con, ← mul_assoc, ← Subring.coe_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, Subring.coe_one, one_mul]
set_option maxHeartbeats 1000000 in
theorem mid (hChi : FrameSplitStatements.HeckeCharacterCongruence) (hQgl : T.AuxiliaryLevelDataExists) (hInc : T.ConjugatePlacesExtension) (hOP : T.OccurrenceForPoints) (hOR : T.OccurrenceTransferCorrespondence) (hSN : T.SemilinearNatMapKilling) (hSame : T.PackagesWithSameRelations)
    (hFib : T.FibreTowerFinite) (hExt : T.ExtPt) (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) (hMC : T.LimitIndependentOfConstant) (hBnd : T.GeneralLinearCohomologyBounds)
    (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) (hr : 0 < Rank.r) (hok : X.Ok J) (hgl : GeneralLinearGlobalData 𝒬 J ix) (hpk : HasPackages Λ (OE E) X.I X.η)
    (hpk₂ : ∀ Λ₂ : AuxiliaryLocalData L l (q + q) U, IsDbl Λ Λ₂ → HasPackages Λ₂ (OE E) X.I X.η ∧ HasPackages Λ₂ (OE E) X.I fun _ : Fin 1 => X.ϖ)
    (norms_le_uniformBound : HasAllSplitOperators X ix S τ τc) (hQ : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j) (M₀ : ℤ) (S' : Finset (Pl L)) (J' : LvJ L Rank.r)
    (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ)
    (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ) (hy : FrameSplitStatements.Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η) {c : ℕ}
    (𝔟' : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c) (M' : ProfiniteCoefficientModule (OE E) X.PG.Δ)
    (hp' : LocalDataAtPrime.Pts (fun e i => X.β e i - sh e) η 𝔟') (hm' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M')
    (hmod : ∀ o : X.Lc.V → Bool, ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (X.Lc.IwahoriDominantMonoid (2 * Rank.r)) (X.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg c,
      LocalDataAtPrime.Pts (wtU X.Lc.pl o (fun e i => X.β e i - sh e) Rank.r) (wtU X.Lc.pl o η 0) 𝔞)
    (P : ShiftedWeightPoint.ShiftedWeightPoint₂ X ix S' J' χ χp θ₀ τ M') : Nonempty (FrameSplitStatements.Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η) := by
  have hatg' : GeneralLinearAtP l X.Gl.jG J' X.PG := DiagonalFamilyEquivariance.generalLinearAtP_of_le hok.generalLinearAtP₂ hy.le fun w hw => (hy.atl w hw).2
  obtain ⟨Λ₂, 𝒬₂, ix₂, Pk₄, ζ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
    LimitNonvanishingStepFour.k4 hQgl hInc hOP hOR hSN X J hok hr hpk (fun Λ₂ h => (hpk₂ Λ₂ h).1) hQ hgl.inj S' J' hy.good hatg' hy.offQ hy.conjugation₂
      P.𝒬₁ P.ix₁ P.generalLinearData P.all P.x P.Pk M' _ P.ζ P.occ
  have hex : ∀ i, ∃ y : OE E, X.ϖ * y = X.η i * θ₀ i := fun i => by
    obtain ⟨y, e⟩ := hok.eta i
    exact ⟨y * θ₀ i, by rw [e, mul_assoc]⟩
  choose η' heta using hex
  haveI := (hQgl.1 L Rank.r l q U Λ J' S' hy.good fun n => ⟨hgl.inj n, hy.offQ n⟩).2.2.1
  obtain ⟨Pk₅⟩ := (hpk₂ Λ₂ a1).2.2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬₂ (T.cZero (m := Rank.r) η') hr a3
    (ZeroFamilyPoint.eqv_cZero η')
  obtain ⟨b1, b2⟩ := ZeroFamilyPoint.k5 hSame X hr Λ₂ 𝒬₂ P.x Pk₄ η' Pk₅ (ZeroFamilyPoint.P_eq X Λ₂ a1 𝒬₂ P.x θ₀ P.hx η' heta) M' _ ζ a6
  have con : ∀ o, ζ (Pk₅.𝒟.al _ o) = o := fun o => (congrArg ζ (b2 o)).trans ((a8 o).trans (P.con o))
  have hu : (χp (X.PG.t (.inl ())) : OE E) * (X.ϖ ^ X.h * X.u₀) = X.ϖ ^ X.h * ((χp (X.PG.t (.inl ())) * X.u₀ : (OE E)ˣ) : OE E) := by
    rw [Units.val_mul, mul_left_comm]
  rw [hu] at b1
  have hI : Pk₅.𝒟.I = Ideal.span {X.ϖ} := Pk₅.hD.I.trans (Pk₅.hE.I.trans Pk₅.hC.I)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  have hB := (hBnd L Rank.r l (q + q) 1 U Λ₂ 𝒬₂ J' S' ix₂ (OE E) (OE E) _ _ X.I _ _ Pk₅ X.PG X.Gl.jG hr a2 hy.good hatg'
    (fun _ => Ideal.mem_span_singleton_self _) hl).1
  have hc : ∀ n i, Λ.w n i ∉ S' ∧ cP (Λ.w n i) ∉ S' ∧ cP (Λ.w n i) ≠ Λ.w n i := fun n i =>
    ⟨hy.offQ n i, (DoubledPlacesFamily.dbl_w a1 n i).2 ▸ DoubledPlacesFamily.dbl_off a1 S' hy.offQ hy.conjugation₂ n (Fin.natAdd q i), hQ n i i⟩
  refine ⟨⟨Λ₂, 𝒬₂, ix₂, η', Pk₅, c, 𝔟', ζ, a1, a2, a4, a5, hatg', hp', hmod, con, fun b => ?_, fun N hN => ?_, fun a => (a9 a).trans (P.vU a),
    fun i i₂ h => ?_, fun i k y hy' => ?_, fun i k y hy' => ?_, heta⟩⟩
  · obtain ⟨b', e⟩ := a7 b
    rw [e]
    exact P.val _
  · exact (TwoWeightOccurrence.nonvanishing_of_occurrence hFib hExt hIw hPts hMC X J hok Pk₅.𝒟 _ hI hB ζ con _ η η 𝔟' 𝔟' M' N hp' hp' hm' hN _).1 b1
  · have hex := fun n => P.all n (ix₂ n (i₂ n)).1 (ix₂ n (i₂ n)).2.1 (ix₂ n (i₂ n)).2.2 (a5 n _).1 (a5 n _).2
      (fun a => (DoubledPlacesFamily.dbl_w a1 n a).1 ▸ (a2.ops n _).2.2.1 (Fin.castAdd q a)) (a2.ops n _).2.2.2.1
    choose i₁ hi₁ using hex
    have hi : ∀ n, P.ix₁ n (i₁ n) = ix₂ n (i₂ n) := hi₁
    refine (a10 (fun n => (((χ (heckeLocalElement (ix n (i n))))⁻¹ : (OE E)ˣ) : OE E)) i₁ i₂ hi).trans ?_
    have := P.vT i i₁ fun n => (h n).trans (hi n).symm
    simp only [hi, ← h] at this
    exact this
  · refine (a11 (fun _ => NormFunctor.elementarySymmetricValue (fun a => AddMonoidAlgebra.single (Pi.single (i, a) 1) (1 : OE E)) k)
      (fun n => EsymmPermutationInvariance.ek P.𝒬₁ X.I n i k) y (fun n => (EsymmPermutationInvariance.laurent_esy_single P.𝒬₁ X.I n i k).symm) fun n => ?_).trans (P.vE i k)
    rw [EsymmPermutationInvariance.extendLaurent_esymm, EsymmPermutationInvariance.laurent_esy_single]
    exact hy' n
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [LevelIdealCongruence.esymm_zero_eq_one₂]; exact LevelIdealCongruence.map_C_eq_one_of_isE_zero X.I ζ _ y hy'
    rcases Nat.lt_or_ge Rank.r k with hk | hk
    · rw [LevelIdealCongruence.esymm_eq_zero_of_lt₂ _ k hk]; exact LevelIdealCongruence.map_C_eq_zero_of_isE_of_lt X.I ζ _ k hk y hy'
    have hex := fun n => P.all n (cP (Λ.w n i)) k true (hc n i).2.1 (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact (hc n i).2.2.symm) (hQ n i) hk
    choose j hj using hex
    exact (a12 i k j y hj hy').trans (val_c hChi X S ix τ τc norms_le_uniformBound S' J' hy.sub hy.good hc hQ χ χp sh θ₀ θ₁ hy.tw M' P i k h0 hk j hj)
end ElementarySymmetricValues
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
set_option maxHeartbeats 1000000 in
theorem FrameSplitStatements.frameFirstHalfOf_holds : FrameSplitStatements.FrameFirstHalfOf := by
  intro hChi hHas hCE hPk hQgl hLev hKer hTw hMT hMC hInc hSame hOP hOR hSN hExt hFib hBnd hMod hMono hIw hPts l q _
  obtain ⟨n₁, h₁⟩ := hHas hCE hPk l 1
  obtain ⟨n₂, h₂⟩ := hHas hCE hPk l q
  refine ⟨fun k => max (n₁ k) (n₂ k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hs hr hok hgl hg hS hQ hix τ τc hval norms_le_uniformBound
  have s1 : T.Slow Λ n₁ := fun n => (hs n).imp id fun h => le_trans (le_max_left _ _) h
  have s2 : T.Slow Λ n₂ := fun n => (hs n).imp id fun h => le_trans (le_max_right _ _) h
  have hsm := TwoWeightOccurrence.small_mem hok.coefficientConditions
  have hη : ∀ a, X.η a ∈ X.I := fun a => Ideal.mem_span_singleton.mpr (hok.eta a)
  have hpk := h₂ E hok.fd (OE E) X.I X.η L q U Λ hη hsm s2
  have hpk₂ : ∀ Λ₂ : AuxiliaryLocalData L l (q + q) U, IsDbl Λ Λ₂ → HasPackages Λ₂ (OE E) X.I X.η ∧ HasPackages Λ₂ (OE E) X.I fun _ : Fin 1 => X.ϖ := fun Λ₂ hd =>
    ⟨h₂ E hok.fd (OE E) X.I X.η L (q + q) U Λ₂ hη hsm fun n => by rw [hd.κ]; exact s2 n,
      h₁ E hok.fd (OE E) X.I _ L (q + q) U Λ₂ (fun _ => Ideal.mem_span_singleton_self _) hsm fun n => by rw [hd.κ]; exact s1 n⟩
  obtain ⟨M₀, hM₀, c, H⟩ := TwoWeightOccurrence.mods hMod hMono X J hok
  refine ⟨M₀, by exact_mod_cast hM₀, fun S' J' χ χp sh θ₀ θ₁ η hy => ?_⟩
  obtain ⟨H₁, H₂⟩ := H η hy.dvd
  obtain ⟨𝔟, M, hp, hm⟩ := H₁ X.β
  obtain ⟨𝔟', M', hp', hm'⟩ := H₁ fun e i => X.β e i - sh e
  obtain ⟨C₀, η₀, 𝔟₀, N₀, hp₀, hm₀, hj⟩ := hok.occ
  have hI : X.Pk.𝒟.I = Ideal.span {X.ϖ} := X.Pk.hD.I.trans (X.Pk.hE.I.trans X.Pk.hC.I)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  have hB := (hBnd L Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ X.I X.η _ X.Pk X.PG X.Gl.jG hr hgl hg hok.generalLinearAtP₂ hη hl).1
  have ho := (TwoWeightOccurrence.nonvanishing_of_occurrence hFib hExt hIw hPts hMC X J hok X.Pk.𝒟 _ hI hB X.ζ hok.con X.β η₀ η 𝔟₀ 𝔟 N₀ M hp₀ hp hm₀ hm X.u₀).2 hj
  obtain ⟨P⟩ := ShiftedWeightPoint.pt3 hQgl hLev hKer hOP hOR hSN hTw hMT X J S ix τ τc hr hok hgl hg hpk hval norms_le_uniformBound S' J' hy.sub hy.offQ hy.good
    hy.le hy.atl χ χp sh θ₀ θ₁ hy.tw η 𝔟 𝔟' M M' hp hp' hm hm' ho
  exact ElementarySymmetricValues.mid hChi hQgl hInc hOP hOR hSN hSame hFib hExt hIw hPts hMC hBnd X J S ix τ τc hr hok hgl hpk hpk₂ norms_le_uniformBound
    (fun n i => (hQ n i).2) _ S' J' χ χp sh θ₀ θ₁ η hy 𝔟' M' hp' hm' (H₂ _) P
end Classicality

end
end
