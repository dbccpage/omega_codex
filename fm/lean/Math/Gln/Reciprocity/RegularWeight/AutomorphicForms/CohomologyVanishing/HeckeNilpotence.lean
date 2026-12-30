import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.FiniteEndomorphismPolynomial
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GeometricDatumPullback
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.CompletedIntegers
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TwistedLatticeFiltration
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.IntegersDiscreteValuation
section

open CategoryTheory Classicality
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TrivialPieceAnnihilator
open KernelIdealTransfer HeckeFinitenessDatum 

abbrev subgroupToAmbientHom (G : NormalLevelGroupDatum) : G.Γ₂ →* G.𝒢 := (G.ι.comp G.Γ'.subtype).comp G.Γ₂.subtype

def cohBd (G : NormalLevelGroupDatum) (l b : ℕ) : ℕ :=
  Nat.card (groupCohomology (ArithmeticGroupCohomology.funRep (Cos (subgroupToAmbientHom G) G.Kp) (Rep.of (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1))))) b)

def cohSum (G : NormalLevelGroupDatum) (l : ℕ) : ℕ := ∑ b ∈ Finset.range (G.D + 1), cohBd G l b

def uPol (Λ : Type) [CommRing Λ] (N C : ℕ) : Polynomial Λ := (Polynomial.X ^ N - Polynomial.X) ^ C

theorem cosetCoef_map {𝒢 R S : Type} [Group 𝒢] [CommRing R] [CommRing S] (f : R →+* S) (K : Subgroup 𝒢)
    (w : MonoidAlgebra R 𝒢) (x : 𝒢) : ArithmeticGroupCohomology.cosetCoef K (MonoidAlgebra.mapRingHom 𝒢 f w) x = f (ArithmeticGroupCohomology.cosetCoef K w x) := by
  unfold ArithmeticGroupCohomology.cosetCoef
  rw [map_sum]
  simp only [MonoidAlgebra.coeff_mapRingHom]
  refine Finset.sum_subset (fun h hh => ?_) (fun h hh hn => ?_)
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff, MonoidAlgebra.coeff_mapRingHom] at hh ⊢
    exact ⟨fun h0 => hh.1 (by rw [h0, map_zero]), hh.2⟩
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff, MonoidAlgebra.coeff_mapRingHom, not_and] at hh hn
    by_contra h0
    exact hn h0 hh.2

theorem mapRingHom_zKer {𝒢 R : Type} [Group 𝒢] [CommRing R] (s : Finset 𝒢) :
    MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom R) (zKer ℤ s) = zKer R s := by
  simp [zKer, map_sum]

theorem op_uP {𝒢 R : Type} [Group 𝒢] [CommRing R] (Kp : Subgroup 𝒢) (s : Finset 𝒢)
    (hz : zKer R s ∈ (ArithmeticGroupCohomology.Level.triv R Kp).hecke) (N C : ℕ) :
    (zKerPolynomialAction Kp s hz).op (uPol R N C) = MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom R) ((zKer ℤ s ^ N - zKer ℤ s) ^ C) := by
  simp [zKerPolynomialAction_op, uPol, map_pow, map_sub, mapRingHom_zKer]

theorem sameOp (l : ℕ) {𝒢 Λ : Type} [Group 𝒢] [CommRing Λ] (Kp : Subgroup 𝒢) (s : Finset 𝒢)
    (hz : zKer Λ s ∈ (ArithmeticGroupCohomology.Level.triv Λ Kp).hecke) (hz' : zKer (ZMod (l ^ 1)) s ∈ (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) Kp).hecke)
    (N C : ℕ) : SameOp (zKerPolynomialAction Kp s hz) (zKerPolynomialAction Kp s hz') {uPol Λ N C} (Ideal.span {uPol (ZMod (l ^ 1)) N C}) false := by
  intro t ht
  rw [Set.mem_singleton_iff] at ht
  subst ht
  refine ⟨uPol (ZMod (l ^ 1)) N C, Ideal.subset_span rfl, fun g => ArithmeticGroupCohomology.cosetCoef Kp ((zKer ℤ s ^ N - zKer ℤ s) ^ C) g,
    fun g => ⟨?_, ?_⟩⟩
  · rw [op_uP, cosetCoef_map]; rfl
  · rw [op_uP, cosetCoef_map]; simp

theorem normal₂ (G : NormalLevelGroupDatum) : G.Γ₂.Normal := ⟨fun n hn g => by
  have hg : G.e (G.ι g) ∈ G.K := (G.sp.memG g).1 g.2
  have hnK : G.e (G.ι n) ∈ G.K := (G.sp.memG n).1 n.2
  have h1 : (⟨_, hnK⟩ : G.K) ∈ G.K'.subgroupOf G.K := by
    rw [Subgroup.mem_subgroupOf]; exact (G.mem₂ n).1 hn
  have := G.nrm.conj_mem _ h1 ⟨_, hg⟩
  rw [Subgroup.mem_subgroupOf] at this
  refine (G.mem₂ _).2 ?_
  simpa using this⟩

theorem finIdx₂ (G : NormalLevelGroupDatum) : G.Γ₂.FiniteIndex := by
  have h : G.Γ₂ = (G.K'.subgroupOf G.K).comap (ExactSequenceFiniteness.sPartHom G.sp) := by
    ext γ
    rw [G.mem₂, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    rfl
  refine ⟨?_⟩
  rw [h, Subgroup.index_comap]
  refine mt (Subgroup.relIndex_eq_zero_of_le_right le_top) ?_
  rw [Subgroup.relIndex_top_right]
  exact G.fi

theorem rho_eq (G : NormalLevelGroupDatum) (l : ℕ) {T : Type} [CommRing T] [Algebra (ZMod (l ^ 1)) T]
    (a : (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).Act T) :
    ArithmeticGroupCohomology.Fn.rho a (ZMod (l ^ 1)) (subgroupToAmbientHom G) = AutomorphicCohomology.coefficientRepresentation a (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1))) (subgroupToAmbientHom G) := by
  ext γ f g
  rfl

theorem coh_card (hF : FinTop) (G : NormalLevelGroupDatum) (l : ℕ) {T : Type} [CommRing T] [Algebra (ZMod (l ^ 1)) T]
    (a : (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).Act T) (b : ℕ) [NeZero (l ^ 1)] :
    Finite (ArithmeticGroupCohomology.coh a (ZMod (l ^ 1)) (subgroupToAmbientHom G) b) ∧ Nat.card (ArithmeticGroupCohomology.coh a (ZMod (l ^ 1)) (subgroupToAmbientHom G) b) = cohBd G l b := by
  have hc : ArithmeticGroupCohomology.coh a (ZMod (l ^ 1)) (subgroupToAmbientHom G) b =
      AutomorphicCohomology.coefficientCohomology a (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1))) (subgroupToAmbientHom G) b := by
    simp only [ArithmeticGroupCohomology.coh, ArithmeticGroupCohomology.coef, AutomorphicCohomology.coefficientCohomology, AutomorphicCohomology.coefficientModule, rho_eq]
  rw [hc]
  have e1 := CosetFunctionCohomology.cohTrans a (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1))) (subgroupToAmbientHom G) (fun _ => rfl) b
  have e0 := CosetFunctionCohomology.cohTrans (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).scalarHeckeAction
    (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1))) (subgroupToAmbientHom G) (fun _ => rfl) b
  have hf0 := ((hF (ZMod (l ^ 1)) (ZMod (l ^ 1)) G.Γ₂ G.𝒢 (ZMod (l ^ 1)) G.Y (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp)
    (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).scalarHeckeAction 1 (subgroupToAmbientHom G) _ G.D G.geo₂ rfl b).2.1 inferInstance).1
  have hf0' : Finite (RestrictScalars (ZMod (l ^ 1)) (ZMod (l ^ 1))
      (AutomorphicCohomology.coefficientCohomology (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).scalarHeckeAction (1 : Representation (ZMod (l ^ 1)) G.Γ₂ (ZMod (l ^ 1)))
        (subgroupToAmbientHom G) b)) := hf0
  have hfin := @Finite.of_equiv _ _ hf0' e0.toEquiv
  exact ⟨@Finite.of_equiv _ _ hfin e1.toEquiv.symm, Nat.card_congr e1.toEquiv⟩

theorem natCast_zero (l : ℕ) : ((l : ℕ) : Polynomial (ZMod (l ^ 1))) = 0 := by
  rw [← map_natCast Polynomial.C, (ZMod.natCast_eq_zero_iff l (l ^ 1)).2 (by simp), map_zero]

theorem cohBd_le_cohSum (G : NormalLevelGroupDatum) (l b : ℕ) (hb : b ≤ G.D) : cohBd G l b ≤ cohSum G l :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hb))

theorem kills₂ (hF : FinTop) (hA : TorsionEndomorphismNilpotence) (G : NormalLevelGroupDatum) (l : ℕ) [Fact l.Prime] (s : Finset G.𝒢)
    (hz : zKer (ZMod (l ^ 1)) s ∈ (ArithmeticGroupCohomology.Level.triv (ZMod (l ^ 1)) G.Kp).hecke) (b : ℕ) (hb : b ≤ G.D) :
    Kills (Ideal.span {uPol (ZMod (l ^ 1)) (l ^ (cohSum G l).factorial) (cohSum G l)})
      (ArithmeticGroupCohomology.coh (zKerPolynomialAction G.Kp s hz) (ZMod (l ^ 1)) (subgroupToAmbientHom G) b) := by
  have : NeZero (l ^ 1) := ⟨by simp [(Fact.out : l.Prime).ne_zero]⟩
  obtain ⟨hfin, hcard⟩ := coh_card hF G l (zKerPolynomialAction G.Kp s hz) b
  intro t ht x
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  rw [mul_smul]
  suffices h : ∀ y : ArithmeticGroupCohomology.coh (zKerPolynomialAction G.Kp s hz) (ZMod (l ^ 1)) (subgroupToAmbientHom G) b,
      uPol (ZMod (l ^ 1)) (l ^ (cohSum G l).factorial) (cohSum G l) • y = 0 by rw [h, smul_zero]
  intro y
  let φ := Module.toAddMonoidEnd (Polynomial (ZMod (l ^ 1))) (ArithmeticGroupCohomology.coh (zKerPolynomialAction G.Kp s hz) (ZMod (l ^ 1)) (subgroupToAmbientHom G) b)
  have hk : ∀ h : ArithmeticGroupCohomology.coh (zKerPolynomialAction G.Kp s hz) (ZMod (l ^ 1)) (subgroupToAmbientHom G) b, l • h = 0 := fun h => by
    rw [← Nat.cast_smul_eq_nsmul (Polynomial (ZMod (l ^ 1))), natCast_zero, zero_smul]
  have := hA l _ (cohSum G l) hk (hcard ▸ cohBd_le_cohSum G l b hb) (φ Polynomial.X)
  have h2 : φ (uPol (ZMod (l ^ 1)) (l ^ (cohSum G l).factorial) (cohSum G l)) = 0 := by
    simp only [uPol, map_pow, map_sub]; exact this
  exact congrArg (fun f : AddMonoid.End _ => f y) h2


end TrivialPieceAnnihilator
end IntegralDuality
end
end
section

open CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace PermutationPieceAnnihilator
open KernelIdealTransfer HeckeFinitenessDatum  TrivialPieceAnnihilator
set_option maxHeartbeats 1000000 in
theorem piece (hV : TorsionCoefficientVanishing₂) (hF : FinTop) (hA : TorsionEndomorphismNilpotence) (G : NormalLevelGroupDatum) (l : ℕ) [Fact l.Prime] {Λ N : Type} [CommRing Λ]
    [AddCommGroup N] [Module Λ N] (ρ : Representation Λ G.Γ' N) (htr : ∀ γ ∈ G.Γ₂, ∀ v, ρ γ v = v)
    (hl : ∀ v : N, l • v = 0) (s : Finset G.𝒢) (H1 : ∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ G.Kp → h = h')
    (H2 : ∀ k ∈ G.Kp, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ G.Kp) (b : ℕ) (hb : b ≤ G.D)
    (v : AutomorphicCohomology.coefficientCohomology (zKerPolynomialAction G.Kp s (zKer_mem_hecke (Λ := Λ) G.Kp s H1 H2)) ρ (G.ι.comp G.Γ'.subtype) b) :
    uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l) ^ (b + 1) • v = 0 := by
  have hz' := zKer_mem_hecke (Λ := ZMod (l ^ 1)) G.Kp s H1 H2
  have := hV Λ (Polynomial Λ) G.Γ' G.𝒢 N G.Kp (zKerPolynomialAction G.Kp s (zKer_mem_hecke (Λ := Λ) G.Kp s H1 H2)) ρ
    (G.ι.comp G.Γ'.subtype) l 1 G.D G.Γ₂ (Polynomial (ZMod (l ^ 1))) (zKerPolynomialAction G.Kp s hz')
    {uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l)} (Ideal.span {uPol (ZMod (l ^ 1)) (l ^ (cohSum G l).factorial) (cohSum G l)})
    (normal₂ G) (finIdx₂ G) htr (Fact.out : l.Prime).pos (fun v => by rw [pow_one]; exact hl v) (sameOp l G.Kp s _ hz' _ _)
    (fun b hb => kills₂ hF hA G l s hz' b hb) b hb
  have hm : uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l) ^ (b + 1) ∈
      Ideal.span {uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l)} ^ (b + 1) :=
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  exact this _ hm v

def subgroupPermHom {K : Type} [Group K] (K' : Subgroup K) {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (κ : Representation Λ K N) : K' →* Equiv.Perm N where
  toFun k :=
    { toFun := κ k
      invFun := κ (k : K)⁻¹
      left_inv := fun v => by
        show (κ (k : K)⁻¹ * κ k) v = v
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun v => by
        show (κ k * κ (k : K)⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; rfl }
  map_one' := Equiv.ext fun v => by simp
  map_mul' a b := Equiv.ext fun v => by simp [map_mul]

theorem subgroupPermHom_apply {K : Type} [Group K] (K' : Subgroup K) {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (κ : Representation Λ K N) (k : K') (v : N) : subgroupPermHom K' κ k v = κ k v := rfl

theorem fixed_ne {K : Type} [Group K] (K' : Subgroup K) {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
    [Finite N] (l : ℕ) [Fact l.Prime] (κ : Representation Λ K N) (hl : ∀ v : N, l • v = 0)
    (hK' : ∀ k ∈ K', ∃ m : ℕ, κ k ^ l ^ m = 1) (hN : Nontrivial N) : ∃ v : N, v ≠ 0 ∧ ∀ k ∈ K', κ k v = v := by
  have hG : IsPGroup l (subgroupPermHom K' κ).range := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    obtain ⟨m, hm⟩ := hK' k k.2
    refine ⟨m, Subtype.ext (Equiv.ext fun v => ?_)⟩
    rw [Subgroup.coe_pow, ← map_pow, Subgroup.coe_one, Equiv.Perm.coe_one, id, subgroupPermHom_apply, Subgroup.coe_pow, map_pow, hm]
    rfl
  have hdvd : l ∣ Nat.card N := by
    obtain ⟨v, hv⟩ := exists_ne (0 : N)
    rw [← addOrderOf_eq_prime (hl v) hv]
    exact addOrderOf_dvd_natCard v
  have h0 : (0 : N) ∈ MulAction.fixedPoints (subgroupPermHom K' κ).range N := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    show subgroupPermHom K' κ k 0 = 0
    rw [subgroupPermHom_apply, map_zero]
  obtain ⟨w, hw, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd h0
  refine ⟨w, hne.symm, fun k hk => ?_⟩
  have := hw ⟨subgroupPermHom K' κ ⟨k, hk⟩, ⟨_, rfl⟩⟩
  exact this

section dev
variable {K : Type} [Group K] {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]

def subgroupFixedSubmodule (K' : Subgroup K) (κ : Representation Λ K N) : Submodule Λ N where
  carrier := {v | ∀ k ∈ K', κ k v = v}
  add_mem' ha hb k hk := by rw [map_add, ha k hk, hb k hk]
  zero_mem' k hk := map_zero _
  smul_mem' c v hv k hk := by rw [map_smul, hv k hk]

theorem subgroupFixedSubmodule_le_comap (K' : Subgroup K) [K'.Normal] (κ : Representation Λ K N) (g : K) :
    subgroupFixedSubmodule K' κ ≤ (subgroupFixedSubmodule K' κ).comap (κ g) := fun v hv k hk => by
  show κ k (κ g v) = κ g v
  have h := hv _ ((inferInstance : K'.Normal).conj_mem k hk g⁻¹)
  rw [map_mul, map_mul, inv_inv, Module.End.mul_apply, Module.End.mul_apply] at h
  have h2 := congrArg (κ g) h
  rwa [← Module.End.mul_apply (κ g) (κ g⁻¹), ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h2

def fixedVectorsRep (K' : Subgroup K) [K'.Normal] (κ : Representation Λ K N) : Representation Λ K (subgroupFixedSubmodule K' κ) where
  toFun g := (κ g).restrict (subgroupFixedSubmodule_le_comap K' κ g)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp)

theorem fixedVectorsRep_apply (K' : Subgroup K) [K'.Normal] (κ : Representation Λ K N) (g : K) (v : subgroupFixedSubmodule K' κ) :
    (fixedVectorsRep K' κ g v : N) = κ g v := rfl

theorem kill_mono {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] (w : T) {a a' : ℕ} (h : a ≤ a') (x : H)
    (hx : w ^ a • x = 0) : w ^ a' • x = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hx, smul_zero]

theorem kills_span {T H : Type} [CommRing T] [AddCommGroup H] [Module T H] (w : T) (h : ∀ x : H, w • x = 0) :
    WeightedShifting.Kills (Ideal.span {w}) H := fun t ht x => by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  rw [mul_smul, h, smul_zero]
end dev

end PermutationPieceAnnihilator
end IntegralDuality
end
end
section

open CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IntegralDuality
namespace FixedPointDevissage
open KernelIdealTransfer HeckeFinitenessDatum  TrivialPieceAnnihilator PermutationPieceAnnihilator

section ses
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]

theorem shortExact_coefficient_quotient {Kp : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T) (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N)
    (P : Submodule Λ N) (ρP : Representation Λ Γ P) (ρQ : Representation Λ Γ (N ⧸ P))
    (hf : ∀ γ x, P.subtype (ρP γ x) = ρ γ (P.subtype x)) (hg : ∀ γ x, P.mkQ (ρ γ x) = ρQ γ (P.mkQ x)) :
    (ShortComplex.mk _ _ (NonPolarizableAndCovers.J.ShortExactAnnihilation.comp_zero a ι ρP ρ ρQ P.subtype P.mkQ hf hg
      (fun x => (Submodule.Quotient.mk_eq_zero P).2 x.2))).ShortExact := by
  have hχ : ∀ k, ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ k).val = (1 : Λ) := fun _ => rfl
  refine AutomorphicCohomology.FunctionModuleExactness.shortExact_of _ (fun F F' h => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => ?_) (fun F hF => ?_) (fun F => ?_)
  · exact Subtype.ext (congrArg (fun E : ArithmeticGroupCohomology.Fn a N => E.val x) h)
  · have hx : ∀ x, F.val x ∈ P := fun x => by
      have := congrArg (fun E : ArithmeticGroupCohomology.Fn a (N ⧸ P) => E.val x) hF
      exact (Submodule.Quotient.mk_eq_zero P).1 this
    exact ⟨⟨fun x => ⟨F.val x, hx x⟩, fun k g => Subtype.ext (F.2 k g)⟩, ArithmeticGroupCohomology.Fn.ext (a := a) fun x => rfl⟩
  · let σ := Function.surjInv (Submodule.mkQ_surjective P)
    refine ⟨⟨fun x => σ (F.val x), fun k g => ?_⟩, ArithmeticGroupCohomology.Fn.ext (a := a) fun x => Function.surjInv_eq _ _⟩
    show σ (F.val (g * k)) = ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ k).val • σ (F.val g)
    have h : ArithmeticGroupCohomology.Fn.val (a := a) F (g * k) = ((ArithmeticGroupCohomology.Level.triv Λ Kp).χ k).val • ArithmeticGroupCohomology.Fn.val (a := a) F g := F.2 k g
    rw [h, hχ, one_smul, one_smul]
end ses

theorem devis (hV : TorsionCoefficientVanishing₂) (hF : FinTop) (hA : TorsionEndomorphismNilpotence) (G : NormalLevelGroupDatum) (l : ℕ) [Fact l.Prime] {Λ : Type} [CommRing Λ]
    (s : Finset G.𝒢) (H1 : ∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ G.Kp → h = h')
    (H2 : ∀ k ∈ G.Kp, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ G.Kp) (b : ℕ) (hb : b ≤ G.D) (n : ℕ) :
    ∀ (N : Type) [AddCommGroup N] [Module Λ N] [Finite N] (κ : Representation Λ G.K N), Nat.card N ≤ n →
    (∀ v : N, l • v = 0) → (∀ k : G.K, k.1 ∈ G.K' → ∃ m : ℕ, κ k ^ l ^ m = 1) →
    ∀ v : AutomorphicCohomology.coefficientCohomology (zKerPolynomialAction G.Kp s (zKer_mem_hecke (Λ := Λ) G.Kp s H1 H2)) (κ.comp (ExactSequenceFiniteness.sPartHom G.sp)) (G.ι.comp G.Γ'.subtype) b,
      uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l) ^ ((b + 1) * Nat.card N) • v = 0 := by
  have : (G.K'.subgroupOf G.K).Normal := G.nrm
  induction n with
  | zero =>
    intro N _ _ _ κ hc
    have : 0 < Nat.card N := Nat.card_pos
    omega
  | succ n ih =>
    intro N _ _ _ κ hc hl hK' v
    have hN1 : 0 < Nat.card N := Nat.card_pos
    by_cases htr : ∀ k : G.K, k.1 ∈ G.K' → κ k = 1
    · refine kill_mono _ (Nat.le_mul_of_pos_right _ hN1) v
        (piece hV hF hA G l (κ.comp (ExactSequenceFiniteness.sPartHom G.sp)) ?_ hl s H1 H2 b hb v)
      intro γ hγ w
      show κ (ExactSequenceFiniteness.sPartHom G.sp γ) w = w
      rw [htr _ ((G.mem₂ γ).1 hγ)]; rfl
    · have hnt : Nontrivial N := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        exact htr fun k _ => LinearMap.ext fun w => Subsingleton.elim _ _
      obtain ⟨w, hw0, hwf⟩ := fixed_ne (G.K'.subgroupOf G.K) l κ hl (fun k hk => hK' k hk) hnt
      let P := subgroupFixedSubmodule (G.K'.subgroupOf G.K) κ
      have hwP : w ∈ P := hwf
      let κQ := κ.quotient P (subgroupFixedSubmodule_le_comap _ κ)
      have hQfin : Finite (N ⧸ P) := Finite.of_surjective _ (Submodule.mkQ_surjective P)
      have hcard := Submodule.card_eq_card_quotient_mul_card P
      have hP2 : 1 < Nat.card P := by
        have : Nontrivial P := ⟨⟨⟨w, hwP⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card_iff_nontrivial.2 this
      have hQ0 : 0 < Nat.card (N ⧸ P) := Nat.card_pos
      have hQlt : Nat.card (N ⧸ P) < Nat.card N := by
        rw [hcard]; exact lt_mul_of_one_lt_left hQ0 hP2
      have hlQ : ∀ q : N ⧸ P, l • q = 0 := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P q
        rw [← map_nsmul, hl, map_zero]
      have hKQ : ∀ k : G.K, k.1 ∈ G.K' → ∃ m : ℕ, κQ k ^ l ^ m = 1 := fun k hk => by
        obtain ⟨m, hm⟩ := hK' k hk
        refine ⟨m, LinearMap.ext fun q => ?_⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P q
        rw [← map_pow]
        show P.mkQ (κ (k ^ l ^ m) x) = P.mkQ x
        rw [map_pow, hm]; rfl
      have ihQ := ih (N ⧸ P) κQ (by omega) hlQ hKQ
      have hlP : ∀ x : P, l • x = 0 := fun x => Subtype.ext (by simpa using hl x)
      have htrP : ∀ γ ∈ G.Γ₂, ∀ x : P, ((fixedVectorsRep _ κ).comp (ExactSequenceFiniteness.sPartHom G.sp)) γ x = x := fun γ hγ x =>
        Subtype.ext (x.2 _ ((G.mem₂ γ).1 hγ))
      have hX := shortExact_coefficient_quotient (zKerPolynomialAction G.Kp s (zKer_mem_hecke (Λ := Λ) G.Kp s H1 H2)) (G.ι.comp G.Γ'.subtype)
        (κ.comp (ExactSequenceFiniteness.sPartHom G.sp)) P ((fixedVectorsRep _ κ).comp (ExactSequenceFiniteness.sPartHom G.sp)) (κQ.comp (ExactSequenceFiniteness.sPartHom G.sp))
        (fun γ x => rfl) (fun γ x => rfl)
      have hkP := kills_span _ fun x => piece hV hF hA G l ((fixedVectorsRep _ κ).comp (ExactSequenceFiniteness.sPartHom G.sp)) htrP hlP s H1 H2 b hb x
      have hkQ := kills_span _ fun x => ihQ x
      have hk := NonPolarizableAndCovers.J.ShortExactAnnihilation.kills_mul_of_shortExact hX b _ _ hkP hkQ
      have := hk _ (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)) v
      rw [← pow_add] at this
      refine kill_mono _ ?_ v this
      calc (b + 1) + (b + 1) * Nat.card (N ⧸ P) = (b + 1) * (1 + Nat.card (N ⧸ P)) := by ring
        _ ≤ (b + 1) * Nat.card N := Nat.mul_le_mul_left _ (by omega)



theorem trB_of (hK : AutomorphicCohomology.ShK) (hC : Cmp) (hV : TorsionCoefficientVanishing₂) (hF : FinTop) (hI : IndBd) (hA : TorsionEndomorphismNilpotence) : TrB := by
  intro l _ G
  refine ⟨(cohSum G l).factorial, Nat.factorial_pos _, ?_⟩
  intro Λ M _ _ _ κ hfin hl hκ hK'
  refine ⟨(G.D + 1) * Nat.card M * cohSum G l, ?_⟩
  intro T _ _ 𝓜 ev t Z hIM hKer hZ j v
  by_cases hj : j ≤ G.D
  · obtain ⟨s, H1, H2, hE⟩ := transfer hK hC G κ hκ 𝓜 ev t Z hIM hKer hZ
    obtain ⟨E, hEt⟩ := hE j
    apply E.injective
    rw [map_zero, tr_poly E t Polynomial.X hEt]
    have hd := devis hV hF hA G l s H1 H2 j hj (Nat.card M) M κ le_rfl hl hK' (E v)
    have hp : (Polynomial.X ^ l ^ (cohSum G l).factorial - Polynomial.X : Polynomial Λ) ^ ((G.D + 1) * Nat.card M * cohSum G l) =
        uPol Λ (l ^ (cohSum G l).factorial) (cohSum G l) ^ ((G.D + 1) * Nat.card M) := by
      rw [uPol, ← pow_mul, mul_comm (cohSum G l)]
    rw [hp]
    exact kill_mono _ (Nat.mul_le_mul_right _ (by omega)) _ hd
  · obtain ⟨c, hc⟩ := hI Λ G.Γ G.𝒢 M G.Y G.ι G.K G.Kp G.Γ' G.e κ G.𝒮 G.D G.sp G.wa hκ G.geo G.ne j
    have := ((hc T 𝓜 ev hIM).1 (by omega)).1 G.Y G.ne
    exact Subsingleton.elim _ _

end FixedPointDevissage
end IntegralDuality
end
end
section

open ArithmeticGroupCohomology.Top (Cos)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace FiniteCosetRepresentatives
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]

theorem finReps (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (Γ₂ : Subgroup Γ) [Γ₂.FiniteIndex] (σ : Cos ι K) :
    ∃ F : Set (Γ × Cos (ι.comp Γ₂.subtype) K), F.Finite ∧
      ∀ γ (σ' : Cos (ι.comp Γ₂.subtype) K), (σ' : 𝒢 ⧸ K) = ((γ • σ : Cos ι K) : 𝒢 ⧸ K) →
        ∃ δ : Γ₂, (Γ₂.subtype δ * γ, δ • σ') ∈ F := by
  refine ⟨Set.range fun q : Γ ⧸ Γ₂ => ((q.out)⁻¹, (show Cos (ι.comp Γ₂.subtype) K from
    ((((q.out)⁻¹ • σ : Cos ι K)) : 𝒢 ⧸ K))), Set.finite_range _, fun γ σ' h => ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Γ₂ γ⁻¹
  refine ⟨k⁻¹, (QuotientGroup.mk γ⁻¹ : Γ ⧸ Γ₂), ?_⟩
  have e1 : ((QuotientGroup.mk γ⁻¹ : Γ ⧸ Γ₂).out)⁻¹ = (k : Γ)⁻¹ * γ := by rw [hk]; group
  refine Prod.ext (by simp [e1]) ?_
  simp only [e1]
  show _ = (k⁻¹ : Γ₂) • σ'
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective σ'
  change (QuotientGroup.mk t : 𝒢 ⧸ K) = QuotientGroup.mk (ι γ * s) at h
  change (QuotientGroup.mk (ι ((k : Γ)⁻¹ * γ) * s) : 𝒢 ⧸ K) = QuotientGroup.mk (ι (k⁻¹ : Γ₂) * t)
  rw [QuotientGroup.eq] at h ⊢
  convert K.inv_mem h using 1
  simp only [map_mul, map_inv, Subgroup.coe_inv]
  group

end FiniteCosetRepresentatives

theorem geoSub {Γ 𝒢 Y : Type} [Group Γ] [Group 𝒢] [MulAction Γ Y] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (𝒮 : InvariantDownwardFamily Γ Y)
    (n : ℕ) (Γ₂ : Subgroup Γ) [Γ₂.FiniteIndex] : HasGeo ι K 𝒮 n →
    HasGeo (ι.comp Γ₂.subtype) K (𝒮.comap Γ₂.subtype id fun _ _ => rfl) n := by
  rintro ⟨X, hX⟩
  have hc : Countable (Cos ι K) := X.nice.cnt
  have hc' : Countable (Cos (ι.comp Γ₂.subtype) K) := hc
  obtain ⟨X', u, hu⟩ := geometricDatum_pullback_holds Γ Γ₂ Y Y (Cos ι K) (Cos (ι.comp Γ₂.subtype) K) 𝒮
    (𝒮.comap Γ₂.subtype id fun _ _ => rfl) n X Γ₂.subtype id (fun σ => (σ : 𝒢 ⧸ K))
    Subtype.val_injective Function.bijective_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => Iff.rfl) hc'
    (FiniteCosetRepresentatives.finReps ι K Γ₂)
  refine ⟨X', fun h => ?_⟩
  obtain ⟨c, hc0, hb⟩ := hX h
  refine ⟨c, hc0, fun ℓ g x => ?_⟩
  rw [hu, hu]
  exact hb _ _ _

end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory Classicality
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel levelAwayFromPrime levelArithmeticSubgroup)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InducedLevelModule

section
variable {L : Fld} [NumberField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {O A 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

theorem indK {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (Jl : LvJ L m) (jp : GLa L m →* 𝒢) (hK𝒬 : 𝒬.K = levelAwayFromPrime l Jl)
    (hηJ : ∀ i, η i ∈ J) (hKq : ∀ g, g ∈ prodGL Jl ↔ g ∈ levelAwayFromPrime l Jl ∧ jp g ∈ Q.K) (hι : Q.ι = jp.comp (rationalToAdelicGL₅ L m))
    (sp : 𝒢 →* GLa L m) (hsp1 : ∀ y, jp (sp y) = y) (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1)
    (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) (a : FiniteCoefficientModule A Q.Δ) (ha : ∀ x ∈ Pk.𝒟.I, ∀ v : a.X, x • v = 0) (n : ℕ)
    (hn : CoefficientFunctorKernelLift.IsFiniteKilledByIdealPow Pk.𝒟 n a.X) :
    ∃ ev, AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L m) (prodGL Jl) (FunctionModelKernelOperator.kap Q a jp (prodGL Jl) fun k hk => ((hKq k).1 hk).2)
        (indRep Q (Pk.𝒟.F n) a) ev ∧
      ∀ (t : 𝒬.WeylInvariantLevelRing J n) (s : Finset (GLa L m)), (∀ h ∈ s, jp h = 1) →
        (∀ v z, Pk.g n (ModuleCat.of A a.X) (t • v) z = ∑ h ∈ s, Pk.g n (ModuleCat.of A a.X) v (h⁻¹ • z)) →
        AutomorphicCohomology.KerOp (Λ := A) (indRep Q (Pk.𝒟.F n) a) ev (MvPolynomial.C t) (∑ h ∈ s, Finsupp.single h 1) := by
  have : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) := ⟨fun γ k z =>
    show (rationalToAdelicGL₅ L m γ * ((show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹) : GLa L m) =
      rationalToAdelicGL₅ L m γ * (show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹ from (mul_assoc _ _ _).symm⟩
  have hη : ∀ i (v : a.X), η i • v = 0 := fun i v => ha _ (by rw [GeneralLinearInducedModel.dIdeal]; exact hηJ i) v
  have hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ := by
    have := hn.2
    rw [GeneralLinearInducedModel.dIdeal, GeneralLinearInducedModel.dKappa] at this
    exact this
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  let e0 : FX Q (Pk.𝒟.F n) a →+ (GLa L m → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)) :=
    Pk.g n (ModuleCat.of A a.X)
  have he := QuotientSection.fnId_of_reduction Q (Pk.𝒟.F n) a (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m)) 𝒬.K (J ^ Λ.κ n) hI e0
    (Pk.g_inj n _ hX hη).1 (fun f => (Pk.g_inj n _ hX hη).2 f)
    (fun u x z => CosetRepresentativeAction.g_nat Pk n hX hη hX hη (ModuleCat.ofHom u) x z)
    (fun γ x z => CosetRepresentativeAction.g_act Pk n _ hX hη γ x z)
  have hK' : 𝒬.K.map (MonoidHom.id (GLa L m)) = levelAwayFromPrime l Jl := by rw [Subgroup.map_id, hK𝒬]
  have hs : FunctionModelKernelOperator.SecD Q (rationalToAdelicGL₅ L m) (𝒬.K.map (MonoidHom.id (GLa L m))) jp sp := by
    refine ⟨hι, hsp1, fun y => ?_, hsp3⟩
    rw [hK']
    refine Subgroup.mem_iInf.2 fun w => ?_
    show localComponentGL w (sp y) ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jl w)
    split_ifs with hw
    · trivial
    · rw [hsp2 y w hw]; exact one_mem _
  refine ⟨_, FunctionModelKernelOperator.indM_indRep he hs (GeneralLinearInducedModel.smulAlg Pk Q a n) fun g => by rw [hK']; exact hKq g, fun t s hs1 hts => ?_⟩
  have hop : ∀ x z, e0 (t • x) z = (s.val.map fun h => e0 x (z * (MonoidHom.id (GLa L m) h⁻¹)⁻¹)).sum :=
    fun x z => hts x z
  have ht : ∀ x z, QuotientSection.eQ Q (Pk.𝒟.F n) a (J ^ Λ.κ n) hI e0 (t • x) z =
      (s.val.map fun h => QuotientSection.eQ Q (Pk.𝒟.F n) a (J ^ Λ.κ n) hI e0 x (z * h)).sum := fun x z => by
    rw [QuotientSection.opQ Q (Pk.𝒟.F n) a (MonoidHom.id (GLa L m)) (J ^ Λ.κ n) hI e0 t s.val hop x z]
    simp
  exact FunctionModelKernelOperator.kerOp_one he hs t s.val hs1 ht
end
end InducedLevelModule

namespace GroupDatumIdentification

theorem ev_one {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) :
    ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := by
  filter_upwards [Λ.lim.eventually (eventually_ge_atTop (Λ.κ 0 + 1))] with n hn
  rcases Nat.eq_zero_or_pos n with rfl | h
  · omega
  · exact h

def gDat [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (J₀ : LvJ L Rank.r)
    (hr : 0 < Rank.r) (pr : GLa L Rank.r →* GLa L Rank.r)
    (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1)
    (hsp : SPartProjection (rationalToAdelicGL₅ L Rank.r) (prodGL J₀) (levelAwayFromPrime l J₀) (levelArithmeticSubgroup l J₀) pr)
    (hwa : ∀ g, ∃ γ, pr (rationalToAdelicGL₅ L Rank.r γ * g) ∈ prodGL J₀)
    (hgeo : HasGeo ((rationalToAdelicGL₅ L Rank.r).comp (levelArithmeticSubgroup l J₀).subtype) (levelAwayFromPrime l J₀)
      ((InvariantSubspaceFamily.prop (stdRep L (Fin Rank.r))).spanDownwardFamily.comap (levelArithmeticSubgroup l J₀).subtype id fun _ _ => rfl)
      (Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1))
    (hnrm : ((NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀).subgroupOf (prodGL J₀)).Normal)
    (hfi : (NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀).relIndex (prodGL J₀) ≠ 0) : HeckeFinitenessDatum.NormalLevelGroupDatum :=
  let f : levelArithmeticSubgroup l J₀ →* prodGL J₀ :=
    { toFun := fun γ => ⟨pr (rationalToAdelicGL₅ L Rank.r γ.1), (hsp.memG γ.1).1 γ.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  haveI : ((NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀).subgroupOf (prodGL J₀)).FiniteIndex := ⟨hfi⟩
  haveI : (((NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀).subgroupOf (prodGL J₀)).comap f).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap, Subgroup.relIndex]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  { Γ := GLq L Rank.r
    𝒢 := GLa L Rank.r
    Y := GLLines L Rank.r
    ι := rationalToAdelicGL₅ L Rank.r
    K := prodGL J₀
    Kp := levelAwayFromPrime l J₀
    K' := NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀
    Γ' := levelArithmeticSubgroup l J₀
    e := pr
    𝒮 := (InvariantSubspaceFamily.prop (stdRep L (Fin Rank.r))).spanDownwardFamily
    D := Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1
    sp := hsp
    wa := hwa
    geo := hgeo
    ne := GeneralLinearInducedModel.nonempty_YG L _ hr
    le := inf_le_left
    nrm := hnrm
    fi := hfi
    ker := fun k hk hk1 => by
      refine Subgroup.mem_inf.2 ⟨hk, ?_⟩
      simp only [Subgroup.mem_iInf]
      intro w hw
      have := hpr k w
      rw [if_pos hw, hk1, map_one] at this
      show localComponentGL w k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r 1
      rw [← this]; exact one_mem _
    Γ₂ := ((NormalFiniteIndexLevel.levelOneCongruenceSubgroup L Rank.r l J₀).subgroupOf (prodGL J₀)).comap f
    mem₂ := fun γ => Iff.rfl
    geo₂ := IntegralDuality.geoSub _ _ _ _ _ hgeo }

theorem key_of [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {J₀ : LvJ L Rank.r} {E : Cf l}
    {q : ℕ} {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
    {X : GLmLevelInput l E L Λ 𝒬} {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (hOE : NormalFiniteIndexLevel.OpE) (hOT : NormalFiniteIndexLevel.OpT)
    (hE : TwistedLatticeFiltration.OcE) (hO : LevelLemmaSplit.OperatorActsAsMultiset) (hr : 0 < Rank.r) (hok : X.Ok J₀) (hgl : GeneralLinearGlobalData 𝒬 J₀ ix) (hgood : IsHyperspecialOutsideLevel l J₀ S)
    (hw : ∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) (x) (hx : RootHeckeOperators X ix x)
    (M : ModuleCat.{0} (OE E)) (hM : Finite M) (ha : ∀ v : M, X.ϖ • v = 0) (n : ℕ) (hn1 : 1 ≤ n) :
    ∃ (t : 𝒬.WeylInvariantLevelRing X.I n) (s : Finset (GLa L Rank.r)), x n = MvPolynomial.C t ∧
      (∀ h ∈ s, ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) ∧ (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ prodGL J₀ → h = h') ∧
      (∀ k ∈ prodGL J₀, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ prodGL J₀) ∧
      ∀ (v : ((X.Pk.𝒟.F n).obj M).V) (z : AdelicGLBiSet L Rank.r), X.Pk.g n M (t • v) z = ∑ h ∈ s, X.Pk.g n M v (h⁻¹ • z) := by
  rcases hx with ⟨i, k, y, hy, rfl⟩ | ⟨i, k, j, hk, hj, rfl⟩
  · obtain ⟨s, h1, h2, h3, h4⟩ := hOE hE l L J₀ E q U Λ 𝒬 X S ix hr hok hgl hgood hw M hM ha n hn1 i k (y n) (hy n)
    exact ⟨y n, s, rfl, h1, h2, h3, h4⟩
  · obtain ⟨s, h1, h2, h3, h4⟩ := hOT hO l L J₀ E q U Λ 𝒬 X S ix hr hok hgl hgood hw M hM ha n hn1 (j n) _ k (hj n) hk
    exact ⟨_, s, rfl, h1, h2, h3, h4⟩

set_option maxHeartbeats 1000000 in
theorem idC_of_parts (hNF : NormalFiniteIndexLevel.LevelNormalFiniteIndex) (hL : NormalFiniteIndexLevel.KpL) (hOE : NormalFiniteIndexLevel.OpE) (hOT : NormalFiniteIndexLevel.OpT) (hGD : NormalFiniteIndexLevel.GroupDatumNonempty)
    (hE : TwistedLatticeFiltration.OcE) (hO : LevelLemmaSplit.OperatorActsAsMultiset) : HeckeFinitenessDatum.CohomologyIdentification := by
  intro hsm hD _ l _ L _ _ J₀
  by_cases hg : 0 < Rank.r ∧ ∃ S, IsHyperspecialOutsideLevel l J₀ S
  swap
  · obtain ⟨G⟩ := hGD
    exact ⟨G, fun E q U _ Λ 𝒬 X S ix hr hok hgl hgood => absurd ⟨hr, S, hgood⟩ hg⟩
  obtain ⟨hr, S₀, hS₀⟩ := hg
  have hP : GLLevelSPartGeometry := IntegralDuality.packG
  have h2 := hP L Rank.r l J₀ S₀ hr hS₀
  obtain ⟨pr, hpr, hsp, hwa, hgeo⟩ := h2
  have h3 := hNF L Rank.r l J₀ S₀ hr hS₀
  obtain ⟨hnrm, hfi⟩ := h3
  refine ⟨gDat L l J₀ hr pr hpr hsp hwa hgeo hnrm hfi, ?_⟩
  intro E q U _ Λ 𝒬 X S ix hr' hok hgl hgood hw hκ x hx a ha
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer X.ϖ).1 hok.coefficientConditions.irr
  have hlϖ : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := hmax ▸ hok.coefficientConditions.pm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hlϖ
  have hl : ∀ v : a.X, l • v = 0 := by
    intro v
    have h1 : ((l : ℕ) : OE E) • v = 0 := by rw [← hc, mul_smul, ha, smul_zero]
    rwa [Nat.cast_smul_eq_nsmul] at h1
  obtain ⟨sp, hsp1, hsp2, -, hsp3⟩ := QuotientSection.secOf (fun w => localComponentGL w) (fun g g' hg => GeneralLinearInducedModel.glExt L _ hg)
    (UnitaryTraceFormula.ovP L l) pr hpr X.Gl.jG hok.generalLinearAtP₂.sur hok.generalLinearAtP₂.ker
  have hK0 : ∀ k ∈ prodGL J₀, X.Gl.jG k ∈ X.PG.K := fun k hk => ((hok.generalLinearAtP₂.lev k).1 hk).2
  have htr : ∀ k : prodGL J₀, (∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w k.1 = 1) →
      FunctionModelKernelOperator.kap X.PG a X.Gl.jG (prodGL J₀) hK0 k = 1 := fun k hk => by
    have h1 : X.Gl.jG k.1 = 1 := (hok.generalLinearAtP₂.ker _).2 hk
    rw [FunctionModelKernelOperator.kap_apply]
    have h2 : (⟨X.Gl.jG k.1, X.PG.le _ (hK0 _ k.2)⟩ : X.PG.Δ) = 1 := Subtype.ext h1
    rw [h2, map_one]
  have hel : ∀ k : GLa L Rank.r, pr k = 1 → ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w k = 1 := fun k hk w hw => by
    have := hpr k w
    rwa [if_pos hw, hk, map_one, eq_comm] at this
  have ha' : ∀ x ∈ X.Pk.𝒟.I, ∀ v : a.X, x • v = 0 := by
    intro x hx v
    rw [GeneralLinearInducedModel.dIdeal] at hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [mul_smul, ha, smul_zero]
  have : Finite a.X := a.fin
  have : Finite (Module.End (OE E) a.X) := Finite.of_injective _ LinearMap.coe_injective
  have : Finite (Module.End (OE E) a.X)ˣ := Finite.of_injective _ Units.val_injective
  refine ⟨hl, FunctionModelKernelOperator.kap X.PG a X.Gl.jG (prodGL J₀) hK0, fun k hk => htr k (hel _ hk), fun k hk => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hL hD L Rank.r l J₀ S₀ hr hS₀ (Module.End (OE E) a.X)ˣ
      (FunctionModelKernelOperator.kap X.PG a X.Gl.jG (prodGL J₀) hK0).toHomUnits
      (fun k hk => Units.ext (by simpa using htr k hk)) k hk
    refine ⟨e, ?_⟩
    have := congrArg Units.val he
    rw [Units.val_pow_eq_pow_val, Units.val_one] at this
    exact this
  filter_upwards [InducedFinitenessVanishing.klEv X.Pk.𝒟 a.X a.fin ha', ev_one Λ] with n hn hn1
  obtain ⟨ev, hI, hK⟩ := InducedLevelModule.indK X.Pk X.PG J₀ X.Gl.jG hgl.K (fun i => Ideal.mem_span_singleton.2 (hok.eta i))
    hok.generalLinearAtP₂.lev hok.generalLinearAtP₂.iot sp hsp1 hsp2 hsp3 a ha' n hn
  have key := key_of hOE hOT hE hO hr' hok hgl hgood hw x hx (ModuleCat.of (OE E) a.X) a.fin ha n hn1
  obtain ⟨t, s, hxt, h1, h2, h3, h4⟩ := key
  have hjp : ∀ h ∈ s, X.Gl.jG h = 1 := fun h hh => (hok.generalLinearAtP₂.ker h).2 (h1 h hh)
  have hpr1 : ∀ h ∈ s, pr h = 1 := fun h hh => GeneralLinearInducedModel.glExt L _ fun w => by
    rw [hpr, map_one]
    split_ifs with hw
    · exact h1 h hh w hw
    · rfl
  refine ⟨_, inferInstance, inferInstance, indRep X.PG (X.Pk.𝒟.F n) a, ev, x n, ∑ h ∈ s, Finsupp.single h 1, hI, ?_,
    ⟨s, hpr1, h2, h3, rfl⟩, fun j => ⟨AddEquiv.refl _, fun v => rfl⟩⟩
  rw [hxt]
  exact hK t s hjp h4

end GroupDatumIdentification
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ piQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace OperatorPrimePowerAnnihilation
open DoubleCosetKernel

theorem prime_pow_smul_eq_zero_of_uniformizer {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hl : (l : OE E) ∈ maximalIdeal (OE E))
    (hϖ : Irreducible ϖ) {M : Type} [AddCommGroup M] [Module (OE E) M] (hM : ∀ v : M, ϖ • v = 0) {n : ℕ} (hn : 1 ≤ n)
    (x : M) : (l ^ n) • x = 0 := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at hl
  obtain ⟨a, ha⟩ := hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← Nat.cast_smul_eq_nsmul (OE E), Nat.cast_pow, ha, pow_add, pow_one,
    show ϖ * a * (ϖ * a) ^ k = (a * (ϖ * a) ^ k) * ϖ by ring, mul_smul, hM, smul_zero]

theorem prime_pow_smul_xb_eq_zero {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} (Λ : Classicality.AuxiliaryLocalData F l q U)
    {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hl : (l : OE E) ∈ maximalIdeal (OE E)) (hϖ : Irreducible ϖ)
    (J : Ideal (OE E)) (M : ModuleCat.{0} (OE E)) (hM : ∀ v : M, ϖ • v = 0) {n : ℕ} (hn : 1 ≤ n)
    (v : Classicality.CoefficientReduction Λ J n M) : (l ^ n) • v = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change ((l ^ n) • (Submodule.Quotient.mk x : M ⧸ (J ^ Λ.κ n • ⊤ : Submodule (OE E) M))) = 0
  rw [← Submodule.Quotient.mk_smul, prime_pow_smul_eq_zero_of_uniformizer hl hϖ hM hn x, Submodule.Quotient.mk_zero]

variable [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {J₀ : LvJ L Rank.r} {E : Cf l} {q : ℕ}
  {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)}
  {X : Classicality.GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem heckeOperator_acts_as_translate_sum (hOc : TwistedLatticeFiltration.OcE) (hr : 0 < Rank.r) (hX : X.Ok J₀) (hG : Classicality.GeneralLinearGlobalData 𝒬 J₀ ix) (M : ModuleCat.{0} (OE E))
    (hM : Finite M) (hϖ : ∀ v : M, X.ϖ • v = 0) (n : ℕ) (hn : 1 ≤ n) (i : Fin q) (k : ℕ) (y : 𝒬.WeylInvariantLevelRing X.I n)
    (hE : 𝒬.IsElementarySymmetricInvariant X.I n i k y) : ∃ s : Finset (GLa L Rank.r), (∀ h ∈ s, ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) ∧
      (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ prodGL J₀ → h = h') ∧ (∀ k ∈ prodGL J₀, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ prodGL J₀) ∧
      ∀ (v : ((X.Pk.𝒟.F n).obj M).V) (z : Classicality.AdelicGLBiSet L Rank.r), X.Pk.g n M (y • v) z = ∑ h ∈ s, X.Pk.g n M v (h⁻¹ • z) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hy : y = 1 := by
      apply Classicality.BaseChangeEigensystem.val_inj 𝒬 X.I n
      unfold Classicality.GlobalLevelData.IsElementarySymmetricInvariant at hE
      rw [hE, map_one]
      simp [NormFunctor.elementarySymmetricValue]
    subst hy
    refine ⟨{1}, ?_, ?_, ?_, ?_⟩
    · intro h hh w _
      rw [Finset.mem_singleton.1 hh, map_one]
    · intro h hh h' hh' _
      rw [Finset.mem_singleton.1 hh, Finset.mem_singleton.1 hh']
    · intro c hc h hh
      refine ⟨1, Finset.mem_singleton_self _, ?_⟩
      rw [Finset.mem_singleton.1 hh, mul_one, mul_one]
      exact inv_mem hc
    · intro v z
      rw [one_smul, Finset.sum_singleton, inv_one, one_smul]
  by_cases hm : Rank.r < k
  · have hy : y = 0 := by
      apply Classicality.BaseChangeEigensystem.val_inj 𝒬 X.I n
      unfold Classicality.GlobalLevelData.IsElementarySymmetricInvariant at hE
      rw [hE, map_zero, Classicality.BaseChangeEigensystem.esymm_eq_zero_of_card_lt₃ _ _ hm]
    subst hy
    refine ⟨∅, by simp, by simp, by simp, fun v z => ?_⟩
    rw [zero_smul, map_zero, Finset.sum_empty, Pi.zero_apply]
  simp only [not_lt] at hm
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (MaximalCompactAtQ (Λ.w n) Rank.r) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS Rank.r k))
    (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_of_mem_levels (M := 1) (by simp) (by simp) _)
  obtain ⟨s, rfl, h1, h2, h3⟩ := exists_kernelSet_of_doubleCoset hG n _ Y hY
  refine ⟨s, h1, h2, h3, fun v z => ?_⟩
  have hη : ∀ a (v : M), X.η a • v = 0 := fun a v => by
    obtain ⟨b, hb⟩ := hX.eta a
    rw [hb, mul_comm, mul_smul, hϖ, smul_zero]
  have key := hOc Λ Rank.r 𝒬 X.I (GLq L Rank.r) (Classicality.AdelicGLBiSet L Rank.r) X.η (Classicality.cStd (OE E) q Rank.r) X.Pk n M i k y s.val hr hM hη
    (prime_pow_smul_xb_eq_zero Λ hX.coefficientConditions.pm hX.coefficientConditions.irr X.I M hϖ hn) hm hE hY v z
  exact key.trans (Finset.sum_map_val _ _)
end OperatorPrimePowerAnnihilation
end IntegralDuality
end
end
section

namespace IntegralDuality

theorem opE : NormalFiniteIndexLevel.OpE := by
  intro hOc _ l _ L _ _ J₀ E q U _ Λ 𝒬 X S ix hr hX hG hJ hw M hM hϖ n hn i k y hE
  exact OperatorPrimePowerAnnihilation.heckeOperator_acts_as_translate_sum hOc hr hX hG M hM hϖ n hn i k y hE

end IntegralDuality

end
section

open ArithmeticGroupCohomology.Top (Cpc sat Nice)
open ArithmeticGroupCohomology.Top (Cos)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TrivialGroupDatum

def trivAct (Γ D : Type) [Monoid Γ] : MulAction Γ D where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def emptyDownFamily (Γ Y : Type) [Group Γ] [MulAction Γ Y] : InvariantDownwardFamily Γ Y where
  mem A := A = ∅
  down A B h hB := Set.subset_empty_iff.mp (hB ▸ h)
  inv γ A hA := by subst hA; simp

section geo
variable {Γ Y S : Type} [Group Γ] [Subsingleton Γ] [MulAction Γ Y] [MulAction Γ S] [Finite S] [Nonempty Y]

def geoTriv (𝒮 : InvariantDownwardFamily Γ Y) (h0 : 𝒮.mem ∅) (h1 : ∀ A, 𝒮.mem A → A = ∅) : HoroballGeometricDatum S 𝒮 0 :=
  letI : MulAction Γ Unit := trivAct Γ Unit
  { D := Unit
    act := trivAct Γ Unit
    nice :=
      { cts := ⟨fun _ => continuous_id⟩
        cell := ⟨Homeomorph.homeomorphOfUnique _ _⟩
        ori := fun m _ γ => ⟨1, Subgroup.one_mem _, fun x => rfl⟩
        cnt := inferInstance
        prop := fun C _ σ σ' => Set.toFinite _
        free := fun γ σ x _ _ => Subsingleton.elim _ _ }
    ne := inferInstance
    ht := fun _ _ _ => 1
    pos := fun _ _ _ => one_pos
    cont := fun _ _ => continuous_const
    inv := fun _ _ _ _ => rfl
    locallyFiniteHeight := fun σ C _ => by simp
    small := fun σ x => by simpa using h0
    meet := fun σ ε _ A hA => ⟨(), fun ℓ hℓ => by
      have := h1 _ hA
      simp only [Finset.coe_eq_empty] at this
      simp [this] at hℓ⟩
    conv := fun σ ε _ A hne hA => by
      have := h1 _ hA
      simp only [Finset.coe_eq_empty] at this
      exact absurd this hne.ne_empty
    core := fun ε _ => ⟨Set.univ, ⟨Set.toFinite _, fun σ => (Set.toFinite _).isCompact⟩,
      fun σ x _ => ⟨1, trivial⟩⟩ }

theorem hasGeoT {𝒢 : Type} [Group 𝒢] [Finite 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) (h0 : 𝒮.mem ∅)
    (h1 : ∀ A, 𝒮.mem A → A = ∅) : HasGeo ι K 𝒮 0 := by
  have : Finite (Cos ι K) := show Finite (𝒢 ⧸ K) from inferInstance
  exact ⟨geoTriv 𝒮 h0 h1, fun h => ⟨1, one_pos, fun ℓ g x => by simp [geoTriv]⟩⟩
end geo

def trivialDatumOverTrivialGroup : HeckeFinitenessDatum.NormalLevelGroupDatum where
  Γ := Unit
  𝒢 := Unit
  Y := Unit
  ι := 1
  K := ⊤
  Kp := ⊤
  K' := ⊤
  Γ' := ⊤
  e := 1
  𝒮 := emptyDownFamily Unit Unit
  D := 0
  sp :=
    { idem := fun _ => rfl
      comm := fun g h _ => by simp
      eK := fun _ _ => Subgroup.mem_top _
      memP := fun g => by simp
      memG := fun γ => by simp }
  wa := fun _ => ⟨1, Subgroup.mem_top _⟩
  geo := hasGeoT _ _ _ (by simp [InvariantDownwardFamily.comap, emptyDownFamily]) (fun A hA => by simpa [InvariantDownwardFamily.comap, emptyDownFamily] using hA)
  ne := ⟨()⟩
  le := le_rfl
  nrm := Subgroup.normal_of_isMulCommutative _
  fi := by simp
  ker := fun _ _ _ => Subgroup.mem_top _
  Γ₂ := ⊤
  mem₂ := fun γ => by simp
  geo₂ := hasGeoT _ _ _ (by simp [InvariantDownwardFamily.comap, emptyDownFamily]) (fun A hA => by simpa [InvariantDownwardFamily.comap, emptyDownFamily] using hA)

end TrivialGroupDatum
end IntegralDuality
end
end
section

namespace IntegralDuality

theorem groupDatumNonempty_holds : NormalFiniteIndexLevel.GroupDatumNonempty := ⟨TrivialGroupDatum.trivialDatumOverTrivialGroup⟩

end IntegralDuality

end
section

noncomputable section
namespace IntegralDuality

theorem idC_of (hE : TwistedLatticeFiltration.OcE) : HeckeFinitenessDatum.CohomologyIdentification :=
  GroupDatumIdentification.idC_of_parts levelNormalFiniteIndex_holds kpL opE (opT_of operatorActsAsMultiset_holds) groupDatumNonempty_holds hE operatorActsAsMultiset_holds

end IntegralDuality

end
end
section

noncomputable section
namespace IntegralDuality

theorem hkFin : HeckeNilpotenceProperty.HeckeNilpotentOnFiniteModules :=
  HeckeFinitenessDatum.hkFin_of Classicality.smFin_holds (FixedPointDevissage.trB_of AutomorphicCohomology.shK_holds cmp vanH finTop_holds indBd torsionEndomorphismNilpotence_holds)
    (idC_of CohomologyClassOccurrence.ocE) (principalCongruenceImageIsPGroup_of Classicality.smFin_holds)

end IntegralDuality

end
end
section
noncomputable section
namespace IntegralDuality
theorem hkNil : Classicality.T.HeckeResiduallyFiniteField := hkNil_of hkFin
end IntegralDuality
end
end
