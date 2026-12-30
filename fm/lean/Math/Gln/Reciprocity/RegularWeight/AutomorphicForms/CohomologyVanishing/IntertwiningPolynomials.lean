import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.RelativeHomologyIsomorphism
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.Transpose
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.FixedPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.VanishingForNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.CompletedIntegers
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.FunctionalSymmetry
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.UnitaryInduction
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
section

open MvPolynomial

noncomputable section
namespace IntegralDuality
namespace IntertwiningPolynomials

section
variable {T T' V W : Type} [CommRing T] [CommRing T'] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T' W]
  (b : V →+ W)

def Cmp (s : T) (s' : T') : Prop := ∀ x, b (s • x) = s' • b x

variable {b}

theorem cmp_add {s t : T} {s' t' : T'} (h : Cmp b s s') (h' : Cmp b t t') : Cmp b (s + t) (s' + t') := fun x => by
  rw [add_smul, map_add, h, h', add_smul]

theorem cmp_mul {s t : T} {s' t' : T'} (h : Cmp b s s') (h' : Cmp b t t') : Cmp b (s * t) (s' * t') := fun x => by
  rw [mul_smul, h, h', mul_smul]

theorem cmp_int (z : ℤ) : Cmp b (z : T) (z : T') := fun x => by
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

theorem cmp_nat (z : ℕ) : Cmp b (z : T) (z : T') := fun x => by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem cmp_one : Cmp b (1 : T) (1 : T') := fun x => by rw [one_smul, one_smul]

theorem cmp_pow {s : T} {s' : T'} (h : Cmp b s s') (n : ℕ) : Cmp b (s ^ n) (s' ^ n) := by
  induction n with
  | zero => simpa using (cmp_one (b := b))
  | succ n ih => rw [pow_succ, pow_succ]; exact cmp_mul ih h

theorem cmp_prod {ι : Type} (s : Finset ι) {f : ι → T} {f' : ι → T'} (h : ∀ i ∈ s, Cmp b (f i) (f' i)) :
    Cmp b (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cmp_one (b := b))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact cmp_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cmp_finprod {ι : Type} {s : Set ι} (hs : s.Finite) {f : ι → T} {f' : ι → T'} (h : ∀ i ∈ s, Cmp b (f i) (f' i)) :
    Cmp b (∏ᶠ i ∈ s, f i) (∏ᶠ i ∈ s, f' i) := by
  rw [finprod_mem_eq_finite_toFinset_prod f hs, finprod_mem_eq_finite_toFinset_prod f' hs]
  exact cmp_prod _ fun i hi => h i (hs.mem_toFinset.1 hi)

theorem cmp_aeval {σ : Type} (P : MvPolynomial σ ℤ) {τ : σ → T} {τ' : σ → T'} (h : ∀ k, Cmp b (τ k) (τ' k)) :
    Cmp b (aeval τ P) (aeval τ' P) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast]
    exact cmp_int z
  | add p q hp hq => rw [map_add, map_add]; exact cmp_add hp hq
  | mul_X p k hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact cmp_mul hp (h k)
end

section
variable {T : Type} [CommRing T]
theorem genN_truncate (N ℓ : ℕ) (τ : ℕ → T) : WeightedShifting.heckeResultantGenericElement N ℓ τ = WeightedShifting.heckeResultantGenericElement N ℓ fun k => if k ≤ N then τ k else 0 := by
  unfold WeightedShifting.heckeResultantGenericElement
  congr 1
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval]
  have : UnitarySimilitudeShimura.hpoly N ℓ τ = UnitarySimilitudeShimura.hpoly N ℓ fun k => if k ≤ N then τ k else 0 := by
    unfold UnitarySimilitudeShimura.hpoly
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [this]
end

section
variable {T T' V W : Type} [CommRing T] [CommRing T'] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T' W]
  {b : V →+ W}
theorem cmp_genN (N ℓ : ℕ) {τ : ℕ → T} {τ' : ℕ → T'} (h : ∀ k ≤ N, Cmp b (τ k) (τ' k)) :
    Cmp b (WeightedShifting.heckeResultantGenericElement N ℓ τ) (WeightedShifting.heckeResultantGenericElement N ℓ τ') := by
  rw [genN_truncate N ℓ τ, genN_truncate N ℓ τ']
  unfold WeightedShifting.heckeResultantGenericElement
  refine cmp_mul (cmp_prod _ fun i _ => ?_) (cmp_aeval _ fun k => ?_)
  · have e : ((ℓ : T) ^ i - 1) = (((ℓ ^ i - 1 : ℤ)) : T) := by push_cast; rfl
    have e' : ((ℓ : T') ^ i - 1) = (((ℓ ^ i - 1 : ℤ)) : T') := by push_cast; rfl
    rw [e, e']; exact cmp_int _
  · by_cases hk : k ≤ N
    · simp only [if_pos hk]; exact h k hk
    · simp only [if_neg hk]; exact fun x => by rw [zero_smul, zero_smul, map_zero]
end

end IntertwiningPolynomials
end IntegralDuality

open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false

namespace IntegralDuality
namespace TranslationKernelSum
open IntertwiningPolynomials

section
variable {Λ 𝒢 M : Type} [CommRing Λ] [Group 𝒢] [AddCommGroup M] [Module Λ M]

theorem transl_opS_eq_sum (Y : Multiset 𝒢) (f : 𝒢 → M) (g : 𝒢) :
    ArithmeticGroupCohomology.transl M (NormFunctor.opS Λ Y) f g = (Y.map fun h => f (g * h)).sum := by
  unfold NormFunctor.opS
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons h Y ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply, ih, ArithmeticGroupCohomology.transl_single, one_smul,
      Multiset.map_cons, Multiset.sum_cons]

theorem sum_ker (Y : Multiset 𝒢) (v : 𝒢 → M) :
    ((Y.map fun h => Finsupp.single h (1 : Module.End Λ M)).sum.sum fun h A => A (v h)) = (Y.map v).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons h Y ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.sum_add_index' (h := fun h (A : Module.End Λ M) => A (v h))
      (fun _ => LinearMap.zero_apply _) (fun _ A B => LinearMap.add_apply A B _), Finsupp.sum_single_index (h := fun h (A : Module.End Λ M) => A (v h)) (LinearMap.zero_apply _), ih,
      Multiset.map_cons, Multiset.sum_cons]
    rfl
end

section
variable {Λ T T' Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] {Kp : Subgroup 𝒢} {a : (Level.triv Λ Kp).Act T'} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)}
  {e : 𝒢 →* 𝒢} {b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M}

theorem cmp_gen (hb : ∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) {s : T} {s' : T'} {Y : Multiset 𝒢} (hY : ∀ h ∈ Y, e h = 1)
    (hK : AutomorphicCohomology.KerOp 𝓜 ev s (Y.map fun h => Finsupp.single h (1 : Module.End Λ M)).sum)
    (ha : a.op s' - NormFunctor.opS Λ Y ∈ (Level.triv Λ Kp).ideal) : IntertwiningPolynomials.Cmp b s s' := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
  have hc : ArithmeticGroupCohomology.transl M (a.op s') (b x).val = ArithmeticGroupCohomology.transl M (NormFunctor.opS Λ Y) (b x).val := Level.Act.congr M ha (b x).2
  rw [hb, hK, sum_ker, ArithmeticGroupCohomology.Fn.smul_val, hc, transl_opS_eq_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun h hh => ?_)
  show ev x ((e g)⁻¹ * g * h) = (b x).val (g * h)
  rw [hb, map_mul, hY h hh, mul_one, mul_assoc]
end

end TranslationKernelSum
end IntegralDuality
end
end
section

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (unitaryLevelAwayFrom unitaryCongruenceSubgroup₂ ιU)
open Classicality (ComplexCohomology cyC bdU UnitaryLines)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace IntegralDuality
namespace VanishingAtOneLevel
open IntertwiningPolynomials TranslationKernelSum

variable [Rank]

def VanAt (N₁ : ℕ) (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) (ℓ : ℕ) : Prop :=
  ∀ (Λ T N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup N] [Module Λ N]
  (a : (unitaryLevelAwayFrom Λ S₀ J).Act T) (ρ : Representation Λ (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (s : ℕ), AutomorphicCohomology.IsGen a ℓ g → AutomorphicCohomology.IsPadicallyContinuous p ρ →
  (∀ v : N, p ^ s • v = 0) →
  (∀ b < AutomorphicCohomology.middleDegree E, ∀ x : AutomorphicCohomology.coefficientCohomology a ρ (ιU S₀ J) b, g ^ N₁ • x = 0) ∧
  ∀ b, AutomorphicCohomology.middleDegree E < b → ∀ x : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (AutomorphicCohomology.coefficientModule a ρ (ιU S₀ J)) b, g ^ N₁ • x = 0

section
variable {E : Fld} [NumberField E] [IsCMField E]
theorem eq_of_forall_cmpUU_eq {x y : UUa E} (h : ∀ w, unitaryLocalComponent w x = unitaryLocalComponent w y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => by
    have e := congrArg (fun g : GL (Fin (2 * Rank.r)) _ => g.val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)) (h w)
    simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃] at e
    exact e))

theorem finite_over {ℓ : ℕ} (hℓ : ℓ.Prime) : {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have hI : Ideal.span {(ℓ : 𝓞 E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  exact (Ideal.finite_factors hI).subset fun u hu => Ideal.dvd_span_singleton.2 hu
end

theorem kill_of_eq {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {N : Rep.{0} T Γ} {j : ℕ} {𝒮₁ 𝒮₂ : InvariantDownwardFamily Γ Y}
    (h : 𝒮₁ = 𝒮₂) {t : T} (hz : ∀ z : Hcs 𝒮₂ N j, t • z = 0) (z : Hcs 𝒮₁ N j) : t • z = 0 := by
  subst h; exact hz z

section core
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {S₀ S : Finset (Pl L)} {J : AutomorphicCohomology.LocalLevelFamily L}
  {A T M : Type} [CommRing A] [CommRing T] [Algebra A T] [AddCommGroup M] [Module A M]
  {κ : Representation A (unitaryProductLevel₂ J) M} {𝓜 : Rep.{0} T (UUq L)} {ev : 𝓜.V →+ (UUa L → M)} {e : UUa L →* UUa L}

set_option maxHeartbeats 2000000 in
theorem core (hK : AutomorphicCohomology.ShK) (hC : IntegralDuality.Cmp) (hI : AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) κ 𝓜 ev)
    (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1)
    (hSP : SPartProjection (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) (unitaryCongruenceSubgroup₂ S₀ J) e)
    (hW : ∀ g, ∃ γ, e (rationalToAdelicUnitary₂ L γ * g) ∈ unitaryProductLevel₂ J) (hκ : ∀ k : unitaryProductLevel₂ J, e k.1 = 1 → κ k = 1)
    (hShp : AutomorphicCohomology.LevelShape l S₀ S J) (hov : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) {s : ℕ} (hs : ∀ v : M, l ^ s • v = 0)
    (hPA : ∃ m : ℕ, ∀ k : unitaryProductLevel₂ J, (∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) →
      (∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 = 1) → κ k = 1)
    {ℓ N₁ : ℕ} (hV : VanAt N₁ L l S₀ J ℓ) (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ)
    (hℓS : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → w ∉ S)
    (τ : Pl L → ℕ → T) (hτ0 : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → τ w 0 = 1)
    (hgen : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ k, 1 ≤ k → k ≤ 2 * Rank.r → ∃ Y : Multiset (UUa L),
      (∀ h ∈ Y, ∀ w' ∈ S₀, unitaryLocalComponent w' h = 1) ∧
      AutomorphicCohomology.KerOp 𝓜 ev (τ w k) (Y.map fun h => Finsupp.single h (1 : Module.End A M)).sum ∧
      ∀ j, IsLocalUnitaryEmbedding w j → NormFunctor.opS A Y - MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl A (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk w (2 * Rank.r) k)) ∈ (unitaryLevelAwayFrom A S₀ J).ideal) :
    let t₀ := ∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (τ w)
    (∀ j < AutomorphicCohomology.middleDegree L, ∀ x : ComplexCohomology (cyC (Y := UnitaryLines L) InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜) j, t₀ ^ N₁ • x = 0) ∧
    ∀ j, AutomorphicCohomology.middleDegree L < j → ∀ x : ComplexCohomology (cyC InvariantDownwardFamily.all (bdU L) 𝓜) j, t₀ ^ N₁ • x = 0 := by
  intro t₀
  have hKGL : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → (if w ∈ S₀ then ⊤ else J w) = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := fun w hw => by
    rw [if_neg fun h => hℓS w hw (hShp.sub h)]
    exact hShp.off w (hℓS w hw)
  obtain ⟨a, g', hg', -⟩ := AutomorphicCohomology.sphAct_holds L ℓ hℓ hsp (fun w hw => AutomorphicCohomology.splitC_ne L ℓ hℓ hsp w hw) A
    (fun w => if w ∈ S₀ then ⊤ else J w) (unitaryLevelAwayFrom A S₀ J) hKGL rfl (fun k _ => rfl)
  obtain ⟨t', ht'eq, ht'⟩ := id hg'
  let φ : unitaryCongruenceSubgroup₂ S₀ J →* unitaryProductLevel₂ J :=
    ((e.comp (rationalToAdelicUnitary₂ L)).comp (unitaryCongruenceSubgroup₂ S₀ J).subtype).codRestrict _ (fun γ => (hSP.memG γ.1).1 γ.2)
  let ρ : Representation A (unitaryCongruenceSubgroup₂ S₀ J) M := κ.comp φ
  obtain ⟨b, hb, hn⟩ := hK A T (MvPolynomial (Pl L × ℕ) A) (UUq L) (UUa L) M (UnitaryLines L) (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) _ (unitaryCongruenceSubgroup₂ S₀ J) e
    κ 𝓜 ev a ρ (bdU L) hSP hW hI hκ (fun γ h => rfl)
  have he1 : ∀ h : UUa L, (∀ w' ∈ S₀, unitaryLocalComponent w' h = 1) → e h = 1 := fun h hh => eq_of_forall_cmpUU_eq fun w' => by
    rw [he, map_one]
    split_ifs with h'
    · exact hh w' h'
    · rfl
  have hcmp : IntertwiningPolynomials.Cmp (V := 𝓜.V) (W := ArithmeticGroupCohomology.Fn a M) b (t₀ ^ N₁) (g' ^ N₁) := by
    rw [ht'eq]
    refine cmp_pow (cmp_finprod (finite_over hℓ) fun w hw => cmp_genN _ _ fun k hk => ?_) N₁
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hτ0 w hw, (ht' w hw).1]; exact cmp_one
    · obtain ⟨Y, hY, hKer, hY2⟩ := hgen w hw k hk1 hk
      obtain ⟨-, j, hj, hop⟩ := (ht' w hw).2 k hk1 hk
      refine cmp_gen hb (fun h hh => he1 h (hY h hh)) hKer ?_
      have := sub_mem hop (hY2 j hj)
      rwa [sub_sub_sub_cancel_right] at this
  have hPAd : AutomorphicCohomology.IsPadicallyContinuous l ρ := fun s' => by
    obtain ⟨m, hm⟩ := hPA
    refine ⟨m, fun γ hγ v => ⟨0, ?_⟩⟩
    have h1 : κ (φ γ) = 1 := hm (φ γ) (fun w hw => by
        show unitaryLocalComponent w (e (rationalToAdelicUnitary₂ L γ.1)) ∈ _
        rw [he, if_pos (show w ∈ S₀ from (Set.ext_iff.1 hov w).2 hw)]
        exact hγ w hw) (fun w hw => by
        show unitaryLocalComponent w (e (rationalToAdelicUnitary₂ L γ.1)) = 1
        rw [he, if_neg (show w ∉ S₀ from fun h => hw ((Set.ext_iff.1 hov w).1 h))])
    show κ (φ γ) v - v = _
    rw [h1, smul_zero]
    exact sub_self v
  obtain ⟨hv1, hv2⟩ := hV A (MvPolynomial (Pl L × ℕ) A) M a ρ g' s hg' hPAd hs
  have hne : Nonempty (UnitaryLines L) := ⟨Projectivization.mk L (Pi.single (Sum.inl ⟨0, Rank.pos⟩) 1) (by simp)⟩
  refine ⟨fun j hj x => ?_, fun j hj x => ?_⟩
  · obtain ⟨β, -, hβ⟩ := (hn j).1
    have hbij := hC (UUq L) (UnitaryLines L) T InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 hne j
    let y := (LinearEquiv.ofBijective (toBd InvariantDownwardFamily.all 𝓜 j) hbij).symm (hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 j x)
    have hy : toBd InvariantDownwardFamily.all 𝓜 j y = hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 j x :=
      (LinearEquiv.ofBijective (toBd InvariantDownwardFamily.all 𝓜 j) hbij).apply_symm_apply _
    have h0 : t₀ ^ N₁ • y = 0 := β.injective (by rw [hβ _ _ hcmp, map_zero]; exact hv1 j hj (β y))
    have h1 : hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 j (t₀ ^ N₁ • x) = 0 := by rw [map_smul, ← hy, ← map_smul, h0, map_zero]
    exact (LinearEquiv.map_eq_zero_iff _).1 h1
  · obtain ⟨β, hβ⟩ := (hn j).2
    have h1 : β (hcRel InvariantDownwardFamily.all (bdU L) 𝓜 j (t₀ ^ N₁ • x)) = 0 := by
      rw [map_smul, hβ _ _ hcmp]
      refine kill_of_eq ?_ (hv2 j hj) _
      exact InvariantDownwardFamily.ext (funext fun B => by simp only [InvariantDownwardFamily.comap, Set.image_id]; rfl)
    exact (LinearEquiv.map_eq_zero_iff _).1 ((AddEquiv.map_eq_zero_iff β).1 h1)
end core

end VanishingAtOneLevel
end IntegralDuality
end
end
section

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (unitaryLevelAwayFrom unitaryCongruenceSubgroup₂)
open Classicality
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace IntegralDuality
namespace LevelIdealMonotone

section alg
variable {𝒢 : Type} [Group 𝒢] {A : Type} [CommRing A]

theorem mem_prod [Rank] {L : Fld} [NumberField L] [IsCMField L] {Jf : ∀ w : Pl L, Subgroup (GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv L w))}
    {g : UUa L} : g ∈ unitaryProductLevel₂ Jf ↔ ∀ w, unitaryLocalComponent w g ∈ Jf w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

theorem ideal_mono' {K K' : Subgroup 𝒢} (h : K ≤ K') : (Level.triv A K).ideal ≤ (Level.triv A K').ideal := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  exact Ideal.subset_span ⟨⟨k.1, h k.2⟩, rfl⟩

theorem gen_mem {K : Subgroup 𝒢} (x k : 𝒢) (hk : k ∈ K) :
    MonoidAlgebra.single (x * k) (1 : A) - MonoidAlgebra.single x 1 ∈ (Level.triv A K).ideal := by
  have : MonoidAlgebra.single (x * k) (1 : A) - MonoidAlgebra.single x 1 =
      MonoidAlgebra.single x 1 * (MonoidAlgebra.single k 1 - MonoidAlgebra.single 1 ((Level.triv A K).χ ⟨k, hk⟩).val) := by
    rw [show (Level.triv A K).χ ⟨k, hk⟩ = 1 from rfl, Units.val_one, mul_sub, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, mul_one]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩)

abbrev mZ (A : Type) [CommRing A] : MonoidAlgebra ℤ 𝒢 →+* MonoidAlgebra A 𝒢 := MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom A)

theorem mZ_single_one (x : 𝒢) : mZ A (MonoidAlgebra.single x (1 : ℤ)) = MonoidAlgebra.single x 1 := by
  simp [MonoidAlgebra.mapRingHom_single]

theorem mZ_map_opS (X : Multiset 𝒢) : mZ A (NormFunctor.opS ℤ X) = NormFunctor.opS A X := by
  unfold NormFunctor.opS
  rw [map_multiset_sum, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => mZ_single_one x)

theorem mZ_mem_trivial_level_ideal {K : Subgroup 𝒢} {x : MonoidAlgebra ℤ 𝒢} (hx : x ∈ (Level.triv ℤ K).ideal) :
    mZ A x ∈ (Level.triv A K).ideal := by
  refine Submodule.span_induction (p := fun x _ => mZ A x ∈ (Level.triv A K).ideal) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    refine Ideal.subset_span ⟨⟨k.1, k.2⟩, ?_⟩
    show MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (((1 : K →* Aˣ) ⟨k.1, k.2⟩ : Aˣ) : A) =
      mZ A (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (((1 : K →* ℤˣ) ⟨k.1, k.2⟩ : ℤˣ) : ℤ))
    rw [MonoidHom.one_apply, MonoidHom.one_apply, Units.val_one, Units.val_one, map_sub, mZ_single_one, mZ_single_one]
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem mZ_map_dbl {H : Type} [Group H] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) :
    mZ A (ArithmeticGroupCohomology.dbl ℤ j Kw δ) = ArithmeticGroupCohomology.dbl A j Kw δ := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hf : (MulAction.orbit Kw (δ : H ⧸ Kw) ∩ Function.support fun h : H ⧸ Kw =>
      (MonoidAlgebra.single (j h.out) (1 : ℤ))).Finite
  · have := AddMonoidHom.map_finsum_mem' (mZ A).toAddMonoidHom hf
    refine this.trans (finsum_congr fun h => finsum_congr fun _ => mZ_single_one _)
  · rw [finsum_mem_eq_zero_of_infinite hf, map_zero]
    rcases subsingleton_or_nontrivial A with hA | hA
    · ext x; exact Subsingleton.elim _ _
    · refine (finsum_mem_eq_zero_of_infinite ?_).symm
      have e : ∀ (R : Type) [CommRing R] [Nontrivial R], (Function.support fun h : H ⧸ Kw =>
          (MonoidAlgebra.single (j h.out) (1 : R))) = Set.univ := fun R _ _ =>
        Set.eq_univ_of_forall fun h => by simp
      rw [e A]; rw [e ℤ] at hf; exact hf
end alg

section gen
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S S₀ : Finset (Pl L)} {Jt Jn : AutomorphicCohomology.LocalLevelFamily L} {𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ}
  {𝒢 : Type} [Group 𝒢] {A : Type} [CommRing A]

theorem lev_le (hd : UnitaryGlobalData 𝒬 ix) (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (n : ℕ)
    (hJn1 : ∀ w, (∀ i, w ≠ Λ.w n i) → Jn w = Jt w) :
    ((𝒬.D n).lev ⊥).map (hU l S Jt).subtype ≤ unitaryProductLevel₂ (fun w => if w ∈ S₀ then ⊤ else Jn w) := by
  rintro _ ⟨h, hh, rfl⟩
  have h1 : h ∈ 𝒬.K := hh.1
  rw [hd.K, Subgroup.mem_subgroupOf] at h1
  have h2 : (𝒬.D n).p h = 1 := hh.2
  refine mem_prod.2 fun w => ?_
  split_ifs with hw
  · exact Subgroup.mem_top _
  · have hwo : w ∉ UnitaryTraceFormula.ovP L l := fun h' => hw ((Set.ext_iff.1 hS₀ w).2 h')
    by_cases hq : ∃ i, w = Λ.w n i
    · obtain ⟨i, rfl⟩ := hq
      have := hd.proj n h i
      rw [h2, Pi.one_apply] at this
      show unitaryLocalComponent (Λ.w n i) h.1 ∈ _
      rw [← this]; exact one_mem _
    · simp only [not_exists] at hq
      show unitaryLocalComponent w h.1 ∈ _
      rw [hJn1 w hq]
      have := mem_prod.1 h1 w
      rwa [if_neg hwo] at this

theorem gen_of (jp : UUa L →* 𝒢) (sp : 𝒢 →* UUa L) (hd : UnitaryGlobalData 𝒬 ix) (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l)
    (hker : ∀ g, jp g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1)
    (hsp : ∀ y, jp (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) (n : ℕ)
    (hJn1 : ∀ w, (∀ i, w ≠ Λ.w n i) → Jn w = Jt w) (i : 𝒬.I n) (w : Pl L) (k : ℕ) (hix : ix n i = (w, k))
    (hsplit : cP w ≠ w) :
    (∀ h ∈ (𝒬.X n i).map (fun x => (sp (jp x.1))⁻¹ * x.1), ∀ w' ∈ S₀, unitaryLocalComponent w' h = 1) ∧
    ∀ j, IsLocalUnitaryEmbedding w j → NormFunctor.opS A ((𝒬.X n i).map fun x => (sp (jp x.1))⁻¹ * x.1) -
      MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl A (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk w (2 * Rank.r) k)) ∈ (unitaryLevelAwayFrom A S₀ Jn).ideal := by
  refine ⟨fun h hh w' hw' => ?_, fun j hj => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hh
    have : jp ((sp (jp x.1))⁻¹ * x.1) = 1 := by rw [map_mul, map_inv, (hsp _).1, inv_mul_cancel]
    exact (hker _).1 this w' ((Set.ext_iff.1 hS₀ w').1 hw')
  · have hop := hd.ops n i
    rw [hix] at hop
    obtain ⟨-, -, -, j₀, hj₀, hop⟩ := hop
    obtain rfl : j = j₀ := (AutomorphicCohomology.localEmbeddings_exist L w hsplit).unique hj hj₀
    rw [(AutomorphicCohomology.doubleCosetPushforward_holds L w k A j hj).2]
    have h2 : NormFunctor.opS A ((𝒬.X n i).map Subtype.val) - ArithmeticGroupCohomology.dbl A j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk w (2 * Rank.r) k) ∈ (unitaryLevelAwayFrom A S₀ Jn).ideal := by
      have := mZ_mem_trivial_level_ideal (A := A) hop
      rw [map_sub, mZ_map_opS, mZ_map_dbl] at this
      exact ideal_mono' (lev_le hd hS₀ n hJn1) this
    have h1 : NormFunctor.opS A ((𝒬.X n i).map fun x => (sp (jp x.1))⁻¹ * x.1) - NormFunctor.opS A ((𝒬.X n i).map Subtype.val) ∈
        (unitaryLevelAwayFrom A S₀ Jn).ideal := by
      unfold NormFunctor.opS
      rw [Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_sub]
      refine multiset_sum_mem _ fun m hm => ?_
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hm
      set x' := (sp (jp x.1))⁻¹ * x.1
      have hk : x'⁻¹ * x.1 ∈ unitaryProductLevel₂ (fun w => if w ∈ S₀ then ⊤ else Jn w) := by
        refine mem_prod.2 fun w => ?_
        split_ifs with hw
        · exact Subgroup.mem_top _
        · have hwo : w ∉ UnitaryTraceFormula.ovP L l := fun h' => hw ((Set.ext_iff.1 hS₀ w).2 h')
          have : unitaryLocalComponent w (x'⁻¹ * x.1) = 1 := by
            simp only [x', mul_inv_rev, inv_inv, map_mul, map_inv, (hsp _).2 w hwo, inv_one, one_mul, mul_one,
              inv_mul_cancel]
          rw [this]; exact one_mem _
      have := gen_mem (A := A) x' _ hk
      rw [mul_inv_cancel_left] at this
      have e : (Function.comp (fun x => MonoidAlgebra.single x (1 : A)) fun x : hU l S Jt => (sp (jp x.1))⁻¹ * x.1) x -
          (Function.comp (fun x => MonoidAlgebra.single x (1 : A)) Subtype.val) x =
          -(MonoidAlgebra.single x.1 (1 : A) - MonoidAlgebra.single x' 1) := by simp [x']
      rw [e]; exact neg_mem this
    have := add_mem h1 h2
    rwa [sub_add_sub_cancel] at this
end gen

end LevelIdealMonotone
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (unitaryLevelAwayFrom unitaryCongruenceSubgroup₂)
open Classicality
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace IntegralDuality
namespace GenericElementAtLevel

theorem map_genN {T T' : Type} [CommRing T] [CommRing T'] (φ : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    φ (WeightedShifting.heckeResultantGenericElement N ℓ t) = WeightedShifting.heckeResultantGenericElement N ℓ (φ ∘ t) := by
  unfold WeightedShifting.heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [map_sub, map_pow, map_natCast, map_one]
  · induction UnitarySimilitudeShimura.CC.Pres N ℓ using MvPolynomial.induction_on with
    | C z => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]; rfl

variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ}
  {O A 𝒢 σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O q (2 * Rank.r)} {Pk : CochainPackage 𝒬 J (UUq L) (AdelicUnitaryBiSet (hU l S Jt)) η c}
  {P : HeckeMonoidDatum (UUq L) 𝒢 σ} {jp : UUa L →* 𝒢}

set_option maxHeartbeats 2000000 in
theorem level (hK : AutomorphicCohomology.ShK) (hC : IntegralDuality.Cmp) (hKm : IntegralDuality.FiniteQuotientContinuity) (hSm : Classicality.T.SmFin) (hPk : IntegralDuality.UnitaryLevelSPartGeometry) (hd : UnitaryGlobalData 𝒬 ix)
    (hunr : UnitaryLift.Unr L) (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (hat : UnitaryDataAtPrime l jp Jt P) (hlJ : (l : A) ∈ J)
    (sp : 𝒢 →* UUa L) (hsp : ∀ y, jp (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) (n : ℕ) (Jn : AutomorphicCohomology.LocalLevelFamily L)
    (hJn1 : ∀ w, (∀ i, w ≠ Λ.w n i) → Jn w = Jt w) (Sn : Finset (Pl L)) (hShp : AutomorphicCohomology.LevelShape l S₀ Sn Jn)
    (hInd : ∀ a : FiniteCoefficientModule A P.Δ, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∃ (κ : Representation A (unitaryProductLevel₂ Jn) a.X) (ev : _),
      AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep P (Pk.𝒞.F n) a) ev ∧ (∀ (k : unitaryProductLevel₂ Jn) (hk : jp k.1 ∈ P.Δ), κ k = a.act ⟨_, hk⟩) ∧
      (∀ k : unitaryProductLevel₂ Jn, jp k.1 ∈ P.K) ∧
      (∀ i, AutomorphicCohomology.KerOp (Λ := A) (indRep P (Pk.𝒞.F n) a) ev (C (𝒬.op J n i)) ((𝒬.X n i).map fun x => Finsupp.single ((sp (jp x.1))⁻¹ * x.1) 1).sum) ∧
      ∀ Z β, IsKer P (Pk.𝒞.F n) a Z β → ∀ x g, ev (β.hom x) g = Z.sum fun y φ => φ (ev x (g * sp y)))
    {ℓ N₁ : ℕ} (hV : VanishingAtOneLevel.VanAt N₁ L l S₀ Jn ℓ) (hℓ : ℓ.Prime) (hspl : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ)
    (hℓS : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → w ∉ Sn) (g : 𝒬.T J n) (hg : IsGenU 𝒬 ix J n ℓ g) :
    (∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g ^ N₁))) ∧
    ∀ j, AutomorphicCohomology.middleDegree L < j → KillsCohomologyAtLevel Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all (bdU L) n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g ^ N₁)) := by
  obtain ⟨t, hgt, ht⟩ := hg
  let φ : 𝒬.T J n →+* MvPolynomial σ (𝒬.R J n) := C.comp (algebraMap (𝒬.T J n) (𝒬.R J n))
  have hfin := VanishingAtOneLevel.finite_over (E := L) hℓ
  have hg0 : (C (algebraMap (𝒬.T J n) (𝒬.R J n) (g ^ N₁)) : MvPolynomial σ (𝒬.R J n)) =
      (∏ᶠ w ∈ {w : Pl L | (ℓ : 𝓞 L) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ fun k => φ (t w k)) ^ N₁ := by
    change φ (g ^ N₁) = _
    rw [map_pow, hgt]
    congr 1
    have h1 := MonoidHom.map_finprod_mem (fun w => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w)) φ.toMonoidHom hfin
    exact h1.trans (finprod_congr fun w => finprod_congr fun _ => map_genN φ _ _ _)
  suffices H : ∀ a : FiniteCoefficientModule A P.Δ, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ →
      (∀ j < AutomorphicCohomology.middleDegree L, ∀ x : ComplexCohomology (cyC (Y := UnitaryLines L) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indRep P (Pk.𝒞.F n) a)) j,
        (C (algebraMap (𝒬.T J n) (𝒬.R J n) (g ^ N₁)) : MvPolynomial σ (𝒬.R J n)) • x = 0) ∧
      ∀ j, AutomorphicCohomology.middleDegree L < j → ∀ x : ComplexCohomology (cyC IntegralDuality.InvariantDownwardFamily.all (bdU L) (indRep P (Pk.𝒞.F n) a)) j,
        (C (algebraMap (𝒬.T J n) (𝒬.R J n) (g ^ N₁)) : MvPolynomial σ (𝒬.R J n)) • x = 0 by
    have e : ∀ a : FiniteCoefficientModule A P.Δ, (Pk.𝒞.I ^ Pk.𝒞.κ n • ⊤ : Submodule A a.X) = (J ^ Λ.κ n • ⊤ : Submodule A a.X) := fun a => by
      rw [Pk.hC.I, Pk.hC.κ]
    exact ⟨fun j hj a ha x => (H a ((e a).symm.trans ha)).1 j hj x, fun j hj a ha x => (H a ((e a).symm.trans ha)).2 j hj x⟩
  intro a ha
  obtain ⟨κ, ev, hI, hκa, hjK, hKer, -⟩ := hInd a ha
  obtain ⟨e, he, hSP, hW, -⟩ := hPk L l S₀ Sn Jn hunr hShp
  have hκ1 : ∀ k : unitaryProductLevel₂ Jn, e k.1 = 1 → κ k = 1 := fun k hk => by
    have h1 : jp k.1 = 1 := (hat.ker _).2 fun w hw => by
      have := he k.1 w
      rw [hk, map_one, if_pos (show w ∈ S₀ from (Set.ext_iff.1 hS₀ w).2 hw)] at this
      exact this.symm
    rw [hκa k (P.le _ (hjK k))]
    have : (⟨jp k.1, P.le _ (hjK k)⟩ : P.Δ) = 1 := Subtype.ext h1
    rw [this, map_one]
  have hPA : ∃ m : ℕ, ∀ k : unitaryProductLevel₂ Jn, (∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) →
      (∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 = 1) → κ k = 1 := by
    haveI : Finite a.X := a.fin
    haveI : Finite (Module.End A a.X) := Finite.of_injective _ DFunLike.coe_injective
    haveI : Finite (Module.End A a.X)ˣ := Finite.of_injective _ Units.val_injective
    obtain ⟨m, hm⟩ := hKm hSm L l S₀ Sn Jn _ (MonoidHom.toHomUnits κ) hShp
    exact ⟨m, fun k h1 h2 => by simpa using congrArg Units.val (hm k h1 h2)⟩
  have hs : ∀ v : a.X, l ^ Λ.κ n • v = 0 := fun v => by
    have h1 : ((l : A) ^ Λ.κ n) • v ∈ (J ^ Λ.κ n • ⊤ : Submodule A a.X) :=
      Submodule.smul_mem_smul (Ideal.pow_mem_pow hlJ _) Submodule.mem_top
    rw [ha] at h1
    rw [← Nat.cast_smul_eq_nsmul A]; push_cast; exact (Submodule.mem_bot A).1 h1
  have hgen : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ k, 1 ≤ k → k ≤ 2 * Rank.r → ∃ Y : Multiset (UUa L),
      (∀ h ∈ Y, ∀ w' ∈ S₀, unitaryLocalComponent w' h = 1) ∧
      AutomorphicCohomology.KerOp (indRep P (Pk.𝒞.F n) a) ev (φ (t w k)) (Y.map fun h => Finsupp.single h (1 : Module.End A a.X)).sum ∧
      ∀ j, IsLocalUnitaryEmbedding w j → NormFunctor.opS A Y - MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl A (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk w (2 * Rank.r) k)) ∈ (unitaryLevelAwayFrom A S₀ Jn).ideal := fun w hw k hk1 hk2 => by
    obtain ⟨i, hix, hti⟩ := (ht w hw).2 k hk1 hk2
    have hG := LevelIdealMonotone.gen_of (A := A) (Jn := Jn) jp sp hd hS₀ hat.ker hsp n hJn1 i w k hix
      (AutomorphicCohomology.splitC_ne L ℓ hℓ hspl w hw)
    refine ⟨_, hG.1, ?_, hG.2⟩
    rw [Multiset.map_map, hti]
    exact hKer i
  have key := VanishingAtOneLevel.core hK hC hI he hSP hW hκ1 hShp hS₀ hs hPA hV hℓ hspl hℓS (fun w k => φ (t w k))
    (fun w hw => by simp only [(ht w hw).1, map_one]) hgen
  rw [hg0]
  exact key

end GenericElementAtLevel
end IntegralDuality
end
end
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open Classicality
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace IntegralDuality
namespace PrimeBelowUnique

theorem prime_uniq {L : Type} [Field L] [NumberField L] (w : Pl L) {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (h : (p : 𝓞 L) ∈ w.asIdeal) (h' : (p' : 𝓞 L) ∈ w.asIdeal) : p = p' := by
  by_contra hne
  have hc : IsCoprime (p : ℤ) (p' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp').2 hne)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 L))
  have : (1 : 𝓞 L) ∈ w.asIdeal := by
    rw [← hab]
    refine add_mem (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_) <;> simpa
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

def pUnder {L : Type} [Field L] [NumberField L] (w : Pl L) : ℕ :=
  if h : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal then h.choose else 0

theorem pUnder_eq {L : Type} [Field L] [NumberField L] (w : Pl L) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ w.asIdeal) :
    pUnder w = p := by
  have hex : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := ⟨p, hp, h⟩
  rw [pUnder, dif_pos hex]
  exact prime_uniq w hex.choose_spec.1 hp hex.choose_spec.2 h

end PrimeBelowUnique

theorem vanU_of_torsionVanishing (hT : ∀ [IwahoriModel.Rank], AutomorphicCohomology.TorsionCoefficientVanishingStatement) (hI : Classicality.T.LevelIsInducedModule) (hS : Classicality.T.SmFin) (hK : AutomorphicCohomology.ShK) (hB : Classicality.T.UnitaryCohomologyBounds) :
    Classicality.T.UnitaryCohomologyVanishing := by
  intro r₀ d q
  obtain ⟨e, he⟩ := vanCl2_of hB r₀ d q
  by_cases hr : r₀ = 0
  · refine ⟨0, 0, ?_⟩
    intro inst L _ _ l q' h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hr0 _ _ _ _ _ _ _ hrr
    exact absurd (hrr.trans hr) (Nat.pos_iff_ne_zero.1 hr0)
  letI inst₀ : Rank := ⟨r₀, Nat.pos_of_ne_zero hr⟩
  obtain ⟨N₁, hN₁⟩ := @hT inst₀ d
  refine ⟨N₁, N₁ * e, ?_⟩
  intro inst L _ _ l q' h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hr0 hunr hd hS₀ hshp hat hη hlJ hrr hqq hcd hIQ hBs
  obtain ⟨r, rpos⟩ := inst
  change r = r₀ at hrr
  subst hrr
  obtain ⟨sp, hsp, hn⟩ := hI L l q' h U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ J η c Pk P jp hr0 hunr hd hS₀ hshp hat hη hlJ
  choose Jn hJn1 hJn2 hJnS hInd using hn
  let Sn : ℕ → Finset (Pl L) := fun n =>
    S ∪ Finset.univ.image (fun i => Λ.w n i) ∪ Finset.univ.image (fun i => cP (Λ.w n i))
  have hSn : ∀ n w, w ∈ Sn n ↔ w ∈ S ∨ ∃ i, w = Λ.w n i ∨ w = cP (Λ.w n i) := fun n w => by
    simp only [Sn, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((h | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact .inl h
      · exact .inr ⟨i, .inl rfl⟩
      · exact .inr ⟨i, .inr rfl⟩
    · rintro (h | ⟨i, rfl | rfl⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨i, rfl⟩)
      · exact .inr ⟨i, rfl⟩
  have hShpn : ∀ n, AutomorphicCohomology.LevelShape l S₀ (Sn n) (Jn n) := fun n => hJnS n (Sn n) (hSn n)
  have hb := fun n => hN₁ L l (Sn n) (Jn n) hcd hIQ hBs
  choose bad hbad using hb
  refine ⟨fun n => bad n ∪ (Sn n).image PrimeBelowUnique.pUnder, ?_⟩
  intro ℓ g hℓg
  have hlev : ∀ n, (∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j
      (algebraMap (𝒬.T J n) (𝒬.R J n) (g n ^ N₁))) ∧
      ∀ j, AutomorphicCohomology.middleDegree L < j → KillsCohomologyAtLevel Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all (bdU L) n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g n ^ N₁)) := fun n => by
    obtain ⟨hℓp, hℓbad, hspl, hgen⟩ := hℓg n
    have hV : VanishingAtOneLevel.VanAt N₁ L l S₀ (Jn n) (ℓ n) :=
      hbad n (ℓ n) hℓp (fun h' => hℓbad (Finset.mem_union_left _ h')) hspl S₀ (Jn n) (hShpn n) (fun w _ => rfl)
    have hℓS : ∀ w : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∉ Sn n := fun w hw hwS =>
      hℓbad (Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hwS, PrimeBelowUnique.pUnder_eq w hℓp hw⟩))
    exact GenericElementAtLevel.level hK cmp kmFin hS packU hd hunr hS₀ hat hlJ sp hsp n (Jn n) (hJn1 n) (Sn n) (hShpn n) (hInd n) hV hℓp
      hspl hℓS (g n) hgen
  exact ⟨fun n => (hlev n).1, he L l q' h U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ J η c Pk P jp hr0 hunr hd hS₀ hshp hat hη hlJ rfl hqq hcd
    N₁ g (fun n => (hlev n).1) (fun n => (hlev n).2)⟩

end IntegralDuality

end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem van_all : Van := van_ofD NearbyCycles.uniformAbstractVanishing_zmod_prime_pow
end UnitaryVanishing
end
end
section
noncomputable section
namespace IntegralDuality
theorem vanU_holds : Classicality.T.UnitaryCohomologyVanishing := vanU_of_torsionVanishing (fun {_} => AutomorphicCohomology.torsionCoefficientVanishingStatement_of UnitaryVanishing.van_all) unitary_level_induced Classicality.smFin_holds AutomorphicCohomology.shK_holds unitaryCohomologyBounds_holds
end IntegralDuality
end
end
