import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.LyingOver
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.CyclotomicSquareCharacter
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.IntegralRounding
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FirstHeckeOperator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.PointAtConstants
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.IntegralLimitHomomorphism
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.PowersOfSequenceIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
section

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace SatakeMapOnHeckeVariables
open WeightedShifting AutomorphicCohomology.SatakeCoefficientField
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (j : ℤ)

def sig : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E) →+* MvPolynomial (IxG m S) (OE E) :=
  (bind₁ fun v : UnitaryTraceFormula.Ix (2 * m) S => sE E m S j v).toRingHom

theorem sig_X (v : UnitaryTraceFormula.Ix (2 * m) S) : sig E m S j (X v) = sE E m S j v := by simp [sig]

theorem map_sig (Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E)) :
    (sig E m S j Q).map (integersInclusion E) = siegelSatake p m S j (Q.map (integersInclusion E)) := by
  induction Q using MvPolynomial.induction_on with
  | C o =>
    rw [show sig E m S j (C o) = C o by simp [sig], map_C, map_C]
    exact (aeval_C _ _).symm.trans (by rw [siegelSatake, AlgHom.comp_apply, aeval_C]; exact (aeval_C _ _).symm)
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, map_mul, hP, sig_X, map_sE, map_mul, map_X, map_mul]

def tuE (w : Pl F) (i : ℕ) : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E) :=
  if i = 0 then 1 else if h : w ∉ S ∧ cP w ≠ w ∧ i ≤ 2 * m then X (⟨w, h.1, h.2.1⟩, ⟨i, by omega⟩) else 0

theorem map_tuE (w : Pl F) (i : ℕ) : (tuE E m S w i).map (integersInclusion E) = tu p (2 * m) S w i := by
  unfold tuE tu
  split_ifs <;> simp

theorem map_genN₂ {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N ℓ : ℕ) (t : ℕ → T) :
    f (heckeResultantGenericElement N ℓ t) = heckeResultantGenericElement N ℓ (f ∘ t) := by
  unfold heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · have e : f (MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres N ℓ)) = (f.toIntAlgHom.comp (MvPolynomial.aeval t)) (UnitarySimilitudeShimura.CC.Pres N ℓ) := rfl
    rw [e, MvPolynomial.comp_aeval]
    rfl

theorem gen_eq {d : ℕ} (ℓ : ℕ) (w : Fin d → Pl F) (hw : Function.Injective w)
    (hs : ∀ v : Pl F, ((ℓ : ℕ) : 𝓞 F) ∈ v.asIdeal ↔ ∃ i, w i = v) :
    gen p (2 * m) S ℓ = ∏ i, heckeResultantGenericElement (2 * m) ℓ (tu p (2 * m) S (w i)) := by
  have h : {v : Pl F | ((ℓ : ℕ) : 𝓞 F) ∈ v.asIdeal} = Set.range w := Set.ext fun v => hs v
  rw [gen, h, finprod_mem_range hw, finprod_eq_prod_of_fintype]

def integralGenericElement {d : ℕ} (ℓ : ℕ) (w : Fin d → Pl F) : MvPolynomial (UnitaryTraceFormula.Ix (2 * m) S) (OE E) :=
  ∏ i, heckeResultantGenericElement (2 * m) ℓ (tuE E m S (w i))

theorem map_integralGenericElement {d : ℕ} (ℓ : ℕ) (w : Fin d → Pl F) :
    (integralGenericElement E m S ℓ w).map (integersInclusion E) = ∏ i, heckeResultantGenericElement (2 * m) ℓ (tu p (2 * m) S (w i)) := by
  rw [integralGenericElement, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show ((MvPolynomial.map (integersInclusion E)) : _ →+* _) (heckeResultantGenericElement (2 * m) ℓ (tuE E m S (w i))) = _ from map_genN₂ _ _ _ _]
  congr 1
  funext k
  exact map_tuE E m S (w i) k

theorem lift {d : ℕ} (ℓ : ℕ) (w : Fin d → Pl F) (hw : Function.Injective w)
    (hs : ∀ v : Pl F, ((ℓ : ℕ) : 𝓞 F) ∈ v.asIdeal ↔ ∃ i, w i = v) :
    (sig E m S j (integralGenericElement E m S ℓ w)).map (integersInclusion E) = siegelSatake p m S j (gen p (2 * m) S ℓ) := by
  rw [map_sig, map_integralGenericElement, gen_eq m S ℓ w hw hs]

theorem sig_integralGenericElement {d : ℕ} (ℓ : ℕ) (w : Fin d → Pl F) :
    sig E m S j (integralGenericElement E m S ℓ w) = ∏ i, heckeResultantGenericElement (2 * m) ℓ (fun k => sig E m S j (tuE E m S (w i) k)) := by
  rw [integralGenericElement, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_genN₂]
  rfl

theorem sig_tuE_eq_sum (w : Pl F) (k : ℕ) (hw : w ∉ S ∧ cP w ≠ w) (hk1 : 1 ≤ k) (hk : k ≤ 2 * m) :
    sig E m S j (tuE E m S w k) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = k then
      C (qE E w ((a * (m - b) : ℕ) : ℤ)) * tvE E m S j w a true * tvE E m S j (cP w) b false else 0 := by
  rw [tuE, if_neg (by omega), dif_pos ⟨hw.1, hw.2, hk⟩, sig_X, sE]

theorem sig_tuE_zero (w : Pl F) : sig E m S j (tuE E m S w 0) = 1 := by
  rw [tuE, if_pos rfl, map_one]
end SatakeMapOnHeckeVariables
end NearbyCycles


open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace GenericElementImage
open Classicality Classicality.GenericElementEnumeration

theorem map_genN_eq_resultant {T : ℕ → Type} [∀ n, CommRing (T n)] {K : Type} [CommRing K] (ψ : (∀ n, T n) →+* K) (N : ℕ)
    (ℓ : ℕ → ℕ) (t : ∀ n, ℕ → T n) (c : K) (hc : ψ (fun n => ((ℓ n : ℕ) : T n)) = c) :
    ψ (fun n => WeightedShifting.heckeResultantGenericElement N (ℓ n) (t n)) = (∏ i ∈ Finset.Icc 1 N, (c ^ i - 1)) *
      Polynomial.resultant (heckeK N c fun k => ψ fun n => t n k)
        ((heckeK N c fun k => ψ fun n => t n k).comp (Polynomial.C c * Polynomial.X)) N N := by
  have hX : (fun o : Option ℕ => ψ (fun n => o.elim ((ℓ n : ℕ) : T n) (t n))) = fun o => o.elim c fun k => ψ fun n => t n k := by
    funext o
    rcases o with _ | k
    · exact hc
    · rfl
  have hg : (fun n => WeightedShifting.heckeResultantGenericElement N (ℓ n) (t n)) = (∏ i ∈ Finset.Icc 1 N,
      ((fun n => ((ℓ n : ℕ) : T n)) ^ i - 1)) *
      fun n => MvPolynomial.aeval (fun o => o.elim ((ℓ n : ℕ) : T n) (t n)) (UniversalHeckeEvaluation.universalHeckeResultant N) := by
    funext n
    simp only [WeightedShifting.heckeResultantGenericElement, Pi.mul_apply, Finset.prod_apply, Pi.sub_apply, Pi.pow_apply, Pi.one_apply, UniversalHeckeEvaluation.pres_eq]
  have h2 := UniversalHeckeEvaluation.pi_aeval ψ (fun n o => o.elim ((ℓ n : ℕ) : T n) (t n)) (UniversalHeckeEvaluation.universalHeckeResultant N)
  rw [hX, UniversalHeckeEvaluation.aeval_universalHeckeResultant] at h2
  rw [hg, map_mul, map_prod, h2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_pow, map_one, hc]

theorem gen_A {K : Type} [Field K] (c μ : K) (hc : c ≠ 0) (hμ : μ ≠ 0) (r s : ℕ) (hs : r = s + 1) (α β : Multiset K)
    (hβ0 : ∀ y ∈ β, y ≠ 0) (h1 : ∀ x ∈ α, ∀ y ∈ α, x ≠ c * y) (h2 : ∀ x ∈ β, ∀ y ∈ β, x ≠ c * y)
    (h3 : ∀ x ∈ α, ∀ y ∈ β, x * y * μ ^ 2 * c ^ 2 ≠ 1) (h4 : ∀ x ∈ α, ∀ y ∈ β, x * y * μ ^ 2 ≠ 1) :
    ∀ a ∈ (α.map (μ * ·)).map (c ^ r * ·) + (β.map fun y => c ^ (r - 1) / y).map (μ⁻¹ * ·),
      ∀ b ∈ (α.map (μ * ·)).map (c ^ r * ·) + (β.map fun y => c ^ (r - 1) / y).map (μ⁻¹ * ·), c * a ≠ b := by
  intro a ha b hb hab
  simp only [Multiset.mem_add, Multiset.mem_map, hs, Nat.add_sub_cancel] at ha hb
  have hcs : c ^ s ≠ 0 := pow_ne_zero _ hc
  rcases ha with ⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩ <;>
    rcases hb with ⟨_, ⟨x', hx', rfl⟩, rfl⟩ | ⟨_, ⟨y', hy', rfl⟩, rfl⟩
  · refine h1 x' hx' x hx ?_
    have : c ^ (s + 1) * μ * (c * x) = c ^ (s + 1) * μ * x' := by linear_combination hab
    exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hc) hμ) this).symm
  · have hy0 := hβ0 y' hy'
    refine h3 x hx y' hy' (mul_left_cancel₀ hcs ?_)
    have hμi : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ
    have hyi : y'⁻¹ * y' = 1 := inv_mul_cancel₀ hy0
    rw [div_eq_mul_inv] at hab
    linear_combination μ * y' * hab + c ^ s * y'⁻¹ * y' * hμi + c ^ s * hyi
  · have hy0 := hβ0 y hy
    refine h4 x' hx' y hy (mul_left_cancel₀ (pow_ne_zero (s + 1) hc) ?_)
    have hμi : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ
    have hyi : y⁻¹ * y = 1 := inv_mul_cancel₀ hy0
    rw [div_eq_mul_inv] at hab
    linear_combination -(μ * y) * hab + c ^ (s + 1) * y⁻¹ * y * hμi + c ^ (s + 1) * hyi
  · have hy0 := hβ0 y hy
    have hy0' := hβ0 y' hy'
    refine h2 y hy y' hy' ?_
    field_simp at hab
    linear_combination -hab
end GenericElementImage
end NearbyCycles


open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace SpecialisationResidueCardinality
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ NearbyCycles.SatakeMapOnHeckeVariables AutomorphicCohomology.SatakeCoefficientField
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}

def psi (Z : TwistedFamilyData F) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) :
    (∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) →+* Ql l :=
  Z.ζ.comp (RingHom.pi fun n => (MvPolynomial.C.comp ((F.𝒬₂.tW F.I n).comp (MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (OE E)))) (fun x => MvPolynomial.X (e n x))))).comp
      (Pi.evalRingHom _ n))

variable (Z : TwistedFamilyData F) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n)

theorem psi_eq (b : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) : psi Z e b = yP Z e b := rfl

theorem psi_nat (ℓ : ℕ → ℕ) : psi Z e (fun n => ((ℓ n : ℕ) : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))) =
    Z.ζ (fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) := by
  simp only [psi, RingHom.comp_apply]
  congr 1
  funext n
  simp

theorem psi_X (x : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) :
    psi Z e (fun n => MvPolynomial.X (x n)) = Z.ζ (fun n => F.tG n (MvPolynomial.X (e n (x n)))) := by
  simp only [psi, RingHom.comp_apply]
  congr 1
  funext n
  simp [UnitaryHeckeFrame.tG]

theorem qE_one_eq_prime {v : Pl L} {ℓ : ℕ} (hp : ℓ.Prime) (hl : ℓ ≠ l) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) (hv : ((ℓ : ℕ) : 𝓞 L) ∈ v.asIdeal) :
    qE E v 1 = (ℓ : OE E) := by
  have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : Ol l) := by
    rw [HeckeLiftAtPlace.absNorm_eq hs hv]
    refine WeightedShifting.PrimeUnitDivisibility.nat_unit l ℓ fun h => hl ?_
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).1 h).symm
  apply Subtype.ext
  show ((((WeightedShifting.qu l v ^ (1 : ℤ) : (Ol l)ˣ)) : Ol l) : Ql l) = ((ℓ : OE E) : Ql l)
  rw [zpow_one, WeightedShifting.qu, dif_pos hu, IsUnit.unit_spec, HeckeLiftAtPlace.absNorm_eq hs hv]
  simp

theorem qE_natCast_eq_pow (v : Pl L) (k : ℕ) : qE E v (k : ℤ) = qE E v 1 ^ k := by
  induction k with
  | zero => simpa using AutomorphicCohomology.SatakeValueAtFirstHecke.normPower_zero E v
  | succ k ih => rw [Nat.cast_succ, AutomorphicCohomology.SatakeValueAtFirstHecke.qE_add_eq_mul, ih, pow_succ]

theorem psi_qE_eq_zpow (v : ℕ → Pl L) (c : Ql l) (hc : psi Z e (fun n => MvPolynomial.C (qE E (v n) 1)) = c) (m : ℤ) :
    psi Z e (fun n => MvPolynomial.C (qE E (v n) m)) = c ^ m := by
  have hk : ∀ k : ℕ, psi Z e (fun n => MvPolynomial.C (qE E (v n) (k : ℤ))) = c ^ k := fun k => by
    have : (fun n => MvPolynomial.C (qE E (v n) (k : ℤ))) =
        (fun n => (MvPolynomial.C (qE E (v n) 1) : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E))) ^ k := by
      funext n
      rw [Pi.pow_apply, qE_natCast_eq_pow, map_pow]
    rw [this, map_pow, hc]
  rcases m with k | k
  · rw [Int.ofNat_eq_natCast, hk, zpow_natCast]
  · have h0 : psi Z e (fun n => MvPolynomial.C (qE E (v n) (Int.negSucc k))) * psi Z e (fun n => MvPolynomial.C (qE E (v n) ((k + 1 : ℕ) : ℤ))) = 1 := by
      rw [← map_mul]
      have : ((fun n => MvPolynomial.C (qE E (v n) (Int.negSucc k))) * fun n => MvPolynomial.C (qE E (v n) ((k + 1 : ℕ) : ℤ))) =
          (1 : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) := by
        funext n
        rw [Pi.mul_apply, ← map_mul, ← AutomorphicCohomology.SatakeValueAtFirstHecke.qE_add_eq_mul, show Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 by omega, AutomorphicCohomology.SatakeValueAtFirstHecke.normPower_zero]
        rfl
      rw [this, map_one]
    rw [hk, zpow_negSucc] at *
    exact eq_inv_of_mul_eq_one_left h0
end
end SpecialisationResidueCardinality
end NearbyCycles
end
end
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open PolarisedDeformation (PS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace SatakeRootsGenericElement
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ NearbyCycles.SatakeMapOnHeckeVariables NearbyCycles.SpecialisationResidueCardinality AutomorphicCohomology.SatakeCoefficientField
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (_root_.PolarisedDeformation.PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
  {e : ∀ n, WeightedShifting.IxG _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n}

def rootsT (𝒢 : PointGaloisData Z) (φ : ℕ → _root_.CharactersWithLocalConditions.G) (c : _root_.AutomorphyLiftingStatement.Ql l) (j : ℤ) : Multiset (_root_.AutomorphyLiftingStatement.Ql l) :=
  (((_root_.Classicality.eig (𝒢.ρ fun n => (φ n)⁻¹).val).map (c ^ j * ·)).map (c ^ _root_.IwahoriModel.Rank.r * ·)) +
    (((_root_.Classicality.eig (𝒢.ρ fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹).val).map fun y => c ^ (_root_.IwahoriModel.Rank.r - 1) / y).map ((c ^ j)⁻¹ * ·))

theorem not_mem_Sn_and_conjPlace_ne {𝒢 : PointGaloisData Z} {n : ℕ} {v : _root_.AdelicSymplecticBasics.Pl L} (hv : v ∈ 𝒢.W n) : v ∉ F.PlacesWithAuxiliary n ∧ _root_.UnitaryLift.cP v ≠ v := by
  obtain ⟨h1, h2, -⟩ : v ∉ F.PlacesWithAuxiliary n ∧ _root_.UnitaryLift.cP v ≠ v ∧ _ := hv
  exact ⟨h1, h2⟩

theorem psi_tvE_eq_esymm {𝒢 : PointGaloisData Z} (h𝒢 : 𝒢.Ok) (he : _root_.Classicality.BoundaryPointStatements.IsIndexCompatible F e) (j : ℤ) (v : ℕ → _root_.AdelicSymplecticBasics.Pl L) (φ : ℕ → _root_.CharactersWithLocalConditions.G) (c : _root_.AutomorphyLiftingStatement.Ql l)
    (hv : ∀ n, v n ∈ 𝒢.W n ∧ FrAt (v n) (φ n))
    (hq : _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (v n) 1)) = c) (hχ : (𝒢.χU fun n => (φ n)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) = c)
    (b : Bool) (a : ℕ) (ha : a ≤ _root_.IwahoriModel.Rank.r) :
    c ^ (a * (a - 1) / 2) * _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (v n) a b) =
      c ^ (if b then j * (a : ℕ) else -(j * (a : ℕ))) *
        ((_root_.Classicality.eig (𝒢.ρ fun n => (φ n)⁻¹).val).map fun x => if b then x else c ^ (_root_.IwahoriModel.Rank.r - 1) / x).esymm a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · have : (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (v n) 0 b) = 1 := by
      funext n
      simp [_root_.AutomorphicCohomology.SatakeCoefficientField.tvE]
    rw [this, map_one]
    simp [Multiset.esymm]
  have hW : ∀ n, v n ∉ F.PlacesWithAuxiliary n ∧ _root_.UnitaryLift.cP (v n) ≠ v n := fun n => not_mem_Sn_and_conjPlace_ne (hv n).1
  let x : ∀ n, WeightedShifting.IxG _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) := fun n => (⟨v n, (hW n).1, (hW n).2⟩, ⟨a, by omega⟩, b)
  have e1 : (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (v n) a b) =
      (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (v n) (if b then j * (a : ℕ) else -(j * (a : ℕ))))) * fun n => _root_.MvPolynomial.X (x n) := by
    funext n
    rw [_root_.Pi.mul_apply, _root_.AutomorphicCohomology.SatakeCoefficientField.tvE, if_neg (by omega), dif_pos ⟨(hW n).1, (hW n).2, ha⟩]
  rw [e1, _root_.map_mul, psi_qE_eq_zpow Z e v c hq, _root_.NearbyCycles.SpecialisationResidueCardinality.psi_X]
  have hk := h𝒢.hk v φ a b (fun n => e n (x n)) fun n => ⟨(hv n).1, (hv n).2, he n (x n)⟩
  rw [hχ] at hk
  rw [← hk]
  ring
theorem sat {𝒢 : PointGaloisData Z} (h𝒢 : 𝒢.Ok) (he : _root_.Classicality.BoundaryPointStatements.IsIndexCompatible F e) (j : ℤ) (w : ℕ → _root_.AdelicSymplecticBasics.Pl L) (φ : ℕ → _root_.CharactersWithLocalConditions.G) (c : _root_.AutomorphyLiftingStatement.Ql l)
    (hw : ∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n)) (hwc : ∀ n, _root_.UnitaryLift.cP (w n) ∈ 𝒢.W n ∧ FrAt (_root_.UnitaryLift.cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹))
    (hq : _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (w n) 1)) = c)
    (hqc : _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (_root_.UnitaryLift.cP (w n)) 1)) = c)
    (hχ : (𝒢.χU fun n => (φ n)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) = c) (hχc : (𝒢.χU fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) = c)
    (k : ℕ) (hk : k ≤ 2 * _root_.IwahoriModel.Rank.r) :
    c ^ (k * (k - 1) / 2) * _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n) k)) =
      (rootsT 𝒢 φ c j).esymm k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : (fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n) 0)) = 1 := by
      funext n
      exact sig_tuE_zero E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (w n)
    rw [this, map_one]
    simp [Multiset.esymm]
  have hW : ∀ n, w n ∉ F.PlacesWithAuxiliary n ∧ _root_.UnitaryLift.cP (w n) ≠ w n := fun n => not_mem_Sn_and_conjPlace_ne (hw n).1
  have e2 : (fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n) k)) =
      ∑ a ∈ Finset.range (_root_.IwahoriModel.Rank.r + 1), ∑ b ∈ Finset.range (_root_.IwahoriModel.Rank.r + 1), if a + b = k then
        (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (w n) ((a * (_root_.IwahoriModel.Rank.r - b) : ℕ) : ℤ))) *
          (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (w n) a true) * (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (_root_.UnitaryLift.cP (w n)) b false) else 0 := by
    funext n
    rw [sig_tuE_eq_sum E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (w n) k (hW n) hk1 hk]
    simp only [Finset.sum_apply]
    refine _root_.Finset.sum_congr rfl fun a _ => _root_.Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> rfl
  have e3 : _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n) k)) =
      ∑ a ∈ Finset.range (_root_.IwahoriModel.Rank.r + 1), ∑ b ∈ Finset.range (_root_.IwahoriModel.Rank.r + 1), if a + b = k then
        c ^ (a * (_root_.IwahoriModel.Rank.r - b)) * _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (w n) a true) *
          _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.AutomorphicCohomology.SatakeCoefficientField.tvE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (_root_.UnitaryLift.cP (w n)) b false) else 0 := by
    rw [e2, map_sum]
    refine _root_.Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine _root_.Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [_root_.map_mul, _root_.map_mul, psi_qE_eq_zpow Z e w c hq, zpow_natCast]
    · exact map_zero _
  rw [e3]
  refine _root_.Classicality.SatakeEsymmCombination.comb _root_.IwahoriModel.Rank.r c _ _ (by rw [Multiset.card_map, LocalEigenvalueNonvanishing.eig_card])
    (by rw [Multiset.card_map, Multiset.card_map, LocalEigenvalueNonvanishing.eig_card]) _ _ (fun a ha => ?_) (fun b hb => ?_) k
  · rw [psi_tvE_eq_esymm h𝒢 he j w φ c hw hq hχ true a ha, _root_.Classicality.SatakeEsymmCombination.esymm_map_mul]
    simp only [if_true, Multiset.map_id']
    rw [← zpow_natCast, ← zpow_mul]
  · rw [psi_tvE_eq_esymm h𝒢 he j (fun n => _root_.UnitaryLift.cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) c hwc hqc hχc false b hb,
      _root_.Classicality.SatakeEsymmCombination.esymm_map_mul]
    simp only [Bool.false_eq_true, if_false]
    rw [inv_pow, show ((c ^ j) ^ b)⁻¹ = c ^ (-(j * (b : ℤ))) by rw [← zpow_natCast, ← zpow_mul, zpow_neg]]
end
end SatakeRootsGenericElement
end NearbyCycles


open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open PolarisedDeformation (PS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace EigenvalueProductAvoidance
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ NearbyCycles.SatakeMapOnHeckeVariables NearbyCycles.SpecialisationResidueCardinality NearbyCycles.SatakeRootsGenericElement AutomorphicCohomology.SatakeCoefficientField
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (_root_.PolarisedDeformation.PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
  {e : ∀ n, WeightedShifting.IxG _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n}

theorem mul_eq_zpow_of_mul_eq_one {c μ : _root_.AutomorphyLiftingStatement.Ql l} (hc : c ≠ 0) (j : ℤ) (hμ : μ = c ^ j) {x y : _root_.AutomorphyLiftingStatement.Ql l} (a : ℕ) (h : x * y * μ ^ 2 * c ^ a = 1) :
    x * y = c ^ (-2 * j - (a : ℤ)) := by
  have h2 : μ ^ 2 * c ^ a = c ^ (2 * j + (a : ℤ)) := by
    rw [hμ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hc]
    congr 1
    push_cast
    ring
  rw [mul_assoc, h2] at h
  rw [show -2 * j - (a : ℤ) = -(2 * j + (a : ℤ)) by ring, zpow_neg]
  exact eq_inv_of_mul_eq_one_left h

theorem loc_ne {𝒢 : PointGaloisData Z} (h𝒢 : 𝒢.Ok) (he : _root_.Classicality.BoundaryPointStatements.IsIndexCompatible F e) (j : ℤ) (ℓ : ℕ → ℕ) (w : ℕ → _root_.AdelicSymplecticBasics.Pl L) (φ : ℕ → _root_.CharactersWithLocalConditions.G) (c : _root_.AutomorphyLiftingStatement.Ql l)
    (hℓ : ∀ n, (ℓ n).Prime ∧ ℓ n ≠ l ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ ∀ v : _root_.AdelicSymplecticBasics.Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal → v ∈ 𝒢.W n)
    (hm : ∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w n).asIdeal ∧ FrAt (w n) (φ n))
    (hmc : ∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (_root_.UnitaryLift.cP (w n)).asIdeal ∧ FrAt (_root_.UnitaryLift.cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹))
    (hc : Z.ζ (fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V _root_.IwahoriModel.Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = c)
    (hχ : (𝒢.χU fun n => (φ n)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) = c) (hχc : (𝒢.χU fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) = c)
    (hE : ∀ (w' : ℕ → _root_.AdelicSymplecticBasics.Pl L) (φ' : ℕ → _root_.CharactersWithLocalConditions.G), (∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w' n).asIdeal ∧ FrAt (w' n) (φ' n)) →
      (∀ i, 1 ≤ i → i ≤ 2 * _root_.IwahoriModel.Rank.r → 𝒢.χU (fun n => (φ' n)⁻¹) ^ i ≠ 1) ∧ ∀ x ∈ _root_.Classicality.eig (𝒢.ρ fun n => (φ' n)⁻¹).val,
        (∀ y ∈ _root_.Classicality.eig (𝒢.ρ fun n => (φ' n)⁻¹).val, x ≠ 𝒢.χU (fun n => (φ' n)⁻¹) * y) ∧
        ∀ y ∈ _root_.Classicality.eig (𝒢.ρ fun n => 𝒢.cx * (φ' n)⁻¹ * 𝒢.cx⁻¹).val, ∀ e : ℤ, x * y ≠ (𝒢.χU (fun n => (φ' n)⁻¹) ^ e : (_root_.AutomorphyLiftingStatement.Ql l)ˣ)) :
    _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => WeightedShifting.heckeResultantGenericElement (2 * _root_.IwahoriModel.Rank.r) (ℓ n) fun k => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n) k)) ≠ 0 := by
  have hq : ∀ v : ℕ → _root_.AdelicSymplecticBasics.Pl L, (∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (v n).asIdeal) →
      _root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (v n) 1)) = c := fun v hv => by
    rw [show (fun n => _root_.MvPolynomial.C (_root_.AutomorphicCohomology.SatakeCoefficientField.qE E (v n) 1)) = fun n => ((ℓ n : ℕ) : MvPolynomial (WeightedShifting.IxG _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n)) (OE E)) from
      funext fun n => by rw [qE_one_eq_prime (hℓ n).1 (hℓ n).2.1 (hℓ n).2.2.1 (hv n), map_natCast], psi_nat, hc]
  have hc0 : c ≠ 0 := hχ ▸ Units.ne_zero _
  have hW : ∀ n, w n ∈ 𝒢.W n ∧ FrAt (w n) (φ n) := fun n => ⟨(hℓ n).2.2.2 _ (hm n).1, (hm n).2⟩
  have hWc : ∀ n, _root_.UnitaryLift.cP (w n) ∈ 𝒢.W n ∧ FrAt (_root_.UnitaryLift.cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹) := fun n => ⟨(hℓ n).2.2.2 _ (hmc n).1, (hmc n).2⟩
  rw [GenericElementImage.map_genN_eq_resultant (_root_.NearbyCycles.SpecialisationResidueCardinality.psi Z e) (2 * _root_.IwahoriModel.Rank.r) ℓ _ c (by rw [psi_nat, hc])]
  obtain ⟨hp1, h1⟩ := hE w φ hm
  obtain ⟨-, h2⟩ := hE (fun n => _root_.UnitaryLift.cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) hmc
  have e2 : (fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹) = fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := funext fun n => by group
  have hcu : ∀ i : ℤ, (((𝒢.χU fun n => (φ n)⁻¹) ^ i : (_root_.AutomorphyLiftingStatement.Ql l)ˣ) : _root_.AutomorphyLiftingStatement.Ql l) = c ^ i := fun i => by
    rw [Units.val_zpow_eq_zpow_val, hχ]
  obtain ⟨s, hs⟩ : ∃ s, Rank.r = s + 1 := ⟨_root_.IwahoriModel.Rank.r - 1, by have := _root_.IwahoriModel.Rank.pos; omega⟩
  refine ResultantNonvanishing.resNz_holds (_root_.AutomorphyLiftingStatement.Ql l) (2 * _root_.IwahoriModel.Rank.r) c _ (rootsT 𝒢 φ c j) ?_
    (fun k hk => _root_.NearbyCycles.SatakeRootsGenericElement.sat h𝒢 he j w φ c hW hWc (hq w fun n => (hm n).1) (hq _ fun n => (hmc n).1) hχ hχc k hk) ?_ ?_
  · simp only [rootsT, Multiset.card_add, Multiset.card_map, LocalEigenvalueNonvanishing.eig_card]
    ring
  · intro i hi1 hi2 h
    refine hp1 i hi1 hi2 (Units.val_eq_one.1 ?_)
    rw [Units.val_pow_eq_pow_val, hχ]
    exact h
  · refine GenericElementImage.gen_A c (c ^ j) hc0 (zpow_ne_zero _ hc0) _root_.IwahoriModel.Rank.r s hs _ _ (fun y hy => LocalEigenvalueNonvanishing.eig_ne _ hy)
      (fun x hx y hy => ?_) (fun x hx y hy => ?_) (fun x hx y hy h => ?_) (fun x hx y hy h => ?_)
    · have := (h1 x hx).1 y hy
      rwa [hχ] at this
    · have := (h2 x hx).1 y hy
      rwa [hχc] at this
    · rw [e2] at hy
      refine (h1 x hx).2 y hy (-2 * j - 2) ?_
      rw [hcu]
      exact mul_eq_zpow_of_mul_eq_one hc0 j rfl 2 h
    · rw [e2] at hy
      refine (h1 x hx).2 y hy (-2 * j - 0) ?_
      rw [hcu]
      exact mul_eq_zpow_of_mul_eq_one hc0 j rfl 0 (by rw [pow_zero, mul_one]; exact h)
end
end EigenvalueProductAvoidance
end NearbyCycles

namespace FramedDeformation
open Classicality Classicality.BoundaryPointStatements FramedDeformation.BoundaryPointStatements₂ NearbyCycles.SatakeMapOnHeckeVariables NearbyCycles.SpecialisationResidueCardinality NearbyCycles.SatakeRootsGenericElement NearbyCycles.EigenvalueProductAvoidance AutomorphicCohomology.SatakeCoefficientField
theorem ValuesAtEllStatements.valEll_holds (hU : Classicality.BoundaryPointStatements.PointFactorsThroughUltrafilter) (hZL : _root_.Classicality.GenericElementEnumeration.ZetaLim) : ValuesAtEllStatements.ValEll := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZo hB 𝒢 h𝒢 e he
  refine ⟨0, fun bad => ?_⟩
  obtain ⟨ℓ, hℓ, hgen⟩ := h𝒢.ell fun n => insert l (bad n)
  obtain ⟨d, w, φ, hw⟩ := FrobeniusEnumeration.enum_holds L ℓ fun n => ⟨(hℓ n).1, (hℓ n).2.2.1⟩
  have hl : ∀ n, ℓ n ≠ l := fun n h => (hℓ n).2.1 (h ▸ Finset.mem_insert_self _ _)
  refine ⟨ℓ, fun n => ⟨(hℓ n).1, fun h => (hℓ n).2.1 (Finset.mem_insert_of_mem h), (hℓ n).2.2.1⟩, fun j _ _ => ?_⟩
  refine ⟨fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (integralGenericElement E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (ℓ n) (w n)),
    fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.lift E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (ℓ n) (w n) (hw n).1 (hw n).2.1, ?_⟩
  rw [← _root_.NearbyCycles.SpecialisationResidueCardinality.psi_eq]
  have e1 : (fun n => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (integralGenericElement E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (ℓ n) (w n))) =
      ∏ i, fun n => WeightedShifting.heckeResultantGenericElement (2 * _root_.IwahoriModel.Rank.r) (ℓ n) fun k => _root_.NearbyCycles.SatakeMapOnHeckeVariables.sig E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) j (tuE E _root_.IwahoriModel.Rank.r (F.PlacesWithAuxiliary n) (w n i) k) := by
    funext n
    rw [sig_integralGenericElement, Finset.prod_apply]
  rw [e1, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have hm : ∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w n i).asIdeal := fun n => ((hw n).2.1 _).2 ⟨i, rfl⟩
  have hfr : ∀ n, FrAt (w n i) (φ n i) := fun n => (hw n).2.2 i
  have hc : ∀ n, FrAt (_root_.UnitaryLift.cP (w n i)) (𝒢.cx * φ n i * 𝒢.cx⁻¹) := fun n =>
    FrobeniusComplexConjugation.frConj_holds L 𝒢.cx h𝒢.base.2.2.2 (w n i) (φ n i) (hfr n)
  have hmc : ∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (_root_.UnitaryLift.cP (w n i)).asIdeal := fun n => IwahoriModel.PlacesOverCount.natCast_mem_conjPlace _ (hm n)
  have t1 := HeckeLiftAtPlace.tend hF h𝒢 ℓ (fun n => w n i) (fun n => φ n i)
    fun n => ⟨(hℓ n).2.2.1, hm n, (hℓ n).2.2.2 _ (hm n), hfr n⟩
  have t2 := HeckeLiftAtPlace.tend hF h𝒢 ℓ (fun n => _root_.UnitaryLift.cP (w n i)) (fun n => 𝒢.cx * φ n i * 𝒢.cx⁻¹)
    fun n => ⟨(hℓ n).2.2.1, hmc n, (hℓ n).2.2.2 _ (hmc n), hc n⟩
  have hχc := tendsto_nhds_unique t2 t1
  have hlam : Z.ζ (fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V _root_.IwahoriModel.Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) =
      (𝒢.χU fun n => (φ n i)⁻¹ : _root_.AutomorphyLiftingStatement.Ql l) := by
    refine hZL l E L q U F Z hF hZo hB 𝒢 h𝒢 ℓ _ fun K => ?_
    have hp : (0 : ℝ) < ‖(l : _root_.AutomorphyLiftingStatement.Ql l)‖ ^ K :=
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (_root_.Fact.out : l.Prime).ne_zero)) K
    exact (Metric.tendsto_nhds.1 t1 _ hp).mono fun n h => by rw [← dist_eq_norm]; exact h.le
  exact loc_ne h𝒢 he j ℓ (fun n => w n i) (fun n => φ n i) _
    (fun n => ⟨(hℓ n).1, hl n, (hℓ n).2.2.1, (hℓ n).2.2.2⟩) (fun n => ⟨hm n, hfr n⟩) (fun n => ⟨hmc n, hc n⟩)
    hlam rfl hχc hgen
end FramedDeformation
end
end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem bdZ_of_fibreTowerFinite (hA : T.BdAnn) (hF : T.FibreTowerFinite) (hP : WeightedShifting.SymmetricBoundaryPoint) : T.BdZ :=
  bdZ hA (boundaryPoint_of_fibreTowerFinite hF (FramedDeformation.ValuesAtEllStatements.valEll_holds pointFactorsThroughUltrafilter₂ (CentralScalarLimit.zetaLim pointFactorsThroughUltrafilter₂)) hP)
end UnitTorsionInputs
end Classicality
end
