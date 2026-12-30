import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalCosetSum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
section
open NumberField IsDedekindDomain
noncomputable section
namespace WeightedShifting
namespace NormValuationInequality
variable {K : Type} [Field K] [NumberField K]
theorem norm_ev_le_iff (w : AdelicSymplecticBasics.Pl K) (e : ℕ) (x : K) :
    ‖AutomorphicRepresentationsGL.ev w (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e ↔
      w.valuation K x ≤ WithZero.exp (-(e : ℤ)) := by
  have h1 : AutomorphicRepresentationsGL.ev w (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x) = (x : w.adicCompletion K) := rfl
  rw [h1, FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hq : (1 : NNReal) < (Ideal.absNorm w.asIdeal : NNReal) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  have h2 : (SymplecticTransfer.qv w)⁻¹ ^ e = ((WithZeroMulInt.toNNReal (ne_zero_of_lt hq) (WithZero.exp (-(e : ℤ))) : NNReal) : ℝ) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have h3 : ∀ (h : WithZero.exp (-(e : ℤ)) ≠ 0), WithZero.unzero h = Multiplicative.ofAdd (-(e : ℤ)) :=
      fun h => WithZero.unzero_coe (x := Multiplicative.ofAdd (-(e : ℤ))) h
    rw [h3]; simp [SymplecticTransfer.qv]
  rw [h2, NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq).le_iff_le]
end NormValuationInequality
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LatticeMembershipCriterion
theorem small_iff_valuation_le_exp {F : CharactersWithLocalConditions.Fld} [NumberField F] (w : AdelicSymplecticBasics.Pl F) (e : ℕ) (x : F) :
    UnipotentCoordinateStatements.Sm w e x ↔ w.valuation F x ≤ WithZero.exp (-(e : ℤ)) :=
  NormValuationInequality.norm_ev_le_iff w e x
theorem mem_lattice_iff_isIntegralSmallAtP {F : CharactersWithLocalConditions.Fld} [NumberField F] (p : ℕ) [Fact p.Prime] {a b : ℕ} (m : AdelicSymplecticBasics.Pl F → ℕ)
    (X : Matrix (Fin a) (Fin b) F) : UnipotentCoordinateStatements.InIntegralDivisibleLattice p m X ↔ RationalLatticeCoordinates.IsIntegralSmallAtP p m X := by
  unfold UnipotentCoordinateStatements.InIntegralDivisibleLattice RationalLatticeCoordinates.IsIntegralSmallAtP LatticeCoordinateIndex.SmallAtPlacesAboveP
  refine forall_congr' fun i => forall_congr' fun j => and_congr (forall_congr' fun w => ?_)
    (forall_congr' fun w => forall_congr' fun _ => small_iff_valuation_le_exp w _ _)
  rw [small_iff_valuation_le_exp]; simp
end LatticeMembershipCriterion
theorem unipotentCoordinateC_holds : UnipotentCoordinateStatements.LatticeCoordinatesAdditive := by
  intro F _ _ p _ a b k m hk hm
  refine ⟨MatrixLatticeBasis.cM p m k, fun X X' Z h => ?_, fun L s hs hL hsL => ?_⟩
  · funext u
    exact congrFun (LatticeCoordinateIndex.cs_add p m k hm
      (X (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.1 (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.2) (X' (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.1 (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.2)
      (Z (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.1 (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).1.2)
      (fun w hw => (LatticeMembershipCriterion.small_iff_valuation_le_exp w _ _).1 (h _ _ w hw).1)
      (fun w hw => (LatticeMembershipCriterion.small_iff_valuation_le_exp w _ _).1 (h _ _ w hw).2.1)
      (fun w hw => (LatticeMembershipCriterion.small_iff_valuation_le_exp w _ _).1 (h _ _ w hw).2.2)) (RationalLatticeCoordinates.finTripleProdEquiv a b _ u).2
  · exact MatrixLatticeBasis.lattice_basis p m k L s hs (fun X hX => (LatticeMembershipCriterion.mem_lattice_iff_isIntegralSmallAtP p m X).1 (hL X hX))
      (fun X hX => hsL X ((LatticeMembershipCriterion.mem_lattice_iff_isIntegralSmallAtP p m X).2 hX))
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLocalSatakeStatements
def IsSiegelLeviProjection [Rank] {K : Type} [CommRing K] (pB : AutomorphicCohomology.parJ K (2 * Rank.r) Rank.r →* GL (Fin Rank.r) K × GL (Fin Rank.r) K) : Prop :=
  ∀ g (i j : Fin Rank.r), (pB g).1.val i j = g.1.val ⟨i, by have := i.2; omega⟩ ⟨j, by have := j.2; omega⟩ ∧
    (pB g).2.val i j = g.1.val ⟨Rank.r + i, by have := i.2; omega⟩ ⟨Rank.r + j, by have := j.2; omega⟩
def LocSat2 : Prop := ∀ [Rank] (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (k : ℕ)
  (pB : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w)), IsSiegelLeviProjection pB →
  k ≤ 2 * Rank.r → ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r),
    dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype o ∈
        (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).ideal ∧
    MonoidAlgebra.mapDomain pB o - ∑ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
      (fun q => q.1 + q.2 = k), ((Ideal.absNorm w.asIdeal : S) ^ (q.1 * (Rank.r - q.2))) • heckeDoubleCosetTensor S w Rank.r Rank.r q.1 q.2 ∈
      (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)))).ideal
def LocEmb : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (w : Pl F)
  (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F) (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
  (pB : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w)),
  UnitaryLift.Unr F → cP w ≠ w → IsLocalUnitaryEmbedding w j → WeightedShifting.IsSiegelProjection pr → IsSiegelLeviProjection pB →
  ∃ τ : GL (Fin Rank.r) (Fv F w) →* GL (Fin Rank.r) (Fv F (cP w)),
    (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), τ g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) ∧
    (∀ (S : Type) [CommRing S] (i : ℕ), i ≤ Rank.r →
      MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i)) -
        dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈
        (Level.triv S (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r))).ideal) ∧
    (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), unitaryLocalComponent (cP w) (j g) ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) ∧
    ∀ g : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r, ∃ h : j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      pr ⟨_, h⟩ = localToAdelicGL w (pB g).1 * localToAdelicGL (cP w) (τ (pB g).2)
end SiegelLocalSatakeStatements
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ResidueCardinalityCongruence
section cm
variable {R G : Type} [CommRing R] [Group G]
theorem cong_mul (L : Level R G) {x x' y y' : MonoidAlgebra R G} (hx : x - x' ∈ L.ideal) (hy : y - y' ∈ L.ideal)
    (h : y ∈ L.hecke) : x * y - x' * y' ∈ L.ideal := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]; exact add_mem (h _ hx) (L.ideal.mul_mem_left _ hy)
end cm
section act
variable {R G T : Type} [CommRing R] [Group G] [CommRing T] [Algebra R T] {L : Level R G} (B : L.Act T)
theorem act_one : B.op 1 - 1 ∈ L.ideal := by simpa [MonoidAlgebra.one_def] using B.alg 1
theorem act_zero : B.op 0 ∈ L.ideal := by simpa using B.alg 0
theorem act_mul {u w : T} {U W : MonoidAlgebra R G} (hu : B.op u - U ∈ L.ideal) (hw : B.op w - W ∈ L.ideal) :
    B.op (u * w) - U * W ∈ L.ideal := by
  have := add_mem (B.mul u w) (cong_mul L hu hw (B.mem w))
  simpa using this
theorem act_smul (c : R) {t : T} {U : MonoidAlgebra R G} (hu : B.op t - U ∈ L.ideal) :
    B.op (algebraMap R T c * t) - c • U ∈ L.ideal := by
  have := act_mul B (B.alg c) hu
  simpa [Algebra.smul_def] using this
theorem act_sum {ι : Type} (s : Finset ι) (f : ι → T) (F : ι → MonoidAlgebra R G)
    (h : ∀ i ∈ s, B.op (f i) - F i ∈ L.ideal) : B.op (∑ i ∈ s, f i) - ∑ i ∈ s, F i ∈ L.ideal := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using act_zero B
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have := add_mem (B.add (f i) (∑ j ∈ s, f j))
      (add_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
    have e : B.op (f i + ∑ j ∈ s, f j) - (F i + ∑ j ∈ s, F j) = B.op (f i + ∑ j ∈ s, f j) - (B.op (f i) + B.op (∑ j ∈ s, f j)) +
      ((B.op (f i) - F i) + (B.op (∑ j ∈ s, f j) - ∑ j ∈ s, F j)) := by abel
    rw [e]; exact this
theorem mapDomain_comp_monoidHom_eq {M N O : Type} [Monoid M] [Monoid N] [Monoid O] (f : N →* O) (g : M →* N) (x : MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain (f.comp g) x = MonoidAlgebra.mapDomain f (MonoidAlgebra.mapDomain g x) :=
  congrArg (fun φ => φ x) (MonoidAlgebra.mapDomainRingHom_comp (R := R) f g)
end act
section dbl1
variable {R Q G : Type} [CommRing R] [Group Q] [Group G]
theorem single_sub_single_mem_triv_ideal₃ (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single g' 1 ∈ (Level.triv R K).ideal := by
  have e : MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : R) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl
theorem dbl_one (j : Q →* G) (K : Subgroup Q) (K' : Subgroup G) (hj : ∀ k ∈ K, j k ∈ K') {δ : Q} (hδ : δ ∈ K) :
    dbl R j K δ - 1 ∈ (Level.triv R K').ideal := by
  classical
  unfold ArithmeticGroupCohomology.dbl
  have h1 : ((δ : Q) : Q ⧸ K) = ((1 : Q) : Q ⧸ K) := QuotientGroup.eq.2 (by simpa using K.inv_mem hδ)
  have ho : MulAction.orbit K ((δ : Q) : Q ⧸ K) = {((1 : Q) : Q ⧸ K)} := by
    rw [h1]; ext c; simp only [Set.mem_singleton_iff]; constructor
    · rintro ⟨k, rfl⟩
      show (((k : Q) * 1 : Q) : Q ⧸ K) = _
      exact QuotientGroup.eq.2 (by simpa using K.inv_mem k.2)
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [ho, finsum_mem_singleton]
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (1 : Q)
  rw [MonoidAlgebra.one_def]
  refine single_sub_single_mem_triv_ideal₃ K' ?_
  rw [hc, inv_one, one_mul, one_mul]
  exact hj _ c.2
end dbl1
section tk
variable {F : Fld} [NumberField F]
theorem heckeDiagonal_zero (w : Pl F) (n : ℕ) : UnitaryTraceFormula.tk w n 0 = 1 := by
  unfold UnitaryTraceFormula.tk
  convert SymplecticTransfer.tμ_zero (n := n) (v := w) using 2
  funext i; simp
end tk
section gen
variable {R G H : Type} [CommRing R] [Group G] [Group H]
theorem mapDomain_mem_triv_ideal (f : H →* G) (K' : Subgroup H) (K : Subgroup G) (hK : ∀ k ∈ K', f k ∈ K)
    {z : MonoidAlgebra R H} (hz : z ∈ (Level.triv R K').ideal) :
    MonoidAlgebra.mapDomain f z ∈ (Level.triv R K).ideal := by
  show MonoidAlgebra.mapDomainAlgHom R R f z ∈ _
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨f k, hK _ k.2⟩, ?_⟩
    rw [map_sub]
    simp [Level.triv, MonoidAlgebra.mapDomain_single]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem map_dbl {Q : Type} [Group Q] (f : G →* H) (j : Q →* G) (K : Subgroup Q) (δ : Q) :
    MonoidAlgebra.mapDomain f (dbl R j K δ) = dbl R (f.comp j) K δ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit K (δ : Q ⧸ K)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
    have e : ∀ z : MonoidAlgebra R G, MonoidAlgebra.mapDomain f z = MonoidAlgebra.mapDomainAlgHom R R f z := fun _ => rfl
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun c _ => by simp [MonoidAlgebra.mapDomain_single]
  · have hsu : ∀ (X : Type) [Group X] (m : Q →* X),
        (MulAction.orbit K (δ : Q ⧸ K) ∩ Function.support fun h : Q ⧸ K => MonoidAlgebra.single (m h.out) (1 : R)).Infinite := by
      intro X _ m
      have : Function.support (fun h : Q ⧸ K => MonoidAlgebra.single (m h.out) (1 : R)) = Set.univ :=
        Set.eq_univ_of_forall fun h => by simp
      rw [this, Set.inter_univ]; exact hs
    rw [finsum_mem_eq_zero_of_infinite (hsu G j), finsum_mem_eq_zero_of_infinite (hsu H (f.comp j))]
    simp
end gen
section loc
variable {F : Fld} [NumberField F] [IsCMField F]
theorem mem_levelAwayS_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {g : GLa F n} :
    g ∈ (hyperspecialAwayLevel p n S).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  show g ∈ prodGL _ ↔ _
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
theorem cmp_ent {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (i j : ι) :
    (localComponentGL w g).val i j = AutomorphicRepresentationsGL.ev w (g.val i j) := rfl
theorem loc_ent {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (Fv F w)) (i j : ι) :
    (localToAdelicGL w g).val i j = AutomorphicRepresentationsGL.upd w ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j) (g.val i j) := rfl
theorem cmp_loc_self {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (g : GL ι (Fv F w)) :
    localComponentGL w (localToAdelicGL w g) = g :=
  Units.ext (Matrix.ext fun i j => by rw [cmp_ent, loc_ent, AutomorphicRepresentationsGL.ev_update_self])
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {u w : Pl F} (h : u ≠ w) (g : GL ι (Fv F w)) :
    localComponentGL u (localToAdelicGL w g) = 1 :=
  Units.ext (Matrix.ext fun i j => by
    rw [cmp_ent, loc_ent, AutomorphicRepresentationsGL.ev_update_ne h, Units.val_one, one_apply, one_apply]
    split_ifs <;> simp)
theorem loc_mem {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) {k : GL (Fin n) (Fv F w)}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : localToAdelicGL w k ∈ (hyperspecialAwayLevel p n S).K := by
  rw [mem_levelAwayS_iff]
  intro u hu
  by_cases h : u = w
  · subst h; rw [cmp_loc_self]; exact hk
  · rw [cmp_loc_ne h]; exact one_mem _
variable {a b : ℕ}
end loc
section qu
variable {F : Fld} [NumberField F]
theorem not_dvd {p : ℕ} (hp : p.Prime) (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) : ¬ p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hc : p ∣ Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hc
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h3 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right h2
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h3
theorem residueCardUnit_coe_eq_absNorm {p : ℕ} [Fact p.Prime] [IsCMField F] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (not_dvd (Fact.out) w hw)
  unfold qu
  rw [dif_pos hu]
  rfl
end qu
end ResidueCardinalityCongruence
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SphericalDoubleCosetCongruence
open ResidueCardinalityCongruence
theorem exists_leviProjection_of_add_eq {K : Type} [CommRing K] (r N : ℕ) (h : r + r = N) :
    ∃ pB : AutomorphicCohomology.parJ K N r →* GL (Fin r) K × GL (Fin r) K, ∀ g (i j : Fin r),
      (pB g).1.val i j = g.1.val ⟨i, by have := i.2; omega⟩ ⟨j, by have := j.2; omega⟩ ∧
      (pB g).2.val i j = g.1.val ⟨r + i, by have := i.2; omega⟩ ⟨r + j, by have := j.2; omega⟩ := by
  subst h
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj K r r
  exact ⟨p, fun g i j => ⟨(hp g).1 i j, (hp g).2 i j⟩⟩
theorem exists_isSiegelLeviProjection [Rank] (K : Type) [CommRing K] : ∃ pB : AutomorphicCohomology.parJ K (2 * Rank.r) Rank.r →* GL (Fin Rank.r) K × GL (Fin Rank.r) K,
    SiegelLocalSatakeStatements.IsSiegelLeviProjection pB :=
  exists_leviProjection_of_add_eq Rank.r (2 * Rank.r) (by omega)
theorem leviSiegel_gen (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (r k N : ℕ) (h : r + r = N)
    (pB : AutomorphicCohomology.parJ (Fv F w) N r →* GL (Fin r) (Fv F w) × GL (Fin r) (Fv F w))
    (hpB : ∀ g (i j : Fin r), (pB g).1.val i j = g.1.val ⟨i, by have := i.2; omega⟩ ⟨j, by have := j.2; omega⟩ ∧
      (pB g).2.val i j = g.1.val ⟨r + i, by have := i.2; omega⟩ ⟨r + j, by have := j.2; omega⟩) (hk : k ≤ N) :
    ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) N r),
      dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (UnitaryTraceFormula.tk w N k) -
        MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) N r).subtype o ∈ (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin N))).ideal ∧
      MonoidAlgebra.mapDomain pB o - ∑ q ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
        (fun q => q.1 + q.2 = k), ((Ideal.absNorm w.asIdeal : S) ^ (q.1 * (r - q.2))) • heckeDoubleCosetTensor S w r r q.1 q.2 ∈
        (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin r)))).ideal := by
  subst h
  exact locSatN_holds F w S r r k pB (fun g => ⟨fun i j => (hpB g i j).1, fun i j => (hpB g i j).2⟩) hk
theorem locSat2 : SiegelLocalSatakeStatements.LocSat2 := fun F _ _ w S _ k pB hpB hk =>
  leviSiegel_gen F w S Rank.r k (2 * Rank.r) (by omega) pB hpB hk
section sat
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem tw_zero (n : ℕ) (S : Finset (Pl F)) : tw p n S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro x
  simp [tw]
theorem loc_comm {ι : Type} [Fintype ι] [DecidableEq ι] {u v : Pl F} (h : u ≠ v) (a : GL ι (Fv F u)) (b : GL ι (Fv F v)) :
    Commute (localToAdelicGL u a) (localToAdelicGL v b) := by
  show localToAdelicGL u a * localToAdelicGL v b = localToAdelicGL v b * localToAdelicGL u a
  refine Units.ext (Matrix.ext fun i k => AutomorphicRepresentationsGL.ext_ev fun x => ?_)
  have hc : localComponentGL x (localToAdelicGL u a) * localComponentGL x (localToAdelicGL v b) = localComponentGL x (localToAdelicGL v b) * localComponentGL x (localToAdelicGL u a) := by
    by_cases hx : x = u
    · subst hx; rw [cmp_loc_ne h b, mul_one, one_mul]
    · rw [cmp_loc_ne hx a, mul_one, one_mul]
  rw [← cmp_ent, ← cmp_ent, map_mul, map_mul, hc]
theorem satakeDiagonal_zero_eq_one (w : Pl F) (n : ℕ) (β : Bool) : SatakeGeneratorStatements.dT w n 0 β = 1 := by
  cases β <;> simp [SatakeGeneratorStatements.dT, heckeDiagonal_zero]
variable {S : Finset (Pl F)} {n : ℕ} (B : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S))
theorem rv (hB : IsSphG p B) (w : Pl F) (hwS : w ∉ S) (hwc : cP w ≠ w) (β : Bool) (i : ℕ) (hi : i ≤ n) :
    B.op (tv p n S w i β) - dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (SatakeGeneratorStatements.dT w n i β) ∈ (hyperspecialAwayLevel p n S).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, satakeDiagonal_zero_eq_one]
    have := sub_mem (act_one B) (dbl_one (R := Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hyperspecialAwayLevel p n S).K
      (fun k hk => loc_mem hwS hk) (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ cP w ≠ w ∧ i ≤ n := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc]
    exact hB (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
end sat
end SphericalDoubleCosetCongruence
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitarySatakeSum
open ResidueCardinalityCongruence SphericalDoubleCosetCongruence
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
theorem cc_ne {w : Pl F} (hwc : cP w ≠ w) : cP (cP w) ≠ cP w := fun h => hwc (by rw [← h]; exact AutomorphyLiftingStatement.cPl_cPl w)
theorem satSumU (B : (hyperspecialAwayLevel p Rank.r S).Act (HeckeRingGLAwayS p Rank.r S)) (hB : IsSphG p B) (hovP : UnitaryTraceFormula.ovP F p ⊆ S) (w : Pl F)
    (hwS : w ∉ S) (hwc : cP w ≠ w) (hcS : cP w ∉ S) (k : ℕ) (hk : k < 2 * Rank.r + 1) :
    B.op (siegelSatake p Rank.r S 0 (X ((⟨w, hwS, hwc⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) S))) -
      ∑ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter (fun q => q.1 + q.2 = k),
        ((Ideal.absNorm w.asIdeal : Ol p) ^ (q.1 * (Rank.r - q.2))) •
          (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1) *
            dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹) ∈
      (hyperspecialAwayLevel p Rank.r S).ideal := by
  have hq : ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := residueCardUnit_coe_eq_absNorm w (fun h => hwS (hovP h))
  rw [siegelSatake, AlgHom.comp_apply, tw_zero, AlgHom.id_apply, aeval_X, Finset.sum_filter, Finset.sum_product]
  refine act_sum B _ _ _ fun a ha => act_sum B _ _ _ fun b hb => ?_
  have ha' : a ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb' : b ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  dsimp only
  by_cases hab : a + b = k
  · rw [if_pos hab, if_pos hab, hq, ← MvPolynomial.algebraMap_eq, mul_assoc]
    exact act_smul B _ (act_mul B (rv B hB w hwS hwc true a ha') (rv B hB (cP w) hcS (cc_ne hwc) false b hb'))
  · rw [if_neg hab, if_neg hab, sub_zero]; exact act_zero B
end UnitarySatakeSum
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryGeneratorCongruence
open ResidueCardinalityCongruence SphericalDoubleCosetCongruence UnitarySatakeSum
theorem sum_cong {R G : Type} [CommRing R] [Group G] (I : Ideal (MonoidAlgebra R G)) {ι : Type} (s : Finset ι) (c : ι → R)
    (L U V : ι → MonoidAlgebra R G) (h : ∀ i ∈ s, U i - V i ∈ I) :
    ∑ i ∈ s, c i • (L i * U i) - ∑ i ∈ s, c i • (L i * V i) ∈ I := by
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← smul_sub, ← mul_sub]
  exact Submodule.smul_of_tower_mem _ _ (I.mul_mem_left _ (h i hi))
theorem satakeSiegelGenerator_of (hE : SiegelLocalSatakeStatements.LocEmb) : SatakeGeneratorStatements.SatakeSiegelGenerator := by
  intro _ F _ _ p _ S A B pr hU hS hovP hA hB hpr x
  obtain ⟨⟨w, hwS, hwc⟩, ⟨k, hk⟩⟩ := x
  have hcS : cP w ∉ S := fun h => hwS (by have := (hS _ h).2; rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
  obtain ⟨j, hj, hAx⟩ := hA (⟨w, hwS, hwc⟩, ⟨k, hk⟩)
  dsimp only at hAx
  obtain ⟨pB, hpB⟩ := exists_isSiegelLeviProjection (Fv F w)
  obtain ⟨τ, hτK, hτd, hjK, hjP⟩ := hE F w j pr pB hU hwc hj hpr hpB
  obtain ⟨o, h1, h2⟩ := locSat2 F w (Ol p) k pB hpB (by omega)
  let ιP : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    { toFun := fun g => ⟨j g.1, (hjP g).fst⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j _ _) }
  have hjL : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), j g ∈ (hyperspecialUnitaryLevel p S).K := by
    intro g hg
    show j g ∈ IwahoriModel.VH.unitaryProductLevel₂ _
    simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro u
    by_cases hu : u ∈ S
    · simp [hu]
    · rw [if_neg hu]
      by_cases h1 : u = w
      · subst h1; rw [hj.self]; exact hg
      · by_cases h2 : u = cP w
        · subst h2; exact hjK g hg
        · rw [hj.other g u h1 h2]; exact one_mem _
  refine ⟨MonoidAlgebra.mapDomain ιP o, ?_, ?_⟩
  · have e1 : MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
          (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r).subtype o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]; rfl
    have e2 : dbl (Ol p) j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
          (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k)) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [map_dbl, MonoidHom.comp_id]
    have hm := mapDomain_mem_triv_ideal (R := Ol p) j _ (hyperspecialUnitaryLevel p S).K hjL h1
    rw [e1, ← sub_add_sub_cancel _ (dbl (Ol p) j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k))]
    refine add_mem hAx ?_
    rw [e2, ← map_sub]
    exact hm
  · have hcomm : ∀ a b, Commute (localToAdelicGL w a) (((localToAdelicGL (cP w)).comp τ) b) := fun a b => loc_comm (Ne.symm hwc) a _
    let Φ : GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w) →* GLa F Rank.r :=
      MonoidHom.noncommCoprod (localToAdelicGL w) ((localToAdelicGL (cP w)).comp τ) hcomm
    have e3 : MonoidAlgebra.mapDomain pr (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain pB o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f o) (congrArg DFunLike.coe (MonoidHom.ext fun g => (hjP g).snd))
    have hΦK : ∀ z ∈ (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)), Φ z ∈ (hyperspecialAwayLevel p Rank.r S).K := fun z hz =>
      mul_mem (loc_mem hwS (Subgroup.mem_prod.1 hz).1) (loc_mem hcS (hτK _ (Subgroup.mem_prod.1 hz).2))
    have hm2 := mapDomain_mem_triv_ideal (R := Ol p) Φ _ (hyperspecialAwayLevel p Rank.r S).K hΦK h2
    replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ _ ∈ (hyperspecialAwayLevel p Rank.r S).ideal := hm2
    have cl : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [map_dbl, map_dbl]
      congr 1
      exact MonoidHom.ext fun x => by simp [Φ]
    have cr : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = MonoidAlgebra.mapDomain (localToAdelicGL (cP w))
          (MonoidAlgebra.mapDomain τ (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f _)
        (congrArg DFunLike.coe (MonoidHom.ext fun x => by simp [Φ]))
    rw [map_sub, map_sum] at hm2
    simp only [heckeDoubleCosetTensor, map_smul, map_mul, cl, cr] at hm2
    have hd : ∀ i, i ≤ Rank.r → MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i))) -
        dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈ (hyperspecialAwayLevel p Rank.r S).ideal := by
      intro i hi
      have h3 := mapDomain_mem_triv_ideal (R := Ol p) (localToAdelicGL (cP w)) _ (hyperspecialAwayLevel p Rank.r S).K (fun z hz => loc_mem hcS hz) (hτd (Ol p) i hi)
      replace h3 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP w)) _ ∈ (hyperspecialAwayLevel p Rank.r S).ideal := h3
      have e : dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ =
          MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP w))
            (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹) := by
        show _ = MonoidAlgebra.mapDomain _ _
        rw [map_dbl, MonoidHom.comp_id]
      rw [map_sub] at h3
      rw [e]
      exact h3
    have hsd := sum_cong (hyperspecialAwayLevel p Rank.r S).ideal ((Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
      (fun q => q.1 + q.2 = k)) (fun q => (Ideal.absNorm w.asIdeal : Ol p) ^ (q.1 * (Rank.r - q.2)))
      (fun q => dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1))
      (fun q => MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.2))))
      (fun q => dbl (Ol p) (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹)
      (fun q hq => hd q.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2)))
    have hs := satSumU B hB hovP w hwS hwc hcS k hk
    rw [e3]
    have := sub_mem (sub_mem hs hm2) hsd
    convert this using 1
    abel
end UnitaryGeneratorCongruence
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DualMatrixConjugation
section mat
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem swapMatrix_mul_mul_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) A) (a b) : (UnitaryLift.EvenFormMatrix n A * M * UnitaryLift.EvenFormMatrix n A) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mat_inv (g : UnitaryLift.EvenUnitaryGroup n A) : UnitaryLift.mat g⁻¹ = UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix n A := by
  have h : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix n A := g.2
  refine Units.inv_eq_of_mul_eq_one_right ?_
  show UnitaryLift.mat g * _ = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
theorem mat_inv_apply (g : UnitaryLift.EvenUnitaryGroup n A) (a b) : UnitaryLift.mat g⁻¹ a b = star (UnitaryLift.mat g b.swap a.swap) := by
  rw [mat_inv, swapMatrix_mul_mul_apply, conjTranspose_apply]
end mat
section ix
variable [Rank]
theorem coe_blockIndex_inl (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inl i) : Fin (2 * Rank.r)) : ℕ) = i := by
  simp [IwahoriModel.VH.ix4]
theorem coe_blockIndex_inr (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inr i) : Fin (2 * Rank.r)) : ℕ) = Rank.r + (Rank.r - (i + 1)) := by
  simp [IwahoriModel.VH.ix4, Fin.val_rev]
  omega
theorem coe_blockIndex_swap (s : UnitaryLift.EvenUnitaryIndex Rank.r) : ((IwahoriModel.VH.ix4 s.swap : Fin (2 * Rank.r)) : ℕ) = 2 * Rank.r - 1 - IwahoriModel.VH.ix4 s := by
  rcases s with a | a <;> have := a.2 <;> simp only [Sum.swap_inl, Sum.swap_inr, coe_blockIndex_inl, coe_blockIndex_inr] <;> omega
theorem blockIndex_symm_rev_swap (i : Fin (2 * Rank.r)) : (IwahoriModel.VH.ix4.symm i.rev).swap = IwahoriModel.VH.ix4.symm i := by
  rw [Equiv.eq_symm_apply]
  apply Fin.ext
  rw [coe_blockIndex_swap, Equiv.apply_symm_apply, Fin.val_rev]
  have := i.2
  omega
end ix
section glob
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem cmp_val (u : Pl F) (g : IwahoriModel.VH.UUa F) (i j) :
    (IwahoriModel.VH.unitaryLocalComponent u g).val i j = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g (IwahoriModel.VH.ix4.symm i) (IwahoriModel.VH.ix4.symm j)) := rfl
theorem ent (u : Pl F) (g : IwahoriModel.VH.UUa F) (a b) :
    AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g a b) = (IwahoriModel.VH.unitaryLocalComponent u g).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) := by
  rw [cmp_val]; simp
theorem cmp_conj (w : Pl F) (g : IwahoriModel.VH.UUa F) (i j) :
    (IwahoriModel.VH.unitaryLocalComponent (cP w) g).val i j = UnitaryLift.cL rfl (((IwahoriModel.VH.unitaryLocalComponent w g)⁻¹).val j.rev i.rev) := by
  rw [← map_inv, cmp_val, cmp_val, mat_inv_apply, blockIndex_symm_rev_swap, blockIndex_symm_rev_swap, ← ArithmeticGroupCohomology.SiegelBlockRelations.star_ev, star_star]
theorem dual_cmp (w : Pl F) (g : IwahoriModel.VH.UUa F) :
    IwahoriModel.VH.unitaryLocalComponent (cP w) g = ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (IwahoriModel.VH.unitaryLocalComponent w g) :=
  Units.ext (Matrix.ext fun i j => by rw [cmp_conj, ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv_val])
theorem dual_K (w : Pl F) {n : ℕ} {g : GL (Fin n) (Fv F w)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin n) := by
  rw [← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄] at hg ⊢
  exact ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv_mem_parahoric _ (DefiniteUnitaryGroup.valuation_localConj _ rfl) _ (fun i j h => absurd h (lt_irrefl _)) g hg
end glob
end DualMatrixConjugation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DoubleCosetIsomorphism
variable {S H H' : Type} [CommRing S] [Group H] [Group H']
theorem smul_mk (K : Subgroup H) (k : K) (g : H) : (k • ((g : H) : H ⧸ K)) = ((k.1 * g : H) : H ⧸ K) := rfl
theorem dbl_iso (τ : H →* H') (hb : Function.Bijective τ) (K : Subgroup H) (K' : Subgroup H')
    (hK : ∀ g, τ g ∈ K' ↔ g ∈ K) (δ : H) :
    MonoidAlgebra.mapDomain τ (dbl S (MonoidHom.id _) K δ) - dbl S (MonoidHom.id _) K' (τ δ) ∈
      (Level.triv S K').ideal := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (_ - _ : MonoidAlgebra S H') 0]; exact zero_mem _
  rw [ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
  unfold ArithmeticGroupCohomology.dbl
  let Q : H ⧸ K → H' ⧸ K' := Quotient.map' τ (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact (hK _).2 hab)
  have hQ : ∀ g : H, Q (g : H ⧸ K) = ((τ g : H') : H' ⧸ K') := fun g => rfl
  have hQi : Set.InjOn Q (MulAction.orbit K ((δ : H) : H ⧸ K)) := by
    intro a _ b _ hab
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    rw [hQ, hQ, QuotientGroup.eq, ← map_inv, ← map_mul] at hab
    exact QuotientGroup.eq.2 ((hK _).1 hab)
  have horb : MulAction.orbit K' ((τ δ : H') : H' ⧸ K') = Q '' MulAction.orbit K ((δ : H) : H ⧸ K) := by
    ext c'
    constructor
    · rintro ⟨k', rfl⟩
      obtain ⟨k, hk⟩ := hb.2 k'.1
      have hkK : k ∈ K := (hK k).1 (hk ▸ k'.2)
      refine ⟨(⟨k, hkK⟩ : K) • ((δ : H) : H ⧸ K), ⟨_, rfl⟩, ?_⟩
      show Q ((k * δ : H) : H ⧸ K) = _
      rw [hQ, map_mul, hk]
      rfl
    · rintro ⟨c, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨τ k.1, (hK _).2 k.2⟩, ?_⟩
      show ((τ k.1 * τ δ : H') : H' ⧸ K') = Q ((k.1 * δ : H) : H ⧸ K)
      rw [hQ, map_mul]
  rw [horb, finsum_mem_image hQi]
  simp only [MonoidHom.id_apply]
  by_cases hs : (MulAction.orbit K ((δ : H) : H ⧸ K)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun c _ => ResidueCardinalityCongruence.single_sub_single_mem_triv_ideal₃ K' ?_
    refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  · have hsu : ∀ f : H ⧸ K → H', (MulAction.orbit K ((δ : H) : H ⧸ K) ∩
        Function.support fun c => MonoidAlgebra.single (f c) (1 : S)).Infinite := by
      intro f
      have : Function.support (fun c => MonoidAlgebra.single (f c) (1 : S)) = Set.univ :=
        Set.eq_univ_of_forall fun c => by simp
      rw [this, Set.inter_univ]; exact hs
    rw [finsum_mem_eq_zero_of_infinite (hsu _), finsum_mem_eq_zero_of_infinite (hsu fun c => (Q c).out), sub_zero]
    exact zero_mem _
theorem doubleCosetElement_eq_of_mul (j : H →* H') (K : Subgroup H) {δ δ' k₁ k₂ : H} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K)
    (h : δ' = k₁ * δ * k₂) : dbl S j K δ' = dbl S j K δ := by
  unfold ArithmeticGroupCohomology.dbl
  have e : ((δ' : H) : H ⧸ K) = (⟨k₁, h₁⟩ : K) • ((δ : H) : H ⧸ K) := by
    rw [smul_mk, h]
    refine QuotientGroup.eq.2 ?_
    simpa [mul_assoc] using K.inv_mem h₂
  rw [e, MulAction.orbit_smul]
end DoubleCosetIsomorphism
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DualHeckeDoubleCoset
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem dual_heckeDiagonal (w : Pl F) (n i : ℕ) :
    ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (UnitaryTraceFormula.tk w n i) = SymplecticTransfer.dg (fun a : Fin n =>
      Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom (SymplecticTransfer.unif w) ^ (-(if (a.rev : ℕ) < i then (1 : ℤ) else 0))) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv_val, UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, diagonal_apply, diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [if_true]
    rw [← map_zpow]
    rfl
  · rw [if_neg (fun e => h (Fin.rev_injective e).symm), if_neg h, map_zero]
theorem norm_conj_uniformizer (w : Pl F) : ‖(Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom (SymplecticTransfer.unif w) *
    (SymplecticTransfer.unif (cP w))⁻¹ : (Fv F (cP w))ˣ).val‖ = 1 := by
  have hv : Valued.v ((UnitaryLift.cL (E := F) (w := w) rfl) (SymplecticTransfer.unif w).val) = WithZero.exp (-1 : ℤ) := by
    exact (DefiniteUnitaryGroup.valuation_localConj _ rfl _).trans (QuaternionJacquetLanglands.CMQuadraticNormCharacter.val_unif w)
  have h1 := SymplecticTransfer.norm_of_val (cP w) hv
  rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif]
  show ‖(UnitaryLift.cL (E := F) (w := w) rfl) (SymplecticTransfer.unif w).val‖ * _ = 1
  rw [h1, _root_.zpow_neg_one, inv_inv, inv_mul_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ (cP w))]
theorem dual_heckeDiagonal_mem_doubleCoset (w : Pl F) (n i : ℕ) : ∃ k₁ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin n), ∃ k₂ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin n),
    ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (UnitaryTraceFormula.tk w n i) = k₁ * (UnitaryTraceFormula.tk (cP w) n i)⁻¹ * k₂ := by
  let μ : Fin n → ℤ := fun a => if (a : ℕ) < i then 1 else 0
  let P := SymplecticTransfer.permGL (Fv F (cP w)) (Fin.revPerm (n := n))
  let U := SymplecticTransfer.dg (fun a : Fin n => (Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom (SymplecticTransfer.unif w) *
    (SymplecticTransfer.unif (cP w))⁻¹) ^ (-μ a.rev))
  have hU : U ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin n) := SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun a => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_conj_uniformizer, _root_.one_zpow]
  refine ⟨P⁻¹, inv_mem (SymplecticTransfer.permGL_mem _), P * U, mul_mem (SymplecticTransfer.permGL_mem _) hU, ?_⟩
  have e1 : P⁻¹ * (UnitaryTraceFormula.tk (cP w) n i)⁻¹ * P = SymplecticTransfer.tμ n (cP w) ((-μ) ∘ Fin.revPerm) := by
    rw [UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg]; exact SymplecticTransfer.tμ_perm _ _
  rw [← mul_assoc, e1, dual_heckeDiagonal, SymplecticTransfer.tμ, ← SymplecticTransfer.diagonalGL_mul₂]
  congr 1
  funext a
  simp only [μ, Function.comp_apply, Pi.neg_apply, Pi.mul_apply, Fin.revPerm_apply]
  rw [mul_zpow, mul_left_comm, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, mul_one]
end DualHeckeDoubleCoset
end WeightedShifting
end
end
