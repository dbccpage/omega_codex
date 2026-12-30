import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements02
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.FullCompatibility
import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.GaleRyser
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.Z
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
variable {p n : ℕ} [Fact p.Prime]
def GnP (K : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → IsWeilDeligneGeneric (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j r)
def IsTransportedWeilDeligneRep (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (ι : Ql p ≃+* ℂ) (R : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (Ql p))
    (N : Matrix (Fin n) (Fin n) (Ql p)) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : Prop :=
  V.N = N.map ι ∧ ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ w : x.W, (w : G) = PadicHodge.res j γ → V.ρ w = (R γ).map ι
def IsWeilDeligneRepAtPlaceOverP (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) : Prop :=
  ∃ R N, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) R N ∧ IsTransportedWeilDeligneRep x j ι R N V
variable (p) in
structure LocalDictionaryAtP : Prop where
  ex : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) R N, PadicHodge.Ind j x.P →
    PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) R N → ∃ V, IsTransportedWeilDeligneRep x j ι R N V
  uq : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V V', PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V → IsWeilDeligneRepAtPlaceOverP x j ι r V' →
    V.par = V'.par
  sup : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) R N (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (φ : WeilDeligneTheory.Par x), PadicHodge.Ind j x.P → IsTransportedWeilDeligneRep x j ι R N V →
    (∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, PadicHodge.res j γ ∈ x.W → ι (R γ).trace = WeilDeligneTheory.chP x φ (PadicHodge.res j γ)) →
    SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V.par = SymmetricPowerDeduction.Loc.sup φ
  rk : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V J, PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
    TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) → ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf x) k V.par = rkJ J k
  ty : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, IsWeilDeligneRepAtPlaceOverP x j ι r V →
    ∃ J, TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r)
  unl : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
    IsWeilDeligneGeneric (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) → SymmetricPowerDeduction.Loc.Unlinked (l := WeilDeligneTheory.locOf x) V.par
  small : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
    RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (l := WeilDeligneTheory.locOf x) V.par → IsWeilDeligneGeneric (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r)
  res : ∀ n (x y : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, x.IsLocalExtension y → PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
    ∃ V', IsWeilDeligneRepAtPlaceOverP y j ι r V' ∧ ∀ a ∈ V.par, ∃ b ∈ V'.par, b.2 = a.2
  sum : ∀ n (y : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (ρ : Rep n (Ol p)) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol p)) V
    (Vi : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ (d i)), PadicHodge.Ind j y.P → IsRep (Gal y.k) ρ → (∀ i, IsRep (Gal y.k) (σ i)) →
    RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i)) → IsWeilDeligneRepAtPlaceOverP y j ι ρ V → (∀ i, IsWeilDeligneRepAtPlaceOverP y j ι (σ i) (Vi i)) →
    ∀ a ∈ V.par, ∃ i, ∃ b ∈ (Vi i).par, b.2 = a.2
  one : ∀ n (K : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)), n = 1 → FiniteDimensional ℚ K → GnP K P σ
structure LocalGenericity (p : ℕ) [Fact p.Prime] : Prop where
  iso : ∀ n (K : Fld) P (r s : Rep n (Ol p)), FiniteDimensional ℚ K → IsRep (Gal K) r → IsRep (Gal K) s →
    Iso (Gal K) (gen r) (gen s) → GnP K P s → GnP K P r
  down : ∀ n (K L : Fld) P (r : Rep n (Ol p)), K ≤ L → FiniteDimensional ℚ L → GnP L P r → GnP K P r
  left : ∀ n m (K : Fld) P (r : Rep n (Ol p)) (A : Rep m (Ol p)) ν, 0 < m → FiniteDimensional ℚ K → P.IsMaximal →
    IsRep (Gal K) r → IsRep (Gal K) A → DrW K ν A → GnP K P (tn r A) → GnP K P r
  ind : ∀ n d c N (L M : Fld) (σ : Fin c → G) (e : Fin N ≃ Fin c × Fin (n * d)) (r : Rep n (Ol p)) (X : Rep d (Ol p))
    (ρ : Rep N (Ol p)) P ν, 0 < N → FiniteDimensional ℚ M → L ≤ M → GalOver L M → F.IsCosetRepresentativeSystem L M σ → P.IsMaximal →
    IsRep (Gal L) r → IsRep (Gal M) X → IsRep (Gal L) ρ → DrW M ν X → loc L P ≤ Gal M →
    F.IsInducedInBasis L M σ e (tn r X) ρ → GnP L P ρ → GnP L P r
def MonodromyLeType (R : Rep n (Ol p)) (P₀ : Ideal Zb) (L : Fld) [NumberField L] (π : Cusp L (Fin n)) : Prop :=
  ∀ (hP : P₀.IsMaximal) (j : Qb →+* Ql p) J, PadicHodge.Ind j P₀ → TyL J (PadicHodge.localGaloisComap j L P₀) (PadicHodge.localPullbackRep j R) →
    ∀ k, NormFunctor.GaleRyserInequalities.jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP)) k ≤ rkJ J k
def LiftingHypothesesAtP (Φ : ∀ (p N : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld), Rep N (Ol p) → Ideal Zb → Prop) : Prop :=
  ∀ (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))) (P₀ : Ideal Zb), 1 < n₀ * m → Fd K → ContainsTwoPRootsOfUnity p K →
  IsRep (Gal K) R → AutomorphyLifting.UnrAe K R → IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf (n₀ * m)) μ' R' π' → (∀ g ∈ Gal K, red R g = red R' g) →
  RegularElementsSpan₂ K R R' → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  DrW K μ R → DworkFamily.IsRegularHodgeTate (n₀ * m) μ → DrW K μ' R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) → StBase R' R → P₀.IsMaximal → (p : Zb) ∈ P₀ → Φ p (n₀ * m) ι K R P₀
def PotentialAutomorphyLifting : Prop := LiftingHypothesesAtP fun p N _ ι K R P₀ => ∀ Y : Fld, IsAvoidField K Y →
  ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin N)), Ext K L Y ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf N) R ∧ MonodromyLeType R P₀ L π
def GenericityLiftingAtP : Prop := LiftingHypothesesAtP fun p N _ ι K R P₀ => GnP K P₀ R
def GenericityAtP : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (P : Ideal Zb),
  RegularReciprocity.IsCMNumberField₂ F → (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) → 2 ≤ n → IsRep (Gal F) r → RegularReciprocity.St.RegGeom .dR F μ (gen r) →
  RegularReciprocity.St.IrrInf F (gen r) → P.IsMaximal → (p : Zb) ∈ P → GnP F P r
def FullLocalGlobalAtP : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
  (hP : P.IsMaximal) (j : Qb →+* Ql l), 0 < m → RegularReciprocity.Nice π.k → π.π.IsRegularAlgebraic → AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r → PadicHodge.Ind j P →
  ∃ V, IsWeilDeligneRepAtPlaceOverP (π.pt P hP) j ι r V ∧ V.par = π.normalizedTwistParameter P hP
abbrev AllLoc : Prop := ∀ (p : ℕ) [Fact p.Prime], LocalDictionaryAtP p
abbrev AllLocalGenericity : Prop := ∀ (p : ℕ) [Fact p.Prime], LocalGenericity p
def LiftGOf : Prop := AllLoc → AllLocalGenericity → FrattiniAvoidFieldKeepsJointImage → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂ → PotentialAutomorphyLifting → GenericityLiftingAtP
def FullLocalGlobalOfGenericity : Prop := AllLoc → RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → RegularReciprocity.St.FontaineMazurIrreducible .dR → RegularReciprocity.St.GaloisRepresentationGeometric .dR → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂ → GenericityAtP → FullLocalGlobalAtP
def FullLocalGlobalTransfer : Prop := RegularReciprocity.St.GaloisRepExistsAlmostEverywhere → FullLocalGlobalAtP → RegularReciprocity.St.LocalGlobalFullAtP
end SemistableCompatibility.Z
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.RankOneGenericity
variable {p : ℕ} [Fact p.Prime]

theorem comm_one (A B : Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)) : A * B = B * A := by
  ext i k
  simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim k 0, mul_comm]

theorem genL_of_rank_one (H : Subgroup (PadicHodge.Γ p)) (hH : IsOpen (H : Set (PadicHodge.Γ p))) (ρ : PadicHodge.LRep p 1) : IsWeilDeligneGeneric H ρ := by
  intro r N hr Y hY _
  obtain ⟨g, hg, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  obtain ⟨-, hu, -⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).str 1 H ρ r N hr
  have hunit := hu g hg ⟨0, f, hd⟩
  have e := hY g hg 0 f hd
  rw [pow_zero, one_smul, comm_one (r g) Y] at e
  have hp1 : (p : PadicHodge.Qp p) ^ f ≠ 1 := by
    intro h
    have h2 : ((p ^ f : ℕ) : PadicHodge.Qp p) = ((1 : ℕ) : PadicHodge.Qp p) := by push_cast; exact h
    have h3 := Nat.cast_injective h2
    have : 1 < p ^ f := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    omega
  have e2 : ((p : PadicHodge.Qp p) ^ f - 1) • (Y * r g) = 0 := by
    rw [sub_smul, one_smul, ← e, sub_self]
  have e3 : Y * r g = 0 := by
    rcases smul_eq_zero.1 e2 with h | h
    · exact absurd (sub_eq_zero.1 h) hp1
    · exact h
  obtain ⟨u, hu'⟩ := hunit
  rw [← hu'] at e3
  have e4 := congrArg (· * (u⁻¹ : (Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p))ˣ).val) e3
  rwa [mul_assoc, Units.mul_inv, mul_one, zero_mul] at e4

end SemistableCompatibility.RankOneGenericity

namespace SemistableCompatibility.Z
variable {p : ℕ} [Fact p.Prime]

theorem gnP_of_rank_one (p : ℕ) [Fact p.Prime] : ∀ n (K : Fld) (P : Ideal Zb) (σ : Rep n (Ol p)), n = 1 →
    FiniteDimensional ℚ K → GnP K P σ := by
  intro n K P σ hn hK j hj
  subst hn
  exact SemistableCompatibility.RankOneGenericity.genL_of_rank_one _ (LarsenPink.isOpen_localGaloisSubgroup hj K) _

end SemistableCompatibility.Z
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.ParameterRestriction
variable {p n : ℕ} [Fact p.Prime]

theorem par_res {x y : Pt} (hle : x.IsLocalExtension y) (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ y.k y.P ℂ n)
    (h : ∀ j, ∀ g ∈ y.W, V'.prim j g = V.prim j g) : V'.par = restrictParameter₂ x y 1 V.par := by
  have o : Ov x y 1 := ⟨hle.1, one_mem _, by simp [hle.2]⟩
  refine Z_inj weil y (funext fun t => funext fun g => ?_)
  rw [Z_res weil o]
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h j g hg, o.nrm weil _ hg]
    simp
  · rw [restrictConjCharacter_of_not_mem hg, Z_not _ _ _ hg]

theorem prim_eq {x y : Pt} (hWy : ∀ g ∈ y.W, g ∈ x.W) (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ y.k y.P ℂ n)
    (hN : V'.N = V.N) (hρ : ∀ (g : G) (a : g ∈ y.W) (b : g ∈ x.W), V'.ρ ⟨g, a⟩ = V.ρ ⟨g, b⟩) (j : ℕ) (g : G)
    (hg : g ∈ y.W) : V'.prim j g = V.prim j g := by
  unfold WeilDeligneRep₂.prim WeilDeligneRep₂.K subgroupExtendByZero₃
  rw [dif_pos hg, dif_pos (hWy g hg), hN]
  dsimp only
  rw [hρ g hg (hWy g hg)]

end SemistableCompatibility.ParameterRestriction
end
end
