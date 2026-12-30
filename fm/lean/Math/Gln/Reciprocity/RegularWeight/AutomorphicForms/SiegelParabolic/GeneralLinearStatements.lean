import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open ArithmeticGroupCohomology (GLa GLq localComponentGL localToAdelicGL rationalToAdelicGL₅)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel levelAwayFromPrime piQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
variable [Rank]
section
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
abbrev GLmLevelInput.I (X : GLmLevelInput l E L Λ 𝒬) : Ideal (OE E) := Ideal.span {X.ϖ}
def GLmLevelInput.vT (X : GLmLevelInput l E L Λ 𝒬) (i : ∀ n, 𝒬.I n) : Ql l := X.ζ fun n => C (𝒬.tW X.I n (MvPolynomial.X (i n)))
def GLmLevelInput.IsElementarySymmetricValue (X : GLmLevelInput l E L Λ 𝒬) (i : Fin q) (k : ℕ) (a : Ql l) : Prop :=
  ∀ y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n, (∀ n, 𝒬.IsElementarySymmetricInvariant X.I n i k (y n)) → X.ζ (fun n => C (y n)) = a
def indexMapOfEquiv {V V' : Type} {m : ℕ} (e : V' ≃ V) : IxG V' m → IxG V m :=
  Sum.map id (Sum.map (fun x => ((e x.1.1, x.1.2), x.2)) fun x => (e x.1, x.2))
structure IsLevelInputExtension (X : GLmLevelInput l E L Λ 𝒬) (X' : GLmLevelInput l E' L Λ 𝒬') (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool)
    (eV : X'.Lc.V ≃ X.Lc.V) (eE : X'.Lc.Emb ≃ X.Lc.Emb) : Prop where
  le : E ≤ E'
  pv : ∀ v, ∃ h : X'.pv v = X.pv (eV v), X.κ (eV v) (X.Lc.ϖ (eV v) : X.Lc.K (eV v)) = h ▸ X'.κ v (X'.Lc.ϖ v : X'.Lc.K v)
  d : ∀ v, X'.Lc.d v = X.Lc.d (eV v)
  v0 : eV X'.v₀ = X.v₀
  pl : ∀ e, X.Lc.pl (eE e) = eV (X'.Lc.pl e)
  emb : ∀ e (x : L), ((X'.Lc.τ e ((X'.κ _).symm (algebraMap L _ x)) : E') : Ql l) = ((X.Lc.τ (eE e) ((X.κ _).symm (algebraMap L _ x)) : E) : Ql l)
  pi : ∀ e, piE X'.Lc e = piE X.Lc (eE e)
  β : ∀ e b, X'.β (e, b) = X.β (eE e, b)
  η : ∀ i, (X'.η i : Ql l) = X.η i
  u : ((X'.ϖ ^ X'.h * X'.u₀ : OE E') : Ql l) = (X.ϖ ^ X.h * X.u₀ : OE E)
  vU : ∀ a, X'.ζ (fun _ => MvPolynomial.X a) = X.ζ fun _ => MvPolynomial.X (indexMapOfEquiv eV a)
  vT : ∀ i i', (∀ n, ix n (i n) = ix' n (i' n)) → X'.vT i' = X.vT i
  vE : ∀ i k a, X.IsElementarySymmetricValue i k a → X'.IsElementarySymmetricValue i k a
structure HasAllSplitOperators (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (S : Finset (Pl L)) (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) : Prop where
  all : ∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix n i = (w, k, b)
  rt : ∀ i k, X.IsElementarySymmetricValue i k (NormFunctor.elementarySymmetricValue (fun a => ((τ (i, a) : OE E) : Ql l)) k)
  rc : ∀ i k (j : ∀ n, 𝒬.I n), 0 < k → (∀ n, ix n (j n) = (cP (Λ.w n i), k, true)) → X.vT j = NormFunctor.elementarySymmetricValue (fun a => ((τc (i, a) : OE E) : Ql l)) k
abbrev GLmLevelInput.fr (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (J : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (Λ₂ : AuxiliaryLocalData L l (q + q) U)
    (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ)
    (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) (Pt : HeckeMonoidDatum (UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)) : UnitaryHeckeFrame l E L q U :=
  ⟨X.ϖ, X.Lc, X.pv, X.κ, X.Gl, S, J, Jt, Λ, Λ₂, 𝒬t, 𝒬₂, twistedPlaceIndex, ix₂, X.v₀, X.PG, Pt⟩
def heckeLocalElement (x : Pl L × ℕ × Bool) : GLa L Rank.r := localToAdelicGL x.1 (if x.2.2 then UnitaryTraceFormula.tk x.1 Rank.r x.2.1 else (UnitaryTraceFormula.tk x.1 Rank.r x.2.1)⁻¹)
structure TwistingCharacterData (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ)
    (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ) : Prop where
  lev : ∀ g ∈ levelAwayFromPrime l J, χ g = 1
  rat : ∀ γ, χ (rationalToAdelicGL₅ L _ γ) * χp (X.PG.ι γ) = 1
  alg : ∀ k ∈ X.Lc.dbl.SemilocalIwahoriSubgroup Rank.r, algebraMap (OE E) E (χp k) = ∏ e, X.Lc.dbl.τ e (k (X.Lc.dbl.pl e)).val.det ^ sh e
  atQ : ∀ n i a, X.ϖ ^ Λ.κ n ∣ (χ (localToAdelicGL (Λ.w n i) (TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i) {a})) : OE E) - θ₀ i
  atC : ∀ n i a (x : (Fv L (cP (Λ.w n i)))ˣ), x.val = UnitaryLift.cL rfl (Λ.π n i).val →
    X.ϖ ^ Λ.κ n ∣ (χ (localToAdelicGL (cP (Λ.w n i)) (TameTaylorWilesSystems.diagonalPowerOnSet x {a})) : OE E) - θ₁ i
def blockRootsAtQ {O : Type} [CommRing O] {q m : ℕ} (τ τc : PlaceRankIndex q m → Oˣ) (θ₀ θ₁ : Fin q → Oˣ) (z : PlaceRankIndex q (2 * m)) : Oˣ :=
  if h : z.2.val < m then θ₀ z.1 * τ (z.1, ⟨z.2.val, h⟩) else (θ₁ z.1 * τc (z.1, (⟨z.2.val - m, by omega⟩ : Fin m).rev))⁻¹
structure TwRel (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) {S : Finset (Pl L)} {J : LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L}
    {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ}
    {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool} {Pt : HeckeMonoidDatum (UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)}
    (Z : TwistedFamilyData (X.fr S J Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ)
    (τ₂ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ) (η' : Fin q → OE E) (θ₀ : Fin q → (OE E)ˣ) : Prop where
  iw : ∀ v, Jt (X.pv v) = AutomorphicRepresentationsGL.Iw (X.pv v) (2 * Rank.r) ∧ Jt (cP (X.pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))
  nea : ArithmeticGroupCohomology.IsTorsionFreeLevel (IwahoriModel.VH.rationalToAdelicUnitary₂ L) (IwahoriModel.VH.unitaryProductLevel₂ (Function.update Jt (X.pv X.v₀) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))
  β : ∀ e i, Z.β e i = X.β e i - sh e
  h : Z.h = X.h
  u : Z.u₀ = χp (X.PG.t (.inl ())) * X.u₀
  vU : ∀ a, Z.ζ (fun _ => MvPolynomial.X a) = ((χp (X.PG.t a) : OE E) : Ql l) * X.ζ fun _ => MvPolynomial.X a
  vT : ∀ (i : ∀ n, 𝒬.I n) (i₂ : ∀ n, 𝒬₂.I n), (∀ n, ix n (i n) = ix₂ n (i₂ n)) →
    Z.ζ (fun n => C (algebraMap (OE E) (𝒬₂.WeylInvariantLevelRing X.I n) ((χ (heckeLocalElement (ix n (i n))))⁻¹ : (OE E)ˣ) * 𝒬₂.tW X.I n (MvPolynomial.X (i₂ n)))) = X.vT i
  tau : ∀ x (y : ∀ n, 𝒬₂.WeylInvariantLevelRing X.I n), (∀ n, InvariantRing.val _ _ (y n) = Z.ρ n (𝒬t.laurentToHecke X.I n (blockEsymmSub (firstBlock Rank.r) τ₂ x))) → Z.ζ (fun n => C (y n)) = 0
  eta : ∀ i, X.ϖ * η' i = X.η i * θ₀ i
  fam : FamilyAtQLastClause X.ϖ (firstBlock Rank.r) τ₂ η' Λ.κ Z.ct
end
namespace T
omit [Rank] in
def ForallGLmLevelData (l q : ℕ) [Fact l.Prime] (Φ : ∀ [Rank] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)), GLmLevelInput l E L Λ 𝒬 → LvJ L Rank.r → Finset (Pl L) →
    (∀ n, 𝒬.I n → Pl L × ℕ × Bool) → Prop) : Prop := ∃ n₀ : ℕ → ℕ,
  ∀ [Rank] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r)
    (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool), Slow Λ n₀ → 0 < Rank.r → X.Ok J → GeneralLinearGlobalData 𝒬 J ix → IsHyperspecialOutsideLevel l J S →
    (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → (∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n i, (ix n i).1 ∉ S ∧ cP (ix n i).1 ≠ (ix n i).1) → Φ E L U Λ 𝒬 X J S ix
omit [Rank] in
def FibreTowerFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (ϖ : OE E) (Γ 𝒢 σ Y Mo : Type) [Group Γ] [Group 𝒢]
  [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ)
  (deg : Mo → ℕ) (c : ℕ) (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg c) (M₀ : ProfiniteCoefficientModule (OE E) P.Δ) (a : σ) (h : ℕ) (u₀ : (OE E)ˣ),
  CoefficientRingConditions l (OE E) E ϖ → 𝒳.I = Ideal.span {ϖ} → FinAll 𝒳 P 𝒜 ℬ D → IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ →
  (∀ j i, j ≠ i → 𝔟.a (P.t a) j i = 0) → (∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔟.a (P.t a) j j) →
  let T := (𝒳.cy P 𝒜 ℬ M₀).cone (𝒳.th a (ϖ ^ h * u₀))
  T.Top U (D + 1) ∧ (∀ j, IsFiniteUpToPower (𝒳.al σ) l (T.L U j)) ∧ LevAt T U (𝒳.al σ ((ϖ ^ h * u₀) ^ 2))
omit [Rank] in
def ResFld : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r), ∃ N₀ > 0, ∀ r₀, r₀ = Rank.r →
  ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (X : GLmLevelInput l E L Λ 𝒬) S ix τ τc, 0 < Rank.r → X.Ok J₀ → GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S → (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → HasAllSplitOperators X ix S τ τc →
    ∀ z, ‖(((τ z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1 ∧ ‖(((τc z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1
omit [Rank] in
def ZInBig : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ →
  ∃ (E' : Cf l) (_ : IsDiscreteValuationRing (OE E')) (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : _) (X' : GLmLevelInput l E' L Λ 𝒬') (eV : _) (eE : _)
    (τ τc : _), E₁ ≤ E' ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E') ∧ GeneralLinearGlobalData 𝒬' J ix' ∧ (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) ∧
    IsLevelInputExtension X X' ix ix' eV eE ∧ HasAllSplitOperators X' ix' S τ τc
omit [Rank] in
def ExistsFrame : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ),
  (∀ b, X.ζ b ∈ OE E) → HasAllSplitOperators X ix S τ τc → ∃ M₀ > 0, ∀ (S' : Finset (Pl L)) (J' : LvJ L Rank.r) χ χp sh θ₀ θ₁ (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ),
  (U : Filter ℕ) ≤ cofinite → UnitaryLift.Unr L → 2 ≤ Rank.r → (∀ v, 0 < X.Lc.d v) → (∀ v, (Rank.r ^ 2 + 4) * X.Lc.d v ≤ ∑ v', X.Lc.d v') →
  S ⊆ S' → (∀ w ∈ S', cP w ≠ w ∧ cP w ∈ S') → (∀ n i, Λ.w n i ∉ S') → IsHyperspecialOutsideLevel l J' S' → (∀ w, J' w ≤ J w) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r ∧ J' w = J w) →
  (∃ w₀ ∈ S', w₀ ∉ UnitaryTraceFormula.ovP L l ∧ ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : 𝓞 L) ∈ w₀.asIdeal ∧ ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J' w, ∀ i j,
    Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2)) →
  TwistingCharacterData X J' χ χp sh θ₀ θ₁ → (∀ i a b, a ∈ firstBlock Rank.r → b ∉ firstBlock Rank.r → IsUnit ((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : OE E) - blockRootsAtQ τ τc θ₀ θ₁ (i, b))) →
  (∀ i, ‖(X.η i : Ql l)‖ < ‖((Rank.r * l : ℕ) : Ql l)‖) → (∀ e i, (M₀ : ℤ) ∣ η e i) → (∀ e, X.Lc.pl e.1 ≠ X.v₀ → η e = 0) →
  (∀ e i j, X.β (e, false) i - sh (e, false) + (X.h + 1) + Rank.r ^ 2 + 2 * Rank.r < X.β (e, true) j - sh (e, true)) →
  ∀ [IsLocalRing (PS E 2)], ∃ (Jt : _) (Λ₂ : _) (𝒬t : _) (𝒬₂ : _) (twistedPlaceIndex : _) (ix₂ : _) (Pt : _) (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)) (η' : _),
    (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt).Ok ∧ Z.Ok ∧ HMod Z ∧ Z.η = η ∧ TwRel X ix Z χ χp sh (blockRootsAtQ τ τc θ₀ θ₁) η' θ₀
end T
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
open ArithmeticGroupCohomology (GLa GLq prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (rationalToAdelicUnitary₂ unitaryProductLevel₂)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def OccurrenceForPoints : Prop := OccurrenceTransferCorrespondence → SemilinearNatMapKilling → ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (𝒴 : PrimeToPFunctor A Γ U R') τ τ'
  (c₀ : ℕ) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A) (K : Type) [Field K] [CharZero K] (ζ : (∀ n, MvPolynomial σ (R n)) →+* K), 0 < c₀ →
  OccurrenceTransferHyp 𝒳 𝒴 τ τ' c₀ → ((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).OccursInCohomology U (RingHom.ker ζ) →
  ∃ ζ' : (∀ n, MvPolynomial σ (R' n)) →+* K, ((𝒴.cy P 𝒜 ℬ M).cone (𝒴.th a u)).OccursInCohomology U (RingHom.ker ζ') ∧
    (∀ b b', CoeffwiseRelated σ (Cor τ τ') b b' → ζ' b' = ζ b) ∧ ∀ b', ∃ b, CoeffwiseRelated σ (Cor τ τ') b b'
def PackagesWithSameRelations : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (h' : ℕ) (η' : Fin h' → A)
  (c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O q m) (Pk' : CochainPackage 𝒬 J Γ Z η' c'), 0 < m → 𝒬.P J η c = 𝒬.P J η' c' →
  ∀ (𝒢 σ Y : Type) [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) θ j b,
    ((Pk.𝒟.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔ ((Pk'.𝒟.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b
def ModTw : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (Γ σ Y : Type) [Group Γ] [MulAction Γ Y] (P : HeckeMonoidDatum Γ (L.G N) σ)
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor O Γ U R) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (c : ℕ) (β η η' : L.Emb → Fin N → ℤ)
  (sh : L.Emb → ℤ) (χ : L.G N →* Oˣ) (𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c)
  (𝔟' : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c) (M₀ M₀' : ProfiniteCoefficientModule O P.Δ) (a : σ) (u : O) (K : Type) [Field K]
  (ζ : (∀ n, MvPolynomial σ (R n)) →+* K), P.K = L.SemilocalIwahoriSubgroup N → P.Δ = L.IwahoriDominantMonoid N → (∀ b, (P.t b : L.G N) ∈ L.Tp N) →
  (∀ k ∈ L.SemilocalIwahoriSubgroup N, algebraMap O E (χ k) = ∏ e, L.τ e (k (L.pl e)).val.det ^ sh e) → LocalDataAtPrime.Pts β η 𝔟 → LocalDataAtPrime.Pts (fun e i => β e i - sh e) η' 𝔟' →
  IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ → IsMono 𝔟' PowerSeries.constantCoeff Set.univ M₀' →
  ((𝒳.cy P 𝒜 ℬ (twP ((Units.coeHom O).comp (χ⁻¹.comp P.Δ.subtype)) M₀)).cone (𝒳.th a u)).OccursInCohomology U (RingHom.ker ζ) →
  ∃ ζ' : (∀ n, MvPolynomial σ (R n)) →+* K, ((𝒳.cy P 𝒜 ℬ M₀').cone (𝒳.th a (χ (P.t a) * u))).OccursInCohomology U (RingHom.ker ζ') ∧
    ζ'.range = ζ.range ∧ (∀ r : ∀ n, R n, ζ' (cR σ r) = ζ (cR σ r)) ∧
    ∀ b, ζ' (fun _ => X b) = ζ (𝒳.al σ (χ (P.t b))) * ζ fun _ => X b
def LimitIndependentOfConstant : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (Γ σ Y : Type) [Group Γ] [MulAction Γ Y] (P : HeckeMonoidDatum Γ (L.G N) σ)
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor O Γ U R) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (c c' : ℕ) (β η η' : L.Emb → Fin N → ℤ)
  (𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c) (𝔟' : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c')
  (M₀ M₀' : ProfiniteCoefficientModule O P.Δ) θ j, LocalDataAtPrime.Pts β η 𝔟 → LocalDataAtPrime.Pts β η' 𝔟' → IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ →
  IsMono 𝔟' PowerSeries.constantCoeff Set.univ M₀' →
  Nonempty (((𝒳.cy P 𝒜 ℬ M₀).cone θ).L U j ≃ₗ[∀ n, MvPolynomial σ (R n)] ((𝒳.cy P 𝒜 ℬ M₀').cone θ).L U j)
def cZero {O : Type} [CommRing O] {q m : ℕ} (η' : Fin q → O) : ℕ → PlaceRankIndex (q + q) m → Fin 1 → LaurentRingAtQ O (q + q) m := fun _ z _ =>
  Fin.addCases (motive := fun _ => LaurentRingAtQ O (q + q) m) (fun i => AddMonoidAlgebra.single (-Pi.single z 1) (η' i)) (fun _ => 0) z.1
def RhoFam : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 => ∀ (O' : Type) [CommRing O'] (ϖ : O')
  (τ : PlaceRankIndex q (2 * Rank.r) → O'ˣ) (η' : Fin q → O') (ct : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin 1 → LaurentRingAtQ O' q (2 * Rank.r)) ρ,
  IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ (Ideal.span {ϖ}) ρ → Eqv ct →
  (∀ n, ∃ (Q : Fin q × Bool × Fin (2 * Rank.r + 1) → PlaceRankIndex q (2 * Rank.r) → LaurentRingAtQ O' q (2 * Rank.r)) (y : PlaceRankIndex q (2 * Rank.r) → LaurentRingAtQ O' q (2 * Rank.r)),
    (∀ x, BlkEqv (firstBlock Rank.r) (Q x)) ∧ BlkEqv (firstBlock Rank.r) y ∧ ∀ z, ct n z 0 =
      (if z.2 ∈ firstBlock Rank.r then AddMonoidAlgebra.single (-Pi.single z 1) (η' z.1) else 0) + ∑ x, blockEsymmSub (firstBlock Rank.r) τ x * Q x z +
        algebraMap O' (LaurentRingAtQ O' q (2 * Rank.r)) (ϖ ^ Λ.κ n) * y z) →
  ∃ (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin 1 → LaurentRingAtQ O' (q + q) Rank.r) (r : ℕ) (φ : Fin r → ∀ n, 𝒬₂.WeylInvariantLevelRing (Ideal.span {ϖ}) n)
    (x : Fin r → Fin q × Bool × Fin (2 * Rank.r + 1)), Eqv c₂ ∧ Eqv (cZero (m := Rank.r) η') ∧
    IsImageFamily 𝒬t 𝒬₂ (Ideal.span {ϖ}) ρ (𝒬t.P (Ideal.span {ϖ}) (fun _ : Fin 1 => ϖ) ct) (𝒬₂.P (Ideal.span {ϖ}) (fun _ : Fin 1 => ϖ) c₂) ∧
    InvariantEquivariantDifference 𝒬₂ (Ideal.span {ϖ}) c₂ (cZero η') φ ∧ Function.Surjective x ∧
    ∀ k n, InvariantRing.val _ _ (φ k n) = ρ n (𝒬t.laurentToHecke (Ideal.span {ϖ}) n (blockEsymmSub (firstBlock Rank.r) τ (x k)))
def PtOf : Prop := OperatorQuotientFinite → ForallRingSeqUltrafilter fun R _ U => ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (α : OE E →+* ∀ n, R n) (T : ComplexTower₂ R) (j : ℕ) (z : Ideal (∀ n, R n)),
  FiniteDimensional ℚ_[l] E → z.IsPrime → z.comap α = ⊥ → IsFiniteUpToPower α l (T.L U j) → ¬ ZeroAt z (T.L U j) →
  ∃ ζ : (∀ n, R n) →+* Ql l, RingHom.ker ζ = z ∧ IsIntegralPoint₂ α ζ ∧ ∀ (S : Type) [CommRing S] (f : S →+* ∀ n, R n) (ζ₀ : S →+* Ql l) (α₀ : OE E →+* S),
    f.comp α₀ = α → (∀ o, ζ₀ (α₀ o) = o) → RingHom.ker ζ₀ = z.comap f → ∃ ζ' : (∀ n, R n) →+* Ql l, RingHom.ker ζ' = z ∧ IsIntegralPoint₂ α ζ' ∧ ζ'.comp f = ζ₀
def LevExN : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) κ (𝒢 : Glob Lc pv κ) (S : Finset (Pl L)) (J : LvJ L Rank.r), IsLoc Lc pv κ →
  UnitaryLift.Unr L → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → IsHyperspecialOutsideLevel l J S → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  (∃ w₀ ∈ S, w₀ ∉ UnitaryTraceFormula.ovP L l ∧ ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : 𝓞 L) ∈ w₀.asIdeal ∧ ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J w, ∀ i j,
    Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2)) →
  (∀ g, g ∈ prodGL J ↔ g ∈ levelAwayFromPrime l J ∧ 𝒢.jG g ∈ Lc.dbl.SemilocalIwahoriSubgroup Rank.r) ∧ ∃ Jt, CompatibleLevels l S J Jt 𝒢.prA 𝒢.sA ∧
    (∀ g, g ∈ unitaryProductLevel₂ Jt ↔ g ∈ levelFullAtPrime l Jt ∧ 𝒢.jU g ∈ Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) ∧
    ∀ v, (Jt (pv v) = AutomorphicRepresentationsGL.Iw (pv v) (2 * Rank.r) ∧ Jt (cP (pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))) ∧
      ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Function.update Jt (pv v) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))
def FibreTowerFiniteOfParts : Prop := Lev → FinitenessAndCompactness → MonomialModuleCompactness → MonomialModuleProperties → BrF → TwOf → TwLaw → FibreTowerFinite
def ZInBigOf : Prop := PackageOfSlowGrowth → CEx → PackageExists → AuxiliaryLevelDataExists → LevelChange → KerMap → GeneralLinearCohomologyBounds → FibreTowerFinite → ExtPt → PtOf → BaseCh → GlobEx → ModEx → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId →
  MkP → LimitIndependentOfConstant → ZInBig
def ExistsFrameOfParts : Prop := PackageOfSlowGrowth → CEx → PackageExists → InvariantFamilyChange → OccurrenceOfSwap → KoszulNakayama → AuxiliaryLevelDataExists → LevExN → GlobEx → RhoEx → RhoFam → FamilyAtQExists → LevelChange → KerMap → Twist →
  ModTw → LimitIndependentOfConstant → ConjugatePlacesExtension → PackagesWithSameRelations → OccurrenceForPoints → OccurrenceTransferCorrespondence → SemilinearNatMapKilling → ExtPt → FibreTowerFinite → GeneralLinearCohomologyBounds → ModEx → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → MkP → ExistsFrame
def UpperBoundOfSiegelInputs : Prop := GeneralLinearCohomologyBounds → KernelCharacterBounds → NuEx → UnitaryCohomologyBounds → SiegelZigzag → GlobEx → LocalIwahoriFactorisation → UpB
def CenExOf : Prop := CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → GlobEx → CenEx
def ResFldOf : Prop := GeneralLinearCohomologyBounds → FibreTowerFinite → ExtPt → LocalIwahoriFactorisation → TwDep → ResFld
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitPolynomialStatements
def IsUnitPolyCoeffSeq {l : ℕ} [Fact l.Prime] (E0 : Cf l) (r : ℕ) (a : ℕ → Ql l) : Prop :=
  a 0 = 1 ∧ (∀ k, r < k → a k = 0) ∧ (∀ k, a k ∈ OE E0) ∧ ∃ u : (OE E0)ˣ, ((u : OE E0) : Ql l) = a r
def ZRoots : Prop := ∀ (l : ℕ) [Fact l.Prime] (E0 : Cf l) (r : ℕ) (ι : Type) [Fintype ι] (a : ι → ℕ → Ql l),
  FiniteDimensional ℚ_[l] E0 → (∀ i, IsUnitPolyCoeffSeq E0 r (a i)) → ∃ E2 : Cf l, E0 ≤ E2 ∧ FiniteDimensional ℚ_[l] E2 ∧
    ∃ τ : ι → Fin r → (OE E2)ˣ, ∀ i k, NormFunctor.elementarySymmetricValue (fun x => (((τ i x : OE E2)) : Ql l)) k = a i k
def ExtendOperators : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∃ (E0 : Cf l) (𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool) (X' : GLmLevelInput l E L Λ 𝒬') (eV : _) (eE : _)
    (A Cc : Fin q → ℕ → Ql l), FiniteDimensional ℚ_[l] E0 ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E0) ∧ GeneralLinearGlobalData 𝒬' J ix' ∧
    (∀ n i, (ix' n i).1 ∉ S ∧ cP (ix' n i).1 ≠ (ix' n i).1) ∧ IsLevelInputExtension X X' ix ix' eV eE ∧
    (∀ n w k b, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix' n i = (w, k, b)) ∧
    (∀ i, IsUnitPolyCoeffSeq E0 Rank.r (A i) ∧ IsUnitPolyCoeffSeq E0 Rank.r (Cc i)) ∧ (∀ i k, X'.IsElementarySymmetricValue i k (A i k)) ∧
    ∀ i k (j : ∀ n, 𝒬'.I n), 0 < k → (∀ n, ix' n (j n) = (cP (Λ.w n i), k, true)) → X'.vT j = Cc i k
def ExtendScalarsOfLevelInput : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∀ E0 E₁ : Cf l, FiniteDimensional ℚ_[l] E0 → FiniteDimensional ℚ_[l] E₁ → (∀ b, X.ζ b ∈ OE E0) →
  ∃ (E' : Cf l) (_ : IsDiscreteValuationRing (OE E')) (X' : GLmLevelInput l E' L Λ 𝒬) (eV : _) (eE : _),
    E₁ ≤ E' ∧ E0 ≤ E' ∧ X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E') ∧ IsLevelInputExtension X X' ix ix eV eE
def ZRelTr : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E₂ E₃ : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (X₂ : GLmLevelInput l E₂ L Λ 𝒬') (X₃ : GLmLevelInput l E₃ L Λ 𝒬')
  ix ix' eV eE eV' eE', IsLevelInputExtension X X₂ ix ix' eV eE → IsLevelInputExtension X₂ X₃ ix' ix' eV' eE' → IsLevelInputExtension X X₃ ix ix' (eV'.trans eV) (eE'.trans eE)
end UnitPolynomialStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarPointStatements
open UnitPolynomialStatements
def IntegersIsDVR : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E → IsDiscreteValuationRing (OE E)
def ScalPt : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix =>
  ∀ (E0 E' : Cf l) (hle : E ≤ E') [IsDiscreteValuationRing (OE E')], FiniteDimensional ℚ_[l] E' → E0 ≤ E' → (∀ b, X.ζ b ∈ OE E0) →
  ∃ (X' : GLmLevelInput l E' L Λ 𝒬) (eV : _) (eE : _), X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E') ∧ IsLevelInputExtension X X' ix ix eV eE
theorem zScal_of (hD : IntegersIsDVR) (hP : ScalPt) : ExtendScalarsOfLevelInput := by
  intro l q _
  obtain ⟨n₀, h⟩ := hP l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hsl hr hok hgl hgood hS1 hS2 hS3 E0 E₁ hE0 hE₁ hint
  have := hE0
  have := hE₁
  have := hok.fd
  have hd := hD l (E₁ ⊔ E0 ⊔ E) inferInstance
  obtain ⟨X', eV, eE, h1, h2, h3⟩ := h E L U Λ 𝒬 X J S ix hsl hr hok hgl hgood hS1 hS2 hS3 E0 (E₁ ⊔ E0 ⊔ E) le_sup_right
    inferInstance (le_trans le_sup_right le_sup_left) hint
  exact ⟨_, hd, X', eV, eE, le_trans le_sup_left le_sup_left, le_trans le_sup_right le_sup_left, h1, h2, h3⟩
end ScalarPointStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientFieldExtension
theorem coeffIntegers_mono₂ {l : ℕ} [Fact l.Prime] {E₂ E₃ : Cf l} (h : E₂ ≤ E₃) : OE E₂ ≤ OE E₃ := fun x hx =>
  Subring.mem_inf.2 ⟨h (Subring.mem_inf.1 hx).1, (Subring.mem_inf.1 hx).2⟩
def lcExt {l : ℕ} [Fact l.Prime] {E E' : Cf l} (hle : E ≤ E') (Lc : LocalDataAtPrime l (OE E) E)
    (hϖ : ∀ e (y : OE E'), algebraMap (OE E') E' y = IntermediateField.inclusion hle (Lc.τ e (Lc.ϖ (Lc.pl e))) → ¬ IsUnit y) :
    LocalDataAtPrime l (OE E') E' where
  V := Lc.V
  K := Lc.K
  Ov := Lc.Ov
  ϖ := Lc.ϖ
  mem := Lc.mem
  fac := Lc.fac
  d := Lc.d
  bs := Lc.bs
  int := Lc.int
  Emb := Lc.Emb
  pl := Lc.pl
  τ e := (IntermediateField.inclusion hle).comp (Lc.τ e)
  τint e x hx := by
    obtain ⟨y, hy⟩ := Lc.τint e x hx
    refine ⟨⟨y, coeffIntegers_mono₂ hle y.2⟩, ?_⟩
    show _ = IntermediateField.inclusion hle (Lc.τ e x)
    rw [← hy]
    exact Subtype.ext rfl
  τϖ := hϖ
  nrm v x := by
    have := congrArg (IntermediateField.inclusion hle) (Lc.nrm v x)
    rw [map_prod, AlgHom.commutes] at this
    exact this
def NonunitsStayNonunits : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l), E ≤ E' → ∀ (y : OE E) (y' : OE E'), (y : Ql l) = y' → ¬ IsUnit y → ¬ IsUnit y'
theorem hϖ_of (hN : NonunitsStayNonunits) {l : ℕ} [Fact l.Prime] {E E' : Cf l} (hle : E ≤ E') (Lc : LocalDataAtPrime l (OE E) E) :
    ∀ e (y : OE E'), algebraMap (OE E') E' y = IntermediateField.inclusion hle (Lc.τ e (Lc.ϖ (Lc.pl e))) → ¬ IsUnit y := by
  intro e y' hy'
  obtain ⟨y, hy⟩ := Lc.τint e _ (Lc.mem (Lc.pl e)).1
  refine hN l E E' hle y y' ?_ (Lc.τϖ e y hy)
  have := congrArg (fun z : E' => (z : Ql l)) hy'
  rw [← hy] at this
  exact this.symm
end CoefficientFieldExtension
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarExtensionStatements
def coeffIntegersInclusion {l : ℕ} [Fact l.Prime] {E E' : Cf l} (h : E ≤ E') : OE E →+* OE E' := Subring.inclusion (CoefficientFieldExtension.coeffIntegers_mono₂ h)
def CoeffIntegersFreeSummand : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (h : E ≤ E'), FiniteDimensional ℚ_[l] E' →
  ∃ (d : ℕ) (e : Fin d → OE E') (p : Fin d → OE E' →+ OE E) (r : OE E' →+ OE E), (∀ k o x, p k (coeffIntegersInclusion h o * x) = o * p k x) ∧
    (∀ x, x = ∑ k, coeffIntegersInclusion h (p k x) * e k) ∧ (∀ o x, r (coeffIntegersInclusion h o * x) = o * r x) ∧ r 1 = 1
def CoeffIntegersEmbeddings : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (h : E ≤ E'), FiniteDimensional ℚ_[l] E' → Normal ℚ_[l] E' →
  ∀ s : OE E' →+* Ql l, (∀ o, s (coeffIntegersInclusion h o) = o) → ∃ σ : OE E' ≃+* OE E', (∀ x, s (σ x) = x) ∧ ∀ o, σ (coeffIntegersInclusion h o) = coeffIntegersInclusion h o
end ScalarExtensionStatements
end Classicality
end
end
section

open ChangeOfWeight NumberField MvPolynomial IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EsymmSmallMembership
section
variable {R : Type} [CommRing R] {m : ℕ}
theorem esymm_eq_zero_of_card_lt₂ (t : Fin m → R) (k : ℕ) (h : m < k) : NormFunctor.elementarySymmetricValue t k = 0 := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]
theorem esymm_card_eq_prod₅ (t : Fin m → R) : NormFunctor.elementarySymmetricValue t m = ∏ j, t j := by
  unfold NormFunctor.elementarySymmetricValue
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.sum_singleton]
theorem map_esymm_fin {S : Type} [CommRing S] (f : R →+* S) (t : Fin m → R) (k : ℕ) : f (NormFunctor.elementarySymmetricValue t k) = NormFunctor.elementarySymmetricValue (fun a => f (t a)) k := by
  simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod]
theorem esymm_inv₂ (s t : Fin m → R) (h : ∀ a, s a * t a = 1) (d : ℕ) (hd : d ≤ m) : NormFunctor.elementarySymmetricValue s d * NormFunctor.elementarySymmetricValue t m = NormFunctor.elementarySymmetricValue t (m - d) := by
  rw [esymm_card_eq_prod₅]
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.sum_mul]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hS.2]⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega⟩
  · intro S _
    rw [← Finset.prod_mul_prod_compl S t, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun a _ => h a,
      Finset.prod_const_one, one_mul]
theorem esymm_hom {S : Type} [CommRing S] (φ : R →+* S) (s : Multiset R) (n : ℕ) : φ (s.esymm n) = (s.map φ).esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, Function.comp_def,
    map_multiset_prod]
theorem esymm_img {N : ℕ} (e : Fin m → Fin N) (he : Function.Injective e) (f : Fin N → R) (d : ℕ) :
    ((Finset.univ.image e).val.map f).esymm d = NormFunctor.elementarySymmetricValue (fun a => f (e a)) d := by
  rw [show Finset.univ.image e = Finset.univ.map ⟨e, he⟩ from (Finset.map_eq_image ⟨e, he⟩ _).symm, Finset.map_val, Multiset.map_map, Finset.esymm_map_val]
  rfl
theorem inj_f : Function.Injective (posB m false) := fun a b h => by
  have := congrArg Fin.val h
  simp only [posB] at this
  exact Fin.ext (by simpa using this)
theorem inj_t : Function.Injective fun a : Fin m => posB m true a.rev := fun a b h => by
  have := congrArg Fin.val h
  simp only [posB] at this
  exact Fin.rev_injective (Fin.ext (by simpa using this))
theorem compl_blk : (firstBlock m)ᶜ = Finset.univ.image fun a : Fin m => posB m true a.rev := by
  ext x
  have hx := x.2
  simp only [firstBlock, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h1 : m ≤ x.val := by
      by_contra h2
      exact h ⟨⟨x.val, by omega⟩, Fin.ext (by simp [posB])⟩
    exact ⟨(⟨x.val - m, by omega⟩ : Fin m).rev, Fin.ext (by simp [posB]; omega)⟩
  · rintro ⟨a, rfl⟩ ⟨b, hb⟩
    have := congrArg Fin.val hb
    have hb2 := b.2
    simp [posB] at this
    omega
theorem card_blk : (firstBlock m).card = m := by
  rw [firstBlock, Finset.card_image_of_injective _ inj_f, Finset.card_univ, Fintype.card_fin]
theorem tau_f {q : ℕ} (τ τc : PlaceRankIndex q m → Rˣ) (θ₀ θ₁ : Fin q → Rˣ) (i : Fin q) (a : Fin m) :
    blockRootsAtQ τ τc θ₀ θ₁ (i, posB m false a) = θ₀ i * τ (i, a) := by
  have := a.2
  simp [blockRootsAtQ, posB, this]
theorem tau_t {q : ℕ} (τ τc : PlaceRankIndex q m → Rˣ) (θ₀ θ₁ : Fin q → Rˣ) (i : Fin q) (a : Fin m) :
    blockRootsAtQ τ τc θ₀ θ₁ (i, posB m true a.rev) = (θ₁ i * τc (i, a))⁻¹ := by
  have h : ¬ (posB m true a.rev).val < m := by simp [posB]
  unfold blockRootsAtQ
  rw [dif_neg h]
  congr 4
  rw [Fin.rev_eq_iff]
  exact Fin.ext (by simp [posB])
end
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
theorem val_inj (n : ℕ) : Function.Injective (InvariantRing.val (𝒬.R J n) (NormFunctor.WQ q m)) := fun _ _ h => Subtype.ext h
theorem exists_isE₂ (n : ℕ) (i : Fin q) (k : ℕ) : ∃ y, 𝒬.IsElementarySymmetricInvariant J n i k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, by unfold GlobalLevelData.IsElementarySymmetricInvariant; rw [map_one]; simp [NormFunctor.elementarySymmetricValue]⟩
  by_cases hm : m < k
  · exact ⟨0, by unfold GlobalLevelData.IsElementarySymmetricInvariant; rw [map_zero, esymm_eq_zero_of_card_lt₂ _ _ hm]⟩
  refine ⟨⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k, fun w => ?_⟩, rfl⟩
  have h := NormFunctor.DiamondLaurentRing.alpha_fix (T := 𝒬.T J n) (M := l ^ n) q m w (X (i, ⟨k - 1, by omega⟩))
  rw [NormFunctor.DiamondLaurentRing.alpha_X] at h
  have e : (k - 1) + 1 = k := by omega
  simp only [e] at h
  exact h
theorem lau_laurentVar₂ (n : ℕ) (z : PlaceRankIndex q m) : 𝒬.laurentToHecke J n (laurentVar A z) = 𝒬.t J n z := by
  unfold GlobalLevelData.laurentToHecke laurentVar
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp [Pi.single_apply, apply_ite, Finset.prod_ite_eq']
theorem lau_algebraMap₃ (n : ℕ) (c : A) : 𝒬.laurentToHecke J n (algebraMap A (LaurentRingAtQ A q m) c) = 𝒬.o J n c := by
  unfold GlobalLevelData.laurentToHecke
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.liftNCRingHom_single]
  simp
theorem val_alg (n : ℕ) (c : A) : InvariantRing.val _ _ (algebraMap A (𝒬.WeylInvariantLevelRing J n) c) = 𝒬.o J n c := rfl
theorem cochainPackage_s_eq_algebraMap {O Γ Z : Type} [CommRing O] [Algebra O A] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
    {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) : Pk.𝒟.s n a = algebraMap A _ a :=
  val_inj 𝒬 J n (by rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s, val_alg])
theorem cochainPackage_al_eq {O Γ Z : Type} [CommRing O] [Algebra O A] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h h' : ℕ} {η : Fin h → A}
    {η' : Fin h' → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c' : ℕ → PlaceRankIndex q m → Fin h' → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c)
    (Pk' : CochainPackage 𝒬 J Γ Z η' c') (σ : Type) : Pk.𝒟.al σ = Pk'.𝒟.al σ :=
  RingHom.ext fun a => funext fun n => by
    show C (Pk.𝒟.s n a) = C (Pk'.𝒟.s n a)
    rw [cochainPackage_s_eq_algebraMap, cochainPackage_s_eq_algebraMap]
theorem cochainPackage_ideal_eq {O Γ Z : Type} [CommRing O] [Algebra O A] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A}
    {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) : Pk.𝒟.I = J := Pk.hD.I.trans (Pk.hE.I.trans Pk.hC.I)
end
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem mem_coeffIntegers_iff (x : Ql l) : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  simp only [LocalLiftingRing.OE]
  simp
  intro _
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
theorem norm_le (x : OE E) : ‖(x : Ql l)‖ ≤ 1 := ((mem_coeffIntegers_iff _).1 x.2).2
theorem unit_iff (x : OE E) : IsUnit x ↔ ¬ ‖(x : Ql l)‖ < 1 := by
  constructor
  · intro hx h
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have h1 : ‖(x : Ql l)‖ * ‖(y : Ql l)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hy]; simp
    nlinarith [norm_le y, norm_nonneg (x : Ql l), norm_nonneg (y : Ql l)]
  · intro h
    have h1 : ‖(x : Ql l)‖ = 1 := le_antisymm (norm_le x) (not_lt.1 h)
    have h0 : (x : Ql l) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
    exact IsUnit.of_mul_eq_one ⟨(x : Ql l)⁻¹, (mem_coeffIntegers_iff _).2 ⟨inv_mem ((mem_coeffIntegers_iff _).1 x.2).1, by rw [norm_inv, h1]; simp⟩⟩
      (Subtype.ext (mul_inv_cancel₀ h0))
variable [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
theorem max_eq (h : Irreducible ϖ) : maximalIdeal (OE E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 h
theorem small_mem (h : Irreducible ϖ) (o : OE E) (ho : ‖(o : Ql l)‖ < 1) : o ∈ Ideal.span {ϖ} := by
  rw [← max_eq h]
  exact (mem_maximalIdeal _).2 fun hu => (unit_iff o).1 hu ho
theorem unif (h : Irreducible ϖ) : FramedDeformation.Unif ϖ :=
  ⟨by by_contra h1; exact h.not_isUnit ((unit_iff ϖ).2 h1), fun o ho => Ideal.mem_span_singleton.1 (small_mem h o ho)⟩
end
end EsymmSmallMembership
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace StandardPointLift
theorem lift_pt (hExt : T.ExtPt) (hPt : T.PtOf) (hFin : T.OperatorQuotientFinite) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)]
    (fd : FiniteDimensional ℚ_[l] E) {R₀ R : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
    (T₀ : ComplexTower₂ R₀) (T₁ : ComplexTower₂ R) (ρ : ∀ n, R₀ n →+* R n) (f : (∀ n, R₀ n) →+* ∀ n, R n) (hf : ∀ b n, f b n = ρ n (b n))
    (α₀ : OE E →+* ∀ n, R₀ n) (α : OE E →+* ∀ n, R n) (hα : f.comp α₀ = α) (c : OE E) (hc : c ≠ 0) (D : ℕ) (h1 : T₁.Top U D)
    (h2 : ∀ j, IsFiniteUpToPower α l (T₁.L U j)) (h3 : LevAt T₁ U (α c)) (hk : ∀ j b, T₁.KillsCohomology₂ U j (f b) → T₀.KillsCohomology₂ U j b)
    (ζ₀ : (∀ n, R₀ n) →+* Ql l) (hcon : ∀ o, ζ₀ (α₀ o) = o) (ho : T₀.OccursInCohomology U (RingHom.ker ζ₀)) :
    ∃ ζ : (∀ n, R n) →+* Ql l, IsIntegralPoint₂ α ζ ∧ ζ.comp f = ζ₀ ∧ ∃ j, ¬ ZeroAt (RingHom.ker ζ) (T₁.L U j) := by
  have hfe : ∀ b, f b = fun n => ρ n (b n) := fun b => funext (hf b)
  obtain ⟨e1, -, e3⟩ := hExt R U (OE E) α l T₁ c D h1 h2 h3
  have hl : ((l : ℕ) : ∀ n, R₀ n) ∉ RingHom.ker ζ₀ := by
    rw [RingHom.mem_ker, map_natCast]
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : l.Prime))
  have hz : ∀ o, α₀ o ∈ RingHom.ker ζ₀ → o = 0 := fun o h => by
    rw [RingHom.mem_ker, hcon] at h
    exact_mod_cast h
  have hoc : (T₁.res ρ).OccursInCohomology U (RingHom.ker ζ₀) := fun b hb => ho b fun j => hk j b (by
    rw [hfe]
    exact (((Classicality.twLaw_holds R U).2.2.2.2.2.2 R₀ ρ T₁).2.2.1 j b).1 (hb j))
  obtain ⟨z, z1, z2, z3⟩ := e3 R₀ ρ α₀ (RingHom.ker ζ₀) (RingHom.ker_isPrime ζ₀)
    (fun o n => by rw [← hf, ← hα]; rfl) hl (fun h => hc (hz c h)) hoc
  have z4 : ∀ b, f b ∈ z ↔ b ∈ RingHom.ker ζ₀ := fun b => by rw [hfe]; exact z3 b
  have z5 : ∀ o, α o ∈ z → o = 0 := fun o h => hz o ((z4 _).1 (by rw [← hα] at h; exact h))
  obtain ⟨j, hj⟩ := (e1 z z1 (fun h => hl ((z4 _).1 (by rwa [map_natCast]))) fun h => hc (z5 c h)).1 z2
  obtain ⟨-, -, -, hx⟩ := hPt hFin R U l E α T₁ j z fd z1 (eq_bot_iff.2 fun o h => z5 o h) (h2 j) hj
  obtain ⟨ζ, k1, k2, k3⟩ := hx _ f ζ₀ α₀ hα hcon (Ideal.ext fun b => (z4 b).symm)
  exact ⟨ζ, k2, k3, j, k1 ▸ hj⟩
theorem eqv_std (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  intro n w z a
  unfold cStd
  have h1 : (w • z).1 = z.1 := rfl
  rw [h1]
  split_ifs
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp
theorem tame_G {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m)) : 𝒬.Tame (AdelicGLBiSet L m) := by
  intro n z k hk x hx e
  have h1 : (𝒬.D n).j k = x := inv_injective (mul_left_cancel (a := (show GLa L m from z)) e)
  have hp : (𝒬.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have : k = 1 := by rw [← (𝒬.D n).pj k, h1, hp]
  subst this
  refine ⟨1, Nat.coprime_one_left _, fun i a b => ?_⟩
  simp
theorem comm_G (L : Fld) [NumberField L] (m : ℕ) : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) :=
  ⟨fun γ h z => (mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show GLa L m from z) h⁻¹).symm⟩
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 𝒬' : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)
theorem laurent_esy_laurentVar (n : ℕ) (i : Fin q) (k : ℕ) :
    𝒬.laurentToHecke J n (NormFunctor.elementarySymmetricValue (fun a => laurentVar A (i, a)) k) = NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k := by
  rw [EsymmSmallMembership.map_esymm_fin]
  simp only [EsymmSmallMembership.lau_laurentVar₂]
variable {𝒬 𝒬' J} {n : ℕ} (ρ : 𝒬.WeylInvariantLevelRing J n →+* 𝒬'.WeylInvariantLevelRing J n)
  (hρ : ∀ (x : LaurentRingAtQ A q m) r, InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ (ρ r) = 𝒬'.laurentToHecke J n x)
include hρ
theorem rho_e (i : Fin q) (k : ℕ) (y : 𝒬.WeylInvariantLevelRing J n) (y' : 𝒬'.WeylInvariantLevelRing J n) (hy : 𝒬.IsElementarySymmetricInvariant J n i k y) (hy' : 𝒬'.IsElementarySymmetricInvariant J n i k y') : ρ y = y' :=
  EsymmSmallMembership.val_inj 𝒬' J n ((hρ _ y (hy.trans (laurent_esy_laurentVar 𝒬 J n i k).symm)).trans ((laurent_esy_laurentVar 𝒬' J n i k).trans hy'.symm))
theorem rho_c (c : A) : ρ (algebraMap A _ c) = algebraMap A _ c :=
  EsymmSmallMembership.val_inj 𝒬' J n ((hρ (algebraMap A _ c) _ (EsymmSmallMembership.lau_algebraMap₃ 𝒬 J n c).symm).trans (EsymmSmallMembership.lau_algebraMap₃ 𝒬' J n c))
end
end StandardPointLift
end Classicality
end
end
