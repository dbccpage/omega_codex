import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrameSplitStatements
variable [Rank]
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
structure Hy [IsDiscreteValuationRing (OE E)] (X : GLmLevelInput l E L Λ 𝒬) (S : Finset (Pl L)) (J : LvJ L Rank.r) (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ)
    (M₀ : ℤ) (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ)
    (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ) (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ) : Prop where
  cof : (U : Filter ℕ) ≤ cofinite
  unr : UnitaryLift.Unr L
  two : 2 ≤ Rank.r
  deg : ∀ v, 0 < X.Lc.d v
  many : ∀ v, (Rank.r ^ 2 + 4) * X.Lc.d v ≤ ∑ v', X.Lc.d v'
  sub : S ⊆ S'
  conjugation₂ : ∀ w ∈ S', cP w ≠ w ∧ cP w ∈ S'
  offQ : ∀ n i, Λ.w n i ∉ S'
  good : IsHyperspecialOutsideLevel l J' S'
  le : ∀ w, J' w ≤ J w
  atl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r ∧ J' w = J w
  deep : ∃ w₀ ∈ S', w₀ ∉ UnitaryTraceFormula.ovP L l ∧ ∃ p₀ : ℕ, p₀.Prime ∧ (p₀ : 𝓞 L) ∈ w₀.asIdeal ∧ ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ J' w, ∀ i j,
    Valued.v (g.val i j - (1 : Matrix _ _ (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2)
  tw : TwistingCharacterData X J' χ χp sh θ₀ θ₁
  unit : ∀ i a b, a ∈ firstBlock Rank.r → b ∉ firstBlock Rank.r → IsUnit ((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : OE E) - blockRootsAtQ τ τc θ₀ θ₁ (i, b))
  small : ∀ i, ‖(X.η i : Ql l)‖ < ‖((Rank.r * l : ℕ) : Ql l)‖
  dvd : ∀ e i, (M₀ : ℤ) ∣ η e i
  off : ∀ e, X.Lc.pl e.1 ≠ X.v₀ → η e = 0
  gap : ∀ e i j, X.β (e, false) i - sh (e, false) + (X.h + 1) + Rank.r ^ 2 + 2 * Rank.r < X.β (e, true) j - sh (e, true)
structure Mid [IsDiscreteValuationRing (OE E)] (X : GLmLevelInput l E L Λ 𝒬) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (S' : Finset (Pl L))
    (J' : LvJ L Rank.r) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ)
    (θ₀ θ₁ : Fin q → (OE E)ˣ) (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ) : Type 1 where
  Λ₂ : AuxiliaryLocalData L l (q + q) U
  𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)
  ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool
  η' : Fin q → OE E
  Pk : CochainPackage 𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun _ : Fin 1 => X.ϖ) (T.cZero (m := Rank.r) η')
  C : ℕ
  𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C
  ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₂.WeylInvariantLevelRing X.I n)) →+* Ql l
  dbl : IsDbl Λ Λ₂
  generalLinearData : GeneralLinearGlobalData 𝒬₂ J' ix₂
  all₂ : ∀ n w k b, w ∉ S' → cP w ≠ w → (∀ a, w ≠ Λ₂.w n a) → k ≤ Rank.r → ∃ i, ix₂ n i = (w, k, b)
  offS : ∀ n i, (ix₂ n i).1 ∉ S' ∧ cP (ix₂ n i).1 ≠ (ix₂ n i).1
  generalLinearAtP₂ : GeneralLinearAtP l X.Gl.jG J' X.PG
  pts : LocalDataAtPrime.Pts (fun e i => X.β e i - sh e) η 𝔟
  hmod : ∀ o : X.Lc.V → Bool, ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (X.Lc.IwahoriDominantMonoid (2 * Rank.r)) (X.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C,
    LocalDataAtPrime.Pts (wtU X.Lc.pl o (fun e i => X.β e i - sh e) Rank.r) (wtU X.Lc.pl o η 0) 𝔞
  con : ∀ o, ζ (Pk.𝒟.al _ o) = o
  val : ∀ b, ζ b ∈ OE E
  occ : ∀ M₀, IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ → ∃ j, ¬ ZeroAt (RingHom.ker ζ)
    (((Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone
      (Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * ((χp (X.PG.t (.inl ())) * X.u₀ : (OE E)ˣ) : OE E)))).L U j)
  vU : ∀ a, ζ (fun _ => MvPolynomial.X a) = ((χp (X.PG.t a) : OE E) : Ql l) * X.ζ fun _ => MvPolynomial.X a
  vT : ∀ (i : ∀ n, 𝒬.I n) (i₂ : ∀ n, 𝒬₂.I n), (∀ n, ix n (i n) = ix₂ n (i₂ n)) →
    ζ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₂.WeylInvariantLevelRing X.I n) ((χ (heckeLocalElement (ix n (i n))))⁻¹ : (OE E)ˣ) * 𝒬₂.tW X.I n (MvPolynomial.X (i₂ n)))) = X.vT i
  veQ : ∀ (i : Fin q) k (y : ∀ n, 𝒬₂.WeylInvariantLevelRing X.I n), (∀ n, 𝒬₂.IsElementarySymmetricInvariant X.I n (Fin.castAdd q i) k (y n)) →
    ζ (fun n => MvPolynomial.C (y n)) = NormFunctor.elementarySymmetricValue (fun a => (((θ₀ i * τ (i, a) : (OE E)ˣ) : OE E) : Ql l)) k
  veC : ∀ (i : Fin q) k (y : ∀ n, 𝒬₂.WeylInvariantLevelRing X.I n), (∀ n, 𝒬₂.IsElementarySymmetricInvariant X.I n (Fin.natAdd q i) k (y n)) →
    ζ (fun n => MvPolynomial.C (y n)) = NormFunctor.elementarySymmetricValue (fun a => (((θ₁ i * τc (i, a) : (OE E)ˣ) : OE E) : Ql l)) k
  eta : ∀ i, X.ϖ * η' i = X.η i * θ₀ i
end
omit [Rank] in
def KEa : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ),
  (∀ b, X.ζ b ∈ OE E) → HasAllSplitOperators X ix S τ τc → ∃ M₀ > 0, ∀ (S' : Finset (Pl L)) (J' : LvJ L Rank.r) χ χp sh θ₀ θ₁ (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ),
  Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η → Nonempty (Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η)
omit [Rank] in
def KEb : Prop := ∀ (l q : ℕ) [Fact l.Prime], T.ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ),
  (∀ b, X.ζ b ∈ OE E) → HasAllSplitOperators X ix S τ τc → ∀ (M₀ : ℤ) (S' : Finset (Pl L)) (J' : LvJ L Rank.r) χ χp sh θ₀ θ₁ (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ),
  Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η → Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η →
  ∀ [IsLocalRing (PS E 2)], ∃ (Jt : _) (Λ₂ : _) (𝒬t : _) (𝒬₂ : _) (twistedPlaceIndex : _) (ix₂ : _) (Pt : _) (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)) (η' : _),
    (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt).Ok ∧ Z.Ok ∧ HMod Z ∧ Z.η = η ∧ TwRel X ix Z χ χp sh (blockRootsAtQ τ τc θ₀ θ₁) η' θ₀
omit [Rank] in
def HeckeCharacterCongruence : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J' : LvJ L Rank.r)
  (S' : Finset (Pl L)) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ) (θ₀ θ₁ : Fin q → (OE E)ˣ),
  TwistingCharacterData X J' χ χp sh θ₀ θ₁ → IsHyperspecialOutsideLevel l J' S' → (∀ n i, Λ.w n i ∉ S' ∧ cP (Λ.w n i) ∉ S' ∧ cP (Λ.w n i) ≠ Λ.w n i) →
  ∀ n i (k : ℕ), k ≤ Rank.r → X.ϖ ^ Λ.κ n ∣ ((χ (heckeLocalElement (cP (Λ.w n i), k, true)) : (OE E)ˣ) : OE E) - ((θ₁ i ^ k : (OE E)ˣ) : OE E)
def FrameFirstHalfOf : Prop := HeckeCharacterCongruence → T.PackageOfSlowGrowth → T.CEx → T.PackageExists → T.AuxiliaryLevelDataExists → T.LevelChange → T.KerMap → T.Twist → T.ModTw → T.LimitIndependentOfConstant → T.ConjugatePlacesExtension → T.PackagesWithSameRelations → T.OccurrenceForPoints →
  T.OccurrenceTransferCorrespondence → T.SemilinearNatMapKilling → T.ExtPt → T.FibreTowerFinite → T.GeneralLinearCohomologyBounds → T.ModEx → T.MonomialModuleProperties → T.LocalIwahoriFactorisation → T.PtsId → KEa
def FrameSecondHalfOf : Prop := T.PackageOfSlowGrowth → T.CEx → T.PackageExists → T.InvariantFamilyChange → T.OccurrenceOfSwap → T.KoszulNakayama → T.AuxiliaryLevelDataExists → T.LevExN → T.GlobEx → T.RhoEx → T.RhoFam → T.FamilyAtQExists →
  T.ExtPt → T.FibreTowerFinite → T.GeneralLinearCohomologyBounds → T.MonomialModuleProperties → T.LocalIwahoriFactorisation → T.PtsId → T.MkP → T.KerMap → KEb
end FrameSplitStatements
end Classicality
end
end
section

open IwahoriModel (Rank)

namespace Classicality
namespace FrameOfSplit
theorem kEend_of_split (ha : FrameSplitStatements.KEa) (hb : FrameSplitStatements.KEb) : T.ExistsFrame := by
  intro l q _
  obtain ⟨na, ha'⟩ := ha l q
  obtain ⟨nb, hb'⟩ := hb l q
  refine ⟨fun k => max (na k) (nb k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hs h0 hok hgl hgood hS hQ hix τ τc hval norms_le_uniformBound
  have sa : T.Slow Λ na := fun n => (hs n).imp id fun h => le_trans (le_max_left _ _) h
  have sb : T.Slow Λ nb := fun n => (hs n).imp id fun h => le_trans (le_max_right _ _) h
  obtain ⟨M₀, hM, hA⟩ := ha' E L U Λ 𝒬 X J S ix sa h0 hok hgl hgood hS hQ hix τ τc hval norms_le_uniformBound
  refine ⟨M₀, hM, ?_⟩
  intro S' J' χ χp sh θ₀ θ₁ η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 _
  have hy : FrameSplitStatements.Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  obtain ⟨m⟩ := hA S' J' χ χp sh θ₀ θ₁ η hy
  exact hb' E L U Λ 𝒬 X J S ix sb h0 hok hgl hgood hS hQ hix τ τc hval norms_le_uniformBound M₀ S' J' χ χp sh θ₀ θ₁ η hy m
end FrameOfSplit
theorem existsFrameOfParts_holds (hc : FrameSplitStatements.HeckeCharacterCongruence) (ha : FrameSplitStatements.FrameFirstHalfOf) (hb : FrameSplitStatements.FrameSecondHalfOf) : T.ExistsFrameOfParts := by
  intro hHas hCE hPk hDS hKE2 hKos hQgl hLev hGlob hRho hRF hPT hLevCh hKer hTw hMT hMC hInc hSame hOccP hOccR hSN hExt hFib hBnd hMod
    hMono hIw hPts hMkP
  exact FrameOfSplit.kEend_of_split (ha hc hHas hCE hPk hQgl hLevCh hKer hTw hMT hMC hInc hSame hOccP hOccR hSN hExt hFib hBnd hMod hMono hIw hPts)
    (hb hHas hCE hPk hDS hKE2 hKos hQgl hLev hGlob hRho hRF hPT hExt hFib hBnd hMono hIw hPts hMkP hKer)
end Classicality

end
section

open ChangeOfWeight NumberField MvPolynomial
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockEsymmVanishing
open EsymmSmallMembership
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A K : Type} [CommRing A] [CommRing K] (J : Ideal A) (ψ : (∀ n, 𝒬.WeylInvariantLevelRing J n) →+* K) (ι : A →+* K)
theorem van_f (hc : ∀ o, ψ (fun n => algebraMap A _ o) = ι o) (i : Fin q) (k : ℕ) (u : Fin m → A)
    (hv : ∀ y, (∀ n, 𝒬.IsElementarySymmetricInvariant J n i k (y n)) → ψ y = NormFunctor.elementarySymmetricValue (fun a => ι (u a)) k) (y : ∀ n, 𝒬.WeylInvariantLevelRing J n)
    (hy : ∀ n, InvariantRing.val _ _ (y n) = NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k - 𝒬.o J n (NormFunctor.elementarySymmetricValue u k)) : ψ y = 0 := by
  have h := hv (y + fun n => algebraMap A _ (NormFunctor.elementarySymmetricValue u k)) fun n => by
    unfold GlobalLevelData.IsElementarySymmetricInvariant
    rw [Pi.add_apply, map_add, hy, val_alg, sub_add_cancel]
  rw [map_add, hc, map_esymm_fin] at h
  exact add_eq_right.1 h
theorem van_t [IsDomain K] (hc : ∀ o, ψ (fun n => algebraMap A _ o) = ι o) (i : Fin q) (k : ℕ) (u : Fin m → Aˣ)
    (hv : ∀ k y, (∀ n, 𝒬.IsElementarySymmetricInvariant J n i k (y n)) → ψ y = NormFunctor.elementarySymmetricValue (fun a => ι (u a)) k) (y : ∀ n, 𝒬.WeylInvariantLevelRing J n) (s : ∀ n, Fin m → 𝒬.R J n)
    (hs : ∀ n a, s n a * 𝒬.t J n (i, a) = 1)
    (hy : ∀ n, InvariantRing.val _ _ (y n) = NormFunctor.elementarySymmetricValue (s n) k - 𝒬.o J n (NormFunctor.elementarySymmetricValue (fun a => (((u a)⁻¹ : Aˣ) : A)) k)) : ψ y = 0 := by
  by_cases hk : m < k
  · have : y = 0 := funext fun n => val_inj 𝒬 J n (by rw [hy, esymm_eq_zero_of_card_lt₂ _ _ hk, esymm_eq_zero_of_card_lt₂ _ _ hk, map_zero, sub_zero, Pi.zero_apply, map_zero])
    rw [this, map_zero]
  have hk' : k ≤ m := not_lt.1 hk
  choose z hz using fun n => exists_isE₂ 𝒬 J n i m
  choose z' hz' using fun n => exists_isE₂ 𝒬 J n i (m - k)
  have e : (y + fun n => algebraMap A _ (NormFunctor.elementarySymmetricValue (fun a => (((u a)⁻¹ : Aˣ) : A)) k)) * z = z' := funext fun n => val_inj 𝒬 J n (by
    rw [Pi.mul_apply, Pi.add_apply, map_mul, map_add, hy, val_alg, sub_add_cancel, hz n, hz' n]
    exact esymm_inv₂ _ _ (hs n) k hk')
  have e2 := congrArg ψ e
  rw [map_mul, map_add, hc, hv _ z hz, hv _ z' hz', map_esymm_fin, add_mul,
    esymm_inv₂ _ _ (fun a => by rw [← map_mul, Units.inv_mul, map_one]) k hk', add_eq_right, esymm_card_eq_prod₅] at e2
  exact (mul_eq_zero.1 e2).resolve_right (Finset.prod_ne_zero_iff.2 fun a _ => ((u a).isUnit.map ι).ne_zero)
theorem laurent_phi_eq_esymm_sub_esymm (n : ℕ) (B : Finset (Fin m)) (τ : PlaceRankIndex q m → Aˣ) (i : Fin q) (b : Bool) (d : Fin (m + 1)) {S : Type} [CommRing S]
    (ρ : 𝒬.R J n →+* S) : ρ (𝒬.laurentToHecke J n (blockEsymmSub B τ (i, b, d))) =
      ((if b then B else Bᶜ).val.map fun a => ρ (𝒬.t J n (i, a))).esymm d -
        ρ (𝒬.o J n (((if b then B else Bᶜ).val.map fun a => (τ (i, a) : A)).esymm d)) := by
  unfold blockEsymmSub
  rw [map_sub, map_sub, lau_algebraMap₃, esymm_hom, esymm_hom, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, lau_laurentVar₂]
end
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)}
  {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool} {A K : Type} [CommRing A] [CommRing K] [IsDomain K] {J : Ideal A}
theorem van_phi {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n} (hρ : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) (ψ : (∀ n, 𝒬₂.WeylInvariantLevelRing J n) →+* K) (ι : A →+* K)
    (hc : ∀ o, ψ (fun n => algebraMap A _ o) = ι o) (τ τc : PlaceRankIndex q Rank.r → Aˣ) (θ₀ θ₁ : Fin q → Aˣ)
    (hQ : ∀ i k y, (∀ n, 𝒬₂.IsElementarySymmetricInvariant J n (Fin.castAdd q i) k (y n)) → ψ y = NormFunctor.elementarySymmetricValue (fun a => ι ((θ₀ i * τ (i, a) : Aˣ) : A)) k)
    (hC : ∀ i k y, (∀ n, 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k (y n)) → ψ y = NormFunctor.elementarySymmetricValue (fun a => ι ((θ₁ i * τc (i, a) : Aˣ) : A)) k)
    (x : Fin q × Bool × Fin (2 * Rank.r + 1)) (y : ∀ n, 𝒬₂.WeylInvariantLevelRing J n)
    (hy : ∀ n, InvariantRing.val _ _ (y n) = ρ n (𝒬t.laurentToHecke J n (blockEsymmSub (firstBlock Rank.r) (blockRootsAtQ τ τc θ₀ θ₁) x))) : ψ y = 0 := by
  obtain ⟨i, b, d⟩ := x
  cases b
  · refine van_t 𝒬₂ J ψ ι hc (Fin.natAdd q i) d (fun a => θ₁ i * τc (i, a)) (hC i) y
      (fun n a => ρ n (𝒬t.t J n (i, posB _ true a.rev))) (fun n a => ?_) fun n => ?_
    · have h := (hρ.snd n i a.rev).2
      rwa [Fin.rev_rev] at h
    · rw [hy, laurent_phi_eq_esymm_sub_esymm, hρ.o, if_neg Bool.false_ne_true, compl_blk, esymm_img _ inj_t, esymm_img _ inj_t]
      simp only [tau_t]
  · refine van_f 𝒬₂ J ψ ι hc (Fin.castAdd q i) d (fun a => ((θ₀ i * τ (i, a) : Aˣ) : A)) (hQ i d) y fun n => ?_
    rw [hy, laurent_phi_eq_esymm_sub_esymm, hρ.o, if_pos rfl, firstBlock, esymm_img _ inj_f, esymm_img _ inj_f]
    simp only [tau_f, (hρ.fst n i _).2]
end BlockEsymmVanishing
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeNonvanishingSwap
open EsymmSmallMembership
theorem swap (hExt : T.ExtPt) (hKE : T.OccurrenceOfSwap) (hKos : T.KoszulNakayama) {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {O K : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [CharZero K] (α : O →+* ∀ n, R n) (ι : O →+* K) (hι : Function.Injective ι)
    (ζ : (∀ n, R n) →+* K) (hc : ∀ o, ζ (α o) = ι o) (p : ℕ) (hp : p ≠ 0) (T T' : ComplexTower₂ R) (θ : ∀ n, R n) (c : O) (hc0 : c ≠ 0) (D D' : ℕ)
    (h : (T.cone θ).Top U D ∧ (∀ j, IsFiniteUpToPower α p ((T.cone θ).L U j)) ∧ LevAt (T.cone θ) U (α c))
    (h' : (T'.cone θ).Top U D' ∧ (∀ j, IsFiniteUpToPower α p ((T'.cone θ).L U j)) ∧ LevAt (T'.cone θ) U (α c)) (r : ℕ) (x : Fin r → ∀ n, R n)
    (hx : ∀ i, ζ (x i) = 0) (N : ℕ) (hN : N ≠ 0)
    (hs : ∃ e : ℕ, ∀ b, (∀ j, (T'.kos (List.ofFn x ++ [θ])).KillsCohomology₂ U j b) → ∀ j, (T.kos (List.ofFn x ++ [θ])).KillsCohomology₂ U j (((N : ∀ n, R n) * b) ^ e))
    (ho : ∃ j, ¬ ZeroAt (RingHom.ker ζ) ((T.cone θ).L U j)) : ∃ j, ¬ ZeroAt (RingHom.ker ζ) ((T'.cone θ).L U j) := by
  have hz : (RingHom.ker ζ).IsPrime := RingHom.ker_isPrime ζ
  have hnat : ∀ k : ℕ, k ≠ 0 → (k : O) ≠ 0 := fun k hk h0 => by
    have := congrArg ι h0
    rw [map_natCast, map_zero] at this
    exact hk (Nat.cast_eq_zero.1 this)
  have hpz : (p : ∀ n, R n) ∉ RingHom.ker ζ := fun h0 => by
    rw [RingHom.mem_ker, map_natCast] at h0
    exact hp (Nat.cast_eq_zero.1 h0)
  have hcz : α c ∉ RingHom.ker ζ := fun h0 => by
    rw [RingHom.mem_ker, hc] at h0
    exact hc0 (hι (h0.trans (map_zero ι).symm))
  have e := hExt R U O α p (T.cone θ) c D h.1 h.2.1 h.2.2
  have e' := hExt R U O α p (T'.cone θ) c D' h'.1 h'.2.1 h'.2.2
  refine (e'.1 _ hz hpz hcz).1 (hKE hKos R U O α T T' θ r x (fun _ => 0) _ hz ?_ (fun i => ?_) (fun i => ?_) ?_ ((e.1 _ hz hpz hcz).2 ho))
  · refine eq_bot_iff.2 fun o h0 => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, hc] at h0
    exact hι (h0.trans (map_zero ι).symm)
  · rw [map_zero, sub_zero]; exact hx i
  · exact e.2.1 (IsDiscreteValuationRing.ringKrullDim_eq_one O).le (hnat p hp) hc0 (x i)
  · obtain ⟨e, he⟩ := hs
    refine ⟨e, N, hnat N hN, ?_⟩
    simpa only [map_zero, sub_zero, map_natCast] using he
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} {Γ 𝒢 σ Y Mo : Type}
  [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
theorem kills_koszul_swap (hExt : T.ExtPt) (hKE : T.OccurrenceOfSwap) (hKos : T.KoszulNakayama) (hFib : T.FibreTowerFinite) (hMono : T.MonomialModuleProperties) (hO : CoefficientRingConditions l (OE E) E ϖ)
    (𝒳 𝒳' : PrimeToPFunctor (OE E) Γ U R) (hI : 𝒳.I = Ideal.span {ϖ}) (hI' : 𝒳'.I = Ideal.span {ϖ}) (hal : 𝒳.al σ = 𝒳'.al σ) (P : HeckeMonoidDatum Γ 𝒢 σ)
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (deg : Mo → ℕ) (C₀ : ℕ) (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C₀) (M₀ : ProfiniteCoefficientModule (OE E) P.Δ)
    (a : σ) (h : ℕ) (u₀ : (OE E)ˣ) (hF : FinAll 𝒳 P 𝒜 ℬ D) (hF' : FinAll 𝒳' P 𝒜 ℬ D)
    (hM : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀)
    (hd : (∀ j i, j ≠ i → 𝔟.a (P.t a) j i = 0) ∧ ∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔟.a (P.t a) j j)
    (ζ : (∀ n, MvPolynomial σ (R n)) →+* Ql l) (hc : ∀ o, ζ (𝒳'.al σ o) = o) (r : ℕ)
    (φ : Fin r → ∀ n, R n) (hφ : ∀ i, ζ (cR σ (φ i)) = 0) (N : ℕ) (hN : N ≠ 0)
    (hs : IsTopologicallyNilpotentOn (Ideal.span {ϖ}) M₀ → ∀ θ : List (∀ n, MvPolynomial σ (R n)), ∃ e : ℕ, ∀ b,
      (∀ j, ((𝒳.cy P 𝒜 ℬ M₀).kos (List.ofFn (fun i => cR σ (φ i)) ++ θ)).KillsCohomology₂ U j b) →
      ∀ j, ((𝒳'.cy P 𝒜 ℬ M₀).kos (List.ofFn (fun i => cR σ (φ i)) ++ θ)).KillsCohomology₂ U j (((N : ∀ n, MvPolynomial σ (R n)) * b) ^ e))
    (ho : ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳'.cy P 𝒜 ℬ M₀).cone (𝒳'.th a (ϖ ^ h * u₀))).L U j)) :
    ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy P 𝒜 ℬ M₀).cone (𝒳.th a (ϖ ^ h * u₀))).L U j) := by
  have hg : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C ϖ)) := by
    rw [PowerSeries.constantCoeff_C]; exact InflationFiniteness.goodBase_of_coefficientRingConditions hO
  have hnil : IsTopologicallyNilpotentOn (Ideal.span {ϖ}) M₀ := by
    rw [← max_eq hO.irr]
    exact ((hMono _ (OE E) _ _ _ _ _ 𝔟 PowerSeries.constantCoeff hg).2.2.1 _ _ hM).1
  have f := hFib l E ϖ _ _ _ _ _ U _ 𝒳 P 𝒜 ℬ D _ _ 𝔟 M₀ a h u₀ hO hI hF hM hd.1 hd.2
  have f' := hFib l E ϖ _ _ _ _ _ U _ 𝒳' P 𝒜 ℬ D _ _ 𝔟 M₀ a h u₀ hO hI' hF' hM hd.1 hd.2
  have hth : 𝒳.th a (ϖ ^ h * u₀) = 𝒳'.th a (ϖ ^ h * u₀) := by unfold PrimeToPFunctor.th; rw [hal]
  dsimp only at f f'
  rw [hth, hal] at f
  rw [hth]
  exact swap hExt hKE hKos U (𝒳'.al σ) (OE E).subtype Subtype.val_injective ζ hc l (Fact.out : l.Prime).ne_zero (𝒳'.cy P 𝒜 ℬ M₀)
    (𝒳.cy P 𝒜 ℬ M₀) (𝒳'.th a (ϖ ^ h * u₀)) ((ϖ ^ h * u₀) ^ 2)
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero h hO.irr.ne_zero) u₀.ne_zero)) _ _ f' f r _ hφ N hN (hs hnil _) ho
end
end ConeNonvanishingSwap
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryProductLevel₂)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FramePointExistence
open EsymmSmallMembership FrameSplitStatements
theorem exU_anti {V : Type} {m : ℕ} (v₀ : V) (a : IxU m) (v : V) : Antitone (exU v₀ a v) := by
  intro i j h
  have : i.val ≤ j.val := h
  cases a with
  | inl _ => simp only [exU]; omega
  | inr k =>
    simp only [exU]
    by_cases h1 : v = v₀ ∧ j.val < k.val
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1]; split <;> omega
theorem strictAnti_exponent {V : Type} {m : ℕ} (v : V × Bool) : StrictAnti (exG (V := V) (m := m) (.inl ()) v) := by
  intro i i' h
  have : i.val < i'.val := h
  simp only [exG]
  split <;> omega
variable [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
theorem dbl_w {Λ₂ : AuxiliaryLocalData L l (q + q) U} (h : IsDbl Λ Λ₂) (n : ℕ) (a : Fin (q + q)) : ∃ i, Λ₂.w n a = Λ.w n i ∨ Λ₂.w n a = cP (Λ.w n i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · exact ⟨i, .inl (h.fst n i).1.symm⟩
  · exact ⟨i, .inr (h.snd n i).1.symm⟩
theorem conjPlace_not_mem₂ {S : Finset (Pl L)} (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) {w : Pl L} (hw : w ∉ S) : cP w ∉ S := fun h => by
  have := (hS _ h).2
  rw [UnitaryLift.conjPlace_conjPlace₆] at this
  exact hw this
theorem exists_tame_levelData (hQ : T.AuxiliaryLevelDataExists) (S S₀ : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) (hs : AutomorphicCohomology.LevelShape l S₀ S Jt) (inj : ∀ n, Function.Injective (Λ.w n))
    (off : ∀ n i, Λ.w n i ∉ S) (sep : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j) :
    ∃ (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ), UnitaryGlobalData 𝒬t twistedPlaceIndex ∧ (∀ n i, cP (twistedPlaceIndex n i).1 ≠ (twistedPlaceIndex n i).1) ∧
      (∀ n w k, w ∉ S → cP w ≠ w → (∀ a, w ≠ Λ.w n a ∧ w ≠ cP (Λ.w n a)) → k ≤ 2 * Rank.r → ∃ i, twistedPlaceIndex n i = (w, k)) ∧
      𝒬t.Tame (AdelicUnitaryBiSet (hU l S Jt)) ∧ SMulCommClass (UUq L) (hU l S Jt) (AdelicUnitaryBiSet (hU l S Jt)) := by
  have h := hQ.2 L l q U Λ Jt S S₀ hs fun n => ⟨inj n, fun i => ⟨off n i, sep n i⟩⟩
  obtain ⟨𝒬t, e, he⟩ := h.1 (fun n => S ∪ (Finset.univ.image (Λ.w n) ∪ Finset.univ.image fun i => cP (Λ.w n i))) fun n =>
    ⟨Finset.subset_union_left, fun w hw => by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with hw | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact .inl (hs.split w hw).2
      · exact .inr (.inr ⟨i, rfl⟩)
      · exact .inr (.inl ⟨i, (UnitaryLift.conjPlace_conjPlace₆ _).symm⟩), fun i => by simp⟩
  refine ⟨𝒬t, _, he, fun n i => (e n i).1.2.2, fun n w k h1 h2 h3 h4 => ⟨(e n).symm (⟨w, ?_, h2⟩, ⟨k, by omega⟩), by simp⟩,
    (h.2.1 𝒬t _ he).1, h.2.2.1⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rintro (hw | ⟨i, hi⟩ | ⟨i, hi⟩)
  · exact h1 hw
  · exact (h3 i).1 hi.symm
  · exact (h3 i).2 hi.symm
variable {E : Cf l} [IsDiscreteValuationRing (OE E)] {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
theorem pt_ex (hG : T.GlobEx) (hIw : T.LocalIwahoriFactorisation) (hMk : T.MkP) (X : GLmLevelInput l E L Λ 𝒬) (hO : CoefficientRingConditions l (OE E) E X.ϖ) (hL : IsLoc X.Lc X.pv X.κ)
    (Jt : AutomorphicCohomology.LocalLevelFamily L) (hJ : ∀ g, g ∈ unitaryProductLevel₂ Jt ↔ g ∈ levelFullAtPrime l Jt ∧ X.Gl.jU g ∈ X.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) :
    ∃ Pt : HeckeMonoidDatum (UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r), UnitaryDataAtPrime l X.Gl.jU Jt Pt ∧ (Pt.K = X.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) ∧ Pt.Δ = X.Lc.IwahoriDominantMonoid (2 * Rank.r)) ∧
      ∀ a, (Pt.t a : X.Lc.G (2 * Rank.r)) = X.Lc.tor (exU X.v₀ a) := by
  have iw := hIw l (OE E) E X.ϖ X.Lc hO (2 * Rank.r)
  obtain ⟨Kp, Km, hf, -⟩ := iw.2.2.2.1
  obtain ⟨P, h1, h2, h3, h4⟩ := hMk _ _ (IxU Rank.r) (X.Gl.jU.comp (rationalToAdelicUnitary₂ L)) _ Kp Km _ (X.Lc.IwahoriDominantMonoid (2 * Rank.r))
    (fun a => X.Lc.tor (exU X.v₀ a)) hf (fun a => (iw.2.1 _).2 ⟨_, exU_anti _ a, rfl⟩)
    (fun k hk => (le_sup_left : (X.Lc.SemilocalIwahoriSubgroup _).toSubmonoid ≤ X.Lc.IwahoriDominantMonoid _) hk) le_sup_right
  have g := ((hG L l (OE E) E X.Lc X.pv X.κ hL).2 X.Gl).1
  exact ⟨P, ⟨g.1, g.2, h1, by rw [h2]; exact hJ⟩, ⟨h2, h3⟩, h4⟩
theorem frame (hQ : T.AuxiliaryLevelDataExists) (hLev : T.LevExN) (hG : T.GlobEx) (hIw : T.LocalIwahoriFactorisation) (hMk : T.MkP) (X : GLmLevelInput l E L Λ 𝒬) {J : LvJ L Rank.r}
    {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ} {M₀ : ℤ} {S' : Finset (Pl L)} {J' : LvJ L Rank.r}
    {χ χp sh θ₀ θ₁ η} (hok : X.Ok J) (inj : ∀ n, Function.Injective (Λ.w n)) (hy : Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η)
    (M : Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η) (hpk : HasPackages Λ (OE E) X.I fun _ : Fin 1 => X.ϖ) :
    ∃ (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ)
      (Pt : HeckeMonoidDatum (UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)), (X.fr S' J' Jt M.Λ₂ 𝒬t M.𝒬₂ twistedPlaceIndex M.ix₂ Pt).Ok ∧
      (∀ v, (Jt (X.pv v) = AutomorphicRepresentationsGL.Iw (X.pv v) (2 * Rank.r) ∧ Jt (cP (X.pv v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))) ∧
        ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ (Function.update Jt (X.pv v) (SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))))) ∧
      (∀ n i, ∀ a ≤ Rank.r, 0 < a → (∃ j, M.ix₂ n j = ((twistedPlaceIndex n i).1, a, true)) ∧ ∃ j, M.ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false)) ∧
      𝒬t.Tame (AdelicUnitaryBiSet (hU l S' Jt)) ∧ SMulCommClass (UUq L) (hU l S' Jt) (AdelicUnitaryBiSet (hU l S' Jt)) := by
  obtain ⟨-, Jt, hc, hJ, hv⟩ := hLev L l (OE E) E X.Lc X.pv X.κ X.Gl S' J' hok.loc hy.unr hy.conjugation₂ hy.good
    (fun w hw => (hy.atl w hw).2.trans (hy.atl w hw).1) hy.deep
  obtain ⟨S₀, -, hs⟩ := hc.shp
  obtain ⟨𝒬t, twistedPlaceIndex, hU, hsp, hall, ht, hsm⟩ := exists_tame_levelData hQ S' S₀ Jt hs inj hy.offQ M.dbl.sep
  obtain ⟨Pt, h1, h2, h3⟩ := pt_ex hG hIw hMk X hok.coefficientConditions hok.loc Jt hJ
  refine ⟨Jt, 𝒬t, twistedPlaceIndex, Pt, ⟨hok.fd, hok.coefficientConditions, hy.cof, hpk, hok.loc, hy.unr, hy.two, hy.deg, hy.many, hc, M.dbl, hU, M.generalLinearData, hall, M.all₂,
    M.generalLinearAtP₂, h1, hok.kg, h2, hok.tg, h3⟩, hv, fun n i a ha _ => ?_, ht, hsm⟩
  obtain ⟨o1, o2, -⟩ := hU.ops n i
  refine ⟨M.all₂ n _ a true o1 (hsp n i) (fun b hb => ?_) ha,
    M.all₂ n _ a false (conjPlace_not_mem₂ hy.conjugation₂ o1) (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact (hsp n i).symm) (fun b hb => ?_) ha⟩
  · obtain ⟨j, hj | hj⟩ := dbl_w M.dbl n b
    · exact (o2 j).1 (hb.trans hj)
    · exact (o2 j).2 (hb.trans hj)
  · obtain ⟨j, hj | hj⟩ := dbl_w M.dbl n b
    · exact (o2 j).2 (by rw [← hj, ← hb, UnitaryLift.conjPlace_conjPlace₆])
    · exact (o2 j).1 (by rw [← UnitaryLift.conjPlace_conjPlace₆ (twistedPlaceIndex n i).1, hb, hj, UnitaryLift.conjPlace_conjPlace₆])
end FramePointExistence
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryProductLevel₂)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OccurrenceSwap
open EsymmSmallMembership FramePointExistence FrameSplitStatements
def constantPolynomialPiHom (σ : Type) {R : ℕ → Type} [∀ n, CommRing (R n)] : (∀ n, R n) →+* ∀ n, MvPolynomial σ (R n) :=
  RingHom.pi fun n => MvPolynomial.C.comp (Pi.evalRingHom _ n)
variable [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {E : Cf l} [IsDiscreteValuationRing (OE E)] {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {J : LvJ L Rank.r}
  {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ} {M₀ : ℤ} {S' : Finset (Pl L)} {J' : LvJ L Rank.r}
  {χ : GLa L Rank.r →* (OE E)ˣ} {χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ} {sh : X.Lc.dbl.Emb → ℤ} {θ₀ θ₁ : Fin q → (OE E)ˣ}
  {η : X.Lc.dbl.Emb → Fin Rank.r → ℤ}
theorem tau_van (M : Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η) {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt)}
    {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ρ : ∀ n, 𝒬t.R X.I n →+* M.𝒬₂.R X.I n} (hρ : IsRho 𝒬t M.𝒬₂ twistedPlaceIndex M.ix₂ X.I ρ) (x)
    (y : ∀ n, M.𝒬₂.WeylInvariantLevelRing X.I n) (hy : ∀ n, InvariantRing.val _ _ (y n) = ρ n (𝒬t.laurentToHecke X.I n (blockEsymmSub (firstBlock Rank.r) (blockRootsAtQ τ τc θ₀ θ₁) x))) :
    M.ζ (fun n => MvPolynomial.C (y n)) = 0 :=
  BlockEsymmVanishing.van_phi hρ (M.ζ.comp (constantPolynomialPiHom _)) (OE E).subtype (fun o => by
    refine Eq.trans ?_ (M.con o)
    refine congrArg M.ζ (funext fun n => ?_)
    show MvPolynomial.C (algebraMap _ _ o) = MvPolynomial.C (M.Pk.𝒟.s n o)
    rw [cochainPackage_s_eq_algebraMap]) τ τc θ₀ θ₁ M.veQ M.veC x y hy
theorem w2_off (hy : Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η) (M : Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η) (n a) : M.Λ₂.w n a ∉ S' := by
  obtain ⟨j, hj | hj⟩ := dbl_w M.dbl n a <;> rw [hj]
  · exact hy.offQ n j
  · exact conjPlace_not_mem₂ hy.conjugation₂ (hy.offQ n j)
theorem occurs_swap (hExt : T.ExtPt) (hKE : T.OccurrenceOfSwap) (hKos : T.KoszulNakayama) (hFib : T.FibreTowerFinite) (hMono : T.MonomialModuleProperties) (hBnd : T.GeneralLinearCohomologyBounds) (hIw : T.LocalIwahoriFactorisation)
    (hPts : T.PtsId) (hok : X.Ok J) (h0 : 0 < Rank.r) (hy : Hy X S J τ τc M₀ S' J' χ χp sh θ₀ θ₁ η) (M : Mid X ix S' J' χ χp sh θ₀ θ₁ τ τc η)
    {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin 1 → LaurentRingAtQ (OE E) (q + q) Rank.r}
    (Pk₂ : CochainPackage M.𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun _ : Fin 1 => X.ϖ) c₂) (r : ℕ) (φ : Fin r → ∀ n, M.𝒬₂.WeylInvariantLevelRing X.I n)
    (hφ : ∀ i, M.ζ (cR _ (φ i)) = 0) (N : ProfiniteCoefficientModule (OE E) X.PG.Δ) (hN : IsMono M.𝔟 PowerSeries.constantCoeff Set.univ N)
    (hs : IsTopologicallyNilpotentOn X.I N → ∀ θ : List (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (M.𝒬₂.WeylInvariantLevelRing X.I n)), ∃ e : ℕ, ∀ b,
      (∀ j, ((Pk₂.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).kos (List.ofFn (fun i => cR _ (φ i)) ++ θ)).KillsCohomology₂ U j b) →
      ∀ j, ((M.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).kos (List.ofFn (fun i => cR _ (φ i)) ++ θ)).KillsCohomology₂ U j
        (((Fintype.card (NormFunctor.WQ (q + q) Rank.r) : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (M.𝒬₂.WeylInvariantLevelRing X.I n)) * b) ^ e)) :
    ∃ j, ¬ ZeroAt (RingHom.ker M.ζ) (((Pk₂.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).cone
      (Pk₂.𝒟.th (.inl ()) (X.ϖ ^ X.h * ((χp (X.PG.t (.inl ())) * X.u₀ : (OE E)ˣ) : OE E)))).L U j) := by
  have hl : (l : OE E) ∈ X.I := by
    have := hok.coefficientConditions.pm
    rwa [max_eq hok.coefficientConditions.irr] at this
  have b := fun c (Pk : CochainPackage M.𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun _ : Fin 1 => X.ϖ) c) =>
    (hBnd L Rank.r l (q + q) 1 U M.Λ₂ M.𝒬₂ J' S' M.ix₂ (OE E) (OE E) _ _ X.I _ c Pk X.PG X.Gl.jG h0 M.generalLinearData hy.good M.generalLinearAtP₂
      (fun _ => Ideal.mem_span_singleton_self _) hl).1
  exact ConeNonvanishingSwap.kills_koszul_swap hExt hKE hKos hFib hMono hok.coefficientConditions Pk₂.𝒟 M.Pk.𝒟 (cochainPackage_ideal_eq _ _ Pk₂) (cochainPackage_ideal_eq _ _ M.Pk) (cochainPackage_al_eq _ _ Pk₂ M.Pk _) X.PG _ _ _ _ _ M.𝔟 N
    (.inl ()) X.h _ (b _ Pk₂) (b _ M.Pk) hN
    (InflationFiniteness.diag_of hIw hPts hok.coefficientConditions X.PG.Δ hok.kg.2 M.𝔟 M.pts (X.PG.t (.inl ())) (exG (.inl ())) (hok.tg _) strictAnti_exponent)
    M.ζ M.con r φ hφ _ Fintype.card_ne_zero hs (M.occ N hN)
end OccurrenceSwap
open EsymmSmallMembership FramePointExistence FrameSplitStatements OccurrenceSwap in
theorem frameSecondHalfOf_holds : FrameSplitStatements.FrameSecondHalfOf := by
  intro hHas hCE hPk hDS hKE hKos hQ hLev hG hRho hRF hPT hExt hFib hBnd hMono hIw hPts hMk hKer l q _
  obtain ⟨n₁, h₁⟩ := hHas hCE hPk l 1
  obtain ⟨n₂, h₂⟩ := hDS l 1
  refine ⟨fun k => max (n₁ k) (n₂ k), ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hs h0 hok hgl hgood hS hQ' hix τ τc hval norms_le_uniformBound M₀ S' J' χ χp sh θ₀ θ₁ η hy M _
  have irr := hok.coefficientConditions.irr
  have s1 : T.Slow Λ n₁ := fun n => (hs n).imp id fun h => le_trans (le_max_left _ _) h
  have s1' : T.Slow M.Λ₂ n₁ := fun n => by rw [M.dbl.κ]; exact s1 n
  have s2' : T.Slow M.Λ₂ n₂ := fun n => by rw [M.dbl.κ]; exact (hs n).imp id fun h => le_trans (le_max_right _ _) h
  have hm : ∀ a : Fin 1, (fun _ : Fin 1 => X.ϖ) a ∈ X.I := fun _ => Ideal.mem_span_singleton_self _
  have hsm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ (OE E) o ∈ X.I := small_mem irr
  have pk := h₁ E hok.fd (OE E) X.I _ L q U Λ hm hsm s1
  have pk₂ := h₁ E hok.fd (OE E) X.I _ L (q + q) U M.Λ₂ hm hsm s1'
  obtain ⟨Jt, 𝒬t, twistedPlaceIndex, Pt, hF, hv, hall, ht, hc⟩ := frame hQ hLev hG hIw hMk X hok hgl.inj hy M pk
  obtain ⟨ct, e1, e2, e3⟩ := hPT l E X.ϖ q Rank.r (2 * Rank.r) (firstBlock Rank.r) (blockRootsAtQ τ τc θ₀ θ₁) M.η' Λ.κ hok.fd (unif irr) card_blk h0 hy.unit
    fun i => by
      rw [M.eta, Subring.coe_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_le _)) (hy.small i)
  obtain ⟨ρ, ρW, r1, r2⟩ := hRho L l q U Λ M.Λ₂ S' J' Jt 𝒬t M.𝒬₂ twistedPlaceIndex M.ix₂ (OE E) E X.Lc X.pv X.κ X.Gl h0 hy.unr hok.loc M.dbl hF.unitaryGlobal M.generalLinearData
    hF.lev hall (OE E) X.I
  obtain ⟨c₂, r, φ, x, f1, f2, f3, f4, -, f6⟩ := hRF L l q U Λ M.Λ₂ S' J' Jt 𝒬t M.𝒬₂ twistedPlaceIndex M.ix₂ (OE E) E X.Lc X.pv X.κ X.Gl h0 hy.unr hok.loc
    M.dbl hF.unitaryGlobal M.generalLinearData hF.lev hall (OE E) X.ϖ (blockRootsAtQ τ τc θ₀ θ₁) M.η' ct ρ r1 e1 e2
  have g := hQ.1 L Rank.r l (q + q) U M.Λ₂ J' S' hy.good fun n => ⟨M.generalLinearData.inj n, w2_off hy M n⟩
  have tm := g.2.1 M.𝒬₂ M.ix₂ M.generalLinearData
  haveI := g.2.2.1
  haveI := hc
  obtain ⟨Pkt⟩ := pk.2 (2 * Rank.r) (hU l S' Jt) (UUq L) (AdelicUnitaryBiSet (hU l S' Jt)) 𝒬t ct (by omega) ht e1
  obtain ⟨Pk₂⟩ := pk₂.2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) M.𝒬₂ c₂ h0 tm f1
  have ds := h₂ E hok.fd (OE E) X.I _ L (q + q) Rank.r U M.Λ₂ (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) M.𝒬₂ hm hsm h0 s2' tm c₂ _ Pk₂ M.Pk
    r φ _ _ (GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
  refine ⟨Jt, M.Λ₂, 𝒬t, M.𝒬₂, twistedPlaceIndex, M.ix₂, Pt, ⟨ct, c₂, Pkt, Pk₂, ρ, ρW, fun e i => X.β e i - sh e, η, M.C, M.𝔟, M.ζ, X.h,
    χp (X.PG.t (.inl ())) * X.u₀⟩, M.η', hF, ⟨r1, f3, r2, ⟨e1, f1⟩, M.pts, hy.off, hy.gap, fun o => ?_, M.val, fun N hN => ?_⟩, M.hmod, rfl,
    ⟨fun v => (hv v).1, (hv _).2, fun _ _ => rfl, rfl, rfl, M.vU, M.vT, tau_van M r1, M.eta, e3⟩⟩
  · exact (congrArg M.ζ (RingHom.congr_fun (cochainPackage_al_eq _ _ Pk₂ M.Pk _) o)).trans (M.con o)
  · exact occurs_swap hExt hKE hKos hFib hMono hBnd hIw hPts hok h0 hy M Pk₂ r φ (fun i => tau_van M r1 (x i) (φ i) (f6 i)) N hN
      fun hn θ => ds N θ f1 f2 f4 hn
end Classicality

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
open NormFunctor (levelAwayFromPrime)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DiagonalProductCongruence
theorem prod_cong {R : Type} [CommRing R] (c : R) {ι : Type} (S : Finset ι) (f : ι → R) (t : R)
    (h : ∀ a ∈ S, c ∣ f a - t) : c ∣ (∏ a ∈ S, f a) - t ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have e : f a * ∏ x ∈ S, f x - t ^ S.card * t =
        (f a - t) * ∏ x ∈ S, f x + t * ((∏ x ∈ S, f x) - t ^ S.card) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
theorem card_lt (m k : ℕ) (hk : k ≤ m) : (Finset.univ.filter fun a : Fin m => (a : ℕ) < k).card = k := by
  have e : (Finset.univ.filter fun a : Fin m => (a : ℕ) < k).map Fin.valEmbedding = Finset.range k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, e, Finset.card_range]
theorem character_diagonalPowerOnSet_eq_prod {L : Type} [Field L] [NumberField L] {G O : Type} [Group G] [CommMonoid O] (w : Pl L) {m : ℕ}
    (f : GL (Fin m) (Fv L w) →* G) (χ : G →* O) (y : (Fv L w)ˣ) (S : Finset (Fin m)) :
    χ (f (TameTaylorWilesSystems.diagonalPowerOnSet y S)) = ∏ a ∈ S, χ (f (TameTaylorWilesSystems.diagonalPowerOnSet y {a})) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalPowerOnSet_empty, map_one, map_one, Finset.prod_empty]
  | insert a S ha ih => rw [TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalPowerOnSet_insert _ ha, map_mul, map_mul, ih, Finset.prod_insert ha]
theorem heckeElement_eq_diagonalPowerOnSet_mul {L : Type} [Field L] [NumberField L] (w : Pl L) (m k : ℕ) (y u : (Fv L w)ˣ) (h : SymplecticTransfer.unif w = y * u) :
    UnitaryTraceFormula.tk w m k = TameTaylorWilesSystems.diagonalPowerOnSet y (Finset.univ.filter fun a : Fin m => (a : ℕ) < k) *
      SymplecticTransfer.dg (fun a : Fin m => u ^ (if (a : ℕ) < k then (1 : ℤ) else 0)) := by
  apply Units.ext
  simp only [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Units.val_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  split_ifs <;> simp
theorem diagonal_mem_integralGL {L : Type} [Field L] [NumberField L] (w : Pl L) {m : ℕ} (t : Fin m → (Fv L w)ˣ)
    (ht : ∀ a, ‖(t a : Fv L w)‖ = 1) : SymplecticTransfer.dg t ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  apply Subgroup.subset_closure
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · show ‖(Matrix.diagonal fun a => (t a : Fv L w)) i j‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs <;> simp [ht]
  · show ‖(Matrix.diagonal fun a => ((t a)⁻¹ : (Fv L w)ˣ).val) i j‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs <;> simp [Units.val_inv_eq_inv_val, ht]
theorem key {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {O : Type} [CommRing O] (m : ℕ)
    (J : NormFunctor.LvJ L m) (l : ℕ) (χ : GLa L m →* Oˣ) (hlev : ∀ g ∈ levelAwayFromPrime l J, χ g = 1)
    (w : Pl L) (hoff : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin m)) (π : (Fv L w)ˣ) (hπ : TameTaylorWilesSystems.Unif π) (c t : O)
    (hat : ∀ a (x : (Fv L (cP w))ˣ), x.val = UnitaryLift.cL rfl π.val → c ∣ (χ (localToAdelicGL (cP w) (TameTaylorWilesSystems.diagonalPowerOnSet x {a})) : O) - t)
    (k : ℕ) (hk : k ≤ m) : c ∣ (χ (localToAdelicGL (cP w) (UnitaryTraceFormula.tk (cP w) m k)) : O) - t ^ k := by
  have hπ0 : (UnitaryLift.cL rfl π.val : Fv L (cP w)) ≠ 0 := by
    intro h0
    have e := UnitaryLift.norm_cL rfl π.val
    rw [h0, norm_zero] at e
    exact π.ne_zero (norm_eq_zero.1 e.symm)
  set y : (Fv L (cP w))ˣ := Units.mk0 _ hπ0 with hy
  set u : (Fv L (cP w))ˣ := y⁻¹ * SymplecticTransfer.unif (cP w) with hu
  have hnu : ‖(u : Fv L (cP w))‖ = 1 := by
    rw [hu, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, hy, Units.val_mk0, UnitaryLift.norm_cL,
      SymplecticTransfer.norm_of_val w (show Valued.v (π : Fv L w) = WithZero.exp (-1 : ℤ) from hπ), UnitaryLift.residueCard_conjPlace₅, zpow_neg_one, inv_inv]
    exact mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ w)
  have hdg := diagonal_mem_integralGL (cP w) (fun a : Fin m => u ^ (if (a : ℕ) < k then (1 : ℤ) else 0)) fun a => by
    split_ifs <;> simp [hnu]
  have h1 : χ (localToAdelicGL (cP w) (SymplecticTransfer.dg (fun a : Fin m => u ^ (if (a : ℕ) < k then (1 : ℤ) else 0)))) = 1 := by
    refine hlev _ ?_
    unfold NormFunctor.levelAwayFromPrime
    refine NormFunctor.LocalComponentCommutation.loc_mem ?_
    by_cases hw : cP w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hw]; exact Subgroup.mem_top _
    · rw [if_neg hw, hoff]; exact hdg
  rw [heckeElement_eq_diagonalPowerOnSet_mul (cP w) m k y u (by rw [hu, mul_inv_cancel_left]), map_mul, map_mul, h1, mul_one, character_diagonalPowerOnSet_eq_prod, Units.coe_prod]
  have e := prod_cong c (Finset.univ.filter fun a : Fin m => (a : ℕ) < k)
    (fun a => (χ (localToAdelicGL (cP w) (TameTaylorWilesSystems.diagonalPowerOnSet y {a})) : O)) t fun a _ => hat a y (Units.val_mk0 _)
  rwa [card_lt m k hk] at e
end DiagonalProductCongruence
end Classicality
end
end
section

open UnitaryLift (cP)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem heckeCharacterCongruence_holds : FrameSplitStatements.HeckeCharacterCongruence := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 X J' S' χ χp sh θ₀ θ₁ hT hG hS n i k hk
  rw [Units.val_pow_eq_pow_val]
  exact DiagonalProductCongruence.key Rank.r J' l χ hT.lev (Λ.w n i) (hG.off _ (hS n i).2.1) (Λ.π n i) (Λ.tw n i).unif _ _
    (fun a x hx => hT.atC n i a x hx) k hk
end Classicality
end
end
