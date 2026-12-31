import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.MatricesUnderExtension
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ScalarMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.OccurrenceTransport
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DiagonalOccurrence
theorem diag_of (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hok : CoefficientRingConditions l (OE E) E ϖ) (Lc : LocalDataAtPrime l (OE E) E) (N : ℕ) (Δ : Submonoid (Lc.G N)) (hΔ : Δ = Lc.IwahoriDominantMonoid N) {C : ℕ} (β η : Lc.Emb → Fin N → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) Δ (Lc.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (hp : LocalDataAtPrime.Pts β η 𝔟) (t : Δ) (a : Lc.V → Fin N → ℤ)
    (ht : (t : Lc.G N) = Lc.tor a) (ha : ∀ v, StrictAnti (a v)) :
    (∀ j i, j ≠ i → 𝔟.a t j i = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔟.a t j j := by
  subst hΔ
  have hm : Lc.tor a ∈ Lc.IwahoriDominantMonoid N := ht ▸ t.2
  have e : t = ⟨_, hm⟩ := Subtype.ext ht
  subst e
  exact (hIw l (OE E) E ϖ Lc hok N).2.2.2.2 C β η 𝔟 hp hPts a hm ha
theorem occurs_iff_limit_nonvanishing (hFib : T.FibreTowerFinite) (hExt : T.ExtPt) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hok : CoefficientRingConditions l (OE E) E ϖ) {Γ 𝒢 σ Y Mo : Type} [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (deg : Mo → ℕ) (c : ℕ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg c) (M₀ : ProfiniteCoefficientModule (OE E) P.Δ) (a : σ) (h : ℕ) (u₀ : (OE E)ˣ)
    (hI : 𝒳.I = Ideal.span {ϖ}) (hF : FinAll 𝒳 P 𝒜 ℬ D) (hM : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀)
    (hd : ∀ j i, j ≠ i → 𝔟.a (P.t a) j i = 0) (hv : ∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔟.a (P.t a) j j)
    (ζ : (∀ n, MvPolynomial σ (R n)) →+* Ql l) (hcon : ∀ o, ζ (𝒳.al σ o) = o) :
    ((𝒳.cy P 𝒜 ℬ M₀).cone (𝒳.th a (ϖ ^ h * u₀))).OccursInCohomology U (RingHom.ker ζ) ↔
      ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy P 𝒜 ℬ M₀).cone (𝒳.th a (ϖ ^ h * u₀))).L U j) := by
  obtain ⟨h1, h2, h3⟩ := hFib l E ϖ Γ 𝒢 σ Y Mo U R 𝒳 P 𝒜 ℬ D deg c 𝔟 M₀ a h u₀ hok hI hF hM hd hv
  have hx := (hExt (fun n => MvPolynomial σ (R n)) U (OE E) (𝒳.al σ) l _ ((ϖ ^ h * u₀) ^ 2) (D + 1) h1 h2 h3).1
  refine hx _ (RingHom.ker_isPrime ζ) ?_ ?_
  · rw [RingHom.mem_ker, map_natCast]
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : l.Prime))
  · rw [RingHom.mem_ker, hcon]
    have h0 : ϖ ≠ 0 := hok.irr.ne_zero
    have : ((ϖ ^ h * u₀) ^ 2 : OE E) ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h0) u₀.ne_zero)
    exact_mod_cast this
theorem exponent_strictAnti {V : Type} (m : ℕ) (v : V × Bool) : StrictAnti (exG (V := V) (m := m) (.inl ()) v) := by
  intro i j hij
  have : i.val < j.val := hij
  simp only [exG]
  split_ifs <;> omega
section
variable [IwahoriModel.Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ IwahoriModel.Rank.r (ArithmeticGroupCohomology.GLa L IwahoriModel.Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem span_eq {ϖ : OE E} (hok : CoefficientRingConditions l (OE E) E ϖ) : maximalIdeal (OE E) = Ideal.span {ϖ} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hok.irr
theorem matrix_diagonal_and_dvd (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) (X : GLmLevelInput l E L Λ 𝒬) (J : NormFunctor.LvJ L IwahoriModel.Rank.r) (hok : X.Ok J) {C : ℕ} (β η : X.Lc.dbl.Emb → Fin IwahoriModel.Rank.r → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent IwahoriModel.Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (hp : LocalDataAtPrime.Pts β η 𝔟) :
    (∀ j i, j ≠ i → 𝔟.a (X.PG.t (.inl ())) j i = 0) ∧ ∀ j, PowerSeries.C X.ϖ ^ LocalDataAtPrime.deg j ∣ 𝔟.a (X.PG.t (.inl ())) j j :=
  diag_of hIw hPts hok.coefficientConditions X.Lc.dbl IwahoriModel.Rank.r X.PG.Δ hok.kg.2 β η 𝔟 hp _ _ (hok.tg _) (fun v => exponent_strictAnti _ v)
theorem exists_point_occurs (hFib : T.FibreTowerFinite) (hExt : T.ExtPt) (hBnd : T.GeneralLinearCohomologyBounds) (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) (X : GLmLevelInput l E L Λ 𝒬)
    (J : NormFunctor.LvJ L IwahoriModel.Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (hr : 0 < IwahoriModel.Rank.r) (hok : X.Ok J)
    (hgl : GeneralLinearGlobalData 𝒬 J ix) (hg : NormFunctor.IsHyperspecialOutsideLevel l J S) :
    ∃ (C : ℕ) (η₀ : X.Lc.dbl.Emb → Fin IwahoriModel.Rank.r → ℤ)
      (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent IwahoriModel.Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ),
      LocalDataAtPrime.Pts X.β η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ ∧
      ((X.Pk.𝒟.cy (Y := GLLines L IwahoriModel.Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (X.Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * X.u₀))).OccursInCohomology U (RingHom.ker X.ζ) := by
  obtain ⟨C, η₀, 𝔟, M₀, hp, hm, j, hj⟩ := hok.occ
  have hI : X.Pk.𝒟.I = Ideal.span {X.ϖ} := X.Pk.hD.I.trans (X.Pk.hE.I.trans X.Pk.hC.I)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  have hB := (hBnd L IwahoriModel.Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ X.I X.η _ X.Pk X.PG X.Gl.jG hr hgl hg hok.generalLinearAtP₂
    (fun a => Ideal.mem_span_singleton.mpr (hok.eta a)) hl).1
  obtain ⟨hd, hv⟩ := matrix_diagonal_and_dvd hIw hPts X J hok X.β η₀ 𝔟 hp
  exact ⟨C, η₀, 𝔟, M₀, hp, hm, (occurs_iff_limit_nonvanishing hFib hExt hok.coefficientConditions X.Pk.𝒟 X.PG _ _ _ _ _ 𝔟 M₀ _ X.h X.u₀ hI hB hm hd hv X.ζ hok.con).2 ⟨j, hj⟩⟩
end
end DiagonalOccurrence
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
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IndexMapExtension
variable [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {E : Cf l} {𝒬 𝒬' : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
def withPackageAndPoint (X : GLmLevelInput l E L Λ 𝒬) (Pk : CochainPackage 𝒬' X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (cStd (OE E) q Rank.r))
    (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬'.WeylInvariantLevelRing X.I n)) →+* Ql l) : GLmLevelInput l E L Λ 𝒬' :=
  ⟨X.ϖ, X.Lc, X.pv, X.κ, X.Gl, X.v₀, X.PG, X.η, Pk, X.β, ζ, X.h, X.u₀⟩
omit [Rank] in
theorem indexMapOfEquiv_refl {V : Type} {m : ℕ} (a : IxG V m) : indexMapOfEquiv (Equiv.refl V) a = a := by
  rcases a with a | a | a <;> rfl
theorem related_operatorExtension (X : GLmLevelInput l E L Λ 𝒬) (Pk : CochainPackage 𝒬' X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (cStd (OE E) q Rank.r))
    (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬'.WeylInvariantLevelRing X.I n)) →+* Ql l) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool) (hinj : ∀ n, Function.Injective (ix' n)) (f : ∀ n, 𝒬.I n → 𝒬'.I n)
    (hf : ∀ n i, ix' n (f n i) = ix n i) (ρ : ∀ n, 𝒬.WeylInvariantLevelRing X.I n →+* 𝒬'.WeylInvariantLevelRing X.I n)
    (r1 : ∀ n t, ρ n (𝒬.tW X.I n t) = 𝒬'.tW X.I n (rename (f n) t))
    (r2 : ∀ n (x : LaurentRingAtQ (OE E) q Rank.r) r, InvariantRing.val _ _ r = 𝒬.laurentToHecke X.I n x → InvariantRing.val _ _ (ρ n r) = 𝒬'.laurentToHecke X.I n x)
    (hζ : ζ.comp (piMvPolynomialMap _ ρ) = X.ζ) : IsLevelInputExtension X (withPackageAndPoint X Pk ζ) ix ix' (Equiv.refl _) (Equiv.refl _) := by
  have hC : ∀ (y : ∀ n, 𝒬.WeylInvariantLevelRing X.I n) (y' : ∀ n, 𝒬'.WeylInvariantLevelRing X.I n), (∀ n, ρ n (y n) = y' n) →
      ζ (fun n => C (y' n)) = X.ζ fun n => C (y n) := fun y y' h => by
    rw [← hζ]
    refine congrArg ζ (funext fun n => ?_)
    show _ = MvPolynomial.map (ρ n) (C (y n))
    rw [map_C, h]
  have hX : ∀ a : IxG X.Lc.V Rank.r,
      ζ (fun _ => MvPolynomial.X a) = X.ζ fun _ => MvPolynomial.X (indexMapOfEquiv (Equiv.refl X.Lc.V) a) := fun a => by
    rw [indexMapOfEquiv_refl, ← hζ]
    exact congrArg ζ (funext fun n => (map_X (ρ n) a).symm)
  refine ⟨le_rfl, fun v => ⟨rfl, rfl⟩, fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl,
    fun a => ?_, fun i i' h => ?_, fun i k a h y' hy' => ?_⟩
  · exact hX a
  · refine hC _ _ fun n => ?_
    rw [r1, rename_X, hinj n ((hf n (i n)).trans (h n))]
    rfl
  · choose y hy using fun n => EsymmSmallMembership.exists_isE₂ 𝒬 X.I n i k
    exact (hC y y' fun n => StandardPointLift.rho_e (ρ n) (r2 n) i k _ _ (hy n) (hy' n)).trans (h y hy)
end IndexMapExtension
open IndexMapExtension in
theorem zPt_of (hHas : T.PackageOfSlowGrowth) (hCE : T.CEx) (hPk : T.PackageExists) (hLev : T.LevelChange) (hKer : T.KerMap) (hBnd : T.GeneralLinearCohomologyBounds) (hFib : T.FibreTowerFinite)
    (hExt : T.ExtPt) (hPt : T.PtOf) (hIw : T.LocalIwahoriFactorisation) (hPts : T.PtsId) : UnitPointStatements.PointOverMoreOperators := by
  intro l q _
  obtain ⟨n₁, h₁⟩ := hHas hCE hPk l q
  refine ⟨n₁, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hs h0 hok hgl hgood hS hQ hix 𝒬' ix' hgl' hinj hix' hsub
  have irr := hok.coefficientConditions.irr
  have hm : ∀ a, X.η a ∈ X.I := fun a => Ideal.mem_span_singleton.mpr (hok.eta a)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  have pk := h₁ E hok.fd (OE E) X.I X.η L q U Λ hm (EsymmSmallMembership.small_mem irr) hs
  have := StandardPointLift.comm_G L Rank.r
  obtain ⟨Pk⟩ := pk.2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬' (cStd (OE E) q Rank.r) h0 (StandardPointLift.tame_G 𝒬')
    (StandardPointLift.eqv_std _ q Rank.r)
  choose f hf using hsub
  obtain ⟨ρ, r1, r2, r3⟩ := (hLev hKer L Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ X.I X.η _ X.Pk X.PG X.Gl.jG h0 hgl hgood hok.generalLinearAtP₂ hm hl
    𝒬' J ix' Pk hgl').2 rfl f hf
  obtain ⟨C, η₀, 𝔟, M₀, hp, hM, ho⟩ := DiagonalOccurrence.exists_point_occurs hFib hExt hBnd hIw hPts X J S ix h0 hok hgl hgood
  have hB := (hBnd L Rank.r l q q U Λ 𝒬' J S ix' (OE E) (OE E) _ _ X.I X.η _ Pk X.PG X.Gl.jG h0 hgl' hgood hok.generalLinearAtP₂ hm hl).1
  obtain ⟨hd, hv⟩ := DiagonalOccurrence.matrix_diagonal_and_dvd hIw hPts X J hok X.β η₀ 𝔟 hp
  obtain ⟨t1, t2, t3⟩ := hFib l E X.ϖ _ _ _ (GLLines L Rank.r) _ U _ Pk.𝒟 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ _ C 𝔟 M₀ (.inl ()) X.h X.u₀ hok.coefficientConditions
    (EsymmSmallMembership.cochainPackage_ideal_eq _ _ Pk) hB hM hd hv
  have hα : (piMvPolynomialMap (IxG X.Lc.V Rank.r) ρ).comp (X.Pk.𝒟.al _) = Pk.𝒟.al _ := RingHom.ext fun o => funext fun n => by
    show MvPolynomial.map (ρ n) (MvPolynomial.C (X.Pk.𝒟.s n o)) = MvPolynomial.C (Pk.𝒟.s n o)
    rw [map_C, EsymmSmallMembership.cochainPackage_s_eq_algebraMap, EsymmSmallMembership.cochainPackage_s_eq_algebraMap, StandardPointLift.rho_c (ρ n) (r2 n)]
  have hθ : ∀ u, piMvPolynomialMap (IxG X.Lc.V Rank.r) ρ (X.Pk.𝒟.th (.inl ()) u) = Pk.𝒟.th (.inl ()) u := fun u => by
    unfold PrimeToPFunctor.th
    rw [map_sub, ← hα]
    congr 1
    funext n
    exact map_X (ρ n) _
  have hc : ((X.ϖ ^ X.h * X.u₀) ^ 2 : OE E) ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ irr.ne_zero) X.u₀.ne_zero)
  obtain ⟨ζ, ⟨k1, E0, k2, k3⟩, k4, k5⟩ := StandardPointLift.lift_pt hExt hPt finiteQuotient_holds hok.fd U _ _ (fun n => MvPolynomial.map (ρ n))
    (piMvPolynomialMap (IxG X.Lc.V Rank.r) ρ) (fun _ _ => rfl) _ _ hα _ hc _ t1 t2 t3
    (fun j b h => (r3 (GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀ _ j b).2 (by rw [hθ]; exact h)) X.ζ hok.con ho
  exact ⟨E0, withPackageAndPoint X Pk ζ, _, _, k2, ⟨hok.fd, hok.coefficientConditions, hok.loc, hok.generalLinearAtP₂, hok.kg, hok.tg, hok.eta, k1, C, η₀, 𝔟, M₀, hp, hM, k5⟩, k3,
    related_operatorExtension X Pk ζ ix ix' hinj f hf ρ r1 r2 k4⟩
end Classicality

end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi)
open IwahoriModel (Rank)
open IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

theorem cenExOf_holds : T.CenExOf := by
  intro hCQ hPE hRF hGE
  intro _ l _ E L _ _ q U _ _ F Z hF hZ E₀ hE₀ o Φ ζ hΦ
  choose γs i hi hlev hf ht using ApproximationTargets.exists_n F hF E₀ hE₀ hPE hRF ζ
  have hη : ∀ a : Fin 1, (fun _ : Fin 1 => F.ϖ) a ∈ F.I := fun a => Ideal.mem_span_singleton_self _
  have hl : (l : OE E) ∈ F.I := by
    have := hF.coefficientConditions.pm
    rwa [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hF.coefficientConditions.irr] at this
  have hc := fun n => hCQ L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r)
    (IxG F.Lc.V Rank.r) F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG (by have := hF.two; omega) hF.generalLinearData hF.lev.good hF.generalLinearAtP₂ hη hl
    n (γs n) [i n] 0 0 (by simpa using hi n) (hlev n)
  choose c₀ hc₀ using hc
  have hι : ∀ n, F.PG.ι (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (γs n)) =
      fun v => Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (ScalarLimitValues.doubledLocalUnitValue F.κ (γs n) v) := by
    intro n; rw [hF.generalLinearAtP₂.iot]; funext v; exact ScalarLimitValues.jG_ratGL_scalar hGE hF.loc F.Gl (γs n) v
  have hok := fun n v => ScalarLimitValues.valD_sub_limZ_mul_inv_pow_mem hF.loc ζ (γs n) (n + 1) (by omega) (hf n) (ht n) v
  refine ⟨fun n => Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (γs n),
    fun n => TensorExtensionRing.inl (OE E) (PolarisedDeformation.PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c₀ n), ScalarLimitValues.doubledLimitPoint ζ, fun v => ScalarLimitValues.val_doubledLimitPoint ζ v, ?_, ?_⟩
  · refine ⟨fun n v => (ScalarLimitValues.doubledLocalUnitValue F.κ (γs n) v : F.Lc.K v.1), fun n v => by
    show (F.PG.ι (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (γs n)) v).val = _
    rw [hι n]; rfl, fun k => ?_⟩
    filter_upwards [hF.cof (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop k)] with n hn v
    exact (hok n v).2 k (by omega)
  · refine ⟨fun n g => ScalarMatrixIwahori.sc_comm _ _ g, fun n g => ?_, fun n => ?_, fun n z => ScalarMatrixIwahori.sc_fix _ _ z,
      fun n M _ _ v => ?_⟩
    · show Commute (F.PG.ι (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (γs n))) g
      rw [hι n]
      show _ * _ = _ * _
      funext v
      exact (ScalarMatrixIwahori.sc_comm _ _ (g v)).eq
    · show F.PG.ι (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (γs n)) ∈ F.PG.K
      rw [hι n, hF.kg.1]
      exact ScalarMatrixIwahori.scalar_mem_iwahori_of_units F.Lc.dbl Rank.r _ (fun v => (hok n v).1.1) (fun v => (hok n v).1.2)
    · apply (hΦ.ex₂.2.1 n (ModuleCat.of (PolarisedDeformation.PS E 2) M)).1
      rw [hΦ.ex₂.1.lin, hΦ.ex₂.1.act]
      exact (hc₀ n).2 _ _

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
noncomputable section
namespace Classicality
namespace LimitNonvanishingStepOne
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem k1 (hQgl : T.AuxiliaryLevelDataExists) (hLev : T.LevelChange) (hKer : T.KerMap) (hOP : T.OccurrenceForPoints) (hOR : T.OccurrenceTransferCorrespondence) (hSN : T.SemilinearNatMapKilling)
    (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ)
    (hr : 0 < Rank.r) (hok : X.Ok J) (hgl : GeneralLinearGlobalData 𝒬 J ix) (hg : IsHyperspecialOutsideLevel l J S) (hpk : HasPackages Λ (OE E) X.I X.η) (norms_le_uniformBound : HasAllSplitOperators X ix S τ τc)
    (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (hsub : S ⊆ S') (hoffQ : ∀ n i, Λ.w n i ∉ S') (hg' : IsHyperspecialOutsideLevel l J' S') (hle : ∀ w, J' w ≤ J w)
    (hatl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r ∧ J' w = J w) (M : ProfiniteCoefficientModule (OE E) X.PG.Δ) (u : OE E)
    (ho : ((X.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (X.Pk.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker X.ζ)) :
    ∃ (𝒬₁ : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix₁ : ∀ n, 𝒬₁.I n → Pl L × ℕ × Bool)
      (Pk₁ : CochainPackage 𝒬₁ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (cStd (OE E) q Rank.r))
      (ζ₁ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) →+* Ql l),
      GeneralLinearGlobalData 𝒬₁ J' ix₁ ∧ 𝒬₁.Tame (AdelicGLBiSet L Rank.r) ∧
      (∀ n w k b, w ∉ S' → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix₁ n i = (w, k, b)) ∧
      (∀ n i, (ix₁ n i).1 ∉ S' ∧ cP (ix₁ n i).1 ≠ (ix₁ n i).1 ∧ ∀ a, (ix₁ n i).1 ≠ Λ.w n a) ∧
      ((Pk₁.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₁.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ₁) ∧
      (∀ b', ∃ b, ζ₁ b' = X.ζ b) ∧
      (∀ o, ζ₁ (Pk₁.𝒟.al _ o) = X.ζ (X.Pk.𝒟.al _ o)) ∧
      (∀ a, ζ₁ (fun _ => MvPolynomial.X a) = X.ζ (fun _ => MvPolynomial.X a)) ∧
      (∀ (i : ∀ n, 𝒬.I n) (i₁ : ∀ n, 𝒬₁.I n), (∀ n, ix n (i n) = ix₁ n (i₁ n)) → ζ₁ (fun n => MvPolynomial.C (𝒬₁.tW X.I n (MvPolynomial.X (i₁ n)))) = X.vT i) ∧
      ∀ (x : ℕ → LaurentRingAtQ (OE E) q Rank.r) (r₀ : ∀ n, 𝒬.WeylInvariantLevelRing X.I n) (r₁ : ∀ n, 𝒬₁.WeylInvariantLevelRing X.I n), (∀ n, InvariantRing.val (𝒬.R X.I n) (NormFunctor.WQ q Rank.r) (r₀ n) = 𝒬.laurentToHecke X.I n (x n)) →
        (∀ n, InvariantRing.val (𝒬₁.R X.I n) (NormFunctor.WQ q Rank.r) (r₁ n) = 𝒬₁.laurentToHecke X.I n (x n)) → ζ₁ (fun n => MvPolynomial.C (r₁ n)) = X.ζ fun n => MvPolynomial.C (r₀ n) := by
  have hinj : ∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S' := fun n => ⟨hgl.inj n, hoffQ n⟩
  obtain ⟨h1, h2, h3, -⟩ := hQgl.1 L Rank.r l q U Λ J' S' hg' hinj
  obtain ⟨𝒬₁, e, hgl₁⟩ := h1 (fun n => S' ∪ Finset.univ.image (Λ.w n))
    (fun n => ⟨Finset.subset_union_left, fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have htame := h2 𝒬₁ _ hgl₁
  letI := h3
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  obtain ⟨Pk₁⟩ := hpk.2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬₁ (cStd (OE E) q Rank.r) hr htame (DiagonalFamilyEquivariance.eqv_cStd _ q Rank.r)
  have hops : ∀ n j, ∃ i, ix n i = ((e n j).1.1, (e n j).2.1.val, (e n j).2.2) := by
    intro n j
    have hm := (e n j).1.2.1
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hm
    exact norms_le_uniformBound.all n _ _ _ (fun h => hm.1 (hsub h)) (e n j).1.2.2 (fun a h => hm.2 a h.symm) (Nat.lt_succ_iff.mp (e n j).2.1.2)
  obtain ⟨hlc, -⟩ := hLev hKer L Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ X.I X.η _ X.Pk X.PG X.Gl.jG hr hgl hg hok.generalLinearAtP₂
    (fun a => Ideal.mem_span_singleton.mpr (hok.eta a)) hl 𝒬₁ J' (fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2)) Pk₁ hgl₁
  obtain ⟨τ₁, τ₁', c₀, hc₀, hD, hT, hLa⟩ := hlc hg'.lev hle (fun w hw => (hatl w hw).2) hops
  obtain ⟨ζ₁, ho₁, hrel, hsur⟩ := hOP hOR hSN (OE E) (GLq L Rank.r) _ _ (GLLines L Rank.r) U _ X.Pk.𝒟 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ Pk₁.𝒟
    τ₁ τ₁' c₀ M (.inl ()) u (Ql l) X.ζ hc₀ hD ho
  refine ⟨𝒬₁, fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2), Pk₁, ζ₁, hgl₁, htame, ?_, ?_, ho₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w k b hw hc hQ hk
    have hw' : w ∉ S' ∪ Finset.univ.image (Λ.w n) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hw, fun a h => hQ a h.symm⟩
    refine ⟨(e n).symm ⟨⟨w, hw', hc⟩, ⟨k, Nat.lt_succ_iff.mpr hk⟩, b⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
  · intro n i
    have hm := (e n i).1.2.1
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hm
    exact ⟨hm.1, (e n i).1.2.2, fun a h => hm.2 a h.symm⟩
  · intro b'
    obtain ⟨b, hb⟩ := hsur b'
    exact ⟨b, hrel b b' hb⟩
  · intro o
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ₁ τ₁' _ _ fun n => hD.2.2.2.2 n o)
  · intro a
    exact hrel _ _ (OccurrenceTransport.relX τ₁ τ₁' a)
  · intro i i₁ h
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ₁ τ₁' _ _ fun n => hT n (i n) (i₁ n) (h n))
  · intro x r₀ r₁ h₀ h₁
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ₁ τ₁' _ _ fun n => hLa n (x n) (r₀ n) (r₁ n) (h₀ n) (h₁ n))
end LimitNonvanishingStepOne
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
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL rationalToAdelicGL₅)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel levelAwayFromPrime)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitNonvanishingStepTwo
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
set_option maxHeartbeats 1000000 in
theorem k2 (hTw : T.Twist) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (hok : X.Ok J) (hr : 0 < Rank.r) (hpk : HasPackages Λ (OE E) X.I X.η)
    (𝒬₁ : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix₁ : ∀ n, 𝒬₁.I n → Pl L × ℕ × Bool)
    (Pk₁ : CochainPackage 𝒬₁ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (cStd (OE E) q Rank.r)) (J' : LvJ L Rank.r) (S' : Finset (Pl L))
    (hgl₁ : GeneralLinearGlobalData 𝒬₁ J' ix₁) (htame : 𝒬₁.Tame (AdelicGLBiSet L Rank.r)) [SMulCommClass (GLq L Rank.r) (GLa L Rank.r) (AdelicGLBiSet L Rank.r)]
    (hg' : IsHyperspecialOutsideLevel l J' S') (hatg' : GeneralLinearAtP l X.Gl.jG J' X.PG) (χ : GLa L Rank.r →* (OE E)ˣ) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ)
    (hlev : ∀ g ∈ levelAwayFromPrime l J', χ g = 1) (hrat : ∀ γ, χ (rationalToAdelicGL₅ L _ γ) * χp (X.PG.ι γ) = 1)
    (ζ₁ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) →+* Ql l) (M : ProfiniteCoefficientModule (OE E) X.PG.Δ) (u : OE E)
    (ho₁ : ((Pk₁.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₁.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ₁)) :
    ∃ (x : ℕ → Fin q → (OE E)ˣ) (Pk₂ : CochainPackage 𝒬₁ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (TwistedFamilyEquivariance.cTw q Rank.r x))
      (ζ₂ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) →+* Ql l),
      (∀ n i a, χ (localToAdelicGL (Λ.w n i) (TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i) {a})) = x n i) ∧
      ((Pk₂.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
        (twP ((Units.coeHom (OE E)).comp (χp⁻¹.comp X.PG.Δ.subtype)) M)).cone (Pk₂.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ₂) ∧
      (∀ b', ∃ b, ζ₂ b' = ζ₁ b) ∧
      (∀ o, ζ₂ (Pk₂.𝒟.al _ o) = ζ₁ (Pk₁.𝒟.al _ o)) ∧
      (∀ a, ζ₂ (fun _ => MvPolynomial.X a) = ζ₁ (fun _ => MvPolynomial.X a)) ∧
      (∀ i₁ : ∀ n, 𝒬₁.I n, ζ₂ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) ((χ (heckeLocalElement (ix₁ n (i₁ n))))⁻¹ : (OE E)ˣ) *
        𝒬₁.tW X.I n (MvPolynomial.X (i₁ n)))) = ζ₁ (fun n => MvPolynomial.C (𝒬₁.tW X.I n (MvPolynomial.X (i₁ n))))) ∧
      ∀ (y : ∀ n, 𝒬₁.WeylInvariantLevelRing X.I n) (i : Fin q) (k : ℕ), (∀ n, 𝒬₁.IsElementarySymmetricInvariant X.I n i k (y n)) →
        ζ₂ (fun n => MvPolynomial.C (y n)) = ζ₁ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) ((x n i : OE E) ^ k) * y n)) := by
  set x : ℕ → Fin q → (OE E)ˣ := fun n i => χ ((𝒬₁.D n).j (NormFunctor.piQ (Λ.π n) i {⟨0, hr⟩})) with hxdef
  have hx : ∀ n i a, χ ((𝒬₁.D n).j (NormFunctor.piQ (Λ.π n) i {a})) = x n i := fun n i a => DiagonalFamilyEquivariance.character_uniformizer_diagonal_eq _ χ _ i a _
  obtain ⟨Pk₂⟩ := hpk.2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬₁ (TwistedFamilyEquivariance.cTw q Rank.r x) hr htame (TwistedFamilyEquivariance.eqv_cTw q Rank.r x)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  obtain ⟨ρ, ρW, hval, hoρ, hδt, hop, hkil⟩ := hTw L Rank.r l q q U Λ 𝒬₁ J' S' ix₁ (OE E) (OE E) _ _ X.I X.η _ Pk₁ X.PG X.Gl.jG hr hgl₁ hg'
    hatg' (fun a => Ideal.mem_span_singleton.mpr (hok.eta a)) hl χ χp (TwistedFamilyEquivariance.cTw q Rank.r x) Pk₂ x hlev hrat hx (fun n z a => rfl)
  let e : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) ≃+* ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n) :=
    RingEquiv.piCongrRight fun n => MvPolynomial.mapEquiv _ (ρW n)
  have he : ∀ b, e b = piMvPolynomialMap _ (fun n => (ρW n : 𝒬₁.WeylInvariantLevelRing X.I n →+* 𝒬₁.WeylInvariantLevelRing X.I n)) b := fun b => rfl
  have hfix : ∀ n a, ρW n (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) a) = algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) a := fun n a =>
    DiagonalFamilyEquivariance.inv_inj _ _ ((hval n _).trans (hoρ n a))
  have hsW : ∀ n (o : OE E), (ρW n : 𝒬₁.WeylInvariantLevelRing X.I n →+* 𝒬₁.WeylInvariantLevelRing X.I n) (Pk₁.𝒟.s n o) = Pk₂.𝒟.s n o := fun n o => by
    rw [RingEquiv.coe_toRingHom, TwistedFamilyEquivariance.s_eq, TwistedFamilyEquivariance.s_eq, hfix]
  have hev : ∀ b n, e b n = MvPolynomial.map (ρW n : 𝒬₁.WeylInvariantLevelRing X.I n →+* 𝒬₁.WeylInvariantLevelRing X.I n) (b n) := fun b n => rfl
  have hθ : piMvPolynomialMap _ (fun n => (ρW n : 𝒬₁.WeylInvariantLevelRing X.I n →+* 𝒬₁.WeylInvariantLevelRing X.I n)) (Pk₁.𝒟.th (Sum.inl () : IxG X.Lc.V Rank.r) u) = Pk₂.𝒟.th (Sum.inl () : IxG X.Lc.V Rank.r) u := by
    funext n
    show MvPolynomial.map (ρW n) (MvPolynomial.X _ - MvPolynomial.C (Pk₁.𝒟.s n u)) = MvPolynomial.X _ - MvPolynomial.C (Pk₂.𝒟.s n u)
    rw [map_sub, MvPolynomial.map_X, MvPolynomial.map_C, hsW]
  have hal : ∀ o, e (Pk₁.𝒟.al (IxG X.Lc.V Rank.r) o) = Pk₂.𝒟.al _ o := fun o => by
    funext n
    rw [hev]
    show MvPolynomial.map _ (MvPolynomial.C (Pk₁.𝒟.s n o)) = MvPolynomial.C (Pk₂.𝒟.s n o)
    rw [MvPolynomial.map_C, hsW]
  have hX : ∀ a, e (fun _ => MvPolynomial.X a) = fun _ => MvPolynomial.X a := fun a => by
    funext n
    rw [hev, MvPolynomial.map_X]
  have hC : ∀ r : ∀ n, 𝒬₁.WeylInvariantLevelRing X.I n, e (fun n => MvPolynomial.C (r n)) = fun n => MvPolynomial.C (ρW n (r n)) := fun r => by
    funext n
    rw [hev, MvPolynomial.map_C, RingEquiv.coe_toRingHom]
  have hgen : ∀ r r' : ∀ n, 𝒬₁.WeylInvariantLevelRing X.I n, (∀ n, ρW n (r n) = r' n) → e.symm (fun n => MvPolynomial.C (r' n)) = fun n => MvPolynomial.C (r n) := by
    intro r r' h
    rw [RingEquiv.symm_apply_eq, hC]
    funext n
    rw [h n]
  have ho₂ := OccurrenceTransport.occurs_comp_ringEquiv _ _ e (fun j b => by
    rw [he]; exact hkil (GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M (Pk₁.𝒟.th (Sum.inl () : IxG X.Lc.V Rank.r) u) j b) ζ₁ ho₁
  rw [hθ] at ho₂
  refine ⟨x, Pk₂, ζ₁.comp e.symm.toRingHom, ?_, ho₂, fun b' => ⟨e.symm b', rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro n i a
    rw [← LocalComponentExt.j_single hgl₁]
    exact hx n i a
  · intro o
    exact congrArg ζ₁ ((RingEquiv.symm_apply_eq e).2 (hal o).symm)
  · intro a
    exact congrArg ζ₁ ((RingEquiv.symm_apply_eq e).2 (hX a).symm)
  · intro i₁
    have key : ∀ n, ρW n (𝒬₁.tW X.I n (MvPolynomial.X (i₁ n))) = algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n)
        ((χ (heckeLocalElement (ix₁ n (i₁ n))))⁻¹ : (OE E)ˣ) * 𝒬₁.tW X.I n (MvPolynomial.X (i₁ n)) := fun n => by
      apply DiagonalFamilyEquivariance.inv_inj
      rw [hval, map_mul, TwistedFamilyEquivariance.val_alg, TwistedFamilyEquivariance.val_invariantsMap_X, hop]
      rfl
    exact congrArg ζ₁ (hgen _ _ key)
  · intro y i k hy
    have key : ∀ n, ρW n (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) ((x n i : OE E) ^ k) * y n) = y n := fun n => by
      apply DiagonalFamilyEquivariance.inv_inj
      have hyn : InvariantRing.val _ _ (y n) = NormFunctor.elementarySymmetricValue (fun a => (𝒬₁.t X.I n (i, a) : 𝒬₁.R X.I n)) k := hy n
      have hesy : ρ n (NormFunctor.elementarySymmetricValue (fun a => (𝒬₁.t X.I n (i, a) : 𝒬₁.R X.I n)) k) =
          (𝒬₁.o X.I n (((x n i)⁻¹ : (OE E)ˣ) : OE E)) ^ k * NormFunctor.elementarySymmetricValue (fun a => (𝒬₁.t X.I n (i, a) : 𝒬₁.R X.I n)) k := by
        rw [← TwistedFamilyEquivariance.esymm_const_mul]
        simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod]
        refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun a _ => ?_
        rw [(hδt n (i, a)).2]
        rfl
      rw [hval, map_mul, map_mul, TwistedFamilyEquivariance.val_alg, hoρ, hyn, hesy, ← mul_assoc, ← map_pow, ← map_mul]
      have h1 : ((x n i : OE E) ^ k * (((x n i)⁻¹ : (OE E)ˣ) : OE E) ^ k) = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [h1, map_one, one_mul]
    exact congrArg ζ₁ (hgen _ _ key)
end LimitNonvanishingStepTwo
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing MvPolynomial
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitNonvanishingStepThree
theorem exponent_antitone {V : Type} (m : ℕ) (b : IxG V m) (v : V × Bool) : Antitone (exG (m := m) b v) := by
  rcases b with _ | x | x
  · exact (DiagonalOccurrence.exponent_strictAnti m v).antitone
  · intro i j hij
    have : i.val ≤ j.val := hij
    simp only [exG]
    split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1.1, by omega⟩ h2
  · intro i j _
    simp only [exG]
    exact le_rfl
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem k3 (hMT : T.ModTw) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (hok : X.Ok J) {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor (OE E) (GLq L Rank.r) U R) (χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ) (sh : X.Lc.dbl.Emb → ℤ)
    (halg : ∀ k ∈ X.Lc.dbl.SemilocalIwahoriSubgroup Rank.r, algebraMap (OE E) E (χp k) = ∏ e, X.Lc.dbl.τ e (k (X.Lc.dbl.pl e)).val.det ^ sh e)
    {C : ℕ} (η : X.Lc.dbl.Emb → Fin Rank.r → ℤ) (𝔟 𝔟' : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C)
    (M M' : ProfiniteCoefficientModule (OE E) X.PG.Δ) (hp : LocalDataAtPrime.Pts X.β η 𝔟) (hp' : LocalDataAtPrime.Pts (fun e i => X.β e i - sh e) η 𝔟')
    (hm : IsMono 𝔟 PowerSeries.constantCoeff Set.univ M) (hm' : IsMono 𝔟' PowerSeries.constantCoeff Set.univ M') (u : OE E)
    (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (R n)) →+* Ql l)
    (ho : ((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (twP ((Units.coeHom (OE E)).comp (χp⁻¹.comp X.PG.Δ.subtype)) M)).cone
      (𝒳.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ)) :
    ∃ ζ' : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (R n)) →+* Ql l,
      ((𝒳.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M').cone (𝒳.th (.inl ()) (χp (X.PG.t (.inl ())) * u))).OccursInCohomology U (RingHom.ker ζ') ∧
      (∀ b', ∃ b, ζ' b' = ζ b) ∧ (∀ r : ∀ n, R n, ζ' (cR _ r) = ζ (cR _ r)) ∧
      ∀ b, ζ' (fun _ => MvPolynomial.X b) = ζ (𝒳.al _ (χp (X.PG.t b))) * ζ fun _ => MvPolynomial.X b := by
  obtain ⟨ζ', h1, h2, h3, h4⟩ := hMT l (OE E) E X.ϖ X.Lc.dbl hok.coefficientConditions Rank.r (GLq L Rank.r) (IxG X.Lc.V Rank.r) (GLLines L Rank.r) X.PG U R 𝒳
    IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp C X.β η η sh χp 𝔟 𝔟' M M' (.inl ()) u (Ql l) ζ hok.kg.1 hok.kg.2
    (fun b => by rw [hok.tg b]; exact Submonoid.subset_closure ⟨_, fun v => exponent_antitone _ b v, rfl⟩) halg hp hp' hm hm' ho
  refine ⟨ζ', h1, fun b' => ?_, h3, h4⟩
  have : ζ' b' ∈ ζ.range := h2 ▸ RingHom.mem_range_self ζ' b'
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb.symm⟩
end LimitNonvanishingStepThree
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
noncomputable section
namespace Classicality
namespace LimitNonvanishingStepFour
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
set_option maxHeartbeats 1000000 in
theorem k4 (hQgl : T.AuxiliaryLevelDataExists) (hInc : T.ConjugatePlacesExtension) (hOP : T.OccurrenceForPoints) (hOR : T.OccurrenceTransferCorrespondence) (hSN : T.SemilinearNatMapKilling)
    (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (hok : X.Ok J) (hr : 0 < Rank.r) (hpk : HasPackages Λ (OE E) X.I X.η)
    (hpk₂ : ∀ Λ₂ : AuxiliaryLocalData L l (q + q) U, IsDbl Λ Λ₂ → HasPackages Λ₂ (OE E) X.I X.η)
    (hQ : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j) (hinj : ∀ n, Function.Injective (Λ.w n))
    (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (hg' : IsHyperspecialOutsideLevel l J' S') (hatg' : GeneralLinearAtP l X.Gl.jG J' X.PG) (hoffQ : ∀ n i, Λ.w n i ∉ S')
    (hcnj : ∀ w ∈ S', cP w ≠ w ∧ cP w ∈ S') (𝒬₁ : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix₁ : ∀ n, 𝒬₁.I n → Pl L × ℕ × Bool)
    (hgl₁ : GeneralLinearGlobalData 𝒬₁ J' ix₁)
    (hall₁ : ∀ n w k b, w ∉ S' → cP w ≠ w → (∀ a, w ≠ Λ.w n a) → k ≤ Rank.r → ∃ i, ix₁ n i = (w, k, b))
    (x : ℕ → Fin q → (OE E)ˣ) (Pk₁ : CochainPackage 𝒬₁ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (TwistedFamilyEquivariance.cTw q Rank.r x))
    (M : ProfiniteCoefficientModule (OE E) X.PG.Δ) (u : OE E) (ζ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₁.WeylInvariantLevelRing X.I n)) →+* Ql l)
    (ho : ((Pk₁.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₁.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ)) :
    ∃ (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool)
      (Pk₂ : CochainPackage 𝒬₂ X.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) X.η (DoubledPlacesFamily.c2 q Rank.r x))
      (ζ₂ : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₂.WeylInvariantLevelRing X.I n)) →+* Ql l),
      IsDbl Λ Λ₂ ∧ GeneralLinearGlobalData 𝒬₂ J' ix₂ ∧ 𝒬₂.Tame (AdelicGLBiSet L Rank.r) ∧
      (∀ n w k b, w ∉ S' → cP w ≠ w → (∀ a, w ≠ Λ₂.w n a) → k ≤ Rank.r → ∃ i, ix₂ n i = (w, k, b)) ∧
      (∀ n i, (ix₂ n i).1 ∉ S' ∧ cP (ix₂ n i).1 ≠ (ix₂ n i).1) ∧
      ((Pk₂.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (Pk₂.𝒟.th (.inl ()) u)).OccursInCohomology U (RingHom.ker ζ₂) ∧
      (∀ b', ∃ b, ζ₂ b' = ζ b) ∧
      (∀ o, ζ₂ (Pk₂.𝒟.al _ o) = ζ (Pk₁.𝒟.al _ o)) ∧
      (∀ a, ζ₂ (fun _ => MvPolynomial.X a) = ζ (fun _ => MvPolynomial.X a)) ∧
      (∀ (c : ℕ → OE E) (i₁ : ∀ n, 𝒬₁.I n) (i₂ : ∀ n, 𝒬₂.I n), (∀ n, ix₁ n (i₁ n) = ix₂ n (i₂ n)) →
        ζ₂ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₂.WeylInvariantLevelRing X.I n) (c n) * 𝒬₂.tW X.I n (MvPolynomial.X (i₂ n)))) =
          ζ (fun n => MvPolynomial.C (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) (c n) * 𝒬₁.tW X.I n (MvPolynomial.X (i₁ n))))) ∧
      (∀ (xl : ℕ → LaurentRingAtQ (OE E) q Rank.r) (r₁ : ∀ n, 𝒬₁.WeylInvariantLevelRing X.I n) (r₂ : ∀ n, 𝒬₂.WeylInvariantLevelRing X.I n),
        (∀ n, InvariantRing.val (𝒬₁.R X.I n) (NormFunctor.WQ q Rank.r) (r₁ n) = 𝒬₁.laurentToHecke X.I n (xl n)) →
        (∀ n, InvariantRing.val (𝒬₂.R X.I n) (NormFunctor.WQ (q + q) Rank.r) (r₂ n) = 𝒬₂.laurentToHecke X.I n (extendLaurent (xl n))) →
        ζ₂ (fun n => MvPolynomial.C (r₂ n)) = ζ (fun n => MvPolynomial.C (r₁ n))) ∧
      ∀ (i : Fin q) (k : ℕ) (j : ∀ n, 𝒬₁.I n) (y : ∀ n, 𝒬₂.WeylInvariantLevelRing X.I n), (∀ n, ix₁ n (j n) = (cP (Λ.w n i), k, true)) →
        (∀ n, 𝒬₂.IsElementarySymmetricInvariant X.I n (Fin.natAdd q i) k (y n)) →
        ζ₂ (fun n => MvPolynomial.C (y n)) = ζ (fun n => MvPolynomial.C (𝒬₁.tW X.I n (MvPolynomial.X (j n)))) := by
  obtain ⟨-, -, -, h4⟩ := hQgl.1 L Rank.r l q U Λ J' S' hg' (fun n => ⟨hinj n, hoffQ n⟩)
  obtain ⟨Λ₂, hd⟩ := h4 hQ
  obtain ⟨g1, g2, g3, -⟩ := hQgl.1 L Rank.r l (q + q) U Λ₂ J' S' hg'
    (fun n => ⟨DoubledPlacesFamily.dbl_inj hd hinj n, DoubledPlacesFamily.dbl_off hd S' hoffQ hcnj n⟩)
  obtain ⟨𝒬₂, e, hgl₂⟩ := g1 (fun n => S' ∪ Finset.univ.image (Λ₂.w n))
    (fun n => ⟨Finset.subset_union_left, fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have htame₂ := g2 𝒬₂ _ hgl₂
  letI := g3
  obtain ⟨Pk₂⟩ := (hpk₂ Λ₂ hd).2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬₂ (DoubledPlacesFamily.c2 q Rank.r x) hr htame₂
    (DoubledPlacesFamily.eqv_c2 q Rank.r x)
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := DiagonalOccurrence.span_eq hok.coefficientConditions ▸ hok.coefficientConditions.pm
  have hmem : ∀ n (j : 𝒬₂.I n), (e n j).1.1 ∉ S' ∧ ∀ a, (e n j).1.1 ≠ Λ₂.w n a := fun n j => by
    have hm := (e n j).1.2.1
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hm
    exact ⟨hm.1, fun a h => hm.2 a h.symm⟩
  have hops : ∀ n j, ∃ i, ix₁ n i = ((e n j).1.1, (e n j).2.1.val, (e n j).2.2) := fun n j =>
    hall₁ n _ _ _ (hmem n j).1 (e n j).1.2.2 (fun a h => (hmem n j).2 (Fin.castAdd q a) (h.trans (DoubledPlacesFamily.dbl_w hd n a).1.symm))
      (Nat.lt_succ_iff.mp (e n j).2.1.2)
  have hc : ∀ n i, cP (Λ.w n i) ∉ S' ∧ cP (cP (Λ.w n i)) ≠ cP (Λ.w n i) ∧ ∀ a, cP (Λ.w n i) ≠ Λ.w n a := fun n i =>
    ⟨(DoubledPlacesFamily.dbl_w hd n i).2 ▸ DoubledPlacesFamily.dbl_off hd S' hoffQ hcnj n (Fin.natAdd q i), by rw [UnitaryLift.conjPlace_conjPlace₆]; exact (hQ n i i).symm, hQ n i⟩
  have hQc : ∀ n i, (∀ k ≤ Rank.r, 0 < k → ∃ j, ix₁ n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix₁ n j = (cP (Λ.w n i), Rank.r, false) :=
    fun n i => ⟨fun k hk _ => hall₁ n _ k true (hc n i).1 (hc n i).2.1 (hc n i).2.2 hk,
      hall₁ n _ _ false (hc n i).1 (hc n i).2.1 (hc n i).2.2 le_rfl⟩
  obtain ⟨τ, τ', hD, hT, hLa, hQE⟩ := hInc L Rank.r l q q U Λ 𝒬₁ J' S' ix₁ (OE E) (OE E) _ _ X.I X.η _ Pk₁ X.PG X.Gl.jG hr hgl₁ hg'
    hatg' (fun a => Ideal.mem_span_singleton.mpr (hok.eta a)) hl Λ₂ 𝒬₂ (fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2))
    (DoubledPlacesFamily.c2 q Rank.r x) Pk₂ hd hgl₂ hpk.1 hops hQc (fun n i b a => DoubledPlacesFamily.c2_spec q Rank.r x n i b a)
  obtain ⟨ζ₂, ho₂, hrel, hsur⟩ := hOP hOR hSN (OE E) (GLq L Rank.r) _ _ (GLLines L Rank.r) U _ Pk₁.𝒟 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ Pk₂.𝒟
    τ τ' (Rank.r.factorial ^ q) M (.inl ()) u (Ql l) ζ (pow_pos (Nat.factorial_pos _) _) hD ho
  have hs : ∀ n (c : OE E), Cor τ τ' n (algebraMap (OE E) (𝒬₁.WeylInvariantLevelRing X.I n) c) (algebraMap (OE E) (𝒬₂.WeylInvariantLevelRing X.I n) c) := fun n c => by
    rw [← TwistedFamilyEquivariance.s_eq X.I Pk₁, ← TwistedFamilyEquivariance.s_eq X.I Pk₂]; exact hD.2.2.2.2 n c
  refine ⟨Λ₂, 𝒬₂, fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2), Pk₂, ζ₂, hd, hgl₂, htame₂, ?_, ?_, ho₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w k b hw hcw hQ2 hk
    have hw' : w ∉ S' ∪ Finset.univ.image (Λ₂.w n) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hw, fun a h => hQ2 a h.symm⟩
    refine ⟨(e n).symm ⟨⟨w, hw', hcw⟩, ⟨k, Nat.lt_succ_iff.mpr hk⟩, b⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
  · intro n i
    exact ⟨(hmem n i).1, (e n i).1.2.2⟩
  · intro b'
    obtain ⟨b, hb⟩ := hsur b'
    exact ⟨b, hrel b b' hb⟩
  · intro o
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ τ' _ _ fun n => hD.2.2.2.2 n o)
  · intro a
    exact hrel _ _ (OccurrenceTransport.relX τ τ' a)
  · intro c i₁ i₂ h
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ τ' _ _ fun n => OccurrenceTransport.cor_mul τ τ' n (hs n (c n)) (hT n (i₁ n) (i₂ n) (h n)))
  · intro xl r₁ r₂ h₁ h₂
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ τ' _ _ fun n => hLa n (xl n) (r₁ n) (r₂ n) (h₁ n) (h₂ n))
  · intro i k j y hj hy
    exact hrel _ _ (OccurrenceTransport.polyRel_const τ τ' _ _ fun n => hQE n i k (j n) (y n) (hj n) (hy n))
end LimitNonvanishingStepFour
end Classicality
end
end
