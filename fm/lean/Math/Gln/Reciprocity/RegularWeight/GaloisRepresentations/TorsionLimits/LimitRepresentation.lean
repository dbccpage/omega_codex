import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RefinedPointTransport
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitRepresentationStatements
open T
def indexCastTwoMul {L : Fld} [NumberField L] [IsCMField L] {N : ℕ} {S : Finset (Pl L)} (w : UnitaryTraceFormula.Ix (N + N) S) : UnitaryTraceFormula.Ix (2 * N) S := (w.1, w.2.cast (by omega))
def EmbeddingsAtBasePlace : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T fun δ => piE F.Lc (𝒢.em δ)
def UZeroEqOneAtPoint : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → F.yU Φ.pointOnThirdRing 0 = 1
def ExistsNearbyRefinedPoints : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → Φ.Out → IsSidonDirection (Z := Z) (o := o) M s →
  ∀ N : ℕ, ∀ᶠ k in atTop, ∃ (y : F.UnitaryPolynomialRing →+* Ql l) (r : (ℕ → G) → GL (Fin (Rank.r + Rank.r)) (Ql l)) (α : Fin (Rank.r + Rank.r) → Ql l),
    IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y ∧ (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) ∧
    IsInternalSequenceRep L U (fun n => (F.PlacesWithAuxiliary n : Set (Pl L))) r ∧ TrAt F.PlacesWithAuxiliary Set.univ (fun w => F.yT y fun n => indexCastTwoMul (L := L) (w n)) r ∧
    IsRefinedCrystallinePoint (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f
      (fun δ i => (fun δ (i : Fin (Rank.r + Rank.r)) => wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) (i.cast (two_mul _).symm) + i.val) δ i +
        M * l ^ k * (fun (_ : PadicHodge.Γ l) (i : Fin (Rank.r + Rank.r)) => s (i.cast (two_mul _).symm)) δ i) α (fun g => r fun _ => PadicHodge.res 𝒢.j g) ∧
    ∀ i ≤ Rank.r, (∏ j : Fin (Rank.r + Rank.r), if j.val < i then α j else 1) /
      ∏ δ ∈ 𝒢.T, piE F.Lc (𝒢.em δ) ^ ((M * l ^ k : ℕ) * PeriodModule.partialWeightSum (fun j : Fin (Rank.r + Rank.r) => s (j.cast (two_mul _).symm)) i) =
      normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (F.yU y) i / F.yU y 0
def LimitRepresentationExists : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → Φ.Out → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ (R : (ℕ → G) → GL (Fin (Rank.r + Rank.r)) (Ql l)) (ψ : G → (Ql l)ˣ) (A : Set (Pl L)) (S' : ℕ → Finset (Pl L)),
    (∀ γ, IsGaloisSequence L γ → (R γ).val = 𝒢.r₀ γ) ∧ IsInternalSequenceRep L U (fun n => (S' n : Set (Pl L))) R ∧ IsSemisimpleOnSequences L R ∧
    TrAt F.PlacesWithAuxiliary A (fun w => F.yT Φ.pointOnThirdRing fun n => indexCastTwoMul (L := L) (w n)) R ∧ AutomorphyLiftingStatement.IsHom (Gal L) ψ ∧ LocalLiftingRing.Sm (Gal L) ψ ∧
    (∀ e : ℕ, 0 < e → e ≤ (Rank.r + Rank.r + (Rank.r + Rank.r)) ^ 2 → ∃ g ∈ Gal L, ψ g ^ e ≠ 1) ∧
    ∀ (Y : Finset (Pl L)), ∀ g ∈ Gal L, ∀ K : Fld, FiniteDimensional ℚ K → ∃ w φ, w ∉ Y ∧ cP w ≠ w ∧ (ψ g ≠ 1 → w ∈ A) ∧
      FrAt w φ ∧ g⁻¹ * φ ∈ Gal K
def RefinedPointLimit : Prop := SeqLim → RefinedPointConjStable → (∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.T.ConjugatesConvergeOfTraces p) → EmbeddingsAtBasePlace → UZeroEqOneAtPoint → ExistsNearbyRefinedPoints → LimitRepresentationExists → LimitPointsOfSidonDirection
def A2EmbOf : Prop := EichlerShimuraIwahori.RDw → EmbeddingsAtBasePlace
def A2PtsOf : Prop := CuspFormRepAtSphericalPlace → GaloisUltralimitExists → Curve → UCusp → LimitCuspFormGaloisRep → (∀ (p : ℕ) [Fact p.Prime], LocPer p) → SidonMultisetUnique → EmbeddingsAtBasePlace → ExistsNearbyRefinedPoints
def LimitRepresentationOfRayClass : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → LimitRepresentationExists
end LimitRepresentationStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField Topology
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UltrametricSequenceLimit

theorem seqPick {Q : ℕ → ℕ → Prop} (h : ∀ N, ∀ᶠ k in atTop, Q N k) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, Q n (k n) := by
  choose a ha using fun N => eventually_atTop.1 (h N)
  exact ⟨fun n => max (a n) n, tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_id,
    fun n => ha n _ (le_max_left _ _)⟩

theorem tendPow {l : ℕ} [Fact l.Prime] {a : ℕ → Ql l} {b : Ql l} (h : ∀ n, ‖a n - b‖ ≤ ‖(l : Ql l)‖ ^ n) :
    Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) h (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) LocalLiftingRing.norm_l)

theorem le_one_of {l : ℕ} [Fact l.Prime] {x y : Ql l} (h : ‖x - y‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  simp only [sub_add_cancel] at this
  exact this.trans (max_le h hy)

theorem tendAff {l : ℕ} [Fact l.Prime] {c d a : Ql l} {u v : ℕ → Ql l} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 1)) : Tendsto (fun n => c * u n * d / v n) atTop (𝓝 (c * a * d)) := by
  have := (((tendsto_const_nhds (x := c)).mul hu).mul (tendsto_const_nhds (x := d))).div hv one_ne_zero
  rw [div_one] at this
  exact this

theorem refinedPointLimit_holds : LimitRepresentationStatements.RefinedPointLimit := by
  intro hSL hRC hPL hE hU0 hP hR _ l _ E L _ _ q U _ _ F Z hF hZ hb 𝒢 h𝒢 o Φ M s hΦ hO hD
  refine ⟨?_, hE l E L q U F Z hF hZ hb 𝒢 h𝒢⟩
  obtain ⟨R, ψ, A, S', hR0, hRS, hRSS, hRT, hψ1, hψ2, hψ3, hψ4⟩ := hR l E L q U F Z hF hZ hb 𝒢 h𝒢 o Φ M s hΦ hO hD
  obtain ⟨k, hk, hkP⟩ := seqPick (hP l E L q U F Z hF hZ hb 𝒢 h𝒢 o Φ M s hΦ hO hD)
  choose y r α hy using hkP
  obtain ⟨X, hX⟩ := hSL WeightedShifting.traceEqOfEqOffCharacterKernel_holds WeightedShifting.taylorZ_holds L l U F.PlacesWithAuxiliary S' (Rank.r + Rank.r) ψ r
    (fun n w => F.yT (y n) fun m => LimitRepresentationStatements.indexCastTwoMul (L := L) (w m)) R (fun w => F.yT Φ.pointOnThirdRing fun m => LimitRepresentationStatements.indexCastTwoMul (L := L) (w m)) A
    (hPL l) hF.cof (by have := Rank.pos; omega) hψ1 hψ2 hψ3 hψ4 (fun n => ⟨(hy n).2.2.1, (hy n).2.2.2.1⟩) hRS hRSS hRT
    (fun n w => (hy n).2.1 _)
  have hres : ∀ g ∈ PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P, PadicHodge.res 𝒢.j g ∈ Gal L := fun g hg => hg.2
  have hRi : ∀ γ : ℕ → G, (∀ m, γ m ∈ Gal L) → ∀ a b, ‖(R γ).val a b‖ ≤ 1 := by
    obtain ⟨E', _, hE'⟩ := hRS.fin
    exact fun γ hγ a b => (LocalLiftingRing.mem_coefficientRing_iff.1 (hE' γ hγ a b)).2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hX 1 one_pos)
  have hU0' : F.yU Φ.pointOnThirdRing 0 = 1 := hU0 l E L q U F Z hF hZ hb 𝒢 h𝒢 o Φ hΦ
  have hyU : ∀ j, Tendsto (fun n => F.yU (y n) j) atTop (𝓝 (F.yU Φ.pointOnThirdRing j)) := by
    intro j
    unfold UnitaryHeckeFrame.yU
    split_ifs
    · exact tendPow fun n => (hy n).2.1 _
    · exact tendsto_const_nhds
  have hsh := tendsto_add_atTop_nat n₀
  refine ⟨fun n g => X (n + n₀) * r (n + n₀) (fun _ => PadicHodge.res 𝒢.j g) * (X (n + n₀))⁻¹, fun n => k (n + n₀),
    fun n => α (n + n₀), hk.comp hsh, ?_, ?_, ?_⟩
  · intro n
    refine hRC _ _ _ _ _ _ _ _ (hy (n + n₀)).2.2.2.2.1 ?_
    intro g hg a b
    exact le_one_of (hn₀ (n + n₀) (by omega) _ (fun _ => hres g hg) a b) (hRi _ (fun _ => hres g hg) a b)
  · intro ε hε
    filter_upwards [hsh.eventually (hX ε hε)] with n hn g hg a b
    have e := congrFun (congrFun (hR0 _ (fun _ => hres g hg)) a) b
    rw [← e]
    exact hn _ (fun _ => hres g hg) a b
  · intro i hi
    refine Tendsto.congr (fun n => ((hy (n + n₀)).2.2.2.2.2 i hi).symm) ?_
    have h0 : Tendsto (fun n => F.yU (y (n + n₀)) 0) atTop (𝓝 1) := by rw [← hU0']; exact (hyU 0).comp hsh
    unfold normalisedUpEigenvalue
    exact tendAff ((hyU i).comp hsh) h0
end UltrametricSequenceLimit
end Classicality
end
end
section

noncomputable section
namespace Classicality
open T LimitRepresentationStatements
theorem a2LimOf_holds (hM : CuspFormRepAtSphericalPlace) (hU : GaloisUltralimitExists) (hD : EichlerShimuraIwahori.RDw) (hE : A2EmbOf) (h0 : UZeroEqOneAtPoint) (hP : A2PtsOf) (hR : LimitRepresentationOfRayClass) :
    A2LimOf := by
  intro hC hUC hG hL hS hSL hRC hPE hRF
  exact UltrametricSequenceLimit.refinedPointLimit_holds hSL hRC (fun p _ => (hL p).2) (hE hD) h0 (hP hM hU hC hUC hG (fun p _ => (hL p).1) hS (hE hD)) (hR hPE hRF)
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RefinedPointStatements
open T
def ApZ : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) Φ.pointOnThirdRing ∧ Φ.pointOnThirdRing (Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.X 0)) = 0 ∧
    ∀ i, F.yU Φ.pointOnThirdRing i ≠ 0
def PlacesOverPrimeInLevel : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  (∀ n, UnitaryTraceFormula.ovP L l ⊆ (F.PlacesWithAuxiliary n : Set (Pl L))) ∧ F.pv F.v₀ ∈ UnitaryTraceFormula.ovP L l
def ApVal : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ N₁ : ℕ, ∀ᶠ k in atTop, ∀ y : F.UnitaryPolynomialRing →+* Ql l, (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N₁) →
    let μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ := fun e i => wtU F.Lc.pl o Z.β Rank.r e i + l ^ k * wtU F.Lc.pl o Z.η 0 e i
    let u := normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ (F.yU y)
    Function.Injective (fun i : Fin (2 * Rank.r) => u (i.val + 1) / u i.val) ∧
    ∀ n : Fin (2 * Rank.r) → ℕ, ∑ i, n i = 2 * Rank.r → ∏ i : Fin (2 * Rank.r), (u (i.val + 1) / u i.val) ^ n i = ∏ i : Fin (2 * Rank.r), u (i.val + 1) / u i.val → n = 1
def A2PtsOf' : Prop := CuspFormRepAtSphericalPlace → GaloisUltralimitExists → Curve → UCusp → LimitCuspFormGaloisRep → (∀ (p : ℕ) [Fact p.Prime], LocPer p) → SidonMultisetUnique → LimitRepresentationStatements.EmbeddingsAtBasePlace →
  LimitRepresentationStatements.ExistsNearbyRefinedPoints
end RefinedPointStatements
end Classicality
end
end
section

open Filter
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql)
open scoped Classical
open IwahoriModel (Rank)

noncomputable section
namespace Classicality
namespace RefinedPointProduct
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Lc : LocalDataAtPrime l (OE E) E}

theorem partialWeightSum_zero {N : ℕ} (w : Fin N → ℤ) : PeriodModule.partialWeightSum w 0 = 0 := by simp [PeriodModule.partialWeightSum]

theorem sw_add_mul {N : ℕ} (a : Fin N → ℤ) (c : ℤ) (b : Fin N → ℤ) (i : ℕ) :
    PeriodModule.partialWeightSum (fun x => a x + c * b x) i = PeriodModule.partialWeightSum a i + c * PeriodModule.partialWeightSum b i := by
  unfold PeriodModule.partialWeightSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem normalisedUpEigenvalue_ne_zero (v₀ : Lc.V) (q : ℕ) {N : ℕ} (μ : Lc.Emb → Fin N → ℤ) (u : ℕ → Ql l) (j : ℕ) (hq : (q : Ql l) ≠ 0)
    (hu : u j ≠ 0) (hpi : ∀ e, Lc.pl e = v₀ → piE Lc e ≠ 0) : normalisedUpEigenvalue v₀ q μ u j ≠ 0 := by
  unfold normalisedUpEigenvalue
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) hu) (Finset.prod_ne_zero_iff.2 fun e he => zpow_ne_zero _ (hpi e ?_))
  simpa using he

theorem prdA_zero_eq_apply_zero (v₀ : Lc.V) (q : ℕ) {N : ℕ} (μ : Lc.Emb → Fin N → ℤ) (u : ℕ → Ql l) : normalisedUpEigenvalue v₀ q μ u 0 = u 0 := by
  simp [normalisedUpEigenvalue, partialWeightSum_zero]

theorem prod_T {T : Finset (PadicHodge.Γ l)} {em : PadicHodge.Γ l → Lc.Emb} {v₀ : Lc.V} (hb : Set.BijOn em T {e | Lc.pl e = v₀})
    (g : Lc.Emb → Ql l) : ∏ δ ∈ T, g (em δ) = ∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), g e := by
  rw [← Finset.prod_image (fun x hx y hy h => hb.injOn hx hy h)]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨δ, hδ, rfl⟩; exact hb.mapsTo hδ
  · intro he; obtain ⟨δ, hδ, h⟩ := hb.surjOn he; exact ⟨δ, hδ, h⟩

theorem prod_main (v₀ : Lc.V) (q : ℕ) {N : ℕ} (β η : Lc.Emb → Fin N → ℤ) (c : ℤ) (s : Fin N → ℤ) (Mk : ℕ)
    (u : ℕ → Ql l) {T : Finset (PadicHodge.Γ l)} {em : PadicHodge.Γ l → Lc.Emb} (hb : Set.BijOn em T {e | Lc.pl e = v₀})
    (hη : ∀ e, Lc.pl e = v₀ → ∀ x, c * η e x = Mk * s x) (hpi : ∀ e, Lc.pl e = v₀ → piE Lc e ≠ 0)
    (hq : (q : Ql l) ≠ 0) (hu : ∀ j, u j ≠ 0) {i : ℕ} (hi : i ≤ N) :
    (∏ j : Fin N, if j.val < i then normalisedUpEigenvalue v₀ q (fun e x => β e x + c * η e x) u (j.val + 1) /
        normalisedUpEigenvalue v₀ q (fun e x => β e x + c * η e x) u j.val else 1) /
      ∏ δ ∈ T, piE Lc (em δ) ^ ((Mk : ℤ) * PeriodModule.partialWeightSum s i) = normalisedUpEigenvalue v₀ q β u i / u 0 := by
  rw [RankTransportTelescoping.prod_ite_div_telescope _ hi fun j _ => normalisedUpEigenvalue_ne_zero v₀ q _ u j hq (hu j) hpi, prdA_zero_eq_apply_zero,
    prod_T hb (fun e => piE Lc e ^ ((Mk : ℤ) * PeriodModule.partialWeightSum s i))]
  have hP : (∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e ^ ((Mk : ℤ) * PeriodModule.partialWeightSum s i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun e he => zpow_ne_zero _ (hpi e (by simpa using he))
  have h3 : normalisedUpEigenvalue v₀ q (fun e x => β e x + c * η e x) u i =
      normalisedUpEigenvalue v₀ q β u i * ∏ e ∈ Finset.univ.filter (Lc.pl · = v₀), piE Lc e ^ ((Mk : ℤ) * PeriodModule.partialWeightSum s i) := by
    unfold normalisedUpEigenvalue
    conv_rhs => rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    have he' : Lc.pl e = v₀ := by simpa using he
    have : (fun x => β e x + c * η e x) = fun x => β e x + (Mk : ℤ) * s x := funext fun x => by rw [hη e he' x]
    show piE Lc e ^ PeriodModule.partialWeightSum (fun x => β e x + c * η e x) i = _
    rw [this, sw_add_mul, zpow_add₀ (hpi e he')]
  rw [h3]
  have h0 := hu 0
  field_simp
theorem prod_main' (v₀ : Lc.V) (q : ℕ) {N : ℕ} (β η : Lc.Emb → Fin N → ℤ) (c : ℤ) (s : Fin N → ℤ) (Mk : ℕ)
    (u : ℕ → Ql l) {T : Finset (PadicHodge.Γ l)} {em : PadicHodge.Γ l → Lc.Emb} (hb : Set.BijOn em T {e | Lc.pl e = v₀})
    (hη : ∀ e, Lc.pl e = v₀ → ∀ x, c * η e x = Mk * s x) (hpi : ∀ e, Lc.pl e = v₀ → piE Lc e ≠ 0)
    (hq : (q : Ql l) ≠ 0) (hu : ∀ j, u j ≠ 0) {a : ℕ} (h : a = N) {i : ℕ} (hi : i ≤ N) :
    (∏ j : Fin a, if j.val < i then normalisedUpEigenvalue v₀ q (fun e x => β e x + c * η e x) u ((j.cast h).val + 1) /
        normalisedUpEigenvalue v₀ q (fun e x => β e x + c * η e x) u (j.cast h).val else 1) /
      ∏ δ ∈ T, piE Lc (em δ) ^ ((Mk : ℤ) * PeriodModule.partialWeightSum (fun j : Fin a => s (j.cast h)) i) = normalisedUpEigenvalue v₀ q β u i / u 0 := by
  subst h
  exact prod_main v₀ q β η c s Mk u hb hη hpi hq hu hi

theorem yU_ne_zero_of_norm_sub_le [Rank] {E : Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [NumberField.IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    (F : UnitaryHeckeFrame l E L q U) (y z : F.UnitaryPolynomialRing →+* Ql l) (n : ℕ)
    (hN : ∀ x ∈ (Finset.range (2 * Rank.r + 1)).image (F.yU z), ‖(l : Ql l)‖ ^ n < ‖x‖)
    (hc : ∀ t, ‖y t - z t‖ ≤ ‖(l : Ql l)‖ ^ n) (i : ℕ) : F.yU y i ≠ 0 := by
  by_cases h : i < 2 * Rank.r + 1
  · have h1 := hN _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩)
    have h2 := hc (fun _ => MvPolynomial.X (Sum.inr ⟨i, h⟩))
    rw [UnitaryHeckeFrame.yU, dif_pos h] at h1 ⊢
    intro h0
    rw [h0, zero_sub, norm_neg] at h2
    linarith
  · rw [UnitaryHeckeFrame.yU, dif_neg h]; exact one_ne_zero
end RefinedPointProduct
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RefinedPointGaloisRank
open T
theorem galU_of_pos_rank (hM : CuspFormRepAtSphericalPlace) (hU : GaloisUltralimitExists) (hG : LimitCuspFormGaloisRep) {L : Fld} [NumberField L] [IsCMField L] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (U : Ultrafilter ℕ) (S : ℕ → Finset (Pl L)) (v : Pl L) (V : UnitarySimilitudeShimura.Over L v) (j : Qb →+* Ql p) (f : ℕ)
    (hc : (U : Filter ℕ) ≤ cofinite) (hov : ∀ n, UnitaryTraceFormula.ovP L p ⊆ S n) (hv : v ∈ UnitaryTraceFormula.ovP L p) (hi : PadicHodge.Ind j V.P)
    (hq : UnitarySimilitudeShimura.qw v = p ^ f) {N : ℕ} (hN : 0 < N) (wt : (L →+* ℂ) → Fin N → ℤ) (κ : Ql p)
    (y : (∀ k, UnitaryTraceFormula.Ix N (S k)) → Ql p) (a : ℕ → Ql p) (hw : ∀ τ, Antitone (wt τ)) (hC : CuspLim ι U S v wt κ y a) :
    ∃ r : (ℕ → G) → GL (Fin N) (Ql p), IsInternalSequenceRep L U (fun k => S k) r ∧ TrAt S Set.univ y r ∧
      IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j L V.P) (fun g => r fun _ => PadicHodge.res j g) ∧
      IsRelationLimit (PadicHodge.localGaloisComap j L V.P) (fun g => r fun _ => PadicHodge.res j g) a (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨r, h1, -, h3, h4, h5⟩ := hG hM hU L p ι U S v V j f hc hov hv hi hq n wt κ y a hw hC
  exact ⟨r, h1, h3, h4, h5⟩

end RefinedPointGaloisRank
set_option maxHeartbeats 1000000 in
theorem a2PtsOf'_holds : RefinedPointStatements.ApZ → RefinedPointStatements.PlacesOverPrimeInLevel → RefinedPointStatements.ApVal → RefinedPointStatements.A2PtsOf' := by
  intro hZp hOv hVal hMem hUL hCur hUC hGal hLoc hSid hEmb _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ
    hOut hDir N
  have hl : l.Prime := Fact.out
  obtain ⟨N₀, k₀, hU⟩ := hUC l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hDir
  obtain ⟨N₁, hV⟩ := hVal l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ M s hΦ hDir
  obtain ⟨hzI, hzs, hzU⟩ := hZp l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨hovS, hv0⟩ := hOv l E L q U F Z hF hZ hB 𝒢 h𝒢
  have hED := hEmb l E L q U F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨hInd, hqw, hEM⟩ := h𝒢.loc
  obtain ⟨hfin, 𝔮, h𝔮, h𝔮z, h𝔮s, h𝔮f, hev⟩ := hOut
  obtain ⟨N₂, hN₂⟩ := PointKernelMembership.ex_small ((Finset.range (2 * Rank.r + 1)).image (F.yU Φ.pointOnThirdRing)) fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hzU i
  have hcur := hCur l E 2 F.UnitaryPolynomialRing (Φ.𝒳t.al (IxU Rank.r)) (MvPowerSeries.X 0) 𝔮 Φ.pointOnThirdRing hF.fd h𝔮 h𝔮f hzI h𝔮z hzs h𝔮s
    (max (max N N₀) (max N₁ N₂))
  have hw := PointKernelMembership.weights_eventually_regular hSid s hDir.2.2.1 hDir.2.2.2.1
    (𝒢.T.image fun δ => fun i : Fin (2 * Rank.r) => wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) i + (i.val : ℤ))
  have hMk : Tendsto (fun k => M * l ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ hDir.1) (tendsto_pow_atTop_atTop_of_one_lt hl.one_lt)
  filter_upwards [hcur, eventually_ge_atTop (max k₀ 1), hev, hV, hMk.eventually hw] with k hcy hk hevk hVk hwk
  obtain ⟨y, hyI, hyq, hys, hyc⟩ := hcy
  have hle : ∀ n ≤ max (max N N₀) (max N₁ N₂), ∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ n := fun n hn t =>
    (hyc t).trans (pow_le_pow_of_le_one (norm_nonneg _) LocalLiftingRing.norm_l.le hn)
  have hyU := RefinedPointProduct.yU_ne_zero_of_norm_sub_le F y Φ.pointOnThirdRing N₂ hN₂ (hle N₂ (le_max_of_le_right (le_max_right _ _)))
  have hk0 : k₀ ≤ k := le_of_max_le_left hk
  have hk1 : 0 < k := le_of_max_le_right hk
  have hl0 := PointKernelMembership.l_cyclotomicLogKernel y
  have hsk := PointKernelMembership.ker_sk (Φ.𝒳t.al (IxU Rank.r)) y (MvPowerSeries.X 0) k hys
  have hA := hfin k hk1
  have hB := hevk (RingHom.ker y) (RingHom.ker_isPrime y) hyq hl0 hsk
  have hC := hU k hk0 y hyI (hle N₀ (le_max_of_le_left (le_max_right _ _)))
  have hD := hC hA (by with_reducible_and_instances exact hB)
  obtain ⟨wt, κ, a, hκ, hanti, hht, hpoly, hcusp⟩ := hD
  obtain ⟨r, hSG, hTr, hRep, hRel⟩ := RefinedPointGaloisRank.galU_of_pos_rank hMem hUL hGal 𝒢.ι U F.PlacesWithAuxiliary (F.pv F.v₀) 𝒢.V₀ 𝒢.j 𝒢.f hF.cof hovS hv0 hInd hqw
    (N := 2 * Rank.r) (by have := Rank.pos; omega) wt κ (F.yT y) a hanti hcusp
  have key : ∀ δ (i : Fin (2 * Rank.r)), htW 𝒢.ι wt 𝒢.j δ i =
      (wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) i + (i.val : ℤ)) + ((M * l ^ k : ℕ) : ℤ) * s i := by
    intro δ i
    rw [hht δ i]
    have h1 := hDir.2.1 (𝒢.em δ) (hEM.pl δ)
    simp only [h1]
    push_cast; ring
  have hWok : ∀ δ, StrictMono (htW 𝒢.ι wt 𝒢.j δ) ∧ ∀ n : Fin (2 * Rank.r) → ℕ, ∑ i, n i = 2 * Rank.r →
      ∑ i, (n i : ℤ) * htW 𝒢.ι wt 𝒢.j δ i = ∑ i, htW 𝒢.ι wt 𝒢.j δ i → n = 1 := by
    intro δ
    obtain ⟨δ', ⟨hδ', hsk'⟩, -⟩ := hED.rep δ
    rw [PointKernelMembership.htW_eq_of_sameK 𝒢.ι wt 𝒢.j 𝒢.V₀.P hsk', show htW 𝒢.ι wt 𝒢.j δ' = _ from funext (key δ')]
    exact hwk _ (Finset.mem_image_of_mem _ hδ')
  obtain ⟨hinj, hsid⟩ := hVk y (hle N₁ (le_max_of_le_right (le_max_left _ _)))
  have hRef := hLoc l (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f (2 * Rank.r) _ (htW 𝒢.ι wt 𝒢.j) κ a _ hED.op hED.rd hRep hκ
    (PointKernelMembership.cusp_a hcusp) (fun δ δ' h => PointKernelMembership.htW_eq_of_sameK 𝒢.ι wt 𝒢.j 𝒢.V₀.P h) hWok hpoly hinj hsid hRel
  have h2 : Rank.r + Rank.r = 2 * Rank.r := (two_mul _).symm
  have hR2 := RankTransportTelescoping.refPt_tr h2 hRef
  have hWe : (fun δ (i : Fin (Rank.r + Rank.r)) => htW 𝒢.ι wt 𝒢.j δ (i.cast h2)) = fun δ i =>
      (wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) (i.cast h2) + (i.val : ℤ)) + (M : ℤ) * (l : ℤ) ^ k * s (i.cast h2) := by
    funext δ i
    rw [key]
    simp only [Fin.val_cast]
    push_cast; ring
  rw [hWe] at hR2
  have hη : ∀ e, F.Lc.pl e = F.v₀ → ∀ x, (l : ℤ) ^ k * wtU F.Lc.pl o Z.η 0 e x = ((M * l ^ k : ℕ) : ℤ) * s x := by
    intro e he x
    rw [hDir.2.1 e he]
    push_cast; ring
  have hpi : ∀ e, F.Lc.pl e = F.v₀ → piE F.Lc e ≠ 0 := by
    intro e he h0
    obtain ⟨δ, hδ, rfl⟩ := hEM.bij.surjOn he
    have h1 := hED.abs δ hδ
    beta_reduce at h1
    rw [h0, norm_zero, zero_pow (Finset.card_ne_zero_of_mem hδ)] at h1
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hl.ne_zero)) h1.symm
  have hq : ((l ^ 𝒢.f : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hl.ne_zero)
  refine ⟨y, fun γ => RankTransportTelescoping.trG h2 (r γ), _, hyI, hle N (le_max_of_le_left (le_max_left _ _)),
    RankTransportTelescoping.seqG_transport h2 hSG, RankTransportTelescoping.trAt_tr h2 hTr, hR2, ?_⟩
  intro i hi
  exact RefinedPointProduct.prod_main' F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0) ((l : ℤ) ^ k) s (M * l ^ k)
    (F.yU y) hEM.bij hη hpi hq hyU h2 (by omega)
end Classicality

end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointReducibility
open T
def cA {l : ℕ} [Fact l.Prime] (c : ℕ) (E₀ : Fld) (L : Fld) [NumberField L] [IsCMField L] : Set (Pl L) :=
  {w | UnitarySimilitudeShimura.SplitE E₀ w ∧ ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1}
def LimitRepInternalSemisimple : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  ∃ (R : (ℕ → G) → GL (Fin (Rank.r + Rank.r)) (Ql l)) (S' : ℕ → Finset (Pl L)),
    (∀ γ, IsGaloisSequence L γ → (R γ).val = 𝒢.r₀ γ) ∧ IsInternalSequenceRep L U (fun n => (S' n : Set (Pl L))) R ∧ IsSemisimpleOnSequences L R
def LimitRepFrobeniusTraces : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → Φ.Out →
  ∀ (w : ∀ n, UnitaryTraceFormula.Ix (Rank.r + Rank.r) (F.PlacesWithAuxiliary n)) (φ : ℕ → G),
    (∀ n, (w n).2.val = 1 ∧ (w n).1.1 ∈ cA (l := l) 𝒢.c 𝒢.E₀ L ∧ FrAt (w n).1.1 (φ n)) →
    (𝒢.r₀ fun n => (φ n)⁻¹).trace = F.yT Φ.pointOnThirdRing fun n => LimitRepresentationStatements.indexCastTwoMul (L := L) (w n)
def ComparisonCharacterExists : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ ψ : G → (Ql l)ˣ, AutomorphyLiftingStatement.IsHom (Gal L) ψ ∧ LocalLiftingRing.Sm (Gal L) ψ ∧
    (∀ e : ℕ, 0 < e → e ≤ (Rank.r + Rank.r + (Rank.r + Rank.r)) ^ 2 → ∃ g ∈ Gal L, ψ g ^ e ≠ 1) ∧
    ∀ (Y : Finset (Pl L)), ∀ g ∈ Gal L, ∀ K : Fld, FiniteDimensional ℚ K → ∃ w φ, w ∉ Y ∧ cP w ≠ w ∧
      (ψ g ≠ 1 → w ∈ cA (l := l) 𝒢.c 𝒢.E₀ L) ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal K
def LimitRepSemisimpleOfRayClass : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → LimitRepInternalSemisimple
def ComparisonCharacterOfRayClass : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → ComparisonCharacterExists
end PointReducibility
end Classicality
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open IwahoriModel (Rank)

namespace Classicality
namespace LimitRepresentationAssembly
open T PointReducibility
theorem isGaloisSequence_frobenius_inv {L : Fld} [NumberField L] [IsCMField L] {w : ℕ → AdelicSymplecticBasics.Pl L} {φ : ℕ → G} (h : ∀ n, FrAt (w n) (φ n)) :
    IsGaloisSequence L fun n => (φ n)⁻¹ := fun n => by
  obtain ⟨P, -, hP⟩ := h n
  exact (Gal L).inv_mem hP.1
theorem limitRepresentationOfRayClass_of_parts (hR : LimitRepSemisimpleOfRayClass) (hT : LimitRepFrobeniusTraces) (hP : ComparisonCharacterOfRayClass) : LimitRepresentationStatements.LimitRepresentationOfRayClass := by
  intro hPr hRay _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hOk o Φ M s hΦ hOut hD
  obtain ⟨R, S', hRv, hSG, hSS⟩ := hR hPr hRay l E L q U F Z hF hZ hB 𝒢 hOk
  obtain ⟨ψ, h1, h2, h3, h4⟩ := hP hPr hRay l E L q U F Z hF hZ hB 𝒢 hOk
  refine ⟨R, ψ, cA (l := l) 𝒢.c 𝒢.E₀ L, S', hRv, hSG, hSS, ?_, h1, h2, h3, h4⟩
  intro w φ hw
  rw [hRv _ (isGaloisSequence_frobenius_inv fun n => (hw n).2.2)]
  exact hT l E L q U F Z hF hZ hB 𝒢 hOk o Φ hΦ hOut w φ hw
end LimitRepresentationAssembly
end Classicality
end
