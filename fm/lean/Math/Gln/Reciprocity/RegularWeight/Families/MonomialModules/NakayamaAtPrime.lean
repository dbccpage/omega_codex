import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.ExactSequence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

noncomputable section
namespace Classicality
namespace NakayamaAtPrime

open ChangeOfWeight

theorem lgP_eq_zero_nakayama {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (θ : T) (hθ : θ ∈ P)
    {X : Type} [AddCommGroup X] [Module T X] [Module.Finite T X]
    (h : ∀ x : X, ∃ r, r ∉ P ∧ ∃ x', θ • x' = r • x) : lgP P X = 0 := by
  unfold lgP
  have hle : (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl X)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime P) • ⊤ := by
    intro v _
    induction v using LocalizedModule.induction_on with
    | h x s =>
      obtain ⟨r, hr, x', hx⟩ := h x
      have e : LocalizedModule.mk x s =
          algebraMap T (Localization.AtPrime P) θ • LocalizedModule.mk x' (⟨r, hr⟩ * s) := by
        rw [algebraMap_smul, LocalizedModule.smul'_mk, hx]
        exact (LocalizedModule.mk_cancel_common_left ⟨r, hr⟩ s x).symm
      rw [e]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P θ).2 hθ
  have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top hle
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have : Subsingleton (LocalizedModule P.primeCompl X) :=
    ⟨fun a b => by
      have ha : a ∈ (⊤ : Submodule (Localization.AtPrime P) _) := Submodule.mem_top
      have hb' : b ∈ (⊤ : Submodule (Localization.AtPrime P) _) := Submodule.mem_top
      rw [hb, Submodule.mem_bot] at ha hb'
      rw [ha, hb']⟩
  exact Module.length_eq_zero

theorem keyP {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (θ : T) (hθ : θ ∈ P)
    {X Y : Type} [AddCommGroup X] [Module T X] [Module.Finite T X] [AddCommGroup Y] [Module T Y]
    (b : X →ₗ[T] Y) (hex : ∀ x, b x = 0 → ∃ x', θ • x' = x) (hY : lgP P Y = 0) : lgP P X = 0 := by
  refine lgP_eq_zero_nakayama P θ hθ fun x => ?_
  obtain ⟨r, hr, hrx⟩ := (CoefficientFunctorAuxiliary.localLength_eq_zero_iff_exists_smul_eq_zero P Y).1 hY (b x)
  obtain ⟨x', hx'⟩ := hex (r • x) (by rw [map_smul]; exact hrx)
  exact ⟨r, hr, x', hx'⟩

theorem locEx {R : Type} [CommRing R] (S : Submonoid R) {X Y : Type} [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] (b : X →ₗ[R] Y) (c : R) (hex : ∀ x, b x = 0 → ∃ x', c • x' = x)
    (v : LocalizedModule S X) (hv : ConeExactSequence.localizedLinearMap S b v = 0) :
    ∃ v', algebraMap R (Localization S) c • v' = v := by
  induction v using LocalizedModule.induction_on with
  | h x s =>
    rw [ConeExactSequence.localizedLinearMap_apply] at hv
    have hv2 : LocalizedModule.mk (b x) s = 0 := by
      rw [← hv, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk']
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hv2
    obtain ⟨w, hw⟩ := hv2
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hw
    obtain ⟨x', hx'⟩ := hex ((w : R) • x) (by rw [map_smul]; exact hw)
    refine ⟨LocalizedModule.mk x' (w * s), ?_⟩
    rw [algebraMap_smul, LocalizedModule.smul'_mk, hx']
    exact LocalizedModule.mk_cancel_common_left w s x

end NakayamaAtPrime
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def ConeNz : Prop := ∀ (A : Type) [CommRing A] (Δ Tp : Type) [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] (𝔇 : PatchedFunctor A Δ Tp U)
  (t : Tp) (u : A) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ) (z : 𝔇.Tr p →+* Ql p) [(RingHom.ker z).IsPrime],
  IsNoetherianRing A → (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦₀.K j M)) → IsAnchoredToPlainComplexes 𝔇 p 𝒦₀ → IsAnchoredToCones 𝔇 t u p 𝒦 → z (𝔇.utT p t) = z (𝔇.alg p u) → ¬ 𝒦₀.Van (RingHom.ker z) M → ¬ 𝒦.Van (RingHom.ker z) M
def GaloisDatumTransport : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) ix (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)]
  [IsLocalRing (PS E' 0)] (O₁ : Subring E) (O₂' : Subring E') (LB : LocalDataAtP O₁) (LB' : LocalDataAtP O₂') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇') (f : PS E hA →+* PS E' 0)
  (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f) (z : 𝔇.Tr l →+* Ql l) (z' : 𝔇'.Tr l →+* Ql l) (Φ : GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l))
  (Θ : ThD l L Rank.r) (N₀ : ℕ), z'.comp c.ρT = z → (∀ t, z' (𝔇'.utT l (c.cD t)) = z (𝔇.utT l t)) →
  IsGaloisPoint W z Φ ρ S ix Θ N₀ → IsGaloisPoint W' z' Φ ρ S ix Θ N₀
def EndTr : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)]
  [IsLocalRing (PS E' 0)] (O₁ : Subring E) (O₂' : Subring E') (LB : LocalDataAtP O₁) (LB' : LocalDataAtP O₂') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇') (f : PS E hA →+* PS E' 0)
  (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f) (z : 𝔇.Tr l →+* Ql l) (z' : 𝔇'.Tr l →+* Ql l) (Φ : GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l))
  (lam w : LB.Emb → Fin LB.m → ℤ) (lam' w' : LB'.Emb → Fin LB'.m → ℤ),
  z'.comp c.ρT = z → (∀ t, z' (𝔇'.utT l (c.cD t)) = z (𝔇.utT l t)) → (∀ e (i : Fin LB'.m), lam' (c.eE e) i = lam e (Fin.cast c.hm i)) →
  (∀ e (i : Fin LB'.m), w' (c.eE e) i = w e (Fin.cast c.hm i)) → EndC W' z' Φ ρ lam' w' → EndC W z Φ ρ lam w
def LowTr : Prop := ∀ {E₁ E₂ : Type} (m m' : ℕ) (h : m' = m) (eE : E₁ ≃ E₂) (lam w : E₁ → Fin m → ℤ) (lam' w' : E₂ → Fin m' → ℤ),
  (∀ e (i : Fin m'), lam' (eE e) i = lam e (Fin.cast h i)) → (∀ e (i : Fin m'), w' (eE e) i = w e (Fin.cast h i)) → IsDominatedWeight lam' w' → IsDominatedWeight lam w
def GaloisLimitPointImplication : Prop := ReciprocityAssembly.A.CmpEx → ReciprocityAssembly.A.ConcretePointBaseChange → ConeNz → ChangeOfWeight.T.AnchoredFiniteSlopeDeltaFunctor → ChangeOfWeight.T.StdFull → ChangeOfWeight.T.GenVan → PhiModuleTheory.O.BadEx → LimitPointConclusion → GaloisDatumTransport → EndTr → LowTr →
  CEx → PackageExists → PackageOfSlowGrowth → ChangeOfWeight.T.PlainA2
end T
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace ModuleFiniteOfUnitPrime

open ChangeOfWeight

theorem finOf {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (p : ℕ) (hp : IsUnit ((p : ℕ) : T))
    (K : Type) [AddCommGroup K] [Module T K] (h : IsFiniteAfterInvertingP α p K) : Module.Finite T K := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
  obtain ⟨N, c, hx⟩ := hs x
  have hm : (((p : ℕ) : T) ^ N) • x ∈ Submodule.span T (s : Set K) := by
    rw [hx]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy)
  obtain ⟨w, hw⟩ := hp.pow N
  rw [← hw] at hm
  have h2 := Submodule.smul_mem _ ((w⁻¹ : Tˣ) : T) hm
  rwa [smul_smul, Units.inv_mul, one_smul] at h2

end ModuleFiniteOfUnitPrime

open ChangeOfWeight

theorem coneNz_holds : T.ConeNz := by
  intro A _ Δ Tp _ _ U p _ 𝔇 t u 𝒦₀ 𝒦 M z _ hA hF hA0 hA1 hz hnv hv
  apply hnv
  intro j
  obtain ⟨α, β, -, hex⟩ := ConeExactSequence.coneEx 𝔇 t u M
  obtain ⟨e0⟩ := hA0 M j
  obtain ⟨e1⟩ := hA1 M (j + 1)
  have hpu : IsUnit ((p : ℕ) : 𝔇.Tr p) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr p) ((p : ℕ) : ∀ n, 𝔇.H n)
    rwa [map_natCast] at h1
  have : Module.Finite (𝔇.Tr p) (𝒦₀.K j M) := ModuleFiniteOfUnitPrime.finOf (𝔇.alg p) p hpu _ (hF j)
  obtain ⟨c, hcdef⟩ : ∃ c : ∀ n, 𝔇.H n, c = fun n => 𝔇.ut n t - 𝔇.s n u := ⟨_, rfl⟩
  have hc : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c = 𝔇.utT p t - 𝔇.alg p u := by
    rw [hcdef, PatchedFunctor.utT, PatchedFunctor.alg, RingHom.comp_apply, ← map_sub]
    exact congrArg _ (funext fun n => rfl)
  have hθ : 𝔇.utT p t - 𝔇.alg p u ∈ RingHom.ker z := by
    rw [RingHom.mem_ker, map_sub, hz, sub_self]
  refine NakayamaAtPrime.keyP (RingHom.ker z) _ hθ
    (e1.symm.toLinearMap ∘ₗ ConeExactSequence.localizedLinearMap (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (β j) ∘ₗ e0.toLinearMap)
    ?_ (hv (j + 1))
  intro x hx
  have hx2 : ConeExactSequence.localizedLinearMap (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (β j) (e0 x) = 0 := by
    exact (LinearEquiv.map_eq_zero_iff e1.symm).1 hx
  have hexR : ∀ y, β j y = 0 → ∃ y', c • y' = y := by
    intro y hy
    have h4 : y ∈ LinearMap.ker (β j) := hy
    rw [← (hex j).2.1] at h4
    obtain ⟨y', hy'⟩ := h4
    refine ⟨y', ?_⟩
    rw [hcdef]
    exact hy'
  obtain ⟨v', hv'⟩ := NakayamaAtPrime.locEx (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (β j) c hexR (e0 x) hx2
  refine ⟨e0.symm v', ?_⟩
  rw [← hc, ← e0.symm.map_smul]
  exact (congrArg e0.symm hv').trans (e0.symm_apply_apply x)

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace Classicality
namespace EigensystemTransport

theorem fun_eq_of_cast {m : ℕ} (g g' : Fin m → ℤ) (H : ∀ i : Fin m, g' i = g (Fin.cast rfl i)) : g' = g := by
  funext i
  exact H i


theorem over_eq {L : Fld} [NumberField L] {p p' : AdelicSymplecticBasics.Pl L} (h : p' = p) (V₀ : UnitarySimilitudeShimura.Over L p) :
    ∃ V₁ : UnitarySimilitudeShimura.Over L p', V₁.P = V₀.P := by
  subst h
  exact ⟨V₀, rfl⟩

theorem sw_rev_eq_of_finCast {m m' : ℕ} (h : m' = m) (g : Fin m → ℤ) (g' : Fin m' → ℤ) (H : ∀ i, g' i = g (Fin.cast h i)) (k : ℕ) :
    PeriodModule.partialWeightSum (fun a : Fin m' => g' a.rev) k = PeriodModule.partialWeightSum (fun a : Fin m => g a.rev) k := by
  subst h
  have : g' = g := funext H
  subst this
  rfl

theorem rev_cast {m m' r : ℕ} (h : m' = m) (h₁ : r = m) (h₂ : r = m') (k : Fin r) :
    Fin.cast h (k.cast h₂).rev = (k.cast h₁).rev := by
  subst h
  rfl

variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (ArithmeticGroupCohomology.GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  [IsLocalRing (PS E' 0)] {O₁ : Subring E} {O₂' : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂'}
  {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U}
  {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'} {f : PS E hA →+* PS E' 0}

omit [IsCMField L] in
theorem exists_elementarySymmetricInvariant {E₁ : Cf l} {h₁ : ℕ} [IsLocalRing (PS E₁ h₁)] (n : ℕ) (i : Fin q) (k : ℕ) :
    ∃ x, 𝒬.IsElementarySymmetricInvariant (maximalIdeal (PS E₁ h₁)) n i k x := by
  refine ⟨⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t (maximalIdeal (PS E₁ h₁)) n (i, a)).val) k, fun w => ?_⟩, rfl⟩
  have h : ∀ a, w • (𝒬.t (maximalIdeal (PS E₁ h₁)) n (i, a)).val = (𝒬.t (maximalIdeal (PS E₁ h₁)) n (i, w i a)).val :=
    fun a => NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q Rank.r) w (i, a)
  refine Eq.trans ?_ (NormFunctor.DiamondLaurentRing.esymm_comp_perm₂ _ (w i) k)
  simp only [NormFunctor.elementarySymmetricValue, Finset.smul_sum, Finset.smul_prod', h]

theorem zR_hecke_image (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f) (z : 𝔇.Tr l →+* Ql l) (z' : 𝔇'.Tr l →+* Ql l) (hρT : z'.comp c.ρT = z)
    (r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) : W'.heckeRingValue z' (fun n => c.ρ n (r n)) = W.heckeRingValue z r := by
  show z' (ReciprocityAssembly.A.hkT W' fun n => c.ρ n (r n)) = z (ReciprocityAssembly.A.hkT W r)
  rw [← hc.hk, ← hρT]
  rfl

theorem comparison_heckeOperator (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f) (n : ℕ) (i : 𝒬.I n) :
    c.ρ n (𝒬.tW _ n (MvPolynomial.X i)) = 𝒬.tW _ n (MvPolynomial.X i) := by
  obtain ⟨ρ', hv, -, hop, -⟩ := hc.bc n
  apply Subtype.val_injective
  have := hv (𝒬.tW _ n (MvPolynomial.X i))
  exact this.trans (hop i)

theorem comparison_elementarySymmetricInvariant (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f) (n : ℕ) (i : Fin q) (k : ℕ) (x : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
    (x' : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E' 0)) n) (hx : 𝒬.IsElementarySymmetricInvariant _ n i k x) (hx' : 𝒬.IsElementarySymmetricInvariant _ n i k x') : c.ρ n x = x' := by
  obtain ⟨ρ', hv, -, -, ht⟩ := hc.bc n
  apply Subtype.val_injective
  have := hv x
  refine this.trans ?_
  show ρ' (InvariantRing.val _ _ x) = InvariantRing.val _ _ x'
  rw [hx, hx']
  simp only [NormFunctor.elementarySymmetricValue, map_sum, map_prod, (ht _).2]

end EigensystemTransport

theorem lowTr_holds : Classicality.T.LowTr := by
  intro E₁ E₂ m m' h eE lam w lam' w' hl hw hL
  subst h
  intro e
  have h1 : lam' (eE e) = lam e := EigensystemTransport.fun_eq_of_cast _ _ (hl e)
  have h2 : w' (eE e) = w e := EigensystemTransport.fun_eq_of_cast _ _ (hw e)
  have := hL (eE e)
  rw [h1, h2] at this
  exact this


set_option maxHeartbeats 800000 in
theorem endTr_holds : Classicality.T.EndTr := by
  intro _ l _ E E' L _ _ q U Λ 𝒬 J hA _ _ O₁ O₂' LB LB' 𝔇 𝔇' W W' f c hc z z' Φ ρ lam w lam' w' hρT hut hlam hw hE
    v V₀ j fv em T tU hP hX hχ
  obtain ⟨V₁, hV⟩ := EigensystemTransport.over_eq (hc.pa v) V₀
  have hbij : Set.BijOn c.eE {e | W.LA.pl (W.D.em e) = v} {e' | W'.LA.pl (W'.D.em e') = c.eV v} := by
    refine ⟨fun e he => ?_, c.eE.injective.injOn, fun e' he' => ?_⟩
    · show W'.LA.pl (W'.D.em (c.eE e)) = c.eV v
      rw [hc.pl e]
      exact congrArg c.eV he
    · refine ⟨c.eE.symm e', ?_, c.eE.apply_symm_apply e'⟩
      show W.LA.pl (W.D.em (c.eE.symm e')) = v
      apply c.eV.injective
      rw [← hc.pl, c.eE.apply_symm_apply]
      exact he'
  have hP' : PlaceAboveData W' (c.eV v) V₁ j fv (fun δ => c.eE (em δ)) T (fun k => c.cD (tU k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hV]; exact hP.ind
    · rw [hc.pa v]; exact hP.qw
    · intro δ
      rw [hc.pl, hP.pl δ]
    · intro δ x
      exact (hc.τ (em δ) x).trans (hP.val δ x)
    · exact hbij.comp hP.bij
    · intro δ δ' h
      rw [hV] at h
      exact congrArg c.eE (hP.same δ δ' h)
    · intro k hk
      obtain ⟨δ, hφ, htU⟩ := hP.cls k (c.hm ▸ hk)
      obtain ⟨δ', a', hcls, hφ', ha'⟩ := hc.tor δ _ hφ
      refine ⟨δ', ?_, by rw [htU, hcls]⟩
      rw [hφ']
      congr 1
      funext v'' i'
      have h1 := ha' (c.eV.symm v'') (Fin.cast c.hm i') i' rfl
      rw [c.eV.apply_symm_apply] at h1
      rw [h1]
      simp only [Fin.val_cast, Equiv.symm_apply_eq]
  have hX' := hX
  have hχ' := hχ
  rw [← hV] at hX' hχ'
  have key := hE (c.eV v) V₁ j fv (fun δ => c.eE (em δ)) T (fun k => c.cD (tU k)) hP' hX' hχ'
  rw [hV] at key
  have e1 : (fun δ => (((LB'.τ (c.eE (em δ)) LB'.ϖp : O₂') : E') : Ql l)) = fun δ => (((LB.τ (em δ) LB.ϖp : O₁) : E) : Ql l) :=
    funext fun δ => hc.τp (em δ)
  have e2 : (fun δ (k : Fin Rank.r) => w' (c.eE (em δ)) (k.cast W'.rk.symm).rev + (k.val : ℤ)) =
      fun δ (k : Fin Rank.r) => w (em δ) (k.cast W.rk.symm).rev + (k.val : ℤ) := by
    funext δ k
    rw [hw, EigensystemTransport.rev_cast]
  have e3 : (fun k => ((l : Ql l) ^ fv) ^ (k * (k - 1) / 2) * z' (𝔇'.utT l (c.cD (tU k))) *
        ∏ δ ∈ T, (((LB'.τ (c.eE (em δ)) LB'.ϖp : O₂') : E') : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB'.m => lam' (c.eE (em δ)) a.rev) k) =
      fun k => ((l : Ql l) ^ fv) ^ (k * (k - 1) / 2) * z (𝔇.utT l (tU k)) *
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O₁) : E) : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (em δ) a.rev) k := by
    funext k
    rw [hut]
    congr 1
    refine Finset.prod_congr rfl fun δ _ => ?_
    rw [hc.τp, EigensystemTransport.sw_rev_eq_of_finCast c.hm (lam (em δ)) (lam' (c.eE (em δ))) (hlam (em δ))]
  rw [e1, e2, e3] at key
  exact key


theorem zPtTr_holds : Classicality.T.GaloisDatumTransport := by
  intro _ l _ E E' L _ _ q U Λ 𝒬 J ix S hA _ _ O₁ O₂' LB LB' 𝔇 𝔇' W W' f c hc z z' Φ ρ Θ N₀ hρT hut hZ
  have hz : ∀ y, z' (c.ρT y) = z y := fun y => by rw [← hρT]; rfl
  exact
    { base := hZ.base
      spl := hZ.spl
      chi := hZ.chi
      chU := hZ.chU
      big := hZ.big
      seq := hZ.seq
      irr := hZ.irr
      all := hZ.all
      hk := fun w φ k i h hk => by
        have := hZ.hk w φ k i h hk
        rw [← EigensystemTransport.zR_hecke_image c hc z z' hρT] at this
        simpa only [EigensystemTransport.comparison_heckeOperator c hc] using this
      res := hZ.res
      det := fun i φ x' hx' => by
        choose x hx using fun n => EigensystemTransport.exists_elementarySymmetricInvariant (E₁ := E) (h₁ := hA) (𝒬 := 𝒬) n i Rank.r
        have e : x' = fun n => c.ρ n (x n) :=
          funext fun n => (EigensystemTransport.comparison_elementarySymmetricInvariant c hc n i Rank.r (x n) (x' n) (hx n) (hx' n).2).symm
        rw [e, EigensystemTransport.zR_hecke_image c hc z z' hρT]
        exact hZ.det i φ x fun n => ⟨(hx' n).1, hx n⟩
      eta := fun i => by rw [hc.η, ← hc.alg, hz]; exact hZ.eta i
      thetaFrobeniusValues := hZ.thetaFrobeniusValues
      gen := hZ.gen
      fld := hZ.fld
      uu := fun t' => by rw [← c.cD.apply_symm_apply t', hut]; exact hZ.uu _ }


end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PlaceSplittingCast
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇}
  {X : GLmLevelInput l E L Λ 𝒬} (I : LocalDataIso W.LA X.Lc.dbl)

theorem placeMap_eq_of_weightRelationData {z : 𝔇.Tr l →+* Ql l} {f : PS E hA →ₐ[OE E] OE E} {ϖ : OE E} {lam i : LB.Emb → Fin LB.m → ℤ} {v : W.LA.V}
    (hk : WeightRelationData W z f ϖ lam i (W.pa v) X I) : I.pv (X.v₀, false) = v :=
  W.loc.inj ((hk.auxCondition X.v₀).1.trans hk.pv0)

def matchingEmbedding (e : LB.Emb) : X.Lc.Emb := (I.em.symm (W.D.em e)).1

theorem matchingEmbedding_spec {v : W.LA.V} (hv : I.pv (X.v₀, false) = v) (e : LB.Emb) (he : W.LA.pl (W.D.em e) = v) :
    X.Lc.pl (matchingEmbedding I e) = X.v₀ ∧ I.em (matchingEmbedding I e, false) = W.D.em e := by
  have h1 := I.pl (I.em.symm (W.D.em e))
  rw [Equiv.apply_symm_apply, he, ← hv] at h1
  have h2 : (X.v₀, false) = (X.Lc.pl (I.em.symm (W.D.em e)).1, (I.em.symm (W.D.em e)).2) := I.pv.injective h1
  obtain ⟨ha, hb⟩ := Prod.mk.inj h2
  refine ⟨ha.symm, ?_⟩
  unfold matchingEmbedding
  rw [hb, Prod.mk.eta, Equiv.apply_symm_apply]

theorem matchingEmbedding_bijOn {v : W.LA.V} (hv : I.pv (X.v₀, false) = v) :
    Set.BijOn (matchingEmbedding I) {e | W.LA.pl (W.D.em e) = v} {e | X.Lc.pl e = X.v₀} := by
  refine ⟨fun e he => (matchingEmbedding_spec I hv e he).1, fun e₁ h₁ e₂ h₂ h => ?_, fun e' he' => ?_⟩
  · have a₁ := (matchingEmbedding_spec I hv e₁ h₁).2
    have a₂ := (matchingEmbedding_spec I hv e₂ h₂).2
    rw [h] at a₁
    exact W.D.em.injective (a₁.symm.trans a₂)
  · refine ⟨W.D.em.symm (I.em (e', false)), ?_, ?_⟩
    · show W.LA.pl (W.D.em (W.D.em.symm (I.em (e', false)))) = v
      rw [Equiv.apply_symm_apply, I.pl, ← hv]
      show I.pv (X.Lc.pl e', false) = _
      rw [show X.Lc.pl e' = X.v₀ from he']
    · show (I.em.symm (W.D.em (W.D.em.symm (I.em (e', false))))).1 = e'
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem val_eq {z : 𝔇.Tr l →+* Ql l} {f : PS E hA →ₐ[OE E] OE E} {ϖ : OE E} {lam i : LB.Emb → Fin LB.m → ℤ} {v : W.LA.V}
    (hk : WeightRelationData W z f ϖ lam i (W.pa v) X I) (e : LB.Emb) (hs : I.em (matchingEmbedding I e, false) = W.D.em e) (x : L) :
    X.Lc.τ (matchingEmbedding I e) ((X.κ (X.Lc.pl (matchingEmbedding I e))).symm (algebraMap L _ x)) =
      W.LA.τ (W.D.em e) ((W.κa (W.LA.pl (W.D.em e))).symm (algebraMap L _ x)) := by
  have h3 : I.fk (X.Lc.pl (matchingEmbedding I e), false) ((W.κa _).symm (algebraMap L _ x)) =
      (X.κ (X.Lc.pl (matchingEmbedding I e))).symm (algebraMap L _ x) :=
    (RingEquiv.eq_symm_apply _).2 (hk.kap _ x).1
  have h4 := I.ta (matchingEmbedding I e, false) (fun w => (W.κa w).symm (algebraMap L _ x))
  rw [hs] at h4
  rw [← h3]
  exact h4

theorem uniformizerImage_matchingEmbedding (e : LB.Emb) (hs : I.em (matchingEmbedding I e, false) = W.D.em e) :
    piE X.Lc (matchingEmbedding I e) = (((LB.τ e LB.ϖp : O') : E) : Ql l) := by
  have h4 := I.ta (matchingEmbedding I e, false) (fun w => (W.LA.ϖ w : W.LA.K w))
  rw [hs] at h4
  have h5 := I.un (X.Lc.dbl.pl (matchingEmbedding I e, false))
  rw [h5] at h4
  unfold piE
  rw [W.D.τ_eq, W.D.op_ϖ]
  exact congrArg _ h4

theorem uniformizerImage_ne_zero (e : X.Lc.Emb) : piE X.Lc e ≠ 0 := by
  unfold piE
  rw [Ne, ZeroMemClass.coe_eq_zero, map_eq_zero_iff (X.Lc.τ e) (X.Lc.τ e).toRingHom.injective]
  exact Units.ne_zero _

theorem partialWeightSum_split (k : ℕ) (a b : Fin LB.m → ℤ) :
    PeriodModule.partialWeightSum (fun c : Fin Rank.r => a (c.cast W.rk.symm).rev) k =
      (∑ c ∈ Finset.univ.filter (fun c : Fin LB.m => c.val < k), (a c.rev - b c.rev)) + PeriodModule.partialWeightSum (fun c : Fin LB.m => b c.rev) k := by
  have h1 : PeriodModule.partialWeightSum (fun c : Fin Rank.r => a (c.cast W.rk.symm).rev) k = ∑ c : Fin LB.m, if c.val < k then a c.rev else 0 := by
    unfold PeriodModule.partialWeightSum
    exact Fintype.sum_equiv (finCongr W.rk.symm) _ _ (fun c => by simp [finCongr_apply])
  rw [h1, Finset.sum_filter]
  unfold PeriodModule.partialWeightSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

theorem over_cast_P {w w' : AdelicSymplecticBasics.Pl L} (h : w = w') (V : UnitarySimilitudeShimura.Over L w) : (h ▸ V : UnitarySimilitudeShimura.Over L w').P = V.P := by
  subst h; rfl
end PlaceSplittingCast
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem ConjugationLimitDoubleCoset.placeDictionary_holds : ConjugationLimitDoubleCoset.PlaceDictionary₂ := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' LB 𝔇 W z f ϖ lam i X I 𝒢 v fv em T tU h hk pa
  have hv := PlaceSplittingCast.placeMap_eq_of_weightRelationData I hk
  have hs : ∀ δ, X.Lc.pl (PlaceSplittingCast.matchingEmbedding I (em δ)) = X.v₀ ∧ I.em (PlaceSplittingCast.matchingEmbedding I (em δ), false) = W.D.em (em δ) :=
    fun δ => PlaceSplittingCast.matchingEmbedding_spec I hv (em δ) (pa.pl δ)
  have hE : PlaceEmbeddingRepresentatives X.κ X.v₀ 𝒢.j (fun δ => PlaceSplittingCast.matchingEmbedding I (em δ)) T :=
    ⟨fun δ => (hs δ).1, fun δ x => by rw [PlaceSplittingCast.val_eq I hk _ (hs δ).2 x]; exact pa.val δ x,
      (PlaceSplittingCast.matchingEmbedding_bijOn I hv).comp pa.bij⟩
  have hβ : ∀ δ k, X.β (PlaceSplittingCast.matchingEmbedding I (em δ), false) k = i (em δ) (k.cast W.rk.symm).rev := fun δ k => by
    rw [(hk.beta _ k).1, (hs δ).2, Equiv.symm_apply_apply]
  refine ⟨fun δ => PlaceSplittingCast.matchingEmbedding I (em δ), by rw [h]; exact pa.qw, hE, hβ, fun δ δ' hd => ?_,
    fun δ => PlaceSplittingCast.uniformizerImage_matchingEmbedding I _ (hs δ).2, ?_⟩
  · have he : em δ = em δ' := pa.same δ δ' (by rw [PlaceSplittingCast.over_cast_P]; exact hd)
    exact ⟨he, by simp only [he]⟩
  · intro k hk1 hkr
    have hkm : k ≤ LB.m := W.rk ▸ hkr
    obtain ⟨δ₀, hφ, htU⟩ := pa.cls k hkm
    have hut := hk.ut X.v₀ ⟨k, by omega⟩ δ₀ (by rw [hv]; exact hφ)
    unfold GLmLevelInput.al
    rw [htU, hut]
    have hmin : (⟨min k Rank.r, by omega⟩ : Fin (Rank.r + 1)) = ⟨k, by omega⟩ := Fin.ext (min_eq_left hkr)
    rw [hmin]
    have p1 : ∏ e ∈ Finset.univ.filter (X.Lc.pl · = X.v₀), piE X.Lc e ^ PeriodModule.partialWeightSum (X.β (e, false)) k =
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^
          PeriodModule.partialWeightSum (fun c : Fin Rank.r => i (em δ) (c.cast W.rk.symm).rev) k := by
      symm
      refine Finset.prod_nbij (fun δ => PlaceSplittingCast.matchingEmbedding I (em δ)) (fun δ hδ => by simpa using hE.bij.mapsTo hδ)
        hE.bij.injOn (fun e he => hE.bij.surjOn (by simpa using he)) (fun δ _ => ?_)
      rw [PlaceSplittingCast.uniformizerImage_matchingEmbedding I _ (hs δ).2]
      congr 2
      funext c
      exact (hβ δ c).symm
    have p2 : ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = I.pv (X.v₀, false)),
        (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), (i e a.rev - lam e a.rev)) =
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), (i (em δ) a.rev - lam (em δ) a.rev)) := by
      symm
      exact Finset.prod_nbij em (fun δ hδ => by simpa [hv] using pa.bij.mapsTo hδ) pa.bij.injOn
        (fun e he => pa.bij.surjOn (by simpa [hv] using he)) (fun δ _ => rfl)
    have p3 : ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^
          PeriodModule.partialWeightSum (fun c : Fin Rank.r => i (em δ) (c.cast W.rk.symm).rev) k =
        (∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), (i (em δ) a.rev - lam (em δ) a.rev))) *
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (em δ) a.rev) k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun δ _ => ?_
      rw [PlaceSplittingCast.partialWeightSum_split (W := W) k (i (em δ)) (lam (em δ)),
        zpow_add₀ (by rw [← PlaceSplittingCast.uniformizerImage_matchingEmbedding I _ (hs δ).2]; exact PlaceSplittingCast.uniformizerImage_ne_zero _)]
    rw [p1, p2, p3]
    ring
end Classicality

end
end
section

open scoped Matrix
open PadicHodge Matrix

set_option linter.unusedVariables false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace Classicality
namespace DoubleCosetInvariance
variable {p : ℕ} [Fact p.Prime]

theorem fix_zpow (h : Γ p) (u : (Qp p)ˣ) (hu : h (u : Qp p) = u) (w : ℤ) :
    h ((u ^ w : (Qp p)ˣ) : Qp p) = ((u ^ w : (Qp p)ˣ) : Qp p) := by
  have e : Units.map (h : Qp p →* Qp p) u = u := Units.ext (by simpa using hu)
  have := congrArg Units.val (map_zpow (Units.map (h : Qp p →* Qp p)) u w)
  rw [e] at this
  simpa using this

theorem eps_fix (h g : Γ p) (w : ℤ) :
    h ((epsL g ^ w : (Qp p)ˣ) : Qp p) = ((epsL g ^ w : (Qp p)ˣ) : Qp p) :=
  fix_zpow h _ (by rw [cyclotomicCharacter_val_eq_algebraMap]; exact galois_apply_algebraMap_padicInt h _) w

theorem eps_conj (s g : Γ p) : epsL (s * g * s⁻¹) = epsL g := by
  rw [cyclotomicCharacter_map_mul, cyclotomicCharacter_map_mul, mul_right_comm, ← cyclotomicCharacter_map_mul, mul_inv_cancel, cyclotomicCharacter_map_one, one_mul]

theorem cancel_left {R : Type} [CommRing R] {n : ℕ} (A B X Y D N : Matrix (Fin n) (Fin n) R)
    (h1 : B * A = 1) (e : A * X * B * Y * D = N) : X * (B * Y) * D = B * N := by
  rw [← e]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B A, h1, Matrix.one_mul]

theorem extendScalars_val₂ {E : PadicCoeffField p} {m : ℕ} (V : Γ p → GL (Fin m) (OE E)) (g : Γ p) :
    (toL V g).val = (V g).val.map ((OE E).val : OE E →+* Qp p) := rfl

theorem extendScalars_mul {E : PadicCoeffField p} {m : ℕ} {V : Γ p → GL (Fin m) (OE E)} {H : Subgroup (Γ p)}
    (hV : PeriodModule.Rp H (fun h => (V h).val)) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    (toL V (a * b)).val = (toL V a).val * (toL V b).val := by
  have e := hV.mul a ha b hb
  rw [extendScalars_val₂, extendScalars_val₂, extendScalars_val₂, e, Matrix.map_mul]

theorem extendScalars_one {E : PadicCoeffField p} {m : ℕ} {V : Γ p → GL (Fin m) (OE E)} {H : Subgroup (Γ p)}
    (hV : PeriodModule.Rp H (fun h => (V h).val)) : (toL V 1).val = 1 := by
  have e := hV.one
  rw [extendScalars_val₂, e]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem doubleCoset_mul_mem₂ {E : PadicCoeffField p} {H : Subgroup (Γ p)} {m : ℕ} {V : Γ p → GL (Fin m) (OE E)}
    (hV : PeriodModule.Rp H (fun h => (V h).val)) {δ h : Γ p} (hh : h ∈ H) {w : Fin m → ℤ}
    (hd : PhiModuleTheory.T.DBs (toL V) δ w) : PhiModuleTheory.T.DBs (toL V) (δ * h) w := by
  obtain ⟨U, M, hU, hM⟩ := hd
  let φ : Qp p →+* BdRPlus p := (G.fD p).comp ((δ * h)⁻¹ : Γ p).toRingEquiv.toRingHom
  let S : Subgroup (Γ p) :=
    ⨅ ab : Fin m × Fin m, MulAction.stabilizer (Γ p) (((δ * h)⁻¹ : Γ p) ((toL V h⁻¹).val ab.1 ab.2))
  have hS : IsOpen (S : Set (Γ p)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  let C : Subgroup (Γ p) := U.comap (MulAut.conj h).toMonoidHom
  have hC : IsOpen (C : Set (Γ p)) := by
    show IsOpen ((fun g => h * g * h⁻¹) ⁻¹' (U : Set (Γ p)))
    exact hU.preimage (by fun_prop)
  refine ⟨H ⊓ C ⊓ S, GeneralLinearGroup.map φ (toL V h⁻¹) * GeneralLinearGroup.map (σDp h⁻¹) M,
    (hV.op.inter hC).inter hS, fun g hg => ?_⟩
  obtain ⟨⟨hgH, hgC⟩, hgS⟩ := hg
  have hgU : h * g * h⁻¹ ∈ U := hgC
  have e := congrArg (fun X => X.map (σDp h⁻¹)) (hM _ hgU)
  simp only [Matrix.map_mul] at e
  have t1 : ((toL V (h * g * h⁻¹)).val.map (fun x => G.fD p (δ⁻¹ x))).map (σDp h⁻¹) =
      (toL V (h * g * h⁻¹)).val.map φ := by
    rw [Matrix.map_map]; congr 1; funext x
    simp [φ, G.galois_algClosureToBdRPlus, _root_.mul_inv_rev, AlgEquiv.mul_apply]
  have t2 : (M.val.map (σDp (h * g * h⁻¹))).map (σDp h⁻¹) = (M.val.map (σDp h⁻¹)).map (σDp g) := by
    rw [Matrix.map_map, Matrix.map_map]; congr 1; funext x
    simp only [Function.comp, ← G.σDp_mul]; congr 2; group
  have t3 : (diagonal fun l => G.fD p ((epsL (h * g * h⁻¹) ^ w l : (Qp p)ˣ) : Qp p)).map (σDp h⁻¹) =
      diagonal fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p) := by
    rw [Matrix.diagonal_map (map_zero _)]; congr 1; funext l; rw [G.galois_algClosureToBdRPlus, eps_conj, eps_fix]
  have t4 : (toL V (h * g * h⁻¹)).val = (toL V h).val * (toL V g).val * (toL V h⁻¹).val := by
    rw [extendScalars_mul hV (H.mul_mem hh hgH) (H.inv_mem hh), extendScalars_mul hV hh hgH]
  have t5 : (toL V h⁻¹).val.map φ * (toL V h).val.map φ = 1 := by
    rw [← Matrix.map_mul, ← extendScalars_mul hV (H.inv_mem hh) hh, inv_mul_cancel, extendScalars_one hV]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have t6 : ((toL V h⁻¹).val.map φ).map (σDp g) = (toL V h⁻¹).val.map φ := by
    ext a b
    have hs := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 hgS (a, b))
    show σDp g (G.fD p (((δ * h)⁻¹ : Γ p) _)) = G.fD p (((δ * h)⁻¹ : Γ p) _)
    rw [G.galois_algClosureToBdRPlus]; exact congrArg (G.fD p) hs
  rw [t1, t2, t3, t4, Matrix.map_mul, Matrix.map_mul] at e
  change (toL V g).val.map φ * ((toL V h⁻¹).val.map φ * M.val.map (σDp h⁻¹)).map (σDp g) * _ =
    (toL V h⁻¹).val.map φ * M.val.map (σDp h⁻¹)
  rw [Matrix.map_mul, t6]
  exact cancel_left _ _ _ _ _ _ t5 e

end DoubleCosetInvariance
end Classicality
end
end
