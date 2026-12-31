import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Intertwining
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Statements
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TameSums
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Exactness
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.Invariants
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.TraceMap
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.ChangeOfWeight
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RepeatedRootDiscriminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
section

open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi fixedVectors₂ diamondElementPi piQ permElementPi HyperspecialFactorData WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.NormExactnessAtLevel
open NormFunctor.FiniteQuotientModuleComparison NormFunctor.ComparisonMapNaturality NormFunctor.IdealAnnihilationSubQuotient
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] [SMulCommClass Γ ℋ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)}
  {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  [Fact l.Prime] (hg : HeckeValueSums.Good 𝒬 J)
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
  {n : ℕ} {A0 : Type} [CommRing A0] (θ : A0 →+* A ⧸ J ^ Λ.κ n)
  (L₀ : ChangeOfWeight.FunctorialTaylorWilesLevel A0 (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (A0 ⧸ (⊥ : Ideal A0)) (PlaceRankIndex q m) (NormFunctor.WQ q m) Unit Unit Unit
    Unit 1 (Ideal.Quotient.mk ⊥) (algebraMap _ _) (l ^ n) (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)))
  (e₀ : ∀ X : ChangeOfWeight.FiniteCoefficientModule A0 Unit, (L₀.C₁ X).X 0 ≃+ NormFunctor.HSetFunctionStatements.fnLev (𝒬.D n) Z (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    (X.X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 X.X)))

theorem shortExact_homX {M N L : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    [Finite M] [Finite N] [Finite L] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L) (hJ : (J ^ Λ.κ n • ⊤ : Submodule A N) = ⊥)
    (hinj : Function.Injective φ) (hsurj : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    ChangeOfWeight.FiniteCoefficientModule.IsShortExact₂ (quotientFiniteModuleHom θ (ModuleCat.ofHom φ : ModuleCat.of A M ⟶ ModuleCat.of A N))
      (quotientFiniteModuleHom θ (ModuleCat.ofHom ψ : ModuleCat.of A N ⟶ ModuleCat.of A L)) := by
  have hJL := kill_quo ψ hsurj hJ
  refine ⟨fun a b hab => ?_, fun w => ?_, ?_⟩
  · obtain ⟨a', rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨b', rfl⟩ := Submodule.mkQ_surjective _ b
    exact congrArg (Submodule.mkQ _) (hinj (mkQ_inj hJ hab))
  · obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨a, rfl⟩ := hsurj w'
    exact ⟨Submodule.mkQ _ a, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨a', rfl⟩ := Submodule.mkQ_surjective _ a
      show Submodule.mkQ _ (ψ (φ a')) = 0
      rw [hex.apply_apply_eq_zero, map_zero]
    · intro w hw
      obtain ⟨w', rfl⟩ := Submodule.mkQ_surjective _ w
      have h1 : ψ w' = 0 := mkQ_inj hJL (hw.trans (map_zero _).symm)
      obtain ⟨a, ha⟩ := (hex w').1 h1
      exact ⟨Submodule.mkQ _ a, by rw [← ha]; rfl⟩

theorem laurentDeltaUnit_pow {T : Type} [CommRing T] (M : ℕ) (z : PlaceRankIndex q m) : (laurentDeltaUnit T q m M z : LevelLaurentRing T q m M) ^ M = 1 := by
  show (NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T (PlaceRankIndex q m) M)ˣ).val ^ M = 1
  unfold NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit
  dsimp only
  rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1
  ext y
  · exact (nsmul_eq_mul _ _).trans (by rw [ZMod.natCast_self, zero_mul]; rfl)
  · simp

theorem norm_exact_at_level [IsLocalRing A0] [Finite A0] (htr : L₀.tr = ⊥)
    (hsc : ∀ X (c : A0) v z, (e₀ X (algebraMap _ (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (Ideal.Quotient.mk ⊥ c) • v)).1 z =
      c • (e₀ X v).1 z)
    (hdl : ∀ X y v z, (e₀ X ((laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) y : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) • v)).1 z =
      (e₀ X v).1 (((𝒬.D n).j (diamondElementPi (Λ.u n) y))⁻¹ • z))
    (htp : ∀ X (y : PlaceRankIndex q m) v z (Y : Multiset ℋ),
      (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) Y →
      (e₀ X ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (levelLaurentUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) (y.1, i) :
        LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n))) • v)).1 z = (Y.map fun h => (e₀ X v).1 (h⁻¹ • z)).sum)
    (hwy : ∀ X σ v z (Y : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) Y →
      (e₀ X (L₀.s σ X 0 v)).1 z = (Y.map fun h => (e₀ X v).1 (h⁻¹ • z)).sum)
    (hnt : ∀ (X X' : ChangeOfWeight.FiniteCoefficientModule A0 Unit) (f : ChangeOfWeight.FiniteCoefficientModule.Hom X X') v z,
      (e₀ X' ((L₀.map₁ f).f 0 v)).1 z = Submodule.mapQ _ _ f.1 (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top) ((e₀ X v).1 z))
    (P₀ : PlaceRankIndex q m → LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (hP : ∀ z, 𝒬.P J η c n z = diamondLaurentCoeffMap (𝒬 := 𝒬) θ (P₀ z))
    (hPC : L₀.ActsThroughNilpotentCoefficients P₀) (hU1 : ∀ i, (1 + P₀ i) ^ l ^ n = 1) (hW₀ : ∀ (w : NormFunctor.WQ q m) i, w • P₀ i = P₀ (w • i))
    (hN₀ : ratioNormIdeal (l ^ n) (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) ≤ diamondEliminationIdeal (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) P₀)
    (𝔫 : Ideal A0) (ϖ₀ : A0) (v r b cc : ℕ) (h𝔫 : 𝔫 ≤ IsLocalRing.maximalIdeal A0)
    (hF : Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk ⊥)) (Ideal.Quotient.mk ⊥ ϖ₀) v r b)) (hcb : cc + r * v ≤ b)
    (hP𝔫 : ∀ i, P₀ i ∈ 𝔫.map ((algebraMap (A0 ⧸ (⊥ : Ideal A0)) (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n))).comp
      (Ideal.Quotient.mk ⊥)))
    (hϖ : θ ϖ₀ ^ cc = 0) : NormFunctor.NormSubfunctorInclusion.NormEx hC hg hN n := by
  intro M N L _ _ _ _ _ _ φ ψ hfinN hJ hinj hsurj hex
  have : Finite M := Finite.of_injective φ hinj
  have : Finite L := Finite.of_surjective ψ hsurj
  haveI : Finite (ModuleCat.of A M) := ‹Finite M›
  haveI : Finite (ModuleCat.of A N) := hfinN
  haveI : Finite (ModuleCat.of A L) := ‹Finite L›
  have hses := shortExact_homX θ φ ψ hJ hinj hsurj hex
  have hlin : ∀ (X : ModuleCat.{0} A) [Finite X] (r : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (x : ((𝒞.F n).obj X).V),
      degreeZeroComparisonEquiv θ hC L₀ e₀ X (diamondLaurentCoeffMap (𝒬 := 𝒬) θ r • x) = r • degreeZeroComparisonEquiv θ hC L₀ e₀ X x :=
    fun X _ r x => psi_lin θ hC L₀ e₀ hsc hdl hg htp X r x
  have hel : ∀ (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V),
      x ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) ↔
        L₀.InE P₀ (degreeZeroComparison θ hC L₀ e₀ X x) := fun X _ x =>
    elim_tr (diamondLaurentCoeffMap (𝒬 := 𝒬) θ) (degreeZeroComparisonEquiv θ hC L₀ e₀ X) (hlin X) _ _ (fun i => by
      rw [map_sub, map_sub, map_one, ← hP, diamondLaurentCoeffMap, NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_dlL]; rfl) x
  have hδ : ∀ i, ((laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n) i : LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n))) ^ l ^ n = 1 :=
    fun i => laurentDeltaUnit_pow _ i
  have h1P : ∀ X : ChangeOfWeight.FiniteCoefficientModule A0 Unit, (∀ x ∈ (⊥ : Ideal A0), ∀ v : X.X, x • v = 0) → ∀ i j (u : (L₀.C₁ X).X j),
      (1 + P₀ i) ^ l ^ n • u = u := fun X _ i j u => by rw [hU1, one_smul]
  have hbot : ∀ x ∈ (⊥ : Ideal A0), ∀ u : (quotientFiniteModule θ (ModuleCat.of A N)).X, x • u = 0 := fun x hx u => by
    rw [(Submodule.mem_bot _).1 hx, zero_smul]
  have hE := (ChangeOfWeight.eexHolds _ _ _ _ _ _ _ _ _ _ _ _ l n _ L₀ P₀ ⊥ Fact.out htr.le hδ hPC h1P _ _ hses hbot 0)
  have hnrm : ∀ (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V),
      degreeZeroComparison θ hC L₀ e₀ X ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm X x) = L₀.nrm (quotientFiniteModule θ X) 0 (degreeZeroComparison θ hC L₀ e₀ X x) := fun X _ x => by
    exact (congrArg (degreeZeroComparison θ hC L₀ e₀ X) (IwahoriLevelFunctor.nrm_apply (NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n) X x)).trans (psi_nrm θ hC L₀ e₀ hg hwy X x)
  have hϖc : ∀ u : (quotientFiniteModule θ (ModuleCat.of A N)).X, ϖ₀ ^ cc • u = 0 := fun u => by
    have := smul_def θ (ModuleCat.of A N) (ϖ₀ ^ cc) u
    rw [map_pow, hϖ, zero_smul] at this
    exact this
  have hfin0 : Finite (A0 ⧸ (⊥ : Ideal A0)) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hCex := 𝒞.exact n M N L φ ψ hfinN (by rw [hC.I, hC.κ]; exact hJ) hinj hsurj hex
  refine ⟨(injective_iff_map_eq_zero (fm (NormFunctor.NormSubfunctorInclusion.normFunctorAtLevel hC hg hN n) φ)).2 fun w hw => ?_, ?_, ?_⟩
  · obtain ⟨w, hw'⟩ := w
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have h1 : Submodule.Quotient.mk (((𝒞.F n).map (ModuleCat.ofHom φ)).hom y) =
        (0 : ((𝒞.F n).obj (ModuleCat.of A N)).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) _)) :=
      congrArg Subtype.val hw
    rw [Submodule.Quotient.mk_eq_zero, hel] at h1
    erw [psi_nat θ hC L₀ e₀ hnt] at h1
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((hel _ y).2 (hE.1 _ h1)))
  · rintro ⟨w, x, rfl⟩
    obtain ⟨x', rfl⟩ := hCex.2.1 x
    refine ⟨⟨_, x', rfl⟩, Subtype.ext ?_⟩
    show Submodule.Quotient.mk (((𝒞.F n).map (ModuleCat.ofHom ψ)).hom ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ x')) =
      Submodule.Quotient.mk ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ (((𝒞.F n).map (ModuleCat.ofHom ψ)).hom x'))
    congr 1
    refine (congrArg _ (IwahoriLevelFunctor.nrm_apply (NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n) _ x')).trans ((map_sum _ _ _).trans ?_)
    refine Eq.trans ?_ (IwahoriLevelFunctor.nrm_apply (NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n) _ _).symm
    exact Finset.sum_congr rfl fun σ _ => ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).s_nat σ _ _).symm
  · rintro ⟨w, u, rfl⟩
    constructor
    · intro h0
      have h1 : Submodule.Quotient.mk (((𝒞.F n).map (ModuleCat.ofHom ψ)).hom ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u)) =
          (0 : ((𝒞.F n).obj (ModuleCat.of A L)).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) _)) :=
        congrArg Subtype.val h0
      rw [Submodule.Quotient.mk_eq_zero, hel] at h1
      erw [psi_nat θ hC L₀ e₀ hnt, hnrm] at h1
      obtain ⟨u₀, hu₀⟩ := ChangeOfWeight.dexHolds _ _ _ _ _ _ _ _ _ _ _ _ l n _ L₀ P₀ ⊥ 𝔫 ⊥ ϖ₀ v r b cc Fact.out ChangeOfWeight.eexHolds
        ChangeOfWeight.invFHolds htr.le hδ hPC h1P hW₀ hN₀ hfin0 le_rfl bot_le h𝔫 hF hcb hP𝔫 _ _ hses hbot hϖc 0 _ h1
      obtain ⟨u', rfl⟩ := psiX_surjective θ hC L₀ e₀ _ u₀
      refine ⟨⟨_, u', rfl⟩, Subtype.ext ?_⟩
      show Submodule.Quotient.mk (((𝒞.F n).map (ModuleCat.ofHom φ)).hom ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u')) =
        Submodule.Quotient.mk ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u)
      have h3 := (hel (ModuleCat.of A N) ((show ((𝒞.F n).obj (ModuleCat.of A N)).V from (NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u) -
          ((𝒞.F n).map (ModuleCat.ofHom φ)).hom ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u'))).2
        (by erw [map_sub, psi_nat θ hC L₀ e₀ hnt, hnrm, hnrm]; exact hu₀)
      exact ((Submodule.Quotient.eq _).2 h3).symm
    · rintro ⟨⟨_, u', rfl⟩, hu'⟩
      rw [← hu']
      apply Subtype.ext
      show Submodule.Quotient.mk (((𝒞.F n).map (ModuleCat.ofHom ψ)).hom (((𝒞.F n).map (ModuleCat.ofHom φ)).hom
        ((NormFunctor.NormSubfunctorInclusion.levelWithWeylOperators hC hg n).nrm _ u'))) = 0
      erw [hCex.2.2.apply_apply_eq_zero]; rfl

end NormFunctor.NormExactnessAtLevel

end
end
section

open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.FiltrationFamilyCoefficients
variable {T0 O : Type} [CommRing T0] [CommRing O] {h q m M : ℕ}

def laurentFamilyQuotBot (s : O →+* T0 ⧸ (⊥ : Ideal T0)) (η0 : Fin h → T0) (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (z : PlaceRankIndex q m) :
    LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m M :=
  NormFunctor.DiamondLaurentRingMaps.diamondLaurentCombination s (fun a => Ideal.Quotient.mk ⊥ (η0 a)) c z

theorem fam_mem (𝔫 : Ideal T0) (s : O →+* T0 ⧸ (⊥ : Ideal T0)) (η0 : Fin h → T0) (hη : ∀ a, η0 a ∈ 𝔫)
    (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (z : PlaceRankIndex q m) :
    laurentFamilyQuotBot (M := M) s η0 c z ∈
      𝔫.map ((algebraMap (T0 ⧸ (⊥ : Ideal T0)) (LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m M)).comp (Ideal.Quotient.mk ⊥)) := by
  unfold laurentFamilyQuotBot NormFunctor.DiamondLaurentRingMaps.diamondLaurentCombination
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem
    ((algebraMap (T0 ⧸ (⊥ : Ideal T0)) (LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m M)).comp (Ideal.Quotient.mk ⊥)) (hη a))

theorem nil_max [IsLocalRing T0] {𝔫 : Ideal T0} {k : ℕ} (h𝔫 : 𝔫 ^ k = ⊥) : 𝔫 ≤ IsLocalRing.maximalIdeal T0 := fun x hx =>
  (IsLocalRing.mem_maximalIdeal x).2 fun hux => by
    have h0 : x ^ k = 0 := by
      have := Ideal.pow_mem_pow hx k
      rw [h𝔫] at this
      exact (Submodule.mem_bot _).1 this
    exact not_isUnit_zero (h0 ▸ hux.pow k)

theorem filt_bot {𝔫 : Ideal T0} {ϖ : T0} {v r b : ℕ} (hF : Nonempty (NormFunctor.Filt 𝔫 ϖ v r b)) :
    Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk (⊥ : Ideal T0))) (Ideal.Quotient.mk (⊥ : Ideal T0) ϖ) v r b) := by
  obtain ⟨f⟩ := hF
  set ε := (RingEquiv.quotientBot T0).symm
  have e1 : ∀ x, ε x = Ideal.Quotient.mk ⊥ x := fun x =>
    (RingEquiv.symm_apply_eq _).2 (RingEquiv.quotientBot_mk _).symm
  have e2 : 𝔫.map ε = 𝔫.map (Ideal.Quotient.mk (⊥ : Ideal T0)) := by
    unfold Ideal.map; congr 1
  rw [← e2, ← e1]
  exact ⟨NormFunctor.CohomologyAnnihilatorReduction.filtMap ε f⟩

variable (L : ChangeOfWeight.FunctorialTaylorWilesLevel T0 (LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m M) (T0 ⧸ (⊥ : Ideal T0)) (PlaceRankIndex q m) (NormFunctor.WQ q m) Unit Unit Unit
    Unit 1 (Ideal.Quotient.mk ⊥) (algebraMap _ _) M (laurentDeltaUnit (T0 ⧸ (⊥ : Ideal T0)) q m M))

theorem coefficientCondition_of_nilpotent (s : O →+* T0 ⧸ (⊥ : Ideal T0)) (η0 : Fin h → T0) (c : PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) {k : ℕ}
    (hk : Ideal.span (Set.range η0) ^ k = ⊥) : L.ActsThroughNilpotentCoefficients (laurentFamilyQuotBot s η0 c) := by
  refine ⟨h, η0, fun i a => NormFunctor.DiamondLaurentRingMaps.laurentToDiamondLaurent s (c i a), fun i => ?_, fun X => ⟨k, fun w x hx => ?_⟩⟩
  · unfold laurentFamilyQuotBot NormFunctor.DiamondLaurentRingMaps.diamondLaurentCombination
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  · rw [hk, Submodule.mem_bot] at hx
    rw [hx, zero_smul]

end NormFunctor.FiltrationFamilyCoefficients

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open NormFunctor (ratioNormIdeal diamondEliminationIdeal)
open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.NormAtLevel
open NormFunctor.FiltrationFamilyCoefficients

theorem normAt (h1 : NormFunctor.HSetFunctionStatements.TameC1) (h3 : NormFunctor.HSetFunctionStatements.DegreeZeroIwahoriComplex) {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A]
    [Algebra (OE E) A] {J : Ideal A} {η : Fin h → A} {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData F l q U} {ℋ Γ Z : Type} [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [SMulCommClass Γ ℋ Z]
    {𝒬 : GlobalLevelData Λ m ℋ} {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
    (hC : IsC 𝒬 J Γ Z 𝒞 e) {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m} (hg : HeckeValueSums.Good 𝒬 J)
    (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)) (hc : Eqv c) (hT : 𝒬.Tame Z) (n : ℕ)
    (T0 : Type) [CommRing T0] [Algebra (OE E) T0] [IsLocalRing T0] [Finite T0] (θ : T0 →+* A ⧸ J ^ Λ.κ n)
    (hθs : ∀ o : OE E, θ (algebraMap (OE E) T0 o) = Ideal.Quotient.mk _ (algebraMap (OE E) A o))
    (η0 : Fin h → T0) (hθη : ∀ a, θ (η0 a) = Ideal.Quotient.mk _ (η a)) (𝔫 : Ideal T0) (hη𝔫 : ∀ a, η0 a ∈ 𝔫) (k : ℕ)
    (h𝔫 : 𝔫 ^ k = ⊥) (ϖ0 : T0) (v r b : ℕ) (hF : Nonempty (NormFunctor.Filt 𝔫 ϖ0 v r b)) (hcb : Λ.κ n + r * v ≤ b)
    (hϖ : θ ϖ0 ^ Λ.κ n = 0) (B : ℕ) (hlB : (l : T0) ^ B = 0) (hnB : B ≤ n)
    (hnU : Classical.choose (NormFunctor.C.unip_holds l B k Fact.out) ≤ n) : NormFunctor.NormSubfunctorInclusion.NormEx hC hg hN n := by
  obtain ⟨L, hLtr, e₀, -, hsc, hdl, htp, hwy, hnt⟩ := h3 h1 NormFunctor.C.second_tame_condition_holds F q m (Λ.w n) l n (Λ.π n) (Λ.u n) ℋ Z 𝒬.K
    (𝒬.D n) T0 ⊥ (Finite.of_surjective _ Ideal.Quotient.mk_surjective) Fact.out (Λ.tw n) hg.1
    (by rw [pow_eq_zero_of_le hnB hlB]; exact zero_mem _) (hT n)
  set s0 : OE E →+* T0 ⧸ (⊥ : Ideal T0) := (Ideal.Quotient.mk ⊥).comp (algebraMap (OE E) T0) with hs0
  have hP : ∀ z, 𝒬.P J η c n z = NormFunctor.ComparisonMapNaturality.diamondLaurentCoeffMap (𝒬 := 𝒬) θ (laurentFamilyQuotBot (M := l ^ n) s0 η0 (c n) z) := fun z => by
    have hs : (NormFunctor.ComparisonMapNaturality.fCoef (𝒬 := 𝒬) θ).comp s0 =
        (MvPolynomial.C).comp ((Ideal.Quotient.mk (J ^ Λ.κ n)).comp (algebraMap (OE E) A)) := RingHom.ext fun o => by
      rw [hs0, RingHom.comp_apply, RingHom.comp_apply, NormFunctor.ComparisonMapNaturality.fCoef_mk, hθs]; rfl
    have hη' : (NormFunctor.ComparisonMapNaturality.fCoef (𝒬 := 𝒬) θ) ∘ (fun a => Ideal.Quotient.mk ⊥ (η0 a)) =
        fun a => MvPolynomial.C (Ideal.Quotient.mk (J ^ Λ.κ n) (η a)) := funext fun a => by
      rw [Function.comp_apply, NormFunctor.ComparisonMapNaturality.fCoef_mk, hθη]
    rw [laurentFamilyQuotBot, NormFunctor.ComparisonMapNaturality.diamondLaurentCoeffMap, NormFunctor.DiamondLaurentRingMaps.diamondLaurentMap_fam, hs, hη']
    unfold GlobalLevelData.P NormFunctor.DiamondLaurentRingMaps.diamondLaurentCombination
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
  have hk : Ideal.span (Set.range η0) ^ k = ⊥ :=
    eq_bot_iff.2 ((Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 hη𝔫)) k).trans h𝔫.le)
  have hP𝔫 := fam_mem (M := l ^ n) 𝔫 s0 η0 hη𝔫 (c n)
  have hlR : (l : LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m (l ^ n)) ^ B = 0 := by
    have := congrArg ((algebraMap (T0 ⧸ (⊥ : Ideal T0)) (LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m (l ^ n))).comp
      (Ideal.Quotient.mk ⊥)) hlB
    rwa [map_pow, map_natCast, map_zero] at this
  have h𝔫R : (𝔫.map ((algebraMap (T0 ⧸ (⊥ : Ideal T0)) (LevelLaurentRing (T0 ⧸ (⊥ : Ideal T0)) q m (l ^ n))).comp
      (Ideal.Quotient.mk ⊥))) ^ k = ⊥ := by rw [← Ideal.map_pow, h𝔫, Ideal.map_bot]
  obtain ⟨hU1, hN₀⟩ := Classical.choose_spec (NormFunctor.C.unip_holds l B k Fact.out) n hnU _ (PlaceRankIndex q m) _
    (laurentDeltaUnit (T0 ⧸ (⊥ : Ideal T0)) q m (l ^ n)) _ hlR h𝔫R hP𝔫
  have hW₀ : ∀ (w : NormFunctor.WQ q m) i, w • laurentFamilyQuotBot (M := l ^ n) s0 η0 (c n) i = laurentFamilyQuotBot s0 η0 (c n) (w • i) := fun w i =>
    NormFunctor.DiamondLaurentRingMaps.fam_smul s0 _ (c n) (hc n) w i
  exact NormFunctor.NormExactnessAtLevel.norm_exact_at_level hC hg hN θ L e₀ hLtr hsc hdl htp hwy hnt _ hP (coefficientCondition_of_nilpotent L s0 η0 (c n) hk) hU1 hW₀ hN₀ 𝔫 ϖ0 v r b
    (Λ.κ n) (nil_max h𝔫) (filt_bot hF) hcb hP𝔫 hϖ

end NormFunctor.NormAtLevel

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open NormFunctor (ratioNormIdeal diamondEliminationIdeal uniformizerVariablesPowIdeal)
open Classicality
open scoped Classical

noncomputable section
namespace NormFunctor.C

theorem normFunctor_exact_all (h1 : NormFunctor.HSetFunctionStatements.TameC1) (h3 : NormFunctor.HSetFunctionStatements.DegreeZeroIwahoriComplex) : NormFunctor.NormFunctorExactStatement.DExAll := by
  intro l _ h
  refine ⟨fun κ => max (κ + NormFunctor.FiD.monCnt (Fin h) κ)
    (Classical.choose (NormFunctor.C.unip_holds l (κ + NormFunctor.FiD.monCnt (Fin h) κ) κ Fact.out)), ?_⟩
  intro E fd A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ _ 𝒬 𝒞 e hC c hg hN hη hO hc hT n hκ hn
  obtain ⟨ϖ, ⟨hϖ1, hϖ2⟩, hϖ0, v, u, hu, h2v⟩ := NormFunctor.UniformizerDividesEll.exists_uniformizer_two_eq_pow_mul_unit fd
  have hκ0 : 0 < Λ.κ n := Nat.pos_of_ne_zero hκ
  obtain ⟨hfinA, hlocA, hF, -⟩ := NormFunctor.FiniteLevelQuotient.lev_aux fd hϖ1 hϖ0 hu h2v
    (by omega : 0 < Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v) hκ0
    (uniformizerVariablesPowIdeal ϖ h (Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v) (Λ.κ n))
    (NormFunctor.FiniteLevelQuotient.lev_eq ϖ h (Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v) (Λ.κ n))
  haveI := hfinA
  haveI := hlocA
  have hϖJ : algebraMap (OE E) A ϖ ∈ J := hO ϖ hϖ1
  have hκb : Λ.κ n ≤ Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v := Nat.le_add_right _ _
  have h𝔫κ : ((Ideal.span (Set.range (MvPowerSeries.X : Fin h → PS E h))).map
      (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h (Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v) (Λ.κ n)))) ^ Λ.κ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  have hϖ : NormFunctor.PolynomialAlgebraKernel.thAm hη hϖJ hκb (algebraMap (OE E) _ ϖ) ^ Λ.κ n = 0 := by
    rw [NormFunctor.PolynomialAlgebraKernel.thAm_C, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hϖJ _
  exact NormFunctor.NormAtLevel.normAt h1 h3 hC hg hN hc hT n _ (NormFunctor.PolynomialAlgebraKernel.thAm hη hϖJ hκb) (fun o => NormFunctor.PolynomialAlgebraKernel.thAm_C hη hϖJ hκb o)
    (fun a => Ideal.Quotient.mk _ (MvPowerSeries.X a)) (fun a => NormFunctor.PolynomialAlgebraKernel.thAm_X hη hϖJ hκb a) _
    (fun a => Ideal.mem_map_of_mem (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h (Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n) * v) (Λ.κ n)))
      (Ideal.subset_span (Set.mem_range_self (f := (MvPowerSeries.X : Fin h → PS E h)) a))) (Λ.κ n) h𝔫κ _ v (NormFunctor.FiD.monCnt (Fin h) (Λ.κ n)) _ hF
    le_rfl hϖ (Λ.κ n + NormFunctor.FiD.monCnt (Fin h) (Λ.κ n)) (NormFunctor.UniformizerDividesEll.l_zero (NormFunctor.UniformizerDividesEll.dvd_l hϖ1 hϖ2 h2v _ _))
    ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)

end NormFunctor.C

end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality NormFunctor.DegreeZeroCoinduction
open scoped Classical

noncomputable section
namespace NormFunctor.DiamondGroupRingFreeness

section psi
variable {O E ι' B Y : Type} [AddCommGroup E] [Finite E] [CommRing B] [AddCommGroup Y]

theorem coeff_symm (f : E →₀ B) : (AddMonoidAlgebra.coeffAddEquiv.symm f : AddMonoidAlgebra B E).coeff = f := by
  rw [← AddMonoidAlgebra.coeffAddEquiv_apply, AddEquiv.apply_symm_apply]

theorem efs (f : E → B) (e : E) : (Finsupp.equivFunOnFinite.symm f) e = f e :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) e

def funEquivAddMonoidAlgebra (lam : Y ≃+ (ι' → B)) : (O × E → Y) ≃+ (O × ι' → AddMonoidAlgebra B E) where
  toFun F p := AddMonoidAlgebra.coeffAddEquiv.symm (Finsupp.equivFunOnFinite.symm fun e => lam (F (p.1, e)) p.2)
  invFun G p := lam.symm fun i => (G (p.1, i)).coeff p.2
  left_inv F := by
    funext ⟨o, e⟩
    simp only [coeff_symm, efs]
    exact lam.symm_apply_apply _
  right_inv G := by
    funext ⟨o, i⟩
    apply AddMonoidAlgebra.coeff_injective
    ext e
    simp only [coeff_symm, efs, AddEquiv.apply_symm_apply]
  map_add' F F' := by
    funext p
    apply AddMonoidAlgebra.coeff_injective
    ext e
    simp only [coeff_symm, efs, Pi.add_apply, map_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem psi_coeff (lam : Y ≃+ (ι' → B)) (F : O × E → Y) (p : O × ι') (e : E) :
    (funEquivAddMonoidAlgebra lam F p).coeff e = lam (F (p.1, e)) p.2 := by
  simp only [funEquivAddMonoidAlgebra, AddEquiv.coe_mk, Equiv.coe_fn_mk, coeff_symm, efs]

theorem psi_smul {A : Type} [CommRing A] [Module A Y] (s : A →+* B) (lam : Y ≃+ (ι' → B))
    (hl : ∀ (x : A) y, lam (x • y) = s x • lam y) (x : A) (F : O × E → Y) :
    funEquivAddMonoidAlgebra lam (x • F) = (AddMonoidAlgebra.single (0 : E) (s x) : AddMonoidAlgebra B E) • funEquivAddMonoidAlgebra lam F := by
  funext p
  apply AddMonoidAlgebra.coeff_injective
  ext e
  rw [Pi.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single_mul_apply, psi_coeff, psi_coeff, neg_zero, zero_add,
    Pi.smul_apply, hl, Pi.smul_apply, smul_eq_mul]

theorem psi_shift (lam : Y ≃+ (ι' → B)) (y : E) (F : O × E → Y) :
    funEquivAddMonoidAlgebra lam (fun p => F (p.1, p.2 - y)) = (AddMonoidAlgebra.single y (1 : B) : AddMonoidAlgebra B E) • funEquivAddMonoidAlgebra lam F := by
  funext p
  apply AddMonoidAlgebra.coeff_injective
  ext e
  rw [Pi.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single_mul_apply, psi_coeff, psi_coeff, one_mul,
    neg_add_eq_sub]
end psi

section fr
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] [IsLocalRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ}
  (hg : Gd m tr l n ϖ u) (ht : HasTameStabilizers D Z l)

include ht in
theorem freeD0 (𝔟 : Ideal A) (hfin : Finite (A ⧸ 𝔟)) (hle : tr ≤ 𝔟) (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (hX : X.Fr 𝔟) :
    ∃ (κ' : Type) (u : M1 D Z tr hg X ≃+ (κ' →₀ AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n)))),
    (∀ (x : A) v, u (algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr x) • v) =
      (AddMonoidAlgebra.single (0 : Fin q × Fin m → ZMod (l ^ n)) (Ideal.Quotient.mk 𝔟 x) :
        AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) • u v) ∧
    ∀ y v, u ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) =
      (AddMonoidAlgebra.single (Pi.single y (1 : ZMod (l ^ n))) (1 : A ⧸ 𝔟) :
        AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) • u v := by
  obtain ⟨⟨ι', eX⟩⟩ := hX
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hg.hl.ne_zero⟩
  have hkill : ∀ x ∈ tr, ∀ v : X.X, x • v = 0 := fun x hx v => by
    apply eX.injective
    rw [map_smul, map_zero]
    ext i
    rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (eX v i)
    rw [← hc, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (hle hx)
  let P := Phi D Z tr hg ht X
  by_cases hnt : Nontrivial (A ⧸ 𝔟)
  · haveI := hnt
    haveI := X.fin
    haveI : Finite ι' := Finite.of_injective (fun i => eX.symm (Finsupp.single i 1))
      (eX.symm.injective.comp (Finsupp.single_left_injective one_ne_zero))
    haveI : IsLocalRing (A ⧸ 𝔟) := IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔟) Ideal.Quotient.mk_surjective
    have hlm : ((l : ℕ) : A ⧸ 𝔟) ∈ IsLocalRing.maximalIdeal (A ⧸ 𝔟) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      refine IsNilpotent.not_isUnit ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk 𝔟), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hle hg.hlt
    obtain ⟨hloc, hfinB⟩ := NormFunctor.LevelCochainFreeness.alg_loc (A := A ⧸ 𝔟) (ι := Fin q × Fin m) n hg.hl hlm
    let lam : CoefficientQuotient tr X ≃ₗ[A] (ι' → A ⧸ 𝔟) := ((Submodule.quotEquivOfEqBot _ (kill_bot tr hkill)).trans eX).trans
      (Finsupp.linearEquivFunOnFinite A (A ⧸ 𝔟) ι')
    have hl : ∀ (x : A) y, lam.toAddEquiv (x • y) = (Ideal.Quotient.mk 𝔟 x) • lam.toAddEquiv y := fun x y => by
      show lam (x • y) = Ideal.Quotient.mk 𝔟 x • lam y
      rw [map_smul]
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul, Ideal.Quotient.algebraMap_eq]
    let Ψ := funEquivAddMonoidAlgebra (O := Og D Z) (E := Fin q × Fin m → ZMod (l ^ n)) lam.toAddEquiv
    haveI := NormFunctor.IdealFunctionSpaces.pi_free (B := AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) (Og D Z × ι')
    let bs := Module.Free.chooseBasis (AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n)))
      (Og D Z × ι' → AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n)))
    refine ⟨_, (P.trans Ψ).trans bs.repr.toAddEquiv, fun x v => ?_, fun y v => ?_⟩
    · show bs.repr (funEquivAddMonoidAlgebra lam.toAddEquiv (P (_ • v))) = _ • bs.repr (funEquivAddMonoidAlgebra lam.toAddEquiv (P v))
      rw [Phi_smul, psi_smul (Ideal.Quotient.mk 𝔟) _ hl, map_smul]
    · show bs.repr (funEquivAddMonoidAlgebra lam.toAddEquiv (P (_ • v))) = _ • bs.repr (funEquivAddMonoidAlgebra lam.toAddEquiv (P v))
      have : P ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) =
          fun p => P v (p.1, p.2 - Pi.single y 1) := funext fun p => Phi_laurentDeltaUnit_smul D Z tr hg ht y v p.1 p.2
      rw [this, psi_shift, map_smul]
  · haveI : Subsingleton (A ⧸ 𝔟) := not_nontrivial_iff_subsingleton.1 hnt
    haveI : Subsingleton X.X := eX.toEquiv.subsingleton
    haveI : Subsingleton (CoefficientQuotient tr X) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Subsingleton.elim a b]⟩
    haveI : Subsingleton (M1 D Z tr hg X) := P.toEquiv.subsingleton
    exact ⟨Empty, ⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
end fr
end NormFunctor.DiamondGroupRingFreeness
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ diamondAugmentationIdeal)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open TameTaylorWilesSystems (Fv)

noncomputable section
namespace NormFunctor.InvariantLiftTransfer
open NormFunctor.IwahoriPowerInvariants NormFunctor.DeepLevelModule NormFunctor.DiamondLaurentRing NormFunctor.UnitOperatorAction NormFunctor.TameTraceKernel

section gen
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u) (hC : TameCoinduction ρ M u)
include H hC

theorem invEx (𝔠 𝔠' : Ideal T)
    (hinv : ∀ x ∈ fixedVectors₂ ρ (IwQ w m), (∀ σ : NormFunctor.WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) x - x ∈ 𝔠 • fixedVectors₂ ρ (IwQ w m)) →
      ∃ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), x - y ∈ 𝔠' • fixedVectors₂ ρ (IwQ w m))
    (x : IwahoriPowerModule H)
    (hx : ∀ σ : NormFunctor.WQ q m, NormFunctor.SphericalLevelModule.sMap H σ x - x ∈ ((diamondAugmentationIdeal (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) ⊔
      𝔠.map (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M))) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) :
    ∃ y, (Submodule.Quotient.mk x : NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H) - sphericalToIwahoriHom H hC y ∈
      (𝔠'.map (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H)) := by
  have hX : ∀ σ : NormFunctor.WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) - traceToIwahori (iwahoriPowerModuleEquiv H x) ∈
      𝔠 • fixedVectors₂ ρ (IwQ w m) := by
    intro σ
    have h := hx σ
    rw [Submodule.sup_smul, Submodule.mem_sup] at h
    obtain ⟨p, hp, r, hr, e⟩ := h
    have hp0 : traceToIwahori (iwahoriPowerModuleEquiv H p) = 0 := (kerIff H hC p).1 hp
    rw [← cRid_eq (T := T) (M := M) (q := q) (m := m)] at hr
    have hr1 := NormFunctor.LevelModuleComparison.traceToSpherical_mem_of_mem_extendedIdeal_smul H 𝔠 r hr
    rw [Ideal.map_id] at hr1
    have : hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) - traceToIwahori (iwahoriPowerModuleEquiv H x) =
        traceToIwahori (iwahoriPowerModuleEquiv H p) + traceToIwahori (iwahoriPowerModuleEquiv H r) := by
      rw [← map_add, ← map_add, e, map_sub, map_sub]
      rw [show traceToIwahori (iwahoriPowerModuleEquiv H (NormFunctor.SphericalLevelModule.sMap H σ x)) = hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) from
        NormFunctor.TraceToIwahoriLevel.tr_op H _ (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi σ) _]
    rw [this, hp0, zero_add]
    exact hr1
  obtain ⟨y, hy, hxy⟩ := hinv _ (tr_mem H _) hX
  obtain ⟨x₀, hx₀⟩ := exPre H hC ⟨y, hy⟩
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [inc_mk H hC _ x₀ hx₀, ← Submodule.Quotient.mk_sub]
  have hd : traceToIwahori (iwahoriPowerModuleEquiv H (x - x₀)) ∈ 𝔠' • fixedVectors₂ ρ (IwQ w m) := by
    rw [map_sub, map_sub, hx₀]; exact hxy
  have hk := (hC.kerT 𝔠' _ (iwahoriPowerModuleEquiv H (x - x₀)).2).1 hd
  obtain ⟨p, hp, k, hk, e⟩ := Submodule.mem_sup.1 hk
  have hpV : p ∈ IwahoriPowerFixed ρ M := Submodule.smul_le_right hp
  have hkV : k ∈ IwahoriPowerFixed ρ M := kerS_le H hk
  have hk0 : traceToIwahori (⟨k, hkV⟩ : IwahoriPowerFixed ρ M) = 0 := by
    have := hC.kerT ⊥ k hkV
    rw [Submodule.bot_smul, Submodule.bot_smul, bot_sup_eq, Submodule.mem_bot] at this
    exact this.2 hk
  have e2 : (Submodule.Quotient.mk (x - x₀) : NormFunctor.SphericalLevelModule.IwahoriLevelQuotient H) = Submodule.Quotient.mk ((iwahoriPowerModuleEquiv H).symm ⟨p, hpV⟩) := by
    rw [quotient_mk_eq_iff_trace_eq H hC, AddEquiv.apply_symm_apply]
    have : iwahoriPowerModuleEquiv H (x - x₀) = ⟨p, hpV⟩ + ⟨k, hkV⟩ := Subtype.ext e.symm
    rw [this, map_add, hk0, add_zero]
  rw [e2, mk_top H]
  have hc := NormFunctor.LevelModuleComparison.iwahoriPowerModuleEquiv_symm_mem_of_mem_smul H (a := RingHom.id T) 𝔠' ⟨p, hpV⟩ (by rw [Ideal.map_id]; exact hp)
  rw [cRid_eq] at hc
  exact Submodule.mem_map_of_mem hc
end gen

theorem transfer {A T T' N N' : Type} [CommRing A] [CommRing T] [CommRing T'] [AddCommGroup N] [Module T N]
    [AddCommGroup N'] [Module T' N'] (Λ : N ≃+ N') (a : A →+* T) (a' : A →+* T') (ha : Function.Surjective a)
    (hΛ : ∀ x n, Λ (a x • n) = a' x • Λ n) (S : Submodule T N) (S' : Submodule T' N') (hS : ∀ n, n ∈ S ↔ Λ n ∈ S')
    (𝔠 : Ideal A) (n : N) : n ∈ 𝔠.map a • S → Λ n ∈ 𝔠.map a' • S' := by
  intro h
  refine Submodule.smul_induction_on (p := fun n => Λ n ∈ 𝔠.map a' • S') h ?_ ?_
  · intro r hr s hs
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective a ha).1 hr
    rw [hΛ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem a' hx) ((hS s).1 hs)
  · intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
end NormFunctor.InvariantLiftTransfer
end
end
section

open scoped Classical
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact

noncomputable section
namespace NormFunctor.IwahoriInvariantApproximation

section spec
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ}
  (hg : Gd m tr l n ϖ u) (ht : HasTameStabilizers D Z l)

include hg ht in
theorem exists_spherical_sub_mem_smul (hC2 : NormFunctor.HSetFunctionStatements.TameC2) (𝔟 : Ideal A) (hfin : Finite (A ⧸ 𝔟)) (hle : tr ≤ 𝔟) (X : ChangeOfWeight.FiniteCoefficientModule A Unit)
    (hX : X.Fr 𝔟) (𝔠 𝔠' : Ideal A) (hb : 𝔟 ≤ 𝔠) (h2 : ∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') :
    ∀ x ∈ fixedVectors₂ (rX D Z tr X) (IwQ w m), (∀ σ : NormFunctor.WQ q m, hkG (rX D Z tr X) (IwQ w m) (IwQ w m) (permElementPi σ) x - x ∈
      𝔠.map (Ideal.Quotient.mk tr) • fixedVectors₂ (rX D Z tr X) (IwQ w m)) →
      ∃ y ∈ fixedVectors₂ (rX D Z tr X) (MaximalCompactAtQ w m), x - y ∈ 𝔠'.map (Ideal.Quotient.mk tr) • fixedVectors₂ (rX D Z tr X) (IwQ w m) := by
  intro x hx hσ
  obtain ⟨⟨ι', eX⟩⟩ := hX
  have hkill : ∀ x ∈ tr, ∀ v : X.X, x • v = 0 := fun x hx v => by
    apply eX.injective
    rw [map_smul, map_zero]
    ext i
    rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (eX v i)
    rw [← hc, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (hle hx)
  by_cases hnt : Nontrivial (A ⧸ 𝔟)
  · haveI := hnt
    haveI := X.fin
    haveI : Finite ι' := Finite.of_injective (fun i => eX.symm (Finsupp.single i 1))
      (eX.symm.injective.comp (Finsupp.single_left_injective one_ne_zero))
    let lam : CoefficientQuotient tr X ≃ₗ[A] (ι' → A ⧸ 𝔟) := ((Submodule.quotEquivOfEqBot _ (kill_bot tr hkill)).trans eX).trans
      (Finsupp.linearEquivFunOnFinite A (A ⧸ 𝔟) ι')
    let Λ : kernelInvariantFunctions D Z (A ⧸ tr) (CoefficientQuotient tr X) ≃+ kernelInvariantFunctions D Z (A ⧸ 𝔟) (ι' → A ⧸ 𝔟) :=
      { toFun := fun f => ⟨fun z => lam (f.1 z), fun k hk hp z => by simp only [f.2 k hk hp z]⟩
        invFun := fun f => ⟨fun z => lam.symm (f.1 z), fun k hk hp z => by simp only [f.2 k hk hp z]⟩
        left_inv := fun f => Subtype.ext (funext fun z => lam.symm_apply_apply _)
        right_inv := fun f => Subtype.ext (funext fun z => lam.apply_symm_apply _)
        map_add' := fun f g => Subtype.ext (funext fun z => map_add lam _ _) }
    have hρ : ∀ g f, Λ (rX D Z tr X g f) = kernelInvariantFunctionsRep D Z (A ⧸ 𝔟) (ι' → A ⧸ 𝔟) g (Λ f) := fun _ _ => rfl
    have hfix : ∀ J f, f ∈ fixedVectors₂ (rX D Z tr X) J ↔ Λ f ∈ fixedVectors₂ (kernelInvariantFunctionsRep D Z (A ⧸ 𝔟) (ι' → A ⧸ 𝔟)) J := fun J f => by
      rw [NormFunctor.InvariantFunctionsHeckeSums.mem_fixS_iff, NormFunctor.InvariantFunctionsHeckeSums.mem_fixS_iff]
      refine forall₂_congr fun g _ => ?_
      rw [← hρ]; exact Λ.injective.eq_iff.symm
    have hΛ : ∀ (c : A) f, Λ (Ideal.Quotient.mk tr c • f) = Ideal.Quotient.mk 𝔟 c • Λ f := fun c f =>
      Subtype.ext (funext fun z => by
        show lam (Ideal.Quotient.mk tr c • f.1 z) = Ideal.Quotient.mk 𝔟 c • lam (f.1 z)
        rw [qsmul, map_smul]
        funext i
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul, Ideal.Quotient.algebraMap_eq])
    have hΛ' : ∀ (c : A) f, Λ.symm (Ideal.Quotient.mk 𝔟 c • f) = Ideal.Quotient.mk tr c • Λ.symm f := fun c f => by
      apply Λ.injective; rw [hΛ, Λ.apply_symm_apply, Λ.apply_symm_apply]
    have hhk : ∀ (σ : NormFunctor.WQ q m) f, Λ (hkG (rX D Z tr X) (IwQ w m) (IwQ w m) (permElementPi σ) f) =
        hkG (kernelInvariantFunctionsRep D Z (A ⧸ 𝔟) (ι' → A ⧸ 𝔟)) (IwQ w m) (IwQ w m) (permElementPi σ) (Λ f) := by
      intro σ f
      have hfin' := ((hypL_rX D Z tr hg X).exact.1 (IwQ w m) (by simp) (IwQ w m) (by simp) (permElementPi σ)).1
      have := Fintype.ofFinite (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwQ w m) (permElementPi σ))
      rw [hkG, hkG, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum]
      rfl
    have hlT : ((l : A ⧸ 𝔟)) ^ n = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔟), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hle hg.hlt
    have hcond : ∀ c : A ⧸ 𝔟, 2 * c ∈ 𝔠.map (Ideal.Quotient.mk 𝔟) → c ∈ 𝔠'.map (Ideal.Quotient.mk 𝔟) := by
      intro c hc
      obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
      have e2 : (2 : A ⧸ 𝔟) * Ideal.Quotient.mk 𝔟 c0 = Ideal.Quotient.mk 𝔟 (2 * c0) := by rw [map_mul, map_ofNat]
      rw [e2, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hb] at hc
      exact Ideal.mem_map_of_mem _ (h2 c0 hc)
    obtain ⟨y', hy', hxy'⟩ := hC2 F q m w l n ϖ u ℋ Z K D (A ⧸ 𝔟) ι' hg.hl hg.htw hg.hm hlT ht
      (𝔠.map (Ideal.Quotient.mk 𝔟)) (𝔠'.map (Ideal.Quotient.mk 𝔟)) hcond (Λ x) ((hfix _ x).1 hx) (fun σ => by
        rw [← hhk, ← map_sub]
        exact NormFunctor.InvariantLiftTransfer.transfer Λ _ _ Ideal.Quotient.mk_surjective hΛ _ _ (hfix _) 𝔠 _ (hσ σ))
    refine ⟨Λ.symm y', (hfix _ _).2 (by rw [Λ.apply_symm_apply]; exact hy'), ?_⟩
    have := NormFunctor.InvariantLiftTransfer.transfer Λ.symm _ _ Ideal.Quotient.mk_surjective hΛ' _ _
      (fun f => by rw [hfix, Λ.apply_symm_apply]) 𝔠' (Λ x - y') hxy'
    rwa [map_sub, Λ.symm_apply_apply] at this
  · haveI : Subsingleton (A ⧸ 𝔟) := not_nontrivial_iff_subsingleton.1 hnt
    haveI : Subsingleton X.X := eX.toEquiv.subsingleton
    haveI : Subsingleton (CoefficientQuotient tr X) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Subsingleton.elim a b]⟩
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [Subsingleton.elim (x - 0) 0]
    exact Submodule.zero_mem _
end spec
end NormFunctor.IwahoriInvariantApproximation
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ diamondAugmentationIdeal ratioNormIdeal)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality NormFunctor.InclusionProjectionComplex NormFunctor.LevelComplexExactness
open scoped Classical

noncomputable section
namespace NormFunctor.TrivialGroupKernelComparison

section parts
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hg : Gd m tr l n ϖ u)
  (ht : HasTameStabilizers D Z l)

include hg ht in
theorem tc1 (hC1 : NormFunctor.HSetFunctionStatements.TameC1) (hfin : Finite (A ⧸ tr)) (X : ChangeOfWeight.FiniteCoefficientModule A Unit) :
    NormFunctor.TameTraceKernel.TameCoinduction (rX D Z tr X) (l ^ n) u := by
  have hlT : ((l : A ⧸ tr)) ^ n = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk tr), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hg.hlt
  obtain ⟨h1, h2, h3, h4⟩ := hC1 F q m w l n ϖ u ℋ Z K D (A ⧸ tr) (CoefficientQuotient tr X) hg.hl hg.htw hg.hm hlT ht
  exact ⟨h1, h2, h3, h4⟩

include ht in
theorem coindJ (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (j : ℕ) : ∃ (Y : Type) (_ : AddCommGroup Y)
    (i : (C1 D Z tr hg X).X j →+ ((Fin q × Fin m → ZMod (l ^ n)) → Y))
    (r : ((Fin q × Fin m → ZMod (l ^ n)) → Y) →+ (C1 D Z tr hg X).X j), (∀ v, r (i v) = v) ∧
    (∀ y v e, i ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) e = i v (e - Pi.single y 1)) ∧
    ∀ y (f : (Fin q × Fin m → ZMod (l ^ n)) → Y), r (fun e => f (e - Pi.single y 1)) =
      (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • r f := by
  cases j with
  | zero => exact NormFunctor.DegreeZeroCoinduction.coind0 D Z tr hg ht X
  | succ j => exact ⟨PUnit, inferInstance, 0, 0, fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl,
      fun _ _ => Subsingleton.elim _ _⟩

include ht in
theorem free_over_diamond_algebra [IsLocalRing A] (𝔟 : Ideal A) (hfin : Finite (A ⧸ 𝔟)) (hle : tr ≤ 𝔟) (X : ChangeOfWeight.FiniteCoefficientModule A Unit)
    (hX : X.Fr 𝔟) (j : ℕ) :
    ∃ (κ' : Type) (u : (C1 D Z tr hg X).X j ≃+ (κ' →₀ AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n)))),
    (∀ (x : A) v, u (algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (Ideal.Quotient.mk tr x) • v) =
      (AddMonoidAlgebra.single (0 : Fin q × Fin m → ZMod (l ^ n)) (Ideal.Quotient.mk 𝔟 x) :
        AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) • u v) ∧
    ∀ y v, u ((Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n) y : Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) • v) =
      (AddMonoidAlgebra.single (Pi.single y (1 : ZMod (l ^ n))) (1 : A ⧸ 𝔟) :
        AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) • u v := by
  cases j with
  | zero => exact NormFunctor.DiamondGroupRingFreeness.freeD0 D Z tr hg ht 𝔟 hfin hle X hX
  | succ j =>
    have : Subsingleton (Empty →₀ AddMonoidAlgebra (A ⧸ 𝔟) (Fin q × Fin m → ZMod (l ^ n))) :=
      ⟨fun a b => Finsupp.ext fun i => i.elim⟩
    exact ⟨Empty, ⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

include ht in
theorem invJ (hT : ∀ X : ChangeOfWeight.FiniteCoefficientModule A Unit, NormFunctor.TameTraceKernel.TameCoinduction (rX D Z tr X) (l ^ n) u) (hC2 : NormFunctor.HSetFunctionStatements.TameC2)
    (𝔟 : Ideal A) (hfin : Finite (A ⧸ 𝔟)) (hle : tr ≤ 𝔟) (X : ChangeOfWeight.FiniteCoefficientModule A Unit) (hX : X.Fr 𝔟) (j : ℕ)
    (𝔠 𝔠' : Ideal A) (hb : 𝔟 ≤ 𝔠) (h2 : ∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') (x : cX D Z tr hg X j)
    (hx : ∀ σ : NormFunctor.WQ q m, sJ D Z tr hg X σ j x - x ∈ ((diamondAugmentationIdeal (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) ⊔
      𝔠.map ((algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n))).comp (Ideal.Quotient.mk tr))) • ⊤ :
        Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X j))) :
    ∃ y, Submodule.Quotient.mk x - gradedInclusion D Z tr hg hT X j y ∈
      (𝔠'.map ((algebraMap (A ⧸ tr) (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n))).comp (Ideal.Quotient.mk tr)) • ⊤ :
        Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) _) := by
  cases j with
  | zero =>
    rw [← Ideal.map_map] at hx ⊢
    exact NormFunctor.InvariantLiftTransfer.invEx (hypL_rX D Z tr hg X) (hT X) (𝔠.map (Ideal.Quotient.mk tr)) (𝔠'.map (Ideal.Quotient.mk tr))
      (NormFunctor.IwahoriInvariantApproximation.exists_spherical_sub_mem_smul D Z tr hg ht hC2 𝔟 hfin hle X hX 𝔠 𝔠' hb h2) x hx
  | succ j =>
    have := quo_sub (diamondAugmentationIdeal (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) • ⊤ :
      Submodule (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (cX D Z tr hg X (j + 1)))
    exact ⟨0, by rw [Subsingleton.elim (_ - _) 0]; exact Submodule.zero_mem _⟩
end parts

section hk
variable {A : Type} [CommRing A] {X Y : ChangeOfWeight.FiniteCoefficientModule A Unit}

def trivialKernelHom (ψ : Unit → (X.X →ₗ[A] Y.X)) : ChangeOfWeight.FiniteCoefficientModule.Hom (X.res (1 : Unit →* Unit)) (Y.res 1) :=
  ⟨ψ (), fun d v => by
    show ψ () (X.act ((1 : Unit →* Unit) d) v) = Y.act ((1 : Unit →* Unit) d) (ψ () v)
    simp only [MonoidHom.one_apply, map_one]
    rfl⟩

omit [CommRing A] in
theorem fs_unit {V : Type} [AddCommMonoid V] (g : Unit ⧸ (⊤ : Subgroup Unit) → V) : ∑ᶠ x, g x = g 1 := by
  have hs : ∀ x : Unit ⧸ (⊤ : Subgroup Unit), x = 1 := fun x => QuotientGroup.induction_on x fun _ => rfl
  exact finsum_eq_single g 1 fun x hx => absurd (hs x) hx
end hk
end NormFunctor.TrivialGroupKernelComparison
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ diamondAugmentationIdeal ratioNormIdeal)
open NormFunctor.HSetFunctionStatements (kernelInvariantFunctions kernelInvariantFunctionsRep fnLev HasTameStabilizers)
open NormFunctor.LevelFunctorShortExact NormFunctor.DegreeZeroLevelComplexes NormFunctor.WeylActionNaturality NormFunctor.InclusionProjectionComplex NormFunctor.LevelComplexExactness NormFunctor.TrivialGroupKernelComparison
open scoped Classical

noncomputable section
namespace NormFunctor.LevelConstruction

section lvl
variable {F : Type} [Field F] [NumberField F] {q m : ℕ}
  {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ℋ : Type} [Group ℋ] {K : Subgroup ℋ} (D : HyperspecialFactorData w m ℋ K) (Z : Type) [MulAction ℋ Z]
  {A : Type} [CommRing A] [IsLocalRing A] (tr : Ideal A) {l n : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ}
  (hg : Gd m tr l n ϖ u) (ht : HasTameStabilizers D Z l) (hT : ∀ X : ChangeOfWeight.FiniteCoefficientModule A Unit, NormFunctor.TameTraceKernel.TameCoinduction (rX D Z tr X) (l ^ n) u)
  (hC2 : NormFunctor.HSetFunctionStatements.TameC2)

def lvl : ChangeOfWeight.FunctorialTaylorWilesLevel A (Classicality.LevelLaurentRing (A ⧸ tr) q m (l ^ n)) (A ⧸ tr) (Classicality.PlaceRankIndex q m) (NormFunctor.WQ q m) Unit Unit Unit Unit 1
    (Ideal.Quotient.mk tr) (algebraMap _ _) (l ^ n) (Classicality.laurentDeltaUnit (A ⧸ tr) q m (l ^ n)) where
  tr := tr
  tr_a _ hx := Ideal.Quotient.eq_zero_iff_mem.2 hx
  C₁ X := C1 D Z tr hg X
  C₀ X := C0 D Z tr X
  map₁ f := map1 D Z tr hg f
  map₀ f := sphericalLevelCochainMap D Z tr f
  comp₁ f g j v := comp1J D Z tr hg f g _ rfl j v
  comp₀ f g j v := comp0J D Z tr f g _ rfl j v
  smul₁ _ x j v := smul1J D Z tr hg x _ rfl j v
  smul₀ _ x j v := smul0J D Z tr x _ rfl j v
  add₁ f g j v := map1_add D Z tr hg f g _ rfl j v
  exact₁ f g hs hY j := exact1J D Z tr hg f g hs hY j
  exact₀ f g hs hY j := exact0J D Z tr f g hs hY j
  s σ X j := sJ D Z tr hg X σ j
  inc X j := gradedInclusion D Z tr hg hT X j
  pr X j := prJ D Z tr hg X j
  fix σ f := NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) σ f
  perm σ y := NormFunctor.DiamondLaurentRing.smul_del (NormFunctor.WQ q m) σ y
  s_d _ _ _ _ := rfl
  s_nat σ := fun {_ _} f j v => sJ_naturality D Z tr hg σ f j v
  s_smul σ _ j r v := sJ_smul_sub_mem_normI_smul_top D Z tr hg σ j r v
  s_one _ j v := sJ_one₂ D Z tr hg j v
  s_mul σ τ _ j v := sJ_mul_sub_mem_normI_smul_top D Z tr hg σ τ j v
  projDifferential _ _ _ := rfl
  auxiliary_compatibility f j v := prJ_naturality D Z tr hg f j v
  projSmul _ j c v := prJ_algebraMap_smul D Z tr hg j c v
  projSurjective _ j := prJ_surjective D Z tr hg hT j
  inclusionProj _ j v := gradedInclusion_prJ D Z tr hg hT j v
  inc_inj _ j 𝔠 y hy := mem_smul_top_of_gradedInclusion_mem D Z tr hg hT j 𝔠 y hy
  coind X j := coindJ D Z tr hg ht X j
  cls _ := ()
  cls_k _ := rfl
  emb := 1
  IwG := ⊤
  iwahori_emb_mem _ _ := Subgroup.mem_top _
  iwahori_surjective _ _ := ⟨(), rfl, rfl⟩
  R0 := ⊤
  R0_a _ := Subring.mem_top _
  R0_δ _ := Subring.mem_top _
  hk _ _ ψ _ _ j := ((map1 D Z tr hg (trivialKernelHom ψ)).f j).toAddMonoidHom
  hk₀ _ _ ψ _ _ j := ((sphericalLevelCochainMap D Z tr (trivialKernelHom ψ)).f j).toAddMonoidHom
  hecke_comm_differential _ _ ψ _ _ j v := (map1 D Z tr hg (trivialKernelHom ψ)).comm j v
  hk_lin _ _ ψ _ _ j x v := ((map1 D Z tr hg (trivialKernelHom ψ)).f j).map_smul _ v
  hk_add _ _ ψ ψ' _ _ _ _ _ _ j v := map1_add D Z tr hg (trivialKernelHom ψ) (trivialKernelHom ψ') (trivialKernelHom (ψ + ψ')) rfl j v
  hk_smul _ _ ψ _ _ c _ _ j v := iwahoriPowerComplexMap_eq_smul_of_eq_smul D Z tr hg c (trivialKernelHom ψ) (trivialKernelHom (c • ψ)) rfl j v
  hecke_natural _ _ _ f ψ _ _ _ _ j v := comp1J D Z tr hg (trivialKernelHom ψ) (f.res 1) (trivialKernelHom fun g => f.1.comp (ψ g)) rfl j v
  hecke_naturality_source _ _ _ f ψ _ _ _ _ j v := comp1J D Z tr hg (f.res 1) (trivialKernelHom ψ) (trivialKernelHom fun g => (ψ g).comp f.1) rfl j v
  hk_conv _ _ _ ψ₁ ψ₂ χ _ _ _ _ _ _ hχ j v := comp1J D Z tr hg (trivialKernelHom ψ₂) (trivialKernelHom ψ₁) (trivialKernelHom χ) (by
    show χ () = _
    rw [hχ (), fs_unit]
    rfl) j v
  hk_s _ _ ψ _ _ σ j v := (sJ_naturality D Z tr hg σ (trivialKernelHom ψ) j v).symm
  hecke_comm_projection _ _ ψ _ _ j v := prJ_naturality D Z tr hg (trivialKernelHom ψ) j v
  freeD 𝔟 hfin hle X hX j := free_over_diamond_algebra D Z tr hg ht 𝔟 hfin hle X hX j
  inv 𝔟 hfin hle X hX j 𝔠 𝔠' hb h2 x hx := invJ D Z tr hg ht hT hC2 𝔟 hfin hle X hX j 𝔠 𝔠' hb h2 x hx
end lvl
end NormFunctor.LevelConstruction

namespace NormFunctor.C

theorem degreeZero_iwahori_complex_holds : NormFunctor.HSetFunctionStatements.DegreeZeroIwahoriComplex := by
  intro hC1 hC2 F _ _ q m w l n ϖ u ℋ Z _ _ K D A _ _ tr hfin hl htw hm hlt ht
  have hg : Gd m tr l n ϖ u := ⟨hl, htw, hm, hlt⟩
  have hT := fun X => NormFunctor.TrivialGroupKernelComparison.tc1 D Z tr hg ht hC1 hfin X
  refine ⟨NormFunctor.LevelConstruction.lvl D Z tr hg ht hT hC2, rfl, fun X => eq1 D Z tr hg X, fun X j hj => ?_,
    fun X c v z => val1_algebraMap_smul D Z tr hg c v z, fun X y v z => val1_laurentDeltaUnit_smul D Z tr hg y v z,
    fun X y v z Ys hD => val_t D Z tr hg y v Ys hD z, fun X σ v z Ys hD => val_s D Z tr hg σ v Ys hD z,
    fun X X' f v z => m1_val D Z tr hg f v z⟩
  cases j with
  | zero => exact absurd rfl hj
  | succ j => exact inferInstanceAs (Subsingleton PUnit)
end NormFunctor.C
end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality NormFunctor.DoubleCosetFunctionSum NormFunctor.NormSubfunctorInclusion NormFunctor.NormsAsLevelFunctions NormFunctor.NormsToLevelFunctions CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.LevelDatumExistence
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {ℰ : PrimeToPFunctor A Γ U (𝒬.R J)}

theorem exists_cochainPackage_of_norm_exact [Fact l.Prime] [SMulCommClass Γ ℋ Z] (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J)
    (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
    (hW : ∀ n (w : NormFunctor.WQ q m) i, w • 𝒬.P J η c n i = 𝒬.P J η c n (w • i))
    (hE : IsElim 𝒞 ℰ (l ^ ·) (𝒬.δ J) (𝒬.P J η c)) (hex : ∀ n, NormEx hC hg hN n) (h1 : NormFunctor.HSetFunctionStatements.TameC1) (ht : 𝒬.Tame Z) :
    ∃ Pk : CochainPackage 𝒬 J Γ Z η c, Pk.𝒞 = 𝒞 ∧ HEq Pk.e e :=
  ⟨{ 𝒞 := 𝒞
     e := e
     hC := hC
     ℰ := EliminationQuotient hE
     hE := isElim_eliminationQuotient hE
     𝒟 := NormFunctorSystem hC hg hN hex
     s := eliminationWeylOperator hC hg hN hW hE
     i := normInclusionElimination hC hg hN hE hex
     hD := isNorm hC hg hN hW hE hex
     weylOperator₃ := fun n σ X x x' Y hY hx' => by
       show Submodule.Quotient.mk ((levelWithWeylOperators hC hg n).s σ X x) = Submodule.Quotient.mk x'
       exact congrArg _ (hC.inj n X (funext fun z => (WeylValueOnFunctions.wey_apply_eq_sum_translates hC n X hg σ Y hY x z).trans (hx' z).symm))
     g := gMap hC hg h1 ht hN
     g_inj := fun n X _ hη => gMap_inj hC hg h1 ht hN n X hη
     g_val := fun n X _ hη v x Y hY hYK hv z => by
       refine gMap_val hC hg h1 ht hN n X hη v x Y hY hYK ?_ z
       have := map_sum (Submodule.mkQ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V))
         (fun w => (levelWithWeylOperators hC hg n).s w X x) Finset.univ
       exact (congrArg (Submodule.mkQ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V))
         ((levelWithWeylOperators hC hg n).nrm_apply X x)).trans (this.trans hv.symm) }, rfl, HEq.rfl⟩

section top
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

theorem l_mem {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] {J : Ideal A}
    (hO : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ J) : (l : A) ∈ J := by
  have := hO (l : OE E) norm_natCast_coefficientRing_lt_one
  rwa [map_natCast] at this

end top

section lev
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A}

theorem o_kill (n : ℕ) {x : A} (hx : x ∈ J ^ Λ.κ n) : 𝒬.o J n x = 0 := by
  show algebraMap (𝒬.T J n) (𝒬.R J n) (MvPolynomial.C (Ideal.Quotient.mk (J ^ Λ.κ n) x)) = 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hx, map_zero, map_zero]

theorem good (hm : 0 < m) (hl : (l : A) ∈ J) (hκ : ∀ n, Λ.κ n = 0 ∨ Λ.κ n ≤ n) : HeckeValueSums.Good 𝒬 J := by
  refine ⟨hm, fun n => ?_⟩
  have h0 : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (J ^ Λ.κ n)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    rcases hκ n with h | h
    · rw [h, pow_zero, Ideal.one_eq_top]; trivial
    · exact Ideal.pow_le_pow_right h (Ideal.pow_mem_pow hl n)
  rw [← map_natCast (MvPolynomial.C (σ := 𝒬.I n) (R := A ⧸ J ^ Λ.κ n)), h0, map_zero]

theorem sub_zero_ring (n : ℕ) (h0 : Λ.κ n = 0) : Subsingleton (𝒬.R J n) := by
  have : Subsingleton (A ⧸ J ^ Λ.κ n) := by
    rw [h0, pow_zero, Ideal.one_eq_top]; exact Ideal.Quotient.subsingleton_iff.2 rfl
  have : Subsingleton (𝒬.T J n) := inferInstanceAs (Subsingleton (MvPolynomial _ (A ⧸ J ^ Λ.κ n)))
  exact inferInstanceAs (Subsingleton (AddMonoidAlgebra (𝒬.T J n) _))
end lev

section lev2
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A}
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem normElim (hη : ∀ a, η a ∈ J) (hl : (l : A) ∈ J) (hlp : l.Prime) (n : ℕ)
    (hn : Λ.κ n = 0 ∨ Classical.choose (NormFunctor.C.unip_holds l (Λ.κ n) (Λ.κ n) hlp) ≤ n) :
    ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) := by
  rcases hn with h0 | hn
  · have := sub_zero_ring (𝒬 := 𝒬) (J := J) n h0
    intro x _
    rw [Subsingleton.elim x 0]; exact zero_mem _
  · have hlk : (l : 𝒬.R J n) ^ Λ.κ n = 0 := by
      rw [← map_natCast (𝒬.o J n), ← map_pow]; exact o_kill n (Ideal.pow_mem_pow hl _)
    have hnk : (J.map (𝒬.o J n)) ^ Λ.κ n = ⊥ := by
      rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; intro x hx; exact o_kill n hx
    exact (Classical.choose_spec (NormFunctor.C.unip_holds l (Λ.κ n) (Λ.κ n) hlp) n hn (𝒬.R J n) (PlaceRankIndex q m) (J.map (𝒬.o J n))
      (𝒬.δ J n) (𝒬.P J η c n) hlk hnk fun i => PackageSwapEquivalence.fam_mem 𝒬 J n η hη c i).2

variable {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)}
  {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} [Fact l.Prime] [SMulCommClass Γ ℋ Z]

theorem normExact_of_kappa_eq_zero (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J)
    (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)) (n : ℕ) (h0 : Λ.κ n = 0) :
    NormEx hC hg hN n := by
  have hX : ∀ X : ModuleCat.{0} A, Subsingleton (CoefficientReduction Λ J n X) := by
    intro X
    show Subsingleton (X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X))
    rw [h0, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    infer_instance
  have hs : ∀ X : ModuleCat.{0} A, Subsingleton (((normFunctorAtLevel hC hg hN n).obj X).V) := by
    intro X
    have : Subsingleton ((𝒞.F n).obj X).V := ⟨fun a b => hC.inj n X (Subsingleton.elim _ _)⟩
    have : Subsingleton ((levelWithWeylOperators hC hg n).C.obj X).V := this
    have hE : Subsingleton (((levelWithWeylOperators hC hg n).E (𝒬.P J η c n)).obj X).V := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with
      | H x => induction b using Submodule.Quotient.induction_on with
        | H y => exact congrArg _ (Subsingleton.elim x y)⟩
    exact ⟨fun a b => Subtype.ext (hE.elim a.1 b.1)⟩
  intro M N L _ _ _ _ _ _ φ ψ _ _ _ _ _
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩,
    fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩
end lev2

theorem packageExists_of_norm_exact_all (hEEx : Classicality.T.EEx) (hD : NormFunctor.NormFunctorExactStatement.DExAll) : Classicality.T.PackageExists := by
  intro l _ h'
  obtain ⟨n₁, hn₁⟩ := hEEx l h'
  obtain ⟨n₂, hn₂⟩ := hD l h'
  refine ⟨fun κ => max (n₁ κ) (max (n₂ κ) (max (Classical.choose (NormFunctor.C.unip_holds l κ κ Fact.out)) κ)), ?_⟩
  intro E fd A _ _ J η F _ _ q m U Λ ℋ Γ Z _ _ _ _ _ 𝒬 hη hO hm hS ht 𝒞 e hC c hc
  have hl := l_mem hO
  have hS1 : Classicality.T.Slow Λ n₁ := fun n => (hS n).imp id fun h => le_trans (le_max_left _ _) h
  obtain ⟨ℰ, hE⟩ := hn₁ E fd A J η F q m U Λ ℋ Γ Z 𝒬 hη hO hm hS1 ht 𝒞 e hC c
  have hg : HeckeValueSums.Good 𝒬 J := good hm hl fun n =>
    (hS n).imp id fun h => le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h
  have hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) := fun n =>
    normElim hη hl Fact.out n ((hS n).imp id fun h =>
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h)
  have hex : ∀ n, NormEx hC hg hN n := fun n => by
    by_cases h0 : Λ.κ n = 0
    · exact normExact_of_kappa_eq_zero hC hg hN n h0
    · have hn : n₂ (Λ.κ n) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ((hS n).resolve_left h0)
      exact hn₂ E fd A J η F q m U Λ ℋ Γ Z 𝒬 𝒞 e hC c hg hN hη hO hc ht n h0 hn
  exact exists_cochainPackage_of_norm_exact hC hg hN (fun n => PackageSwapEquivalence.fam_smul 𝒬 J n η c hc) hE hex NormFunctor.C.first_tame_condition_holds ht

end NormFunctor.LevelDatumExistence

namespace NormFunctor.C
theorem packageExists_of_quotient (h : Classicality.T.EEx) : Classicality.T.PackageExists :=
  NormFunctor.LevelDatumExistence.packageExists_of_norm_exact_all h (NormFunctor.C.normFunctor_exact_all NormFunctor.C.first_tame_condition_holds NormFunctor.C.degreeZero_iwahori_complex_holds)
end NormFunctor.C

end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open ArithmeticGroupCohomology (GLa)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)

noncomputable section
namespace NormFunctor.GaloisPointStep

theorem galStepE_holds₂ : NormFunctor.C.GalStepE := by
  intro L _ _ m l _ E D R' 𝒯 C₀ J S q s d N₁ dL W Γ ℓ θ' ε' Kf b Q Y 𝔍 Iw Cw U δ₀ Dn ix ixc iy gs hgs hOk hnp hL
    hF hblk hTrT hExistsGaloisClosureFrobenius hV hU hb hlev hDn hne ε₀ K₀ hε₀ hε₀1 hε₀c hK₀ hε'0 z hz hzn hza hzv hzη hup i hT
  subst hL
  obtain ⟨E', hE, z', t, hfd, hz', ht, htor⟩ := hT
  have hClos' : LimitClosureCondition (bothBlocksCondition 𝒯) C₀ D.pol D.F D.L (fun g => D.a g) := by rw [eq_false hnp]; exact hExistsGaloisClosureFrobenius
  set η : Fin q → OE E' := fun i => z' (constantLevelPolyPiHom Y (etaVariable E i)) with hηdef
  set xg : (ℕ → G) → OE E' := fun γ => z' fun n => ix n (γ n) with hxgdef
  set thg : (ℕ → G) → ℕ → OE E' := fun γ i => z' fun n => ixc n (γ n) i with hthgdef
  have hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0 := fun f hf =>
    Subtype.ext ((hz' f).trans (hzn f hf))
  set o₂ : OE E' := z' fun n => (Y n).up (gs n) with ho₂
  have ho₂0 : ‖((o₂ : OE E') : Ql l)‖ ≠ 0 := by rw [norm_ne_zero_iff, ho₂, hz']; exact hup
  obtain ⟨a₂, ha₂⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ho₂0))
    (show ‖(l : Ql l)‖ < 1 from LocalLiftingRing.norm_l)
  have hbk : ∀ k, ∀ᶠ n in (U : Filter ℕ), k ≤ b n := fun k => hU (hb.eventually (eventually_ge_atTop k))
  have hesy : ∀ᶠ n in (U : Filter ℕ), ∀ zz : Fin q × Fin m,
      ‖((elementarySymmetricValue (fun a => (t (zz.1, a) : OE E')) (zz.2.val + 1) : OE E') : Ql l) - θ' ((Y n).sph zz)‖ ≤ ε' ε₀ := by
    refine eventually_all.2 fun zz => ?_
    filter_upwards [hzv zz] with n hn
    rw [← ht zz, hz']; exact hn
  have hdel : ∀ zz : Fin q × Fin m, ‖((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1‖ ≤ ε' ε₀ := by
    intro zz
    have h1 : ‖((η zz.1 : OE E') : Ql l)‖ ≤ ε' ε₀ := by rw [hηdef, hz']; exact hzη _
    have h2 : ‖((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l)‖ ≤ 1 :=
      (InjectivityOfNearRoots.mem_padicClosureIntegers_iff _).1 (Subring.mem_inf.1 (((t zz)⁻¹ : (OE E')ˣ) : OE E').2).2
    have e : ((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1 =
        ((η zz.1 : OE E') : Ql l) * ((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) := by
      push_cast; ring
    rw [e, norm_mul]
    calc _ ≤ ε' ε₀ * 1 := mul_le_mul h1 h2 (norm_nonneg _) hε'0
      _ = ε' ε₀ := mul_one _
  have lev : ∀ K', ∃ S' ∈ U, ∃ x : ∀ n ∈ S', (Y n).T₁ →+* IntegersModPrimePow E' (max (Kf a₂ ε₀ K') K'),
      (∀ a : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
        x n hn (X (Sum.inl (a n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (a n)))) ∧
      ∀ᶠ n in (U : Filter ℕ), ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K' (t z : OE E'))
          (fun z => mkT E' K' (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
        ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf a₂ ε₀ K') K')) *
            x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1))) := by
    intro K'
    obtain ⟨S', hS', x, hx1, hx2⟩ := htor (max (Kf a₂ ε₀ K') K')
    refine ⟨S', hS', x, hx2, ?_⟩
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ a : (Y n).I, ((Y n).inj a).1.1 ∈ Cw n → ∀ hn : n ∈ S',
        HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a))) (θ' ((Y n).inj a)) := by
      refine UltrafilterUniformChoice.all_good U hne (fun n a => ((Y n).inj a).1.1 ∈ Cw n → ∀ hn : n ∈ S',
        HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a))) (θ' ((Y n).inj a))) fun a => ?_
      filter_upwards [hx2 a, hza a] with n hn1 hn2 hw hn
      exact ⟨z' fun n => X (Sum.inl (a n)), (hn1 hn).symm, by rw [hz']; exact hn2 hw⟩
    have hgev := PolynomialEvaluationLimit.g_ev Y U S' x z' hnull Γ ℓ iy hx2
    have e : (fun n => (Y n).up (gs n)) = fun n => (Y n).up (aeval (fun o : Option (Fin dL × Fin m) =>
        o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ) := funext fun n => by rw [hgs n]
    filter_upwards [hS', hall, hesy, hbk (max (Kf a₂ ε₀ K') K'), hgev] with n hnS hna hne' hnb hng
    obtain ⟨hJ, hC, hd, hu⟩ := hx1 n hnS
    have hgo : mkT E' (max (Kf a₂ ε₀ K') K') o₂ = x n hnS (rename Sum.inl (gs n)) := by
      rw [hgs n, hng hnS, ho₂, e]
    obtain ⟨ρ, hρ, hc⟩ := (hlev n).2.2.1.2 i a₂ ε₀ (max (Kf a₂ ε₀ K') K') K' E' hE (x n hnS)
      (fun z => (t z : OE E')) (fun z => 1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ)) hε₀ (le_max_left _ _) hnb hfd hJ hC
      (fun z => (t z).isUnit) ⟨o₂, hgo, ha₂.le⟩ hd hu (fun a hw => hna a hw hnS) hdel hne'
    exact ⟨hnS, ρ, hρ, fun a P φ h1 h2 h3 => by rw [GaloisPointCoefficients.signedTriangularPow_cast]; exact hc a P φ h1 h2 h3⟩
  have hinj : ∀ i, Function.Injective fun s => t (i, s) := by
    intro j
    obtain ⟨S', hS', x, hxa, hev⟩ := lev K₀
    obtain ⟨n, hnS, ρ, hρ, -⟩ := hev.exists
    have hφ := ((hlev n).2.2.2 j).2.1
    have hφG : (Q n).φ j ∈ Gal D.L := hφ.1
    have hφi : ((Q n).φ j)⁻¹ ∈ Gal D.L := inv_mem hφG
    refine InjectivityOfNearRoots.inj_of_near hOk.pos E' (R' ((Q n).φ j)) (ρ ((Q n).φ j)) (ρ ((Q n).φ j)⁻¹) (fun s => t (j, s)) ε₀
      hε₀c ?_ (fun a c => hρ.near _ hφG a c) (hρ.frob j) (hK₀.trans_le ((hlev n).2.2.2 j).2.2)
    rw [← hρ.hom _ hφG _ hφi, mul_inv_cancel, hρ.one]
  have hK : ∀ K, ∃ r : ℕ → G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∀ᶠ n in (U : Filter ℕ), TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE
      (fun s => mkT E' K (t s)) (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = mkT E' K (xg γ) ∧
        ∀ i, (r n (γ n)).toBlocks₁₁.charpoly.coeff i = mkT E' K (thg γ i) := by
    intro K
    obtain ⟨S', hS', x, hxa, hev⟩ := lev K
    have hr : ∀ n, ∃ r : G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
        TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
          (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
        ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf a₂ ε₀ K) K)) *
            x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1)))) →
        TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE (fun s => mkT E' K (t s))
          (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r ∧
        (∀ hn : n ∈ S', ∀ g ∈ Gal D.L, ∀ a P, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P →
          IsFrob D.L P g⁻¹ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf a₂ ε₀ K) K)) *
            x n hn (X (Sum.inl a))) ((r g).toBlocks₁₁.charpoly.coeff (m - (((Y n).inj a).2.val + 1)))) ∧
        ∀ j, (r ((Q n).φ j)⁻¹).toBlocks₁₁.charpoly =
          ∏ s, (Polynomial.X - Polynomial.C (mkT E' K (t (j, s) : OE E'))) := by
      intro n
      by_cases h : ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
          TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
            (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
          ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
            Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf a₂ ε₀ K) K)) *
              x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1)))
      · obtain ⟨hn, ρ, hρ, hc⟩ := h
        obtain ⟨r, hr1, hr2⟩ := NormFunctor.C.grIndM l E m q n D R' 𝒯 (Q n) ε₀ E' hE K _ _ ρ hOk hnp hF (hlev n).1 hTrT hblk hρ
        refine ⟨r, fun _ => ⟨hr1, fun hn' g hg a P hcw hov hfr => ?_, fun j => ?_⟩⟩
        · rw [hr2 g hg]
          have := hc a P g⁻¹ hcw hov hfr
          rwa [inv_inv] at this
        · rw [hr2 _ (inv_mem ((hlev n).2.2.2 j).2.1.1)]
          exact hρ.frob j
      · exact ⟨0, fun h' => absurd h' h⟩
    choose r hr using hr
    refine ⟨r, hev.mono fun n hn => (hr n hn).1, fun γ hγ => ?_⟩
    have hm : 0 < m := hOk.pos
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (U : Filter ℕ)) fun n => hDn n (γ n) (hγ n))
      with h1 | h2
    · obtain ⟨j, hj⟩ := FrobeniusCoefficientUltralimit.exists_eventually_of_eventually_exists U _ h1
      refine EventualEvaluationCases.eventually_trace_and_charpoly_coeff_eq U z' hnull hm (fun n => (r n (γ n)).toBlocks₁₁) (fun n => ix n (γ n)) (fun n => ixc n (γ n))
        (fun k n => X (Sum.inr (j, k))) (fun s => (t (j, s) : OE E')) (fun k => ht (j, k)) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hev, hj] with n hn hjn
        rw [hjn.1]; exact (hr n hn).2.2 j
      · filter_upwards [hj] with n hjn; exact hjn.2.1 ⟨0, hm⟩ rfl
      · filter_upwards [hj] with n hjn; exact hjn.2.2.1
      · filter_upwards [hj] with n hjn; exact hjn.2.2.2.1
      · filter_upwards [hj] with n hjn; exact hjn.2.2.2.2
    · obtain ⟨n0, w0, -⟩ := h2.exists
      obtain ⟨bw, a, hba⟩ := FrobeniusCoefficientUltralimit.choose_ev (α := fun n => Fin m → (Y n).I) ⟨(w0, (⊥ : Ideal Zb))⟩
        (fun n => ⟨fun _ => Classical.choice (hne n)⟩) U
        (fun n (b : AdelicSymplecticBasics.Pl D.L × Ideal Zb) (a : Fin m → (Y n).I) => b.1 ∈ Cw n ∧ TameTaylorWilesSystems.Ov b.1 b.2 ∧ IsFrob D.L b.2 (γ n)⁻¹ ∧
          (∀ k, ((Y n).inj (a k)).1.1 = b.1 ∧ ((Y n).inj (a k)).2 = k) ∧
          (∀ k : Fin m, k.val = 0 → ix n (γ n) = X (Sum.inl (a k))) ∧
          (∀ k : Fin m, ixc n (γ n) (m - (k.val + 1)) =
            (-1) ^ (k.val + 1) * (Ideal.absNorm b.1.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (a k))) ∧
          ixc n (γ n) m = 1 ∧ ∀ i > m, ixc n (γ n) i = 0)
        (h2.mono fun n ⟨w, P, a, h⟩ => ⟨(w, P), a, h⟩)
      have hcoef : ∀ k : Fin m, ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.charpoly.coeff (m - (k.val + 1)) =
          ((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm (bw n).1.asIdeal) k.val : ℤ) : Trc E' K) *
            mkT E' K (z' fun n => X (Sum.inl (a n k))) := by
        intro k
        filter_upwards [hxa (fun n => a n k), hev, hba] with n hn1 hn2 hb
        obtain ⟨hw, hov, hfr, hinj', -⟩ := hb
        have hgL : γ n ∈ Gal D.L := by simpa using inv_mem hfr.1
        have hc := (hr n hn2).2.1 hn2.1 (γ n) hgL (a n k) (bw n).2 (by rw [(hinj' k).1]; exact hw)
          (by rw [(hinj' k).1]; exact hov) hfr
        rw [(hinj' k).1, (hinj' k).2] at hc
        exact GaloisPointCoefficients.coef_step (le_max_right _ _) _ _ _ _ (hn1 hn2.1) hc
      refine EventualEvaluationCases.eventually_trace_eq_of_monic_coeff U z' hnull hm (fun n => (r n (γ n)).toBlocks₁₁) (fun n => ix n (γ n)) (fun n => ixc n (γ n))
        (fun k n => X (Sum.inl (a n k))) (fun n k => GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm (bw n).1.asIdeal) k)
        (fun n => GaloisPointCoefficients.signedTriangularPow_zero _) hcoef ?_ ?_ ?_ ?_
      · filter_upwards [hba] with n hb; exact hb.2.2.2.2.1 ⟨0, hm⟩ rfl
      · filter_upwards [hba] with n hb k; rw [hb.2.2.2.2.2.1 k, GaloisPointCoefficients.signedTriangularPow_cast]
      · filter_upwards [hba] with n hb; exact hb.2.2.2.2.2.2.1
      · filter_upwards [hba] with n hb; exact hb.2.2.2.2.2.2.2
  have key := CharpolyCoefficientReduction.galOfC NormFunctor.C.tame_commutation_holds NormFunctor.C.twLinM E m q D (bothBlocksCondition 𝒯) C₀ U Q Dn ε₀ E' hE t η xg thg hOk hfd hU
    (fun n => (hlev n).1) hε₀1 hClos' hV hinj hK
  obtain ⟨y, hy⟩ := key
  have e1 : (fun i (_ : Fin 1) => ((η i : OE E') : Ql l)) = fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)) := by
    funext i _; exact hz' _
  have e2 : (fun γ => ((xg γ : OE E') : Ql l)) = fun γ => z fun n => ix n (γ n) := by
    funext γ; exact hz' _
  have e3 : (fun γ i => ((thg γ i : OE E') : Ql l)) = fun γ i => z fun n => ixc n (γ n) i := by
    funext γ i; exact hz' _
  rw [e1, e2, e3] at hy
  exact ⟨y, hy⟩

end NormFunctor.GaloisPointStep
end
end
section

noncomputable section
namespace NormFunctor.C

theorem galStepE_holds : NormFunctor.C.GalStepE := NormFunctor.GaloisPointStep.galStepE_holds₂

end NormFunctor.C

end
end
