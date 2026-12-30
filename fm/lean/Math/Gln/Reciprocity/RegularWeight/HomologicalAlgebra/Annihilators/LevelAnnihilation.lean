import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AnnihilatorComparison
import Gln.Reciprocity.RegularWeight.GroupTheory.CentralSubgroups.FiniteIndexPreimage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ValuationKernelBounds
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.ProductRetract
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.GhostMapProducts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.QuotientOfProduct
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace LevelAnnihilationSplit
def LevKill : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d D : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m) (S : Finset (AdelicSymplecticBasics.Pl L))
  (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (A B : Type) [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra A B]
  (I : Ideal A) (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R I)) e (𝒢 σ : Type) [Group 𝒢] (jp : GLa L m →* 𝒢)
  (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
  (Iw : Set (AdelicSymplecticBasics.Pl L)) (ιx : ∀ n, (Y n).I → 𝒬.I n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (V : ProfiniteCoefficientModule A P.Δ) (eV : V.X ≃ₗ[A] (Fin d → B)) (ψ : ∀ n, (Y n).T₁ →+* 𝒬.R I n) (b : ℕ → ℕ)
  (𝔞 : ∀ n, Ideal (Y n).T₁),
  FiniteDimensional ℚ_[l] E → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e → GeneralLinearAtP l jp J P →
  (l : A) ∈ I → (∀ i, V.F i = I ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x,
    eV (V.act ⟨_, h⟩ x) = ((W γ).map ((algebraMap A B).comp (algebraMap (OE E) A))).mulVec (eV x)) →
  (∀ n, TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ix n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    (∀ o, ψ n (MvPolynomial.C o) = 𝒬.o I n (algebraMap (OE E) A o)) ∧
    (∀ a, ψ n (MvPolynomial.X (Sum.inl a)) = 𝒬.op I n (ιx n a)) ∧
    (∀ z, ψ n (MvPolynomial.X (Sum.inr (Sum.inl z))) = 𝒬.δ I n z) ∧
    (∀ z : Fin q × Fin m, ψ n (MvPolynomial.X (Sum.inr (Sum.inr z))) =
      ∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t I n (z.1, i) : 𝒬.R I n)) ∧
    FinAt E (arithmeticSubgroupEmbedding l J) W ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n))) D ∧
    ∀ f ∈ 𝔞 n, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E (b n)) j f) →
  ∀ (n i : ℕ), i ≤ Λ.κ n → i ≤ b n → 1 ≤ b n → ∀ f : Fin (D + 1) → (Y n).T₁, (∀ k, f k ∈ 𝔞 n) →
    ∀ j (y : ComplexCohomology (((𝒞.tw P V).cy (Y := GLLines L m) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).X n i) j),
      (∏ k, (MvPolynomial.C (ψ n (f k)) : MvPolynomial σ (𝒬.R I n))) • y = 0
def LinkOf : Prop := LevKill → ChangeOfWeight.T.ShapiroGhostComparison
end LevelAnnihilationSplit
end IntegralDuality
end
end
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField

namespace IntegralDuality

theorem linkOf : IntegralDuality.LevelAnnihilationSplit.LinkOf := by
  intro LK l _ E L _ _ m q d D U Λ 𝒬 J S ix A B _ _ _ _ I 𝒞 e 𝒢 σ _ jp P Y Q Iw ιx W V eV ψ b 𝔞
    h1 h2 h3 h4 h5 h6 h7 h8 h9 hb x hx j i
  have hκ := Λ.lim.eventually (Filter.eventually_ge_atTop i)
  have hbi := hb.eventually (Filter.eventually_ge_atTop (max i 1))
  filter_upwards [hκ, hbi] with n hn hbn
  exact IdealPowerAnnihilation.map_pow_kill _ (𝔞 n) (D + 1)
    (fun f hf y => LK l E L m q d D U Λ 𝒬 J S ix A B I 𝒞 e 𝒢 σ jp P Y Q Iw ιx W V eV ψ b 𝔞
      h1 h2 h3 h4 h5 h6 h7 h8 h9 n i hn (le_of_max_le_left hbn) (le_of_max_le_right hbn) f hf j y)
    (x n) (hx n)

end IntegralDuality

end
section

open CategoryTheory Classicality

noncomputable section
namespace IntegralDuality

theorem indBd : IndBd := indBd_of AutomorphicCohomology.shK_holds finTop_holds cmp relativeLongExactSequence_holds

theorem indUq : InducedCohomologyUnique := indUq_main

theorem hcRel_exists {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) :
    Nonempty (ComplexCohomology (cyC 𝒜 ℬ N) j ≃ₗ[T] Hrel 𝒜 ℬ N j) := ⟨hcRel 𝒜 ℬ N j⟩

theorem packG : GLLevelSPartGeometry := glLevelSPartGeometry_of_partGL_of_geoGL partGL generalLinear_geometricData pullS

theorem packU : UnitaryLevelSPartGeometry := unitaryLevelSPartGeometry_of_geometricData unitarySPartExists_holds unitary_geometricData pullS

end IntegralDuality

end
end
section
noncomputable section
namespace IntegralDuality
theorem generalLinearCohomologyBounds_holds : Classicality.T.GeneralLinearCohomologyBounds := generalLinearCohomologyBounds_of_indBd_packG indBd packG
theorem valuationKernelBounds_holds : Classicality.T.KernelCharacterBounds := valuationKernelBounds_of_indBd_packG indBd packG
theorem unitaryCohomologyBounds_holds : Classicality.T.UnitaryCohomologyBounds := unitaryCohomologyBounds_of_indBd_packU indBd packU
end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open NormFunctor (HyperspecialFactorData GQ IwahoriPowerSubgroupPi)

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TaylorWilesLevelPart
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ}

theorem j_eq {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w') {K K' : Subgroup (GLa L m)}
    (D : HyperspecialFactorData w m (GLa L m) K) (D' : HyperspecialFactorData w' m (GLa L m) K')
    (hp : ∀ g i, D.p g i = localComponentGL (w i) g) (he : ∀ g w₁, (∀ i, w₁ ≠ w i) → localComponentGL w₁ (D.j g) = 1)
    (hp' : ∀ g i, D'.p g i = localComponentGL (w' i) g) (he' : ∀ g w₁, (∀ i, w₁ ≠ w' i) → localComponentGL w₁ (D'.j g) = 1)
    (h : GQ w m) (h' : GQ w' m) (hh : HEq h h') : D.j h = D'.j h' := by
  subst hw
  cases hh
  refine UnitaryCusps.GeneralLinearApproximation.gl_ext fun w₁ => ?_
  by_cases hw₁ : ∃ i, w₁ = w i
  · obtain ⟨i, rfl⟩ := hw₁
    rw [← hp, ← hp', D.pj, D'.pj]
  · simp only [not_exists] at hw₁
    rw [he _ _ fun i h => hw₁ i h, he' _ _ fun i h => hw₁ i h]

theorem p_eq {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w') {K K' : Subgroup (GLa L m)}
    (D : HyperspecialFactorData w m (GLa L m) K) (D' : HyperspecialFactorData w' m (GLa L m) K') (hp : ∀ g i, D.p g i = localComponentGL (w i) g)
    (hp' : ∀ g i, D'.p g i = localComponentGL (w' i) g) (g : GLa L m) : HEq (D.p g) (D'.p g) := by
  subst hw
  exact heq_of_eq (funext fun i => by rw [hp, hp'])

theorem lev_eq {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w') {K K' : Subgroup (GLa L m)}
    (hK : K = K') (D : HyperspecialFactorData w m (GLa L m) K) (D' : HyperspecialFactorData w' m (GLa L m) K') (hp : ∀ g i, D.p g i = localComponentGL (w i) g)
    (hp' : ∀ g i, D'.p g i = localComponentGL (w' i) g) (M : ℕ) : D.lev (IwahoriPowerSubgroupPi w m M) = D'.lev (IwahoriPowerSubgroupPi w' m M) := by
  subst hw hK
  have : D.p = D'.p := MonoidHom.ext fun g => funext fun i => by rw [hp, hp']
  ext g
  simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, this]

section spart
variable {l : ℕ} {J : NormFunctor.LvJ L m} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (e : GLa L m →* GLa L m)
  (p : GLa L m →* GQ w m) (hp : ∀ g i, p g i = localComponentGL (w i) g) (hoff : ∀ i, w i ∉ UnitaryTraceFormula.ovP L l)
  (hcmp : ∀ g w₁, localComponentGL w₁ (e g) = if w₁ ∈ UnitaryTraceFormula.ovP L l then localComponentGL w₁ g else 1)
include hp hoff hcmp

theorem p_e (g : GLa L m) : p (e g) = 1 := funext fun i => by
  rw [hp, hcmp, if_neg (hoff i)]; rfl

theorem proj_inv_mul (g : GLa L m) : p ((e g)⁻¹ * g) = p g := by
  rw [map_mul, map_inv, p_e e p hp hoff hcmp, inv_one, one_mul]

theorem sPart_iwahoriPowerLevel (M : ℕ) (hS : SPartProjection (rationalToAdelicGL₅ L m) (ArithmeticGroupCohomology.prodGL J) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.levelArithmeticSubgroup l J) e) :
    SPartProjection (rationalToAdelicGL₅ L m) (ArithmeticGroupCohomology.prodGL J ⊓ (IwahoriPowerSubgroupPi w m M).comap p) (NormFunctor.levelAwayFromPrime l J ⊓ (IwahoriPowerSubgroupPi w m M).comap p) (NormFunctor.levelArithmeticSubgroup l J) e where
  idem := hS.idem
  comm := hS.comm
  eK k hk := ⟨hS.eK k hk.1, by
    show p (e k) ∈ IwahoriPowerSubgroupPi w m M
    rw [p_e e p hp hoff hcmp]; exact one_mem _⟩
  memP g := by
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, proj_inv_mul e p hp hoff hcmp, hS.memP]
  memG γ := by
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, p_e e p hp hoff hcmp, one_mem, and_true, hS.memG]

theorem waQ (M : ℕ) (hw : ∀ g, ∃ γ, e (rationalToAdelicGL₅ L m γ * g) ∈ ArithmeticGroupCohomology.prodGL J) (g : GLa L m) :
    ∃ γ, e (rationalToAdelicGL₅ L m γ * g) ∈ ArithmeticGroupCohomology.prodGL J ⊓ (IwahoriPowerSubgroupPi w m M).comap p := by
  obtain ⟨γ, hγ⟩ := hw g
  refine ⟨γ, hγ, ?_⟩
  show p (e _) ∈ IwahoriPowerSubgroupPi w m M
  rw [p_e e p hp hoff hcmp]; exact one_mem _
end spart
end IntegralDuality.TaylorWilesLevelPart
end
end
section

open ChangeOfWeight Classicality NumberField
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open NormFunctor (IwahoriPowerSubgroupPi HyperspecialFactorData GQ diamondElementPi piQ)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TaylorWilesOperatorEvaluation
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ}

theorem heq_diamondElementPi {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w')
    {u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} {u' : ∀ i, (TameTaylorWilesSystems.Fv (w' i))ˣ} (hu : HEq u u') (y : Fin q × Fin m) :
    HEq (diamondElementPi (m := m) u y) (diamondElementPi (m := m) u' y) := by
  subst hw; cases hu; rfl

theorem heq_piQ {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w')
    {u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} {u' : ∀ i, (TameTaylorWilesSystems.Fv (w' i))ˣ} (hu : HEq u u') (i : Fin q) (S : Finset (Fin m)) :
    HEq (piQ (m := m) u i S) (piQ (m := m) u' i S) := by
  subst hw; cases hu; rfl

theorem doubleCoset_of_heq {w w' : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w = w') {K K' : Subgroup (GLa L m)}
    (D : HyperspecialFactorData w m (GLa L m) K) (D' : HyperspecialFactorData w' m (GLa L m) K') (hj : ∀ h h', HEq h h' → D.j h = D'.j h') (M : ℕ)
    {g : GQ w m} {g' : GQ w' m} (hg : HEq g g') (X : Multiset (GLa L m)) :
    D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m M) g X → D'.IsDoubleCosetList (IwahoriPowerSubgroupPi w' m M) g' X := by
  subst hw; cases hg
  have : ∀ h, D.j h = D'.j h := fun h => hj h h HEq.rfl
  rintro ⟨Z, hZ, h1, h2⟩
  exact ⟨Z, by rw [hZ]; exact Multiset.map_congr rfl fun h _ => this h, h1, h2⟩

section gen
variable {l : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m))
  {A : Type} [CommRing A] (I : Ideal A) {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ)
  (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R I)) (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ I n X))
  (n : ℕ) (a : FiniteCoefficientModule A P.Δ) (hI : (I ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥)

abbrev eQ : FX P (𝒞.F n) a →+ (GLa L m → a.X) :=
  IntegralDuality.QuotientSection.eQ P (𝒞.F n) a (I ^ Λ.κ n) hI (e n (ModuleCat.of A a.X) : _ →+ (GLa L m → _))

theorem eQ_tr (t : 𝒬.R I n) (X : Multiset (GLa L m))
    (hop : ∀ x z, e n (ModuleCat.of A a.X) (t • x) z = (X.map fun h => e n (ModuleCat.of A a.X) x (h⁻¹ • z)).sum)
    (x : FX P (𝒞.F n) a) (z : GLa L m) :
    eQ 𝒬 I P 𝒞 e n a hI (t • x) z = (X.map fun h => eQ 𝒬 I P 𝒞 e n a hI x (z * h)).sum := by
  have := IntegralDuality.QuotientSection.opQ P (𝒞.F n) a (MonoidHom.id (GLa L m)) (I ^ Λ.κ n) hI
    (e n (ModuleCat.of A a.X) : _ →+ (GLa L m → _)) t X hop x z
  simp only [MonoidHom.coe_id, Multiset.map_id] at this
  exact this

theorem eQ_op {J : NormFunctor.LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e)
    (hG : GeneralLinearGlobalData 𝒬 J ix) (i : 𝒬.I n) (w : AdelicSymplecticBasics.Pl L) (k : ℕ) (hix : ix n i = (w, k, true)) (x : FX P (𝒞.F n) a)
    (z : GLa L m) : eQ 𝒬 I P 𝒞 e n a hI (𝒬.op I n i • x) z =
      ((NormFunctor.sphX m w k).map fun h => eQ 𝒬 I P 𝒞 e n a hI x (z * h)).sum := by
  rw [eQ_tr 𝒬 I P 𝒞 e n a hI _ (𝒬.X n i) (fun x z => hC.operatorDatum n _ i x z)]
  have hops := (hG.ops n i).2.2.2.2
  rw [hix] at hops
  simp only [if_true] at hops
  rw [← NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl] at hops
  have hf := IntegralDuality.FunctionModelSection.fnId 𝒬 I P 𝒞 e hC n a hI
  refine IntegralDuality.TranslationHeckeCompatibility.sum_congr _ _ hops _ (fun k' hk' g => ?_) z
  refine (hf.rng _).1 ⟨x, rfl⟩ k' ⟨hk'.1, ?_⟩ g
  show (𝒬.D n).p k' ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)
  have : (𝒬.D n).p k' ∈ (⊥ : Subgroup (GQ (Λ.w n) m)) := hk'.2
  rw [Subgroup.mem_bot.1 this]; exact one_mem _

theorem eQ_diamond_smul (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (y : Classicality.PlaceRankIndex q m) (x : FX P (𝒞.F n) a) (z : GLa L m) :
    eQ 𝒬 I P 𝒞 e n a hI ((𝒬.δ I n y : 𝒬.R I n) • x) z =
      (Multiset.map (fun h => eQ 𝒬 I P 𝒞 e n a hI x (z * h)) ({(𝒬.D n).j (diamondElementPi (Λ.u n) y)} : Multiset (GLa L m))).sum :=
  eQ_tr 𝒬 I P 𝒞 e n a hI _ _ (fun x z => by
    rw [hC.dia n _ y x z, Multiset.map_singleton, Multiset.sum_singleton]) x z

theorem eQ_up (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (y : Classicality.PlaceRankIndex q m) (X : Multiset (GLa L m))
    (hX : (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) X)
    (x : FX P (𝒞.F n) a) (z : GLa L m) :
    eQ 𝒬 I P 𝒞 e n a hI ((∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t I n (y.1, i) : 𝒬.R I n)) • x) z =
      (X.map fun h => eQ 𝒬 I P 𝒞 e n a hI x (z * h)).sum :=
  eQ_tr 𝒬 I P 𝒞 e n a hI _ _ (fun x z => hC.upOperator n _ y x z X hX) x z

theorem ev_C [Algebra A (𝒬.R I n)] (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (jp : GLa L m →* 𝒢) (c : A) (x : (indRep P (𝒞.F n) a).V)
    (g : GLa L m) : IntegralDuality.FunctionModelKernelOperator.ev P (𝒞.F n) a (eQ 𝒬 I P 𝒞 e n a hI) jp
      ((MvPolynomial.C (𝒬.o I n c) : MvPolynomial σ (𝒬.R I n)) • x) g =
      c • IntegralDuality.FunctionModelKernelOperator.ev P (𝒞.F n) a (eQ 𝒬 I P 𝒞 e n a hI) jp x g := by
  rw [IntegralDuality.FunctionModelKernelOperator.ev_apply, IntegralDuality.FunctionModelKernelOperator.C_val, ← hC.s n, ← 𝒞.smul n, IntegralDuality.FunctionModelKernelOperator.ev_apply]
  have hf := IntegralDuality.FunctionModelSection.fnId 𝒬 I P 𝒞 e hC n a hI
  rw [hf.nat]; rfl
end gen
end IntegralDuality.TaylorWilesOperatorEvaluation
end
end
section

open CategoryTheory Classicality

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ShapiroAnnihilation

theorem hc_empty {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] [IsEmpty Y] (N : Rep.{0} T Γ) (j : ℕ)
    (y : ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp N) j) : y = 0 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have : v = 0 := Subtype.ext (funext fun z => (IsEmpty.false (z 0).2).elim)
  subst this
  rfl

theorem shapiro_smul_eq_zero {Λ T T' Γ 𝒢 M Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
    [Group 𝒢] [AddCommGroup M] [Module Λ M] [MulAction Γ Y] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ)
    (e : 𝒢 →* 𝒢) (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M))
    (a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T') (ρ : Representation Λ Γ' M) (hS : SPartProjection ι K Kp Γ' e)
    (hw : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hκ : ∀ k : K, e k.1 = 1 → κ k = 1)
    (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) :
    ∃ b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M, (∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) ∧ ∀ (j : ℕ) (t : T) (t' : T'),
      (∀ x, b (t • x) = t' • b x) → (∀ y : AutomorphicCohomology.coefficientCohomology a ρ (ι.comp Γ'.subtype) j, t' • y = 0) →
      ∀ y : ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp 𝓜) j, t • y = 0 := by
  obtain ⟨b, hb, hn⟩ := AutomorphicCohomology.shK_holds Λ T T' Γ 𝒢 M Y ι K Kp Γ' e κ 𝓜 ev a ρ InvariantDownwardFamily.emp hS hw hI hκ hρ
  refine ⟨b, hb, fun j t t' hbt hk y => ?_⟩
  obtain ⟨β, -, hβ⟩ := (hn j).1
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [hc_empty 𝓜 j y, smul_zero]
  have hbij := IntegralDuality.cmp Γ Y T InvariantDownwardFamily.all InvariantDownwardFamily.all 𝓜 hY j
  obtain ⟨h⟩ := hcRel_exists (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp 𝓜 j
  obtain ⟨z, hz⟩ := hbij.2 (h y)
  have hz0 : t • z = 0 := β.injective (by rw [hβ t t' hbt z, hk, map_zero])
  apply h.injective
  rw [map_smul, ← hz, ← map_smul, hz0, map_zero, map_zero]

theorem exists_shapiro_addEquiv {Λ T T' Γ 𝒢 M Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
    [Group 𝒢] [AddCommGroup M] [Module Λ M] [MulAction Γ Y] [Nonempty Y] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢)
    (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M))
    (a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T') (ρ : Representation Λ Γ' M) (hS : SPartProjection ι K Kp Γ' e)
    (hw : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hκ : ∀ k : K, e k.1 = 1 → κ k = 1)
    (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) :
    ∃ b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M, (∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) ∧ ∀ j : ℕ,
      ∃ β : ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp 𝓜) j ≃+ AutomorphicCohomology.coefficientCohomology a ρ (ι.comp Γ'.subtype) j,
        ∀ (t : T) (t' : T'), (∀ x, b (t • x) = t' • b x) → ∀ y, β (t • y) = t' • β y := by
  obtain ⟨b, hb, hn⟩ := AutomorphicCohomology.shK_holds Λ T T' Γ 𝒢 M Y ι K Kp Γ' e κ 𝓜 ev a ρ InvariantDownwardFamily.emp hS hw hI hκ hρ
  refine ⟨b, hb, fun j => ?_⟩
  obtain ⟨β, -, hβ⟩ := (hn j).1
  have hbij := IntegralDuality.cmp Γ Y T InvariantDownwardFamily.all InvariantDownwardFamily.all 𝓜 ‹_› j
  obtain ⟨h⟩ := hcRel_exists (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp 𝓜 j
  let τ : groupCohomology 𝓜 j ≃ₗ[T] Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp 𝓜 j := LinearEquiv.ofBijective _ hbij
  refine ⟨(h.trans τ.symm).toAddEquiv.trans β, fun t t' hbt y => ?_⟩
  show β ((h.trans τ.symm) (t • y)) = t' • β ((h.trans τ.symm) y)
  rw [map_smul, hβ t t' hbt]
end IntegralDuality.ShapiroAnnihilation
end
end
section

open ChangeOfWeight Classicality NumberField
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (IwahoriPowerSubgroupPi HyperspecialFactorData GQ diamondElementPi piQ)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PrimeToLProjectionTrivial
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ} {l : ℕ} {J : NormFunctor.LvJ L m} {𝒢 σ : Type} [Group 𝒢]
  {P : HeckeMonoidDatum (GLq L m) 𝒢 σ} {jp : GLa L m →* 𝒢} (pr : GLa L m →* GLa L m)
  (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1)
include hpr

theorem jp_pr_eq_jp (hA : GeneralLinearAtP l jp J P) (g : GLa L m) : jp (pr g) = jp g := by
  have h : jp ((pr g)⁻¹ * g) = 1 := (hA.ker _).2 fun w hw => by
    rw [map_mul, map_inv, hpr, if_pos hw, inv_mul_cancel]
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h

theorem triv (hA : GeneralLinearAtP l jp J P) (h : GLa L m) (hh : ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) : jp h = 1 ∧ pr h = 1 :=
  ⟨(hA.ker h).2 hh, UnitaryCusps.GeneralLinearApproximation.gl_ext fun w => by
    rw [hpr, map_one]
    split_ifs with hw
    · exact hh w hw
    · rfl⟩

theorem triv_loc (hA : GeneralLinearAtP l jp J P) {w : AdelicSymplecticBasics.Pl L} (hw : w ∉ UnitaryTraceFormula.ovP L l) (c : GL (Fin m) (TameTaylorWilesSystems.Fv w)) :
    jp (localToAdelicGL w c) = 1 ∧ pr (localToAdelicGL w c) = 1 :=
  triv pr hpr hA _ fun w' hw' => NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun h => hw (by rw [← h]; exact hw')) c
end IntegralDuality.PrimeToLProjectionTrivial
end
end
section

open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality.LevelAnnihilation

theorem levKill : IntegralDuality.LevelAnnihilationSplit.LevKill := by
  intro l _ E L _ _ m q d D U Λ 𝒬 J S ix A B _ _ _ _ I 𝒞 e 𝒢 σ _ jp P Y Q Iw ιx W V eV ψ b 𝔞 hE hJ hG hC hA hlI hF
    hW hY n i hiκ hib hb1 f hf j y
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    haveI : IsEmpty (GLLines L 0) := ⟨fun p => Projectivization.rep_nonzero p (Subsingleton.elim _ _)⟩
    have h0 : y = 0 := IntegralDuality.ShapiroAnnihilation.hc_empty ((𝒞.tw P V).N n i) j y
    rw [h0, smul_zero]
  obtain ⟨hTw, hw, hϖ, hu, hix, hψC, hψop, hψδ, hψt, hFin, hKill⟩ := hY n
  obtain ⟨pr, hpr, hSP, hwa, -⟩ := IntegralDuality.packG L m l J S hm hJ
  have hI : (I ^ Λ.κ n • ⊤ : Submodule A (V.q i).X) = ⊥ := by
    refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    show r • (Submodule.Quotient.mk v : V.X ⧸ V.F i) ∈ (⊥ : Submodule A (V.X ⧸ V.F i))
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, hF i]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hiκ hr) trivial
  obtain ⟨sp, hs⟩ := IntegralDuality.FunctionModelSection.exists_commutingSection_GL 𝒬 P jp hA hG pr hpr n
  letI iAR : Algebra A (𝒬.R I n) := (𝒬.o I n).toAlgebra
  have hInd := IntegralDuality.InducedRestrictionGL.indRep_induced_GL 𝒬 I P 𝒞 e hC n (V.q i) hI sp jp hs (fun c => rfl)
  letI iOX : Module (OE E) (V.q i).X := Module.compHom (V.q i).X (algebraMap (OE E) A)
  haveI : IsScalarTower (OE E) A (V.q i).X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI iOR : Algebra (OE E) (𝒬.R I n) := ((𝒬.o I n).comp (algebraMap (OE E) A)).toAlgebra
  haveI : IsScalarTower (OE E) A (𝒬.R I n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hInd' := IntegralDuality.InducedRestrictionGL.indM_resRep (Λ := OE E) hInd
  set K := (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ⊓ P.K.comap jp with hK
  have hKK : ∀ g, g ∈ 𝒬.K ↔ g ∈ NormFunctor.levelAwayFromPrime l J := fun g => by rw [hG.K]
  have hKeq : K = ArithmeticGroupCohomology.prodGL J ⊓ (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)).comap (𝒬.D n).p := by
    ext g
    show ((g ∈ 𝒬.K ∧ (𝒬.D n).p g ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ∧ jp g ∈ P.K) ↔
      (g ∈ ArithmeticGroupCohomology.prodGL J ∧ (𝒬.D n).p g ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    rw [hKK, hA.lev]; tauto
  have hKp : (Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n)) = NormFunctor.levelAwayFromPrime l J ⊓ (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)).comap (𝒬.D n).p := by
    rw [IntegralDuality.TaylorWilesLevelPart.lev_eq hw hG.K.symm (Y n).D (𝒬.D n) hTw.proj (hG.proj n) (l ^ n)]
    ext g
    show (g ∈ 𝒬.K ∧ (𝒬.D n).p g ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ↔ (g ∈ NormFunctor.levelAwayFromPrime l J ∧ (𝒬.D n).p g ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    rw [hKK]
  have hSPn : SPartProjection (rationalToAdelicGL₅ L m) K ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n))) (NormFunctor.levelArithmeticSubgroup l J) pr := by
    rw [hKeq, hKp]
    exact IntegralDuality.TaylorWilesLevelPart.sPart_iwahoriPowerLevel pr (𝒬.D n).p (hG.proj n) (fun i => (hG.off n i).1) hpr _ hSP
  have hwan : ∀ g, ∃ γ, pr (rationalToAdelicGL₅ L m γ * g) ∈ K := by
    rw [hKeq]; exact IntegralDuality.TaylorWilesLevelPart.waQ pr _ (hG.proj n) (fun i => (hG.off n i).1) hpr _ hwa
  have hΔ : ∀ γ : NormFunctor.levelArithmeticSubgroup l J, jp (rationalToAdelicGL₅ L m γ) ∈ P.K := fun γ => by
    rw [← IntegralDuality.PrimeToLProjectionTrivial.jp_pr_eq_jp pr hpr hA]; exact ((hA.lev _).1 ((hSP.memG γ).1 γ.2)).2
  let ρA : Representation A (NormFunctor.levelArithmeticSubgroup l J) (V.q i).X := (V.q i).act.comp
    { toFun := fun γ => ⟨jp (rationalToAdelicGL₅ L m γ), P.le _ (hΔ γ)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let ρ := IntegralDuality.InducedRestrictionGL.resRep (Λ := OE E) ρA
  let κ := IntegralDuality.InducedRestrictionGL.resRep (Λ := OE E) (IntegralDuality.FunctionModelKernelOperator.kap P (V.q i) jp K fun k hk => hk.2)
  have hκ : ∀ k : K, pr k.1 = 1 → κ k = 1 := fun k hk1 => LinearMap.ext fun v => by
    show (V.q i).act ⟨jp k.1, _⟩ v = v
    have : ∀ h, (⟨jp k.1, h⟩ : P.Δ) = 1 := fun h => Subtype.ext
      (show jp k.1 = 1 from (IntegralDuality.PrimeToLProjectionTrivial.jp_pr_eq_jp pr hpr hA k.1).symm.trans (by rw [hk1, map_one]))
    rw [this, map_one]; rfl
  have hρ : ∀ (γ : NormFunctor.levelArithmeticSubgroup l J) (h : pr (rationalToAdelicGL₅ L m γ) ∈ K), ρ γ = κ ⟨_, h⟩ := fun γ h => LinearMap.ext fun v => by
    show (V.q i).act ⟨jp (rationalToAdelicGL₅ L m γ), _⟩ v = (V.q i).act ⟨jp (pr (rationalToAdelicGL₅ L m γ)), _⟩ v
    congr 2
    exact Subtype.ext (IntegralDuality.PrimeToLProjectionTrivial.jp_pr_eq_jp pr hpr hA _).symm
  obtain ⟨bS, hbS, hkill⟩ := IntegralDuality.ShapiroAnnihilation.shapiro_smul_eq_zero (Y := GLLines L m) (T' := (Y n).T₁) (rationalToAdelicGL₅ L m) K _ (NormFunctor.levelArithmeticSubgroup l J) pr κ
    (indRep P (𝒞.F n) (V.q i)) _ (Y n).a₁ ρ hSPn hwan hInd' hκ hρ
  have he := IntegralDuality.FunctionModelSection.fnId 𝒬 I P 𝒞 e hC n (V.q i) hI
  have hj : ∀ h h', HEq h h' → (Y n).D.j h = (𝒬.D n).j h' := fun h h' hh =>
    IntegralDuality.TaylorWilesLevelPart.j_eq hw (Y n).D (𝒬.D n) hTw.proj hTw.emb (hG.proj n) (hG.emb n) h h' hh
  have hoffY : ∀ g (w' : AdelicSymplecticBasics.Pl L), w' ∈ UnitaryTraceFormula.ovP L l → localComponentGL w' ((Y n).D.j g) = 1 := fun g w' hw' =>
    hTw.emb g w' fun i h => (hG.off n i).1 (by rw [← congrFun hw i, ← h]; exact hw')
  have hbop : ∀ (t : 𝒬.R I n) (X : Multiset (GLa L m)), (∀ h ∈ X, ∀ w' ∈ UnitaryTraceFormula.ovP L l, localComponentGL w' h = 1) →
      (∀ x z, IntegralDuality.TaylorWilesOperatorEvaluation.eQ 𝒬 I P 𝒞 e n (V.q i) hI (t • x) z =
        (X.map fun h => IntegralDuality.TaylorWilesOperatorEvaluation.eQ 𝒬 I P 𝒞 e n (V.q i) hI x (z * h)).sum) →
      ∀ x g, (bS ((MvPolynomial.C t : MvPolynomial σ (𝒬.R I n)) • x)).val g = (X.map fun h => (bS x).val (g * h)).sum :=
    fun t X hX ht x g => IntegralDuality.TranslationHeckeCompatibility.b_op (σ := σ) he hs pr (fun x g => (bS x).val g) hbS t X
      (fun h hh => IntegralDuality.PrimeToLProjectionTrivial.triv pr hpr hA h (hX h hh)) ht x g
  have hCc : ∀ (o : OE E) x, bS (((MvPolynomial.C : 𝒬.R I n →+* MvPolynomial σ (𝒬.R I n)).comp (ψ n)) (MvPolynomial.C o) • x) = o • bS x := fun o x =>
    ArithmeticGroupCohomology.Fn.ext fun g => by
      rw [RingHom.comp_apply, hψC, hbS, IntegralDuality.TaylorWilesOperatorEvaluation.ev_C 𝒬 I P 𝒞 e n (V.q i) hI hC jp]
      show _ = o • (bS x).val g
      rw [hbS]; rfl
  have hXg : ∀ v, ∃ X : Multiset (GLa L m), (Y n).a₁.op (MvPolynomial.X v) - NormFunctor.opS (OE E) X ∈
      (ArithmeticGroupCohomology.Level.triv (OE E) ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n)))).ideal ∧
      ∀ x g, (bS (((MvPolynomial.C : 𝒬.R I n →+* MvPolynomial σ (𝒬.R I n)).comp (ψ n)) (MvPolynomial.X v) • x)).val g = (X.map fun h => (bS x).val (g * h)).sum := by
    rintro (a | z | z)
    · refine ⟨NormFunctor.sphericalHeckeMultiset m S ((Y n).inj a), (Y n).sys₁ (Sum.inl a), fun x g => ?_⟩
      have hw0 : ((Y n).inj a).1.1 ∉ UnitaryTraceFormula.ovP L l := by
        have := (hG.ops n (ιx n a)).1; rwa [hix a] at this
      refine hbop _ _ (fun h hh w' hw' => ?_) (fun x z => ?_) x g
      · obtain ⟨c, rfl⟩ := NormFunctor.DiamondCommutation₃.exists_eq_locGL_of_mem_sphX₂ hh
        exact NormFunctor.LocalComponentCommutation.cmp_loc_ne (fun h => hw0 (by rw [← h]; exact hw')) c
      · rw [hψop a]
        exact IntegralDuality.TaylorWilesOperatorEvaluation.eQ_op 𝒬 I P 𝒞 e n (V.q i) hI hC hG (ιx n a) _ _ (hix a) x z
    · refine ⟨{(Y n).D.j (diamondElementPi (Y n).u z)}, (Y n).sys₁ (Sum.inr (Sum.inl z)), fun x g => ?_⟩
      refine hbop _ _ (fun h hh w' hw' => ?_) (fun x z' => ?_) x g
      · rw [Multiset.mem_singleton] at hh; subst hh; exact hoffY _ w' hw'
      · rw [hψδ z, IntegralDuality.TaylorWilesOperatorEvaluation.eQ_diamond_smul 𝒬 I P 𝒞 e n (V.q i) hI hC z x z', hj _ _ (IntegralDuality.TaylorWilesOperatorEvaluation.heq_diamondElementPi hw hu z)]
    · refine ⟨(Y n).XU z, (Y n).sys₁ (Sum.inr (Sum.inr z)), fun x g => ?_⟩
      obtain ⟨Z, hZ, -⟩ := (Y n).hU z
      refine hbop _ _ (fun h hh w' hw' => ?_) (fun x z' => ?_) x g
      · rw [hZ, Multiset.mem_map] at hh
        obtain ⟨g', -, rfl⟩ := hh
        exact hoffY g' w' hw'
      · rw [hψt z]
        exact IntegralDuality.TaylorWilesOperatorEvaluation.eQ_up 𝒬 I P 𝒞 e n (V.q i) hI hC z _ (IntegralDuality.TaylorWilesOperatorEvaluation.doubleCoset_of_heq hw (Y n).D (𝒬.D n) hj (l ^ n)
          (IntegralDuality.TaylorWilesOperatorEvaluation.heq_piQ hw hϖ z.1 _) _ ((Y n).hU z)) x z'
  refine hkill j _ (∏ k, f k) (fun x => ?_) ?_ y
  · have hc := IntegralDuality.TranslationHeckeCompatibility.compat (Y n).a₁ (indRep P (𝒞.F n) (V.q i)) ((MvPolynomial.C : 𝒬.R I n →+* MvPolynomial σ (𝒬.R I n)).comp (ψ n)) bS hCc hXg (∏ k, f k) x
    rw [map_prod] at hc
    exact hc
  · intro y'
    exact IntegralDuality.CoefficientAnnihilator.killer hE (Y n).a₁ (NormFunctor.arithmeticSubgroupEmbedding l J) W D (b n) hb1 hFin f (fun k j => hKill _ (hf k) j) V I hF eV i
      hlI hib (fun o v => rfl) ρ (fun γ => ⟨jp (rationalToAdelicGL₅ L m γ), P.le _ (hΔ γ)⟩) (fun γ v => rfl) (fun γ x => hW γ _ x) j y'
end IntegralDuality.LevelAnnihilation
end
end
section

namespace IntegralDuality
theorem dsLink : ChangeOfWeight.T.ShapiroGhostComparison := IntegralDuality.linkOf IntegralDuality.LevelAnnihilation.levKill
end IntegralDuality

end
