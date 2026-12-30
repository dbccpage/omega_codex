import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.GhostMapProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.ProductRetract
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TwistedLatticeFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.GroupCohomologyComparison
section

open ChangeOfWeight ArithmeticGroupCohomology Classicality

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.HeckeCompatibilityRename

section compat
variable {S Gq ι₀ ι₁ Γ T : Type} [CommRing S] [Group Gq] [Group Γ] [CommRing T] {Kp : Subgroup Gq}
  (a : (Level.triv S Kp).Act (MvPolynomial ι₁ S)) {M : Type} [AddCommGroup M] [Module S M] (𝓜 : Rep.{0} T Γ)
  (ψ : MvPolynomial ι₀ S →+* T) (δ : ι₀ → ι₁) (b : 𝓜.V →+ Fn a M)

theorem hecke_compat_rename (hC : ∀ (o : S) x, b (ψ (MvPolynomial.C o) • x) = o • b x)
    (hX : ∀ v : ι₀, ∃ X : Multiset Gq, a.op (MvPolynomial.X (δ v)) - NormFunctor.opS S X ∈ (Level.triv S Kp).ideal ∧
      ∀ x g, (b (ψ (MvPolynomial.X v) • x)).val g = (X.map fun h => (b x).val (g * h)).sum)
    (f : MvPolynomial ι₀ S) (x : 𝓜.V) : b (ψ f • x) = MvPolynomial.rename δ f • b x := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C o => rw [hC, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, map_add, add_smul]
  | mul_X p v hp =>
    obtain ⟨X, hXi, hXs⟩ := hX v
    have h1 : b (ψ (MvPolynomial.X v) • x) = MvPolynomial.X (δ v) • b x := Fn.ext fun g => by
      rw [hXs, Fn.smul_val]
      exact ((congrFun (Level.Act.congr M hXi (b x).2) g).trans (IntegralDuality.TranslationHeckeCompatibility.transl_eq_multiset_sum X _ g)).symm
    rw [map_mul, mul_smul, hp, h1, map_mul, MvPolynomial.rename_X, mul_smul]
end compat

section ind
variable {Λ T Γ 𝒢 M M' : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M]
  [Module Λ M] [AddCommGroup M'] [Module Λ M'] {K : Subgroup 𝒢}

def conjRepresentation (κ : Representation Λ K M) (t : M ≃ₗ[Λ] M') : Representation Λ K M' where
  toFun k := t.toLinearMap ∘ₗ κ k ∘ₗ t.symm.toLinearMap
  map_one' := by ext v; simp
  map_mul' x y := by ext v; simp

theorem conjRepresentation_apply (κ : Representation Λ K M) (t : M ≃ₗ[Λ] M') (k : K) (v : M') :
    conjRepresentation κ t k v = t (κ k (t.symm v)) := rfl

def evTr {V : Type} [AddCommGroup V] (ev : V →+ (𝒢 → M)) (t : M ≃ₗ[Λ] M') : V →+ (𝒢 → M') :=
  (t.toLinearMap.toAddMonoidHom.compLeft 𝒢).comp ev

theorem evalTransport_apply {V : Type} [AddCommGroup V] (ev : V →+ (𝒢 → M)) (t : M ≃ₗ[Λ] M') (x : V) (g : 𝒢) :
    evTr ev t x g = t (ev x g) := rfl

theorem inducedModule_transport {ι : Γ →* 𝒢} {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)}
    (h : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (t : M ≃ₗ[Λ] M') : AutomorphicCohomology.IsInducedFunctionModule ι K (conjRepresentation κ t) 𝓜 (evTr ev t) := by
  refine ⟨fun x y hxy => h.inj (funext fun g => t.injective (congrFun hxy g)), fun f => ⟨?_, ?_⟩,
    fun γ x g => ?_, fun c x => ?_⟩
  · rintro ⟨x, rfl⟩ k g
    rw [evalTransport_apply, evalTransport_apply, conjRepresentation_apply, LinearEquiv.symm_apply_apply]
    exact congrArg t ((h.rng _).1 ⟨x, rfl⟩ k g)
  · intro hf
    obtain ⟨x, hx⟩ := (h.rng fun g => t.symm (f g)).2 fun k g => by
      rw [hf k g, conjRepresentation_apply, LinearEquiv.symm_apply_apply]
    exact ⟨x, funext fun g => by rw [evalTransport_apply, hx, LinearEquiv.apply_symm_apply]⟩
  · rw [evalTransport_apply, evalTransport_apply, h.act]
  · funext g
    rw [evalTransport_apply, h.sca, Pi.smul_apply, Pi.smul_apply, map_smul, evalTransport_apply]
end ind
end IntegralDuality.HeckeCompatibilityRename
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open NormFunctor (LvJ levelAwayFromPrime)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace InducedEvaluationEquiv
section
variable {L : Fld} [NumberField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {O A 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

def valuesIdentification {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    FX Q (Pk.𝒟.F n) a →+ (GLa L m → a.X) :=
  QuotientSection.eQ Q (Pk.𝒟.F n) a (J ^ Λ.κ n) hI
    (Pk.g n (ModuleCat.of A a.X) : FX Q (Pk.𝒟.F n) a →+ (GLa L m → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)))

theorem valuesIdentification_apply {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥)
    (x : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    valuesIdentification Pk Q n a hI x z = QuotientSection.qe a (J ^ Λ.κ n) hI (Pk.g n (ModuleCat.of A a.X) x z) := rfl

theorem valuesIdentification_functionModel {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hη : ∀ i (v : a.X), η i • v = 0)
    (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    FunctionModelKernelOperator.FnId Q (Pk.𝒟.F n) a (rationalToAdelicGL₅ L m) (𝒬.K.map (MonoidHom.id (GLa L m))) (valuesIdentification Pk Q n a hI) := by
  have : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) := ⟨fun γ k z =>
    show (rationalToAdelicGL₅ L m γ * ((show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹) : GLa L m) =
      rationalToAdelicGL₅ L m γ * (show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹ from (mul_assoc _ _ _).symm⟩
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  exact QuotientSection.fnId_of_reduction Q (Pk.𝒟.F n) a (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m)) 𝒬.K (J ^ Λ.κ n) hI
    (Pk.g n (ModuleCat.of A a.X) : FX Q (Pk.𝒟.F n) a →+ (GLa L m → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)))
    (Pk.g_inj n _ hX hη).1 (fun f => (Pk.g_inj n _ hX hη).2 f)
    (fun u x z => CosetRepresentativeAction.g_nat Pk n hX hη hX hη (ModuleCat.ofHom u) x z)
    (fun γ x z => CosetRepresentativeAction.g_act Pk n _ hX hη γ x z)

theorem sectionDatum_of_commute {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (Jl : LvJ L m) (jp : GLa L m →* 𝒢) (hK𝒬 : 𝒬.K = levelAwayFromPrime l Jl)
    (hι : Q.ι = jp.comp (rationalToAdelicGL₅ L m)) (sp : 𝒢 →* GLa L m) (hsp1 : ∀ y, jp (sp y) = y)
    (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1) (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) :
    FunctionModelKernelOperator.SecD Q (rationalToAdelicGL₅ L m) (𝒬.K.map (MonoidHom.id (GLa L m))) jp sp := by
  have hK' : 𝒬.K.map (MonoidHom.id (GLa L m)) = levelAwayFromPrime l Jl := by rw [Subgroup.map_id, hK𝒬]
  refine ⟨hι, hsp1, fun y => ?_, hsp3⟩
  rw [hK']
  refine Subgroup.mem_iInf.2 fun w => ?_
  show localComponentGL w (sp y) ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jl w)
  split_ifs with hw
  · trivial
  · rw [hsp2 y w hw]; exact one_mem _

theorem inducedModule_of_annihilated {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (Jl : LvJ L m) (jp : GLa L m →* 𝒢) (hK𝒬 : 𝒬.K = levelAwayFromPrime l Jl)
    (hι : Q.ι = jp.comp (rationalToAdelicGL₅ L m)) (hKq : ∀ g, g ∈ prodGL Jl ↔ g ∈ levelAwayFromPrime l Jl ∧ jp g ∈ Q.K)
    (sp : 𝒢 →* GLa L m) (hsp1 : ∀ y, jp (sp y) = y) (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1)
    (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hη : ∀ i (v : a.X), η i • v = 0)
    (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L m) (prodGL Jl) (FunctionModelKernelOperator.kap Q a jp (prodGL Jl) fun k hk => ((hKq k).1 hk).2)
      (indRep Q (Pk.𝒟.F n) a) (FunctionModelKernelOperator.ev Q (Pk.𝒟.F n) a (valuesIdentification Pk Q n a hI) jp) := by
  have hK' : 𝒬.K.map (MonoidHom.id (GLa L m)) = levelAwayFromPrime l Jl := by rw [Subgroup.map_id, hK𝒬]
  exact FunctionModelKernelOperator.indM_indRep (valuesIdentification_functionModel Pk Q n a hη hI) (sectionDatum_of_commute Q Jl jp hK𝒬 hι sp hsp1 hsp2 hsp3) (GeneralLinearInducedModel.smulAlg Pk Q a n) fun g => by rw [hK']; exact hKq g

theorem valuesIdentification_naturality {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (n : ℕ) (a b : FiniteCoefficientModule A Q.Δ) (u : FiniteCoefficientModule.Hom a b)
    (hηa : ∀ i (v : a.X), η i • v = 0) (hηb : ∀ i (v : b.X), η i • v = 0)
    (hIa : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) (hIb : (J ^ Λ.κ n • ⊤ : Submodule A b.X) = ⊥)
    (x : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    valuesIdentification Pk Q n b hIb (fm (Pk.𝒟.F n) u.1 x) z = u.1 (valuesIdentification Pk Q n a hIa x z) := by
  have hXa : Finite (ModuleCat.of A a.X) := a.fin
  have hXb : Finite (ModuleCat.of A b.X) := b.fin
  rw [valuesIdentification_apply, valuesIdentification_apply]
  have := CosetRepresentativeAction.g_nat Pk n hXa hηa hXb hηb (ModuleCat.ofHom u.1) x z
  erw [this]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (Pk.g n (ModuleCat.of A a.X) x z)
  erw [← hw]
  rfl

theorem ev_nat {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (jp : GLa L m →* 𝒢) (n : ℕ) (a b : FiniteCoefficientModule A Q.Δ) (u : FiniteCoefficientModule.Hom a b)
    (hηa : ∀ i (v : a.X), η i • v = 0) (hηb : ∀ i (v : b.X), η i • v = 0)
    (hIa : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) (hIb : (J ^ Λ.κ n • ⊤ : Submodule A b.X) = ⊥)
    (x : (indRep Q (Pk.𝒟.F n) a).V) (g : GLa L m) :
    FunctionModelKernelOperator.ev Q (Pk.𝒟.F n) b (valuesIdentification Pk Q n b hIb) jp ((indMap Q (Pk.𝒟.F n) u).hom x) g =
      u.1 (FunctionModelKernelOperator.ev Q (Pk.𝒟.F n) a (valuesIdentification Pk Q n a hIa) jp x g) := by
  rw [FunctionModelKernelOperator.ev_apply, FunctionModelKernelOperator.ev_apply]
  exact valuesIdentification_naturality Pk Q n a b u hηa hηb hIa hIb _ g

theorem valuesIdentification_operator_eq_sum {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥)
    (t : 𝒬.WeylInvariantLevelRing J n) (X : Multiset (GLa L m))
    (hop : ∀ x z, Pk.g n (ModuleCat.of A a.X) (t • x) z = (X.map fun y => Pk.g n (ModuleCat.of A a.X) x (y⁻¹ • z)).sum)
    (x : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    valuesIdentification Pk Q n a hI (t • x) z = (X.map fun y => valuesIdentification Pk Q n a hI x (z * y)).sum := by
  have := QuotientSection.opQ Q (Pk.𝒟.F n) a (MonoidHom.id (GLa L m)) (J ^ Λ.κ n) hI
    (Pk.g n (ModuleCat.of A a.X) : FX Q (Pk.𝒟.F n) a →+ (GLa L m → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)))
    t X hop x z
  simp only [MonoidHom.coe_id, Multiset.map_id] at this
  exact this
end
end InducedEvaluationEquiv
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace TruncatedQuotientAction
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {d hA : ℕ} [IsLocalRing (PS E hA)] {Δ : Type} [Monoid Δ]
  {f : PS E hA →ₐ[OE E] OE E} {V : ProfiniteCoefficientModule (PS E hA) Δ} {eV : V.X ≃+ (Fin d → OE E)}

theorem q_eta {q : ℕ} (η : Fin q → PS E hA) (hf : ∀ a, f (η a) = 0) (heV : ∀ x v, eV (x • v) = f x • eV v)
    (k : ℕ) (i : Fin q) (v : (V.q k).X) : η i • v = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h0 : η i • w = 0 := eV.injective (by rw [heV, hf, zero_smul, map_zero])
  show η i • (Submodule.Quotient.mk w : V.X ⧸ V.F k) = 0
  rw [← Submodule.Quotient.mk_smul, h0]
  rfl

theorem q_kill (hF : ∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) {k N : ℕ} (hk : k ≤ N) :
    (maximalIdeal (PS E hA) ^ N • ⊤ : Submodule (PS E hA) (V.q k).X) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  show r • (Submodule.Quotient.mk v : V.X ⧸ V.F k) ∈ (⊥ : Submodule (PS E hA) (V.X ⧸ V.F k))
  rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, hF k]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hk hr) trivial

theorem l_mem (f : PS E hA →ₐ[OE E] OE E) (hE : FiniteDimensional ℚ_[l] E) :
    ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := hu.map f
  rw [map_natCast] at h1
  exact (mem_maximalIdeal _).1 (IntegralDuality.TruncatedLocalRing.l_max hE) h1

theorem quotient_pow_smul_eq_zero (f : PS E hA →ₐ[OE E] OE E) (hE : FiniteDimensional ℚ_[l] E) (hF : ∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) {k n : ℕ}
    (hkn : k ≤ n) (w : (V.q k).X) : (l ^ n) • w = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  show (l ^ n) • (Submodule.Quotient.mk u : V.X ⧸ V.F k) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul (PS E hA), Nat.cast_pow,
    hF k]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hkn (Ideal.pow_mem_pow (l_mem f hE) n)) trivial

theorem pow_smul_eq_zero_on_redF_obj (f : PS E hA →ₐ[OE E] OE E) (hE : FiniteDimensional ℚ_[l] E) (hF : ∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) {k n : ℕ}
    (hkn : k ≤ n) (I : Ideal (PS E hA)) (v : (moduleReductionFunctor I).obj (ModuleCat.of (PS E hA) (V.q k).X)) : (l ^ n) • v = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  show (l ^ n) • (Submodule.Quotient.mk w : (V.q k).X ⧸ (I • ⊤ : Submodule (PS E hA) (V.q k).X)) = 0
  rw [← Submodule.Quotient.mk_smul, quotient_pow_smul_eq_zero f hE hF hkn w]
  rfl

variable (t : ∀ k, (V.q k).X ≃+ (Fin d → IntegersModMaximalPow E k))
  (ht : ∀ k (v : V.X), t k (Submodule.Quotient.mk v) = fun i => Ideal.Quotient.mk (DerivedPatching.maximalIdealExtension₂ E (OE E) ^ k) (eV v i))
include ht

theorem t_smul (heV : ∀ x v, eV (x • v) = f x • eV v) (k : ℕ) (o : OE E) (v : (V.q k).X) :
    t k (algebraMap (OE E) (PS E hA) o • v) = o • t k v := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  show t k (algebraMap (OE E) (PS E hA) o • (Submodule.Quotient.mk u : V.X ⧸ V.F k)) = _
  rw [← Submodule.Quotient.mk_smul, ht, ht, heV, AlgHom.commutes]
  funext i
  simp only [Pi.smul_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem t_tr (k : ℕ) (w : (V.q (k + 1)).X) : t k ((V.tr k).1 w) = TwistedLatticeFiltration.vectorReductionSucc E d k (t (k + 1) w) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  show t k ((V.tr k).1 (Submodule.Quotient.mk u)) = _
  have e1 : (V.tr k).1 (Submodule.Quotient.mk u) = (Submodule.Quotient.mk u : V.X ⧸ V.F k) := rfl
  rw [e1, ht, ht]
  rfl

theorem t_act {Γ : Type} [Group Γ] (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (δ : Δ) (γ : Γ)
    (hW : ∀ x, eV (V.act δ x) = (W γ).mulVec (eV x)) (k : ℕ) (v : (V.q k).X) :
    t k (V.quotientAction₄ k δ v) = latticeRepBaseChange W (IntegersModMaximalPow E k) γ (t k v) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have e1 : V.quotientAction₄ k δ (Submodule.Quotient.mk u) = (Submodule.Quotient.mk (V.act δ u) : V.X ⧸ V.F k) := rfl
  rw [e1, ht, ht, hW]
  have := TwistedLatticeFiltration.vectorReductionModPow_equivariant W k γ (eV u)
  refine Eq.trans ?_ this
  funext i
  simp [NormFunctor.latticeRepBaseChange, CoefficientCohomologyEigenclass.vectorReductionModPow, Matrix.mulVec, dotProduct]
end
end TruncatedQuotientAction
end IntegralDuality
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

theorem shNat : IntegralDuality.LevelLemmaSplit.ShNat := by
  intro Λ T T' Γ 𝒢 M₁ M₂ _ _ _ _ _ _ _ _ _ _ _ Kp Γ' ι e 𝓜₁ 𝓜₂ ev₁ ev₂ a ρ₁ ρ₂ u φ hφ b₁ b₂ j β₁ β₂
    hb₁ hb₂ hu i₁ i₂ y
  have hb : ∀ x, b₂ (u.hom x) = PrimePowerCoefficientShortExact.fnLin a φ (b₁ x) := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
    rw [PrimePowerCoefficientShortExact.fnLin_val, hb₂, hb₁, hu]
  obtain ⟨z, rfl⟩ := WeightedShifting.EigenvectorPolynomialAction.piSurj 𝓜₁ j y
  obtain ⟨z₁, h11, h12⟩ := i₁ z
  obtain ⟨zu, hu1, hu2⟩ := WeightedShifting.EigenvectorPolynomialAction.mapInd u j z
  obtain ⟨z₂, h21, h22⟩ := i₂ zu
  obtain ⟨zf, hf1, hf2⟩ := WeightedShifting.EigenvectorPolynomialAction.mapInd (PrimePowerCoefficientShortExact.fnHom a (ι.comp Γ'.subtype) ρ₁ ρ₂ φ hφ) j z₁
  have e1 : ((groupCohomology.functor T Γ j).map u).hom (π 𝓜₁ j z) = π 𝓜₂ j zu := hu2
  have e2 : ((groupCohomology.functor T' Γ' j).map (PrimePowerCoefficientShortExact.fnHom a (ι.comp Γ'.subtype) ρ₁ ρ₂ φ hφ)).hom
      (π _ j z₁) = π _ j zf := hf2
  rw [e1, h12, e2, h22]
  congr 1
  apply WeightedShifting.EigenvectorPolynomialAction.iInj _ j
  funext γ
  rw [h21, hf1, hu1]
  simp only [MonoidHom.id_apply]
  rw [h11]
  exact hb _

end IntegralDuality

end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localComponentGL)

noncomputable section
namespace IntegralDuality
namespace DoubleCosetCongruence

theorem doubleCoset_congr {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ} {w : Fin q → Pl L} {K K' : Subgroup (GLa L m)}
    (D : NormFunctor.HyperspecialFactorData w m (GLa L m) K) (D' : NormFunctor.HyperspecialFactorData w m (GLa L m) K') (hj : ∀ h, D.j h = D'.j h)
    (J : Subgroup (NormFunctor.GQ w m)) (g : NormFunctor.GQ w m) (X : Multiset (GLa L m)) : D.IsDoubleCosetList J g X → D'.IsDoubleCosetList J g X := by
  rintro ⟨Z, hZ, h1, h2⟩
  exact ⟨Z, by rw [hZ]; exact Multiset.map_congr rfl fun h _ => hj h, h1, h2⟩

end DoubleCosetCongruence

theorem sphericalDoubleCosetList_holds : IntegralDuality.LevelLemmaSplit.SphericalDoubleCosetList := by
  intro L _ _ m l q U Λ 𝒬 J ix hG n i k
  have hw := hG.inj n
  have hs := NormFunctor.SphericalDoubleCosets₂.spherical_operator_doubleCoset (m := m) hw (fun u => TameTaylorWilesSystems.Kx u m) (fun _ => rfl) (ϖ := Λ.π n) i (Λ.tw n i).unif k
  refine DoubleCosetCongruence.doubleCoset_congr _ _ (fun h => ?_) _ _ _ hs
  show NormFunctor.LocalProductEmbedding.localProductEmbeddingGL hw h = _
  refine NormFunctor.LocalComponentCommutation.gl_ext fun u => ?_
  by_cases e : ∃ a, u = Λ.w n a
  · obtain ⟨a, rfl⟩ := e
    rw [NormFunctor.LocalProductEmbedding.cmpGL_localProductEmbedding, ← hG.proj n _ a, (𝒬.D n).pj]
  · simp only [not_exists] at e
    rw [NormFunctor.LocalProductEmbedding.cmpGL_localProductEmbedding_of_ne hw e, hG.emb n h u e]

end IntegralDuality

end

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight

noncomputable section
namespace IntegralDuality
namespace ModuleReductionSurjective

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {d : ℕ} {M : Type} [AddCommGroup M]

def reduceCoordinates (eV : M ≃+ (Fin d → OE E)) (k : ℕ) : M →+ (Fin d → IntegersModMaximalPow E k) where
  toFun v i := Ideal.Quotient.mk _ (eV v i)
  map_zero' := by funext i; simp
  map_add' v w := by funext i; simp

theorem reduceCoordinates_surjective (eV : M ≃+ (Fin d → OE E)) (k : ℕ) : Function.Surjective (reduceCoordinates eV k) := by
  intro w
  choose u hu using fun i => Ideal.Quotient.mk_surjective (w i)
  exact ⟨eV.symm u, funext fun i => by simp [reduceCoordinates, hu]⟩
end
end ModuleReductionSurjective

theorem quotientIsFreeTruncated_holds : LevelLemmaSplit.QuotientIsFreeTruncated := by
  intro l _ E d hA _ Δ _ f V eV hE hsm hF k
  have hker : (V.F k).toAddSubgroup = (ModuleReductionSurjective.reduceCoordinates eV k).ker := by
    ext v
    rw [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker, ocF l E hA d Δ f V eV hE hsm hF k v, funext_iff]
    simp [ModuleReductionSurjective.reduceCoordinates, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (ModuleReductionSurjective.reduceCoordinates_surjective eV k)), fun v => rfl⟩

end IntegralDuality

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace InducedEquivOperators
section
variable {L : Fld} [NumberField L] {m l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {O A 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ)
  (n : ℕ) (a : FiniteCoefficientModule A Q.Δ) (hη : ∀ i (v : a.X), η i • v = 0) (hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥)
include hη

theorem valuesIdentification_scalar_smul (hO : LevelLemmaSplit.OperatorActsAsMultiset) (hm : 0 < m) (hl : ∀ v : CoefficientReduction Λ J n (ModuleCat.of A a.X), (l ^ n) • v = 0)
    (r : 𝒬.WeylInvariantLevelRing J n) (x : A) (hr : InvariantRing.val _ _ r = 𝒬.o J n x) (v : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    InducedEvaluationEquiv.valuesIdentification Pk Q n a hI (r • v) z = x • InducedEvaluationEquiv.valuesIdentification Pk Q n a hI v z := by
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  rw [InducedEvaluationEquiv.valuesIdentification_apply, InducedEvaluationEquiv.valuesIdentification_apply]
  have := (hO Λ m 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c Pk n (ModuleCat.of A a.X) hm hX hη hl).2 r x hr v z
  erw [this]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (Pk.g n (ModuleCat.of A a.X) v z)
  erw [← hw]
  rfl

theorem valuesIdentification_X_smul {J' : LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (hO : LevelLemmaSplit.OperatorActsAsMultiset) (hm : 0 < m)
    (hl : ∀ v : CoefficientReduction Λ J n (ModuleCat.of A a.X), (l ^ n) • v = 0) (hG : GeneralLinearGlobalData 𝒬 J' ix) (i : 𝒬.I n) (w : AdelicSymplecticBasics.Pl L)
    (k : ℕ) (hix : ix n i = (w, k, true)) (x : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    InducedEvaluationEquiv.valuesIdentification Pk Q n a hI (𝒬.tW J n (MvPolynomial.X i) • x) z =
      ((NormFunctor.sphX m w k).map fun y => InducedEvaluationEquiv.valuesIdentification Pk Q n a hI x (z * y)).sum := by
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  rw [InducedEvaluationEquiv.valuesIdentification_operator_eq_sum Pk Q n a hI _ (𝒬.X n i)
    (fun x z => (hO Λ m 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c Pk n (ModuleCat.of A a.X) hm hX hη hl).1 i x z)]
  have hops := (hG.ops n i).2.2.2.2
  rw [hix] at hops
  simp only [if_true] at hops
  rw [← NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl] at hops
  have hf := InducedEvaluationEquiv.valuesIdentification_functionModel Pk Q n a hη hI
  refine IntegralDuality.TranslationHeckeCompatibility.sum_congr _ _ hops _ (fun k' hk' g => ?_) z
  exact (hf.rng _).1 ⟨x, rfl⟩ k' (Subgroup.mem_map.2 ⟨k', hk'.1, rfl⟩) g

theorem valuesIdentification_spherical_smul (hE : TwistedLatticeFiltration.OcE) (hD : LevelLemmaSplit.SphericalDoubleCosetList) [IsCMField L] {J' : LvJ L m}
    {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (hG : GeneralLinearGlobalData 𝒬 J' ix) (hm : 0 < m)
    (hl : ∀ v : CoefficientReduction Λ J n (ModuleCat.of A a.X), (l ^ n) • v = 0) (i : Fin q) (k : ℕ) (hk : k ≤ m) (t : 𝒬.WeylInvariantLevelRing J n)
    (ht : 𝒬.IsElementarySymmetricInvariant J n i k t) (x : FX Q (Pk.𝒟.F n) a) (z : GLa L m) :
    InducedEvaluationEquiv.valuesIdentification Pk Q n a hI (t • x) z = ((NormFunctor.sphX m (Λ.w n i) k).map fun y => InducedEvaluationEquiv.valuesIdentification Pk Q n a hI x (z * y)).sum := by
  have hX : Finite (ModuleCat.of A a.X) := a.fin
  exact InducedEvaluationEquiv.valuesIdentification_operator_eq_sum Pk Q n a hI _ _ (fun x z => hE Λ m 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c Pk n (ModuleCat.of A a.X) i k t
    (NormFunctor.sphX m (Λ.w n i) k) hm hX hη hl hk ht (hD L m l q U Λ 𝒬 J' ix hG n i k) x z) x z
end
end InducedEquivOperators
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL localToAdelicGL)

open scoped Classical

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace LevelLemmaAtDepth

set_option maxHeartbeats 1000000 in
theorem keyK (hE : TwistedLatticeFiltration.OcE) (hO : LevelLemmaSplit.OperatorActsAsMultiset) (hD : LevelLemmaSplit.SphericalDoubleCosetList)
    {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m q d hA : ℕ}
    [IsLocalRing (PS E hA)] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m}
    {S : Finset (AdelicSymplecticBasics.Pl L)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {η : Fin q → PS E hA}
    (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
    {𝒢 Tp : Type} [Group 𝒢] [One Tp] {jp : GLa L m →* 𝒢} {P : HeckeMonoidDatum (GLq L m) 𝒢 Tp}
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
    (β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
    (dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin m → IxS m S)
    (hm : 0 < m) (hG : GeneralLinearGlobalData 𝒬 J ix) (hAt : GeneralLinearAtP l jp J P) (hS : IsSys a₀ (sphericalHeckeMultiset m S))
    (pr : GLa L m →* GLa L m) (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1)
    (hSP : SPartProjection (rationalToAdelicGL₅ L m) (prodGL J) (levelAwayFromPrime l J) (levelArithmeticSubgroup l J) pr)
    (hwa : ∀ g, ∃ γ, pr (rationalToAdelicGL₅ L m γ * g) ∈ prodGL J)
    (sp : 𝒢 →* GLa L m) (hsp1 : ∀ y, jp (sp y) = y) (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1)
    (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) (n k : ℕ)
    (hβ : (∀ o, InvariantRing.val _ _ (β n (MvPolynomial.C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E hA) o)) ∧
      (∀ a, β n (MvPolynomial.X (Sum.inl a)) = 𝒬.tW _ n (MvPolynomial.X a) ∧
        ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
      ∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (MvPolynomial.X (Sum.inr v))) ∧
        (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2)
    (a : FiniteCoefficientModule (PS E hA) P.Δ) (hη : ∀ i (v : a.X), η i • v = 0)
    (hI : (maximalIdeal (PS E hA) ^ Λ.κ n • ⊤ : Submodule (PS E hA) a.X) = ⊥)
    (hl : ∀ v : CoefficientReduction Λ (maximalIdeal (PS E hA)) n (ModuleCat.of (PS E hA) a.X), (l ^ n) • v = 0)
    (t : a.X ≃+ (Fin d → IntegersModMaximalPow E k)) (ht : ∀ (o : OE E) v, t (algebraMap (OE E) (PS E hA) o • v) = o • t v)
    (hW : ∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) v, t (a.act ⟨_, h⟩ v) = latticeRepBaseChange W (IntegersModMaximalPow E k) γ (t v)) :
    ∃ b : (indRep P (Pk.𝒟.F n) a).V →+ ArithmeticGroupCohomology.Fn a₀ (Fin d → IntegersModMaximalPow E k),
      (∀ x g, (b x).val g = t (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) a (InducedEvaluationEquiv.valuesIdentification Pk P n a hI) jp x ((pr g)⁻¹ * g))) ∧
      ∀ j, ∃ B : groupCohomology (indRep P (Pk.𝒟.F n) a) j ≃+
          AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) ((rationalToAdelicGL₅ L m).comp (levelArithmeticSubgroup l J).subtype) j,
        ArithmeticGroupCohomology.Induces (levelArithmeticSubgroup l J).subtype (indRep P (Pk.𝒟.F n) a)
          (AutomorphicCohomology.coefficientModule a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) ((rationalToAdelicGL₅ L m).comp (levelArithmeticSubgroup l J).subtype)) b j B.toAddMonoidHom ∧
        ∀ bb y, B ((MvPolynomial.C (β n bb) : MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) • y) =
          MvPolynomial.rename (dn n) bb • B y := by
  have hK0 : ∀ k ∈ prodGL J, jp k ∈ P.K := fun k hk => ((hAt.lev k).1 hk).2
  have hInd := InducedEvaluationEquiv.inducedModule_of_annihilated Pk P J jp hG.K hAt.iot hAt.lev sp hsp1 hsp2 hsp3 n a hη hI
  letI iOX : Module (OE E) a.X := Module.compHom a.X (algebraMap (OE E) (PS E hA))
  haveI : IsScalarTower (OE E) (PS E hA) a.X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI iOR : Algebra (OE E) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) :=
    ((algebraMap (PS E hA) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n))).comp
      (algebraMap (OE E) (PS E hA))).toAlgebra
  haveI : IsScalarTower (OE E) (PS E hA) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hInd' := IntegralDuality.InducedRestrictionGL.indM_resRep (Λ := OE E) hInd
  let tL : a.X ≃ₗ[OE E] (Fin d → IntegersModMaximalPow E k) := { t with map_smul' := fun o v => ht o v }
  have hInd2 := HeckeCompatibilityRename.inducedModule_transport hInd' tL
  have hκ : ∀ k' : prodGL J, pr k'.1 = 1 → HeckeCompatibilityRename.conjRepresentation (IntegralDuality.InducedRestrictionGL.resRep (Λ := OE E)
      (FunctionModelKernelOperator.kap P a jp (prodGL J) fun k hk => ((hAt.lev k).1 hk).2)) tL k' = 1 := fun k' hk1 =>
    LinearMap.ext fun v => by
      rw [HeckeCompatibilityRename.conjRepresentation_apply, IntegralDuality.InducedRestrictionGL.resRep_apply, FunctionModelKernelOperator.kap_apply]
      have : jp k'.1 = 1 := (IntegralDuality.PrimeToLProjectionTrivial.jp_pr_eq_jp pr hpr hAt k'.1).symm.trans (by rw [hk1, map_one])
      rw [FunctionModelKernelOperator.act_eq a _ this, LinearEquiv.apply_symm_apply]; rfl
  have hρ : ∀ (γ : levelArithmeticSubgroup l J) (h : pr (rationalToAdelicGL₅ L m γ) ∈ prodGL J), latticeRepBaseChange W (IntegersModMaximalPow E k) γ =
      HeckeCompatibilityRename.conjRepresentation (IntegralDuality.InducedRestrictionGL.resRep (Λ := OE E)
        (FunctionModelKernelOperator.kap P a jp (prodGL J) fun k hk => ((hAt.lev k).1 hk).2)) tL ⟨_, h⟩ := fun γ h =>
    LinearMap.ext fun v => by
      rw [HeckeCompatibilityRename.conjRepresentation_apply, IntegralDuality.InducedRestrictionGL.resRep_apply, FunctionModelKernelOperator.kap_apply]
      have hjp := IntegralDuality.PrimeToLProjectionTrivial.jp_pr_eq_jp pr hpr hAt (rationalToAdelicGL₅ L m γ)
      have h' : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ := by rw [← hjp]; exact P.le _ (hK0 _ h)
      have e1 : (⟨jp (pr (rationalToAdelicGL₅ L m γ)), P.le _ (hK0 _ h)⟩ : P.Δ) = ⟨jp (rationalToAdelicGL₅ L m γ), h'⟩ := Subtype.ext hjp
      show _ = t (a.act ⟨jp (pr (rationalToAdelicGL₅ L m γ)), P.le _ (hK0 _ h)⟩ (tL.symm v))
      rw [e1, hW γ h']
      exact congrArg _ (tL.apply_symm_apply v).symm
  obtain ⟨b, hb, hn⟩ := AutomorphicCohomology.shK_holds (OE E) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n))
    (MvPolynomial (IxS m S) (OE E)) (GLq L m) (GLa L m) (Fin d → IntegersModMaximalPow E k) (GLLines L m) (rationalToAdelicGL₅ L m) (prodGL J) (levelAwayFromPrime l J)
    (levelArithmeticSubgroup l J) pr _ (indRep P (Pk.𝒟.F n) a) _ a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) IntegralDuality.InvariantDownwardFamily.emp hSP hwa hInd2 hκ hρ
  have hbv : ∀ x g, (b x).val g =
      t (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) a (InducedEvaluationEquiv.valuesIdentification Pk P n a hI) jp x ((pr g)⁻¹ * g)) := fun x g => hb x g
  have he := InducedEvaluationEquiv.valuesIdentification_functionModel Pk P n a hη hI
  have hs := InducedEvaluationEquiv.sectionDatum_of_commute P J jp hG.K hAt.iot sp hsp1 hsp2 hsp3
  have htriv : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → ∀ kk, ∀ h ∈ NormFunctor.sphX m w kk, jp h = 1 ∧ pr h = 1 := fun w hw kk h hh => by
    obtain ⟨c, rfl⟩ := NormFunctor.DiamondCommutation₃.exists_eq_locGL_of_mem_sphX₂ hh
    exact IntegralDuality.PrimeToLProjectionTrivial.triv_loc pr hpr hAt hw c
  have hval : ∀ (r : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (Xs : Multiset (GLa L m)), (∀ h ∈ Xs, jp h = 1 ∧ pr h = 1) →
      (∀ x z, InducedEvaluationEquiv.valuesIdentification Pk P n a hI (r • x) z = (Xs.map fun h => InducedEvaluationEquiv.valuesIdentification Pk P n a hI x (z * h)).sum) →
      ∀ x g, (b ((MvPolynomial.C r : MvPolynomial Tp _) • x)).val g = (Xs.map fun h => (b x).val (g * h)).sum := by
    intro r Xs hX hr x g
    have := IntegralDuality.TranslationHeckeCompatibility.b_op (σ := Tp) he hs pr
      (fun x g => FunctionModelKernelOperator.ev P (Pk.𝒟.F n) a (InducedEvaluationEquiv.valuesIdentification Pk P n a hI) jp x ((pr g)⁻¹ * g)) (fun _ _ => rfl) r Xs hX hr x g
    rw [hbv, this, map_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun h _ => (hbv x (g * h)).symm)
  have hCv : ∀ (o : OE E) x g, (b ((MvPolynomial.C (β n (MvPolynomial.C o)) : MvPolynomial Tp _) • x)).val g =
      o • (b x).val g := by
    intro o x g
    have e1 := FunctionModelKernelOperator.ev_apply P (Pk.𝒟.F n) a (InducedEvaluationEquiv.valuesIdentification Pk P n a hI) jp
      ((MvPolynomial.C (β n (MvPolynomial.C o)) : MvPolynomial Tp _) • x) ((pr g)⁻¹ * g)
    have e2 := FunctionModelKernelOperator.C_val (σ := Tp) (P := P) (F := Pk.𝒟.F n) (a := a) (β n (MvPolynomial.C o)) x (jp ((pr g)⁻¹ * g))
    have e3 := InducedEquivOperators.valuesIdentification_scalar_smul Pk P n a hη hI hO hm hl _ _ (hβ.1 o)
      ((show IndS P (Pk.𝒟.F n) a from x).1 (jp ((pr g)⁻¹ * g))) ((pr g)⁻¹ * g)
    refine (hbv _ g).trans (((congrArg t e1).trans ((congrArg (fun v => t (InducedEvaluationEquiv.valuesIdentification Pk P n a hI v ((pr g)⁻¹ * g)))
      e2).trans ((congrArg t e3).trans (ht _ _)))).trans (congrArg (o • ·) (hbv x g).symm))
  have hop : ∀ bb x, b ((MvPolynomial.C (β n bb) : MvPolynomial Tp _) • x) = MvPolynomial.rename (dn n) bb • b x := by
    intro bb x
    refine HeckeCompatibilityRename.hecke_compat_rename a₀ (indRep P (Pk.𝒟.F n) a) (MvPolynomial.C.comp (β n)) (dn n) b (fun o x => ?_)
      (fun v => ?_) bb x
    · exact ArithmeticGroupCohomology.Fn.ext fun g => hCv o x g
    · rcases v with a' | v
      · refine ⟨sphericalHeckeMultiset m S (dn n (Sum.inl a')), hS _, fun x g => ?_⟩
        have hix := (hβ.2.1 a').2
        have hw0 : (dn n (Sum.inl a')).1.1 ∉ UnitaryTraceFormula.ovP L l := by
          have := (hG.ops n a').1; rwa [hix] at this
        refine hval _ _ (htriv _ hw0 _) (fun x z => ?_) x g
        rw [(hβ.2.1 a').1]
        exact InducedEquivOperators.valuesIdentification_X_smul Pk P n a hη hI hO hm hl hG a' _ _ hix x z
      · refine ⟨sphericalHeckeMultiset m S (dn n (Sum.inr v)), hS _, fun x g => ?_⟩
        have hIsE := (hβ.2.2 v).1
        have h1 := (hβ.2.2 v).2.1
        have h2 := (hβ.2.2 v).2.2
        have hsX : sphericalHeckeMultiset m S (dn n (Sum.inr v)) = NormFunctor.sphX m (Λ.w n v.1) (v.2.val + 1) := by
          show NormFunctor.sphX m (dn n (Sum.inr v)).1.1 ((dn n (Sum.inr v)).2.val + 1) = _
          rw [h1, h2]
        have key := hval _ _ (htriv _ (hG.off n v.1).1 _)
          (fun x z => InducedEquivOperators.valuesIdentification_spherical_smul Pk P n a hη hI hE hD hG hm hl v.1 (v.2.val + 1) v.2.isLt _ hIsE x z) x g
        exact key.trans (congrArg (fun Xs => (Multiset.map (fun h => (b x).val (g * h)) Xs).sum) hsX).symm
  refine ⟨b, hbv, fun j => ?_⟩
  obtain ⟨B, hB, hBt⟩ := (hn j).1
  exact ⟨B, hB, fun bb y => hBt _ _ (hop bb) y⟩

end LevelLemmaAtDepth
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter ChangeOfWeight CategoryTheory
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace IntegralDuality
namespace InducedLevelAssembly

set_option maxHeartbeats 1000000 in
theorem lvl_of (hE : TwistedLatticeFiltration.OcE) (hO : LevelLemmaSplit.OperatorActsAsMultiset) (hH : LevelLemmaSplit.HcNat) (hN : LevelLemmaSplit.ShNat) (hD : LevelLemmaSplit.SphericalDoubleCosetList)
    (hT : LevelLemmaSplit.QuotientIsFreeTruncated) : LevelLemmaSplit.InducedLevelLemma := by
  intro l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e W f V eV a₀ β dn hEf hm hU hJ hG hAt hS hFin
    hf heV hF hW hβ n
  haveI : Nonempty (GLLines L m) := GeneralLinearInducedModel.nonempty_YG L m hm
  obtain ⟨pr, hpr, hSP, hwa, -⟩ := IntegralDuality.packG L m l J S hm hJ
  obtain ⟨sp, hsp1, hsp2, -, hsp3⟩ := QuotientSection.secOf (fun w => localComponentGL (ι := Fin m) w)
    (fun g g' h => GeneralLinearInducedModel.glExt L m h) (UnitaryTraceFormula.ovP L l) pr hpr jp hAt.sur hAt.ker
  choose t ht using hT l E d hA Δ f V eV hEf heV hF
  choose G hGn using fun j => hH (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) (GLq L m) (GLLines L m) j
  have hηk : ∀ k i (v : (restrictFiniteModule₂ e.toMonoidHom (V.q k)).X), η i • v = 0 := fun k => TruncatedQuotientAction.q_eta η hf heV k
  have hIk : ∀ k, k ≤ Λ.κ n →
      (maximalIdeal (PS E hA) ^ Λ.κ n • ⊤ : Submodule (PS E hA) (restrictFiniteModule₂ e.toMonoidHom (V.q k)).X) = ⊥ :=
    fun k hk => TruncatedQuotientAction.q_kill hF hk
  have hlk : ∀ k, k ≤ n → ∀ v : CoefficientReduction Λ (maximalIdeal (PS E hA)) n
      (ModuleCat.of (PS E hA) (restrictFiniteModule₂ e.toMonoidHom (V.q k)).X), (l ^ n) • v = 0 :=
    fun k hkn => TruncatedQuotientAction.pow_smul_eq_zero_on_redF_obj f hEf hF hkn _
  have htk : ∀ k (o : OE E) v, t k (algebraMap (OE E) (PS E hA) o • v) = o • t k v := TruncatedQuotientAction.t_smul t ht heV
  have hWk : ∀ k (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) v,
      t k ((restrictFiniteModule₂ e.toMonoidHom (V.q k)).act ⟨_, h⟩ v) = latticeRepBaseChange W (IntegersModMaximalPow E k) γ (t k v) := fun k γ h v =>
    TruncatedQuotientAction.t_act t ht W (e ⟨_, h⟩) γ (hW γ h) k v
  have key := fun k (hk : k ≤ Λ.κ n) (hkn : k ≤ n) => LevelLemmaAtDepth.keyK hE hO hD Pk W a₀ β dn hm hG hAt hS pr hpr hSP hwa
    sp hsp1 hsp2 hsp3 n k (hβ n) (restrictFiniteModule₂ e.toMonoidHom (V.q k)) (hηk k) (hIk k hk) (hlk k hkn) (t k) (htk k) (hWk k)
  choose b hb B hB using key
  have key' : ∀ k j, ∃ Ψ : ComplexCohomology (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily (GLq L m) (GLLines L m)) IntegralDuality.InvariantDownwardFamily.emp
      (indRep P (Pk.𝒟.F n) (restrictFiniteModule₂ e.toMonoidHom (V.q k)))) j →+ AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) (arithmeticSubgroupEmbedding l J) j,
      ∀ (hk : k ≤ Λ.κ n) (hkn : k ≤ n), Ψ = (B k hk hkn j).toAddMonoidHom.comp (G j _).toLinearMap.toAddMonoidHom := by
    intro k j
    by_cases h : k ≤ Λ.κ n ∧ k ≤ n
    · exact ⟨(B k h.1 h.2 j).toAddMonoidHom.comp (G j _).toLinearMap.toAddMonoidHom, fun _ _ => rfl⟩
    · exact ⟨0, fun hk hkn => absurd ⟨hk, hkn⟩ h⟩
  choose Ψ hΨ using key'
  refine ⟨Ψ, fun k hk hkn j => ⟨?_, fun bb y => ?_, fun hk1 hkn1 y => ?_⟩⟩
  · rw [hΨ k j hk hkn]
    exact (B k hk hkn j).bijective.comp (G j _).bijective
  · rw [hΨ k j hk hkn]
    exact (congrArg (B k hk hkn j) ((G j _).map_smul _ y)).trans ((hB k hk hkn j).2 bb _)
  · rw [hΨ k j hk hkn, hΨ (k + 1) j hk1 hkn1]
    letI iOR : Algebra (OE E) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) :=
      ((algebraMap (PS E hA) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n))).comp
        (algebraMap (OE E) (PS E hA))).toAlgebra
    have hev : ∀ x g, t k (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) (restrictFiniteModule₂ e.toMonoidHom (V.q k))
        (InducedEvaluationEquiv.valuesIdentification Pk P n _ (hIk k hk)) jp ((indMap P (Pk.𝒟.F n) (LevelLemmaSplit.trRes e.toMonoidHom V k)).hom x) g) =
        TwistedLatticeFiltration.vectorReductionSucc E d k (t (k + 1) (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) (restrictFiniteModule₂ e.toMonoidHom (V.q (k + 1)))
          (InducedEvaluationEquiv.valuesIdentification Pk P n _ (hIk (k + 1) hk1)) jp x g)) := fun x g =>
      (congrArg (t k) (InducedEvaluationEquiv.ev_nat Pk P jp n _ _ (LevelLemmaSplit.trRes e.toMonoidHom V k) (hηk _) (hηk _) (hIk _ hk1)
        (hIk _ hk) x g)).trans (TruncatedQuotientAction.t_tr t ht k _)
    have e1 := hGn j _ _ (indMap P (Pk.𝒟.F n) (LevelLemmaSplit.trRes e.toMonoidHom V k)) y
    refine (congrArg (B k hk hkn j) e1).trans ?_
    exact hN (OE E) (MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) (MvPolynomial (IxS m S) (OE E)) (GLq L m)
      (GLa L m) (Fin d → IntegersModMaximalPow E (k + 1)) (Fin d → IntegersModMaximalPow E k) (levelAwayFromPrime l J) (levelArithmeticSubgroup l J) (rationalToAdelicGL₅ L m) pr _ _
      (((t (k + 1)).toAddMonoidHom.compLeft (GLa L m)).comp (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) _
        (InducedEvaluationEquiv.valuesIdentification Pk P n _ (hIk (k + 1) hk1)) jp))
      (((t k).toAddMonoidHom.compLeft (GLa L m)).comp (FunctionModelKernelOperator.ev P (Pk.𝒟.F n) _ (InducedEvaluationEquiv.valuesIdentification Pk P n _ (hIk k hk)) jp))
      a₀ (latticeRepBaseChange W (IntegersModMaximalPow E (k + 1))) (latticeRepBaseChange W (IntegersModMaximalPow E k)) (indMap P (Pk.𝒟.F n) (LevelLemmaSplit.trRes e.toMonoidHom V k))
      (TwistedLatticeFiltration.vectorReductionSucc E d k) (TwistedLatticeFiltration.vectorReductionSucc_equivariant W k) (b (k + 1) hk1 hkn1) (b k hk hkn) j
      (B (k + 1) hk1 hkn1 j).toAddMonoidHom (B k hk hkn j).toAddMonoidHom (hb (k + 1) hk1 hkn1) (hb k hk hkn) hev
      (hB (k + 1) hk1 hkn1 j).1 (hB k hk hkn j).1 _

end InducedLevelAssembly
end IntegralDuality
end
end
section

namespace IntegralDuality

theorem ocS_of (hE : IntegralDuality.TwistedLatticeFiltration.OcE) : IntegralDuality.TwistedLatticeFiltration.OcS :=
  LevelLemmaFromInduced.occurrence_of_inducedLevelLemma (InducedLevelAssembly.lvl_of hE operatorActsAsMultiset_holds hcNat shNat sphericalDoubleCosetList_holds quotientIsFreeTruncated_holds)

end IntegralDuality

end
