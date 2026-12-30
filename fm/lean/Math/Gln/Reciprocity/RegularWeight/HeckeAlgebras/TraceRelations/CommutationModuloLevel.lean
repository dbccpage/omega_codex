import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedPolynomialModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.GeneralLinearStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedModuleRepresentation
section

open ArithmeticGroupCohomology MvPolynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology.DoubleCosetNormaliser
variable {S G I H : Type} [CommRing S] [Group G] [Group H] {K : Subgroup G}

theorem gen_mem (x : G) (hx : x ∈ K) : MonoidAlgebra.single x (1 : S) - 1 ∈ (Level.triv S K).ideal :=
  Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩

theorem single_hecke (k : G) (hk : ∀ x ∈ K, k⁻¹ * x * k ∈ K) :
    ∀ y ∈ (Level.triv S K).ideal, y * MonoidAlgebra.single k (1 : S) ∈ (Level.triv S K).ideal := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    have h := (Level.triv S K).ideal.mul_mem_left (MonoidAlgebra.single k (1 : S)) (gen_mem (S := S) _ (hk x.1 x.2))
    have e : (MonoidAlgebra.single x.1 (1 : S) - 1) * MonoidAlgebra.single k (1 : S) =
        MonoidAlgebra.single k (1 : S) * (MonoidAlgebra.single (k⁻¹ * x.1 * k) (1 : S) - 1) := by
      rw [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        show k * (k⁻¹ * x.1 * k) = x.1 * k by group, mul_one (MonoidAlgebra.single k (1 : S)), one_mul (MonoidAlgebra.single k (1 : S))]
    rw [← e] at h
    exact h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem dbl_comm (j : H →* G) (Kw : Subgroup H) (δ : H) (y : G) (hy : ∀ h, Commute y (j h)) :
    Commute (MonoidAlgebra.single y (1 : S)) (dbl S j Kw δ) := by
  unfold dbl
  refine finsum_mem_induction (fun t => Commute (MonoidAlgebra.single y (1 : S)) t) (Commute.zero_right _)
    (fun _ _ h h' => h.add_right h') fun h _ => ?_
  show _ * _ = _ * _
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, (hy _).eq]

theorem comm_gen (t d : MonoidAlgebra S G) (ht : t ∈ (Level.triv S K).hecke) (hd : t - d ∈ (Level.triv S K).ideal)
    (k x : G) (hk : ∀ x ∈ K, k⁻¹ * x * k ∈ K) (hx : x ∈ K) (hc : Commute (MonoidAlgebra.single (k * x⁻¹) (1 : S)) d) :
    MonoidAlgebra.single k (1 : S) * t - t * MonoidAlgebra.single k 1 ∈ (Level.triv S K).ideal := by
  have e0 : MonoidAlgebra.single k (1 : S) = MonoidAlgebra.single (k * x⁻¹) (1 : S) * MonoidAlgebra.single x 1 := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel_right, mul_one]
  have h1 := ht _ (gen_mem (S := S) x hx)
  have h2 := single_hecke k hk _ hd
  have h3 := gen_mem (S := S) x hx
  generalize MonoidAlgebra.single k (1 : S) = u at *
  generalize MonoidAlgebra.single (k * x⁻¹) (1 : S) = v at *
  generalize MonoidAlgebra.single x (1 : S) = w at *
  have e : u * t - t * u = v * ((w - 1) * t) + v * (t - d) - (d * v) * (w - 1) - (t - d) * u := by
    rw [mul_sub v t d, hc.eq, e0]; noncomm_ring
  rw [e]
  exact sub_mem (sub_mem (add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ hd)) (Ideal.mul_mem_left _ _ h3)) h2

theorem comm_all (a : (Level.triv S K).Act (MvPolynomial I S)) (k : G) (hk : ∀ x ∈ K, k⁻¹ * x * k ∈ K)
    (hX : ∀ i, MonoidAlgebra.single k (1 : S) * a.op (X i) - a.op (X i) * MonoidAlgebra.single k 1 ∈ (Level.triv S K).ideal)
    (s : MvPolynomial I S) :
    MonoidAlgebra.single k (1 : S) * a.op s - a.op s * MonoidAlgebra.single k 1 ∈ (Level.triv S K).ideal := by
  have hu := single_hecke (S := S) k hk
  generalize MonoidAlgebra.single k (1 : S) = u at *
  have cong : ∀ t d, t - d ∈ (Level.triv S K).ideal → u * d - d * u ∈ (Level.triv S K).ideal →
      u * t - t * u ∈ (Level.triv S K).ideal := fun t d h h' => by
    have e : u * t - t * u = (u * d - d * u) + u * (t - d) - (t - d) * u := by noncomm_ring
    rw [e]; exact sub_mem (add_mem h' (Ideal.mul_mem_left _ _ h)) (hu _ h)
  induction s using MvPolynomial.induction_on with
  | C c =>
    refine cong _ _ (a.alg c) ?_
    rw [Algebra.commutes, sub_self]; exact zero_mem _
  | add p q hp hq =>
    refine cong _ _ (a.add p q) ?_
    have e : u * (a.op p + a.op q) - (a.op p + a.op q) * u = (u * a.op p - a.op p * u) + (u * a.op q - a.op q * u) := by
      noncomm_ring
    rw [e]; exact add_mem hp hq
  | mul_X p i hp =>
    refine cong _ _ (a.mul p (X i)) ?_
    have e : u * (a.op p * a.op (X i)) - (a.op p * a.op (X i)) * u =
        (u * a.op p - a.op p * u) * a.op (X i) + a.op p * (u * a.op (X i) - a.op (X i) * u) := by noncomm_ring
    rw [e]; exact add_mem (a.mem _ _ hp) (Ideal.mul_mem_left _ _ (hX i))

variable {M : Type} [AddCommGroup M] [Module S M]

theorem transl_dbl (j : H →* G) (Kw : Subgroup H) (δ : H) (f : G → M) (g : G) :
    transl M (dbl S j Kw δ) f g = transl M (dbl ℤ j Kw δ) f g := by
  unfold dbl
  by_cases h : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ h, finsum_mem_eq_finite_toFinset_sum _ h, map_sum, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [transl_single, transl_single, one_smul, one_smul]
  · by_cases hS : Nontrivial S
    · rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite]
      · simp
      · rwa [Set.inter_eq_left.2 fun c _ => by simp]
      · rwa [Set.inter_eq_left.2 fun c _ => by simp]
    · have := not_nontrivial_iff_subsingleton.1 hS
      have := Module.subsingleton S M
      exact Subsingleton.elim _ _

theorem op_all {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (a : (Level.triv S K).Act (MvPolynomial I S))
    (f : MvPolynomial I S →+* T) (ev : V →+ (G → M)) (hK : ∀ x, ∀ k ∈ K, ∀ g, ev x (g * k) = ev x g)
    (hC : ∀ c x, ev (f (C c) • x) = c • ev x) (d : I → MonoidAlgebra S G) (hd : ∀ i, a.op (X i) - d i ∈ (Level.triv S K).ideal)
    (hX : ∀ i x, ev (f (X i) • x) = transl M (d i) (ev x)) (r : MvPolynomial I S) (x : V) :
    ev (f r • x) = transl M (a.op r) (ev x) := by
  have hs : ∀ x, ev x ∈ (Level.triv S K).sub M := fun x k g => by
    show ev x (g * k.1) = (1 : S) • ev x g
    rw [one_smul]; exact hK x k.1 k.2 g
  induction r using MvPolynomial.induction_on generalizing x with
  | C c => rw [hC, ← MvPolynomial.algebraMap_eq, Level.Act.congr M (a.alg c) (hs x), AlgHom.commutes]; rfl
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, Level.Act.congr M (a.add p q) (hs x), map_add]; rfl
  | mul_X p i hp =>
    rw [map_mul, mul_smul, hp, hX, Level.Act.congr M (a.mul p (X i)) (hs x), map_mul, Module.End.mul_apply,
      Level.Act.congr M (hd i) (hs x)]
end AutomorphicCohomology.DoubleCosetNormaliser
end
end
section

open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalIntegralElementInLevel
theorem locGL_mem_kmm {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Sn : Finset (Pl L)} (mm : Pl L → ℕ) {w : Pl L} (hw : w ∉ Sn)
    {y : GL (Fin m) (Fv L w)} (hy : y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : localToAdelicGL w y ∈ LevelAnnihilationClasses.kmm m Sn mm := by
  unfold LevelAnnihilationClasses.kmm prodGL
  refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_comap.2 ?_
  by_cases e : u = w
  · subst e; rw [SphericalOperatorsAllLevels.cmp_loc]; beta_reduce; rw [if_neg hw]; exact hy
  · rw [SphericalOperatorsAllLevels.cmp_loc_ne e]; exact one_mem _
end LocalIntegralElementInLevel
namespace InducedModuleCommutation
theorem commK_holds : OperatorsCommuteModIdeal := by
  intro L _ _ m l _ E Sn mm K hle hK hN a' ha s k hk
  refine DoubleCosetNormaliser.comm_all a' k (hN k hk) (fun x => ?_) s
  refine DoubleCosetNormaliser.comm_gen _ _ (a'.mem _) (ha x) k (localToAdelicGL x.1.1 (localComponentGL x.1.1 k)) (hN k hk)
    (LocalIntegralElementInLevel.locGL_mem_kmm mm x.1.2.1 (hK k hk _ x.1.2.1)) (DoubleCosetNormaliser.dbl_comm _ _ _ _ fun h => SphericalOperatorsAllLevels.comm_of ?_ h)
  rw [map_mul, map_inv, SphericalOperatorsAllLevels.cmp_loc, mul_inv_cancel]
end InducedModuleCommutation
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace OperatorCommutationModuloLevel

theorem conj_mem {G : Type} [Group G] {K' K : Subgroup G} (hle : K' ≤ K) (hN : (K'.subgroupOf K).Normal) :
    ∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K' := fun k hk x hx =>
  Subgroup.mem_subgroupOf.1 (hN.conj_mem ⟨x, hle hx⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨k, hk⟩)

theorem conj_mem' {G : Type} [Group G] {K' K : Subgroup G} (hle : K' ≤ K) (hN : (K'.subgroupOf K).Normal) :
    ∀ k ∈ K, ∀ x ∈ K', k⁻¹ * x * k ∈ K' := fun k hk x hx => by
  have := conj_mem hle hN k⁻¹ (inv_mem hk) x hx
  rwa [inv_inv] at this

theorem inv_of {Λ T Γ G M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group G] [AddCommGroup M] [Module Λ M]
    {ι : Γ →* G} {K K' : Subgroup G} {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (G → M)}
    (hI : IsInducedFunctionModule ι K κ 𝓜 ev) (hle : K' ≤ K) (ht : ∀ k : K, k.1 ∈ K' → κ k = 1) :
    ∀ x, ∀ k ∈ K', ∀ g, ev x (g * k) = ev x g := fun x k hk g => by
  have := (hI.rng (ev x)).1 ⟨x, rfl⟩ ⟨k, hle hk⟩ g
  rw [ht _ (inv_mem hk)] at this
  exact this

theorem component_mem_integral_of_not_mem {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
    {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢) (n : ℕ) {Jl : LvJ L m} {S Sn : Finset (Pl L)}
    (hK : 𝒬.K = NormFunctor.levelAwayFromPrime l Jl) (hG : IsHyperspecialOutsideLevel l Jl S) (hS : S ⊆ Sn) :
    ∀ k ∈ IntegralDuality.GeneralLinearInducedInput.InducedModuleLevel 𝒬 P jp n, ∀ w ∉ Sn, localComponentGL w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  intro k hk w hw
  have h1 : k ∈ 𝒬.K := hk.1.1
  rw [hK] at h1
  have h2 := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h1 w)
  have hw' : w ∉ S := fun h => hw (hS h)
  beta_reduce at h2
  rwa [if_neg fun h => hw' (hG.ell w h), hG.off w hw'] at h2

section fk
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (σ : Type) (E : Cf l) [Algebra (OE E) A] (Sn : Finset (Pl L)) (n : ℕ)
    (e : WeightedShifting.IxG m Sn → 𝒬.I n)
theorem fK_X_eq_C_op (x : WeightedShifting.IxG m Sn) : LevelAnnihilationClasses.fK 𝒬 J σ E Sn n e (X x) = C (𝒬.op J n (e x)) := by
  unfold LevelAnnihilationClasses.fK GlobalLevelData.op
  rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X']
theorem fK_C_eq_algebraMap (c : OE E) : LevelAnnihilationClasses.fK 𝒬 J σ E Sn n e (C c) = algebraMap A (MvPolynomial σ (𝒬.R J n)) (algebraMap (OE E) A c) := by
  unfold LevelAnnihilationClasses.fK
  rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_C, IsScalarTower.algebraMap_apply A (𝒬.R J n), MvPolynomial.algebraMap_eq]
  rfl
end fk

set_option maxHeartbeats 1000000 in
theorem inducedOperators_of_indG (hg : IntegralDuality.GeneralLinearInducedModule) : InducedModuleOperators.InducedPolynomialModule₂ := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hd hG hA hη hl
  have H := hg L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hd hG hA hη hl
  beta_reduce at H ⊢
  intro E _ Sn e hE hix hSn a
  obtain ⟨k₀, mm₀, H⟩ := H a
  refine ⟨k₀, mm₀, fun n hn mm h1 h2 a' ha' => ?_⟩
  obtain ⟨hk, ev, hI, hop, hlev⟩ := H n hn
  obtain ⟨hle, hN, ht⟩ := hlev (Sn n) mm (hSn n).1 (hSn n).2 h1 h2
  letI : Module (OE E) a.X := Module.compHom a.X (algebraMap (OE E) A)
  refine ⟨_, _, ev, hI, hle, conj_mem hle hN, ht, hk,
    InducedModuleCommutation.commK_holds L m l E (Sn n) mm _ hle (component_mem_integral_of_not_mem P jp n hd.K hG (hSn n).1) (conj_mem' hle hN) a' ha', fun r x => ?_⟩
  refine DoubleCosetNormaliser.op_all a' (LevelAnnihilationClasses.fK 𝒬 J σ E (Sn n) n (e n)) ev (inv_of hI hle ht) (fun c x => ?_) _ ha' (fun i x => ?_) r x
  · rw [fK_C_eq_algebraMap, hI.sca]; rfl
  · funext g
    rw [fK_X_eq_C_op, hop, hix]
    exact (DoubleCosetNormaliser.transl_dbl _ _ _ _ _).symm
end OperatorCommutationModuloLevel
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl transl)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ModuleCommutationModuloLevel

theorem desc {S T T' Λ Γ G M : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [CommRing Λ] [Group Γ] [Group G]
    [AddCommGroup M] [Module Λ M] [Module S M] [Algebra S Λ] [Algebra Λ T'] (hSM : ∀ (s : S) (v : M), s • v = algebraMap S Λ s • v)
    {K' K : Subgroup G} (κ : Representation Λ K M) {ι : Γ →* G} {𝓜 : Rep.{0} T' Γ} {ev : 𝓜.V →+ (G → M)}
    (hI : IsInducedFunctionModule ι K κ 𝓜 ev) (hle : K' ≤ K) (hN : ∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K') (ht : ∀ k : K, k.1 ∈ K' → κ k = 1)
    (l k₀ : ℕ) (hk : ∀ v : M, (l : Λ) ^ k₀ • v = 0) (a' : (Level.triv S K').Act T) (f : T →+* T')
    (hc : ∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈ (Level.triv S K').ideal)
    (hop : ∀ r x, ev (f r • x) = transl M (a'.op r) (ev x)) :
    ∃ (Δ : Type) (_ : Group Δ) (π : K →* Δ) (D : MiddleDegreeVanishing.FunctionModuleTranslation.Datum a' π) (N : Rep.{0} S Δ),
      (∀ v : N.V, (l : S) ^ k₀ • v = 0) ∧ ∀ H : Subgroup Γ,
      ∃ ε : (MiddleDegreeVanishing.FunctionModuleTranslation.equivariantFunctionRep D (ι.comp H.subtype) N).V ≃+ (Rep.res H.subtype 𝓜).V,
        (∀ g v, ε ((MiddleDegreeVanishing.FunctionModuleTranslation.equivariantFunctionRep D (ι.comp H.subtype) N).ρ g v) = (Rep.res H.subtype 𝓜).ρ g (ε v)) ∧
        (∀ r v, ε (r • v) = f r • ε v) := by
  have : IsScalarTower S Λ M := ⟨fun x y z => by rw [Algebra.smul_def, mul_smul, hSM]⟩
  have : (K'.subgroupOf K).Normal := ⟨fun x hx k => Subgroup.mem_subgroupOf.2 (hN k.1 k.2 x.1 (Subgroup.mem_subgroupOf.1 hx))⟩
  refine ⟨InducedModuleRestriction.LevelQuotient K' K, inferInstance, InducedModuleRestriction.piQ K' K, InducedModuleRestriction.datum hle hc, InducedModuleRestriction.levelQuotientRep (S := S) κ ht, fun v => ?_, fun H =>
    ⟨InducedModuleRestriction.inducedModuleAddEquiv κ ht (InducedModuleRestriction.datum hle hc) (InducedModuleRestriction.indM_res_subgroup κ hI H), fun g v => InducedModuleRestriction.eps_rho κ ht _ (InducedModuleRestriction.indM_res_subgroup κ hI H) g v,
      fun r v => InducedModuleRestriction.eps_smul κ ht _ (InducedModuleRestriction.indM_res_subgroup κ hI H) f (fun r x g => congrFun (hop r x) g) r v⟩⟩
  have := hSM ((l : S) ^ k₀) v
  rw [map_pow, map_natCast] at this
  exact this.trans (hk v)

set_option maxHeartbeats 1000000 in
theorem inducedCommutation_of_inducedOperators (hg : InducedModuleOperators.InducedPolynomialModule₂) : InducedModuleCommutation.IndM := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hd hG hA hη hl
  have H := hg L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hd hG hA hη hl
  beta_reduce at H ⊢
  intro E _ Sn e hE hix hSn a
  obtain ⟨k₀, mm₀, H⟩ := H E Sn e hE hix hSn a
  refine ⟨k₀, mm₀, fun n hn mm h1 h2 a' ha' => ?_⟩
  obtain ⟨K, κ, ev, hI, hle, hN, ht, hk, hc, hop⟩ := H n hn mm h1 h2 a' ha'
  letI : Module (OE E) a.X := Module.compHom a.X (algebraMap (OE E) A)
  have hh := desc (fun _ _ => rfl) κ hI hle hN ht l k₀ hk a' _ hc hop
  obtain ⟨Δ, iΔ, π, D, N, hN0, hε⟩ := hh
  exact ⟨K, Δ, iΔ, π, D, N, hN0, fun s _ _ => hε (AutomorphicCohomology.standardParabolic L m s)⟩

theorem inducedCommutation_of_indG (hg : IntegralDuality.GeneralLinearInducedModule) : InducedModuleCommutation.IndM := inducedCommutation_of_inducedOperators (OperatorCommutationModuloLevel.inducedOperators_of_indG hg)
end ModuleCommutationModuloLevel
end AutomorphicCohomology
end
end
