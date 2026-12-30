import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.CochainPullbackContraction
variable {R R' G H : Type} [CommRing R] [CommRing R'] [Group G] [Group H]

theorem pi_zero_succ (A : Rep R G) (n : ℕ) (z : cocycles A (n + 1)) (b : (Fin n → G) → A.V)
    (h : inhomogeneousCochains.d A n b = iCocycles A (n + 1) z) : π A (n + 1) z = 0 := by
  have h1 : toCocycles A n (n + 1) b = z := by
    apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
    have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom b)
    rw [inhomogeneousCochains.d_def] at this
    exact Eq.trans this h
  rw [← h1]
  exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)).hom b)

theorem d_iCocycles_eq_zero₂ (A : Rep R G) (n : ℕ) (z : cocycles A n) :
    inhomogeneousCochains.d A n (iCocycles A n z) = 0 := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) n (n + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this

theorem exists_of_pi (A : Rep R G) (i j : ℕ) (hij : (ComplexShape.up ℕ).prev j = i) (z : cocycles A j)
    (h : π A j z = 0) : ∃ b, toCocycles A i j b = z := by
  have ex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (toCocycles A i j) (π A j) ((inhomogeneousCochains A).toCycles_comp_homologyπ i j))
    ((inhomogeneousCochains A).homologyIsCokernel i j hij)
  exact (ShortComplex.moduleCat_exact_iff _).1 ex z h

theorem cob_of_pi (A : Rep R G) (n : ℕ) (z : cocycles A (n + 1)) (h : π A (n + 1) z = 0) :
    ∃ b : (Fin n → G) → A.V, inhomogeneousCochains.d A n b = iCocycles A (n + 1) z := by
  obtain ⟨b, rfl⟩ := exists_of_pi A n (n + 1) (by simp) z h
  refine ⟨b, ?_⟩
  have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom b)
  rw [inhomogeneousCochains.d_def] at this
  exact this.symm

theorem zero_of_pi (A : Rep R G) (z : cocycles A 0) (h : π A 0 z = 0) : z = 0 := by
  obtain ⟨b, rfl⟩ := exists_of_pi A 0 0 (by simp) z h
  apply (ModuleCat.mono_iff_injective (iCocycles A 0)).1 inferInstance
  have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) 0 0).hom b)
  rw [HomologicalComplex.shape _ _ _ (by simp)] at this
  rw [map_zero]
  exact this

theorem sgn_map {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R' W] (φ : V →+ W) (m : ℕ) (v : V) :
    φ (((-1 : R) ^ m) • v) = ((-1 : R') ^ m) • φ v := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

def pull {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : G →* H) (φ : V →+ W) {n : ℕ} (c : (Fin n → H) → V) :
    (Fin n → G) → W := fun x => φ (c fun i => f (x i))

theorem contract_map (f : G →* H) {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    Fin.contractNth j (· * ·) (fun i => f (g i)) = fun i => f (Fin.contractNth j (· * ·) g i) := by
  funext i
  unfold Fin.contractNth
  split_ifs <;> simp

theorem d_pull (A : Rep R H) (B : Rep R' G) (f : G →* H) (φ : A.V →+ B.V)
    (hφ : ∀ g x, φ (A.ρ (f g) x) = B.ρ g (φ x)) (n : ℕ) (c : (Fin n → H) → A.V) :
    inhomogeneousCochains.d B n (pull f φ c) = pull f φ (inhomogeneousCochains.d A n c) := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply, pull, map_add, map_sum]
  refine congrArg₂ (· + ·) (hφ _ _).symm (Finset.sum_congr rfl fun k _ => ?_)
  rw [sgn_map (R := R) (R' := R') φ, contract_map]

end AutomorphicCohomology.CochainPullbackContraction
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.CocycleAdditiveEquivalence
open AutomorphicCohomology.CochainPullbackContraction
variable {R R' G H : Type} [CommRing R] [CommRing R'] [Group G] [Group H]

theorem iCocycles_injective (A : Rep R G) (n : ℕ) : Function.Injective (iCocycles A n) :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance

theorem cocycles_ext_iCocycles (A : Rep R G) (n : ℕ) {z z' : cocycles A n}
    (h : ∀ x, (iCocycles A n z : (Fin n → G) → A.V) x = (iCocycles A n z' : (Fin n → G) → A.V) x) : z = z' :=
  iCocycles_injective A n (funext h)

theorem iCocycles_add_apply (A : Rep R G) (n : ℕ) (z z' : cocycles A n) (x : Fin n → G) :
    (iCocycles A n (z + z') : (Fin n → G) → A.V) x =
      (iCocycles A n z : (Fin n → G) → A.V) x + (iCocycles A n z' : (Fin n → G) → A.V) x :=
  congrFun (map_add (iCocycles A n).hom z z') x

theorem iCocycles_smul_apply (A : Rep R G) (n : ℕ) (t : R) (z : cocycles A n) (x : Fin n → G) :
    (iCocycles A n (t • z) : (Fin n → G) → A.V) x = t • (iCocycles A n z : (Fin n → G) → A.V) x :=
  congrFun (map_smul (iCocycles A n).hom t z) x

theorem pi_smul (A : Rep R G) (n : ℕ) (t : R) (z : cocycles A n) : π A n (t • z) = t • π A n z :=
  map_smul (π A n).hom t z

theorem pi_surj (A : Rep R G) (n : ℕ) : Function.Surjective (π A n) :=
  (ModuleCat.epi_iff_surjective (π A n)).1 inferInstance

theorem iCocycles_zero (A : Rep R G) (n : ℕ) : (iCocycles A n (0 : cocycles A n) : (Fin n → G) → A.V) = 0 :=
  map_zero (iCocycles A n).hom

section pullc
variable (A : Rep R H) (B : Rep R' G) (f : G →* H) (φ : A.V →+ B.V) (hφ : ∀ g x, φ (A.ρ (f g) x) = B.ρ g (φ x))
include hφ

theorem pull_closed (n : ℕ) (z : cocycles A n) :
    inhomogeneousCochains.d B n (pull f φ (iCocycles A n z : (Fin n → H) → A.V)) = 0 := by
  rw [d_pull A B f φ hφ, d_iCocycles_eq_zero₂]
  funext x
  exact map_zero φ

def pullbackCocycle (n : ℕ) (z : cocycles A n) : cocycles B n :=
  cocyclesMk (pull f φ (iCocycles A n z : (Fin n → H) → A.V)) (pull_closed A B f φ hφ n z)

theorem pullbackCocycle_val (n : ℕ) (z : cocycles A n) (x : Fin n → G) :
    (iCocycles B n (pullbackCocycle A B f φ hφ n z) : (Fin n → G) → B.V) x =
      φ ((iCocycles A n z : (Fin n → H) → A.V) fun i => f (x i)) :=
  congrFun (iCocycles_mk (pull f φ (iCocycles A n z : (Fin n → H) → A.V)) (pull_closed A B f φ hφ n z)) x

def pullbackCocycleHom (n : ℕ) : cocycles A n →+ cocycles B n :=
  AddMonoidHom.mk' (pullbackCocycle A B f φ hφ n) fun z z' => cocycles_ext_iCocycles B n fun x => by
    rw [iCocycles_add_apply, pullbackCocycle_val, pullbackCocycle_val, pullbackCocycle_val, iCocycles_add_apply, map_add]

theorem pull_ker (n : ℕ) (z : cocycles A n) (h : π A n z = 0) : π B n (pullbackCocycle A B f φ hφ n z) = 0 := by
  cases n with
  | zero =>
    obtain rfl := zero_of_pi A z h
    have : pullbackCocycle A B f φ hφ 0 0 = 0 := cocycles_ext_iCocycles B 0 fun x => by
      rw [pullbackCocycle_val, iCocycles_zero, iCocycles_zero]
      exact map_zero φ
    rw [this, map_zero]
  | succ n =>
    obtain ⟨b, hb⟩ := cob_of_pi A n z h
    refine pi_zero_succ B n _ (pull f φ b) ?_
    rw [d_pull A B f φ hφ, hb]
    funext x
    exact (pullbackCocycle_val A B f φ hφ _ z x).symm

def cohAdd (n : ℕ) : groupCohomology A n →+ groupCohomology B n :=
  AddMonoidHom.liftOfSurjective (π A n).hom.toAddMonoidHom (pi_surj A n)
    ⟨(π B n).hom.toAddMonoidHom.comp (pullbackCocycleHom A B f φ hφ n), fun z hz => pull_ker A B f φ hφ n z hz⟩

theorem cohAdd_pi (n : ℕ) (z : cocycles A n) : cohAdd A B f φ hφ n (π A n z) = π B n (pullbackCocycle A B f φ hφ n z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply (π A n).hom.toAddMonoidHom _ _
    ⟨(π B n).hom.toAddMonoidHom.comp (pullbackCocycleHom A B f φ hφ n), fun z hz => pull_ker A B f φ hφ n z hz⟩ z

end pullc

theorem addEquiv_coh (A : Rep R G) (B : Rep R' G) (φ : A.V ≃+ B.V) (hφ : ∀ g x, φ (A.ρ g x) = B.ρ g (φ x)) (n : ℕ) :
    ∃ E : groupCohomology A n ≃+ groupCohomology B n, ∀ (t : R) (t' : R'), (∀ x, φ (t • x) = t' • φ x) →
      ∀ y, E (t • y) = t' • E y := by
  have hφ' : ∀ g x, φ.symm (B.ρ g x) = A.ρ g (φ.symm x) := fun g x => by
    apply φ.injective
    rw [hφ]
    simp
  let F := cohAdd A B (MonoidHom.id G) φ.toAddMonoidHom hφ n
  let F' := cohAdd B A (MonoidHom.id G) φ.symm.toAddMonoidHom hφ' n
  refine ⟨{ F with
    invFun := F'
    left_inv := fun y => ?_
    right_inv := fun y => ?_ }, ?_⟩
  · obtain ⟨z, rfl⟩ := pi_surj A n y
    show F' (F _) = _
    simp only [F, F', cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles A n fun x => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    simp
  · obtain ⟨z, rfl⟩ := pi_surj B n y
    show F (F' _) = _
    simp only [F, F', cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles B n fun x => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    simp
  · intro t t' h y
    obtain ⟨z, rfl⟩ := pi_surj A n y
    show F (t • _) = t' • F _
    rw [← pi_smul]
    simp only [F, cohAdd_pi]
    rw [← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles B n fun x => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, iCocycles_smul_apply, pullbackCocycle_val]
    exact h _

theorem kill_family {J : Type} (A : Rep R' H) (B : Rep R G) (e : G ≃* H) (P : J → A.V →+ B.V)
    (hP : ∀ j g x, P j (A.ρ (e g) x) = B.ρ g (P j x)) (hb : Function.Bijective fun x j => P j x) (t : R) (t' : R')
    (ht : ∀ j x, P j (t' • x) = t • P j x) (n : ℕ) (hk : ∀ y : groupCohomology B n, t • y = 0)
    (y : groupCohomology A n) : t' • y = 0 := by
  obtain ⟨z, rfl⟩ := pi_surj A n y
  rw [← pi_smul]
  have hφ := fun j => hP j
  let f : G →* H := e.toMonoidHom
  have hz : ∀ j, π B n (t • pullbackCocycle A B f (P j) (hφ j) n z) = 0 := fun j => by rw [pi_smul]; exact hk _
  cases n with
  | zero =>
    have : t' • z = 0 := cocycles_ext_iCocycles A 0 fun x => by
      have hx : x = fun i => f (Fin.elim0 i) := funext fun i => Fin.elim0 i
      rw [iCocycles_smul_apply]
      refine hb.1 (funext fun j => ?_)
      have h1 := zero_of_pi B _ (hz j)
      have h2 := congrFun (congrArg (iCocycles B 0) h1) (Fin.elim0)
      rw [iCocycles_zero] at h2
      have h3 := iCocycles_smul_apply B 0 t (pullbackCocycle A B f (P j) (hφ j) 0 z) Fin.elim0
      rw [pullbackCocycle_val] at h3
      have h4 : (iCocycles A 0 0 : (Fin 0 → H) → A.V) x = 0 := by rw [iCocycles_zero]; rfl
      show P j _ = P j _
      rw [h4, map_zero, ht, hx]
      exact h3.symm.trans h2
    rw [this, map_zero]
  | succ n =>
    choose b hbz using fun j => cob_of_pi B n _ (hz j)
    let c : (Fin n → H) → A.V := fun x => Function.surjInv hb.2 fun j => b j fun i => e.symm (x i)
    have hc : ∀ j x, P j (c x) = b j fun i => e.symm (x i) := fun j x =>
      congrFun (Function.surjInv_eq hb.2 _) j
    have hpc : ∀ j, pull f (P j) c = b j := fun j => by
      funext x
      simp only [pull, hc]
      congr 1
      funext i
      exact e.symm_apply_apply _
    refine pi_zero_succ A n _ c ?_
    funext x
    refine hb.1 (funext fun j => ?_)
    show P j _ = P j _
    have h1 := congrFun (d_pull A B f (P j) (hφ j) n c) fun i => e.symm (x i)
    have hx : (fun i => f (e.symm (x i))) = x := funext fun i => e.apply_symm_apply _
    simp only [pull] at h1
    rw [hx] at h1
    rw [← h1, show (pull f (P j) c) = b j from hpc j, hbz j, iCocycles_smul_apply, pullbackCocycle_val, hx, iCocycles_smul_apply, ht]

end AutomorphicCohomology.CocycleAdditiveEquivalence
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractFiniteness
theorem fin_abs {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (X Y : Submodule ℂ E)
    (hX : IsClosed (X : Set E)) (hY : IsClosed (Y : Set E)) (Tm : X →L[ℂ] Y) (cT : IsCompactOperator Tm) {I : Type}
    (ℓ : I → Y →L[ℂ] ℂ) (onto : ∀ y : Y, ∃ x : X, ∀ i, ℓ i (Tm x) = ℓ i y) :
    FiniteDimensional ℂ (LinearMap.range (LinearMap.pi fun i => (ℓ i : Y →ₗ[ℂ] ℂ))) := by
  have : CompleteSpace X := hX.completeSpace_coe
  have : CompleteSpace Y := hY.completeSpace_coe
  set f : Y →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i => (ℓ i : Y →ₗ[ℂ] ℂ) with hf
  have memN : ∀ y, y ∈ LinearMap.ker f ↔ ∀ i, ℓ i y = 0 := fun y => by
    simp [hf, LinearMap.mem_ker, funext_iff]
  have hN : IsClosed ((LinearMap.ker f : Submodule ℂ Y) : Set Y) := by
    have e : ((LinearMap.ker f : Submodule ℂ Y) : Set Y) = ⋂ i, (ℓ i) ⁻¹' {0} := by
      ext y; simp only [SetLike.mem_coe, memN, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [e]; exact isClosed_iInter fun i => isClosed_singleton.preimage (ℓ i).continuous
  have : IsClosed ((LinearMap.ker f : Submodule ℂ Y) : Set Y) := hN
  let q := (LinearMap.ker f).mkQL
  let F : X →L[ℂ] Y ⧸ LinearMap.ker f := q.comp Tm
  have sF : Function.Surjective F := fun z => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx⟩ := onto y
    refine ⟨x, (Submodule.Quotient.eq _).2 ((memN _).2 fun i => by simp [hx i])⟩
  obtain ⟨K, hK, hK0⟩ := cT
  have oF := F.isOpenMap sF
  have nK : q '' K ∈ 𝓝 (0 : Y ⧸ LinearMap.ker f) := by
    refine Filter.mem_of_superset ((oF _ isOpen_interior).mem_nhds ⟨0, mem_interior_iff_mem_nhds.2 hK0, by simp⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Tm x, Set.mem_preimage.1 (interior_subset hx), rfl⟩
  obtain ⟨ε, εp, hε⟩ := Metric.mem_nhds_iff.1 nK
  have cb : IsCompact (Metric.closedBall (0 : Y ⧸ LinearMap.ker f) (ε / 2)) :=
    (hK.image q.continuous).of_isClosed_subset Metric.isClosed_closedBall
      ((Metric.closedBall_subset_ball (by linarith)).trans hε)
  have := FiniteDimensional.of_isCompact_closedBall₀ ℂ (by linarith) cb
  exact LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange f)
end AbstractFiniteness
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProductLevelAction
variable {𝒢 𝒢' : Type} [Group 𝒢] [Group 𝒢'] {K : Subgroup 𝒢} {K' : Subgroup 𝒢'}
abbrev prodL (K : Subgroup 𝒢) (K' : Subgroup 𝒢') : Level ℂ (𝒢 × 𝒢') := Level.triv ℂ (K.prod K')
variable (𝒢 𝒢') in
def monoidAlgebraInl : MonoidAlgebra ℂ 𝒢 →ₐ[ℂ] MonoidAlgebra ℂ (𝒢 × 𝒢') := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (MonoidHom.inl 𝒢 𝒢')
variable (𝒢 𝒢') in
def monoidAlgebraInr : MonoidAlgebra ℂ 𝒢' →ₐ[ℂ] MonoidAlgebra ℂ (𝒢 × 𝒢') := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (MonoidHom.inr 𝒢 𝒢')
theorem monoidAlgebraInl_single (g : 𝒢) (c : ℂ) : monoidAlgebraInl 𝒢 𝒢' (MonoidAlgebra.single g c) = MonoidAlgebra.single (g, 1) c := by
  simp [monoidAlgebraInl, MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.mapDomain_single]
theorem monoidAlgebraInr_single (g : 𝒢') (c : ℂ) : monoidAlgebraInr 𝒢 𝒢' (MonoidAlgebra.single g c) = MonoidAlgebra.single (1, g) c := by
  simp [monoidAlgebraInr, MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.mapDomain_single]
theorem inl_inr_comm (x : MonoidAlgebra ℂ 𝒢) (y : MonoidAlgebra ℂ 𝒢') :
    monoidAlgebraInl 𝒢 𝒢' x * monoidAlgebraInr 𝒢 𝒢' y = monoidAlgebraInr 𝒢 𝒢' y * monoidAlgebraInl 𝒢 𝒢' x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [map_add, add_mul, mul_add, hs, ht]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht => simp [map_add, add_mul, mul_add, hs, ht]
    | single h d => simp [monoidAlgebraInl_single, monoidAlgebraInr_single, MonoidAlgebra.single_mul_single, mul_comm]
theorem inl_one : monoidAlgebraInl 𝒢 𝒢' 1 = 1 := map_one _
theorem inr_one : monoidAlgebraInr 𝒢 𝒢' 1 = 1 := map_one _
theorem triv_gen {G : Type} [Group G] (H : Subgroup G) (k : (Level.triv ℂ H).K) :
    MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 ((Level.triv ℂ H).χ k).val = MonoidAlgebra.single k.1 1 - 1 := by
  show _ - MonoidAlgebra.single 1 ((1 : ℂˣ) : ℂ) = _
  rw [Units.val_one, MonoidAlgebra.one_def]
theorem gen_mem (k : K) (k' : K') : MonoidAlgebra.single ((k : 𝒢), (k' : 𝒢')) (1 : ℂ) - 1 ∈ (prodL K K').ideal :=
  Ideal.subset_span ⟨⟨(k.1, k'.1), ⟨k.2, k'.2⟩⟩, triv_gen _ _⟩
theorem single_sub_one_mem_triv_ideal (k : K) : MonoidAlgebra.single (k : 𝒢) (1 : ℂ) - 1 ∈ (Level.triv ℂ K).ideal :=
  Ideal.subset_span ⟨k, triv_gen _ _⟩
theorem inl_ideal {x : MonoidAlgebra ℂ 𝒢} (hx : x ∈ (Level.triv ℂ K).ideal) : monoidAlgebraInl 𝒢 𝒢' x ∈ (prodL K K').ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [triv_gen, map_sub, monoidAlgebraInl_single, inl_one]
    exact gen_mem k (1 : K')
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem inr_ideal {x : MonoidAlgebra ℂ 𝒢'} (hx : x ∈ (Level.triv ℂ K').ideal) : monoidAlgebraInr 𝒢 𝒢' x ∈ (prodL K K').ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [triv_gen, map_sub, monoidAlgebraInr_single, inr_one]
    exact gen_mem (1 : K) k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
theorem inl_hecke {t : MonoidAlgebra ℂ 𝒢} (ht : t ∈ (Level.triv ℂ K).hecke) : monoidAlgebraInl 𝒢 𝒢' t ∈ (prodL K K').hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [triv_gen]
    obtain ⟨⟨k, k'⟩, hk⟩ := k
    have e : MonoidAlgebra.single (k, k') (1 : ℂ) - 1 =
        monoidAlgebraInl 𝒢 𝒢' (MonoidAlgebra.single k 1) * monoidAlgebraInr 𝒢 𝒢' (MonoidAlgebra.single k' 1 - 1) +
          monoidAlgebraInl 𝒢 𝒢' (MonoidAlgebra.single k 1 - 1) := by
      simp [monoidAlgebraInl_single, monoidAlgebraInr_single, MonoidAlgebra.single_mul_single, mul_sub, map_sub]
    show (MonoidAlgebra.single (k, k') (1 : ℂ) - 1) * _ ∈ _
    rw [e, add_mul, mul_assoc, ← inl_inr_comm, ← mul_assoc, ← map_mul, ← map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (inr_ideal (single_sub_one_mem_triv_ideal ⟨k', hk.2⟩))) (inl_ideal (ht _ (single_sub_one_mem_triv_ideal ⟨k, hk.1⟩)))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem inr_hecke {t : MonoidAlgebra ℂ 𝒢'} (ht : t ∈ (Level.triv ℂ K').hecke) : monoidAlgebraInr 𝒢 𝒢' t ∈ (prodL K K').hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [triv_gen]
    obtain ⟨⟨k, k'⟩, hk⟩ := k
    have e : MonoidAlgebra.single (k, k') (1 : ℂ) - 1 =
        monoidAlgebraInr 𝒢 𝒢' (MonoidAlgebra.single k' 1) * monoidAlgebraInl 𝒢 𝒢' (MonoidAlgebra.single k 1 - 1) +
          monoidAlgebraInr 𝒢 𝒢' (MonoidAlgebra.single k' 1 - 1) := by
      simp [monoidAlgebraInl_single, monoidAlgebraInr_single, MonoidAlgebra.single_mul_single, mul_sub, map_sub]
    show (MonoidAlgebra.single (k, k') (1 : ℂ) - 1) * _ ∈ _
    rw [e, add_mul, mul_assoc, inl_inr_comm, ← mul_assoc, ← map_mul, ← map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (inl_ideal (single_sub_one_mem_triv_ideal ⟨k, hk.1⟩))) (inr_ideal (ht _ (single_sub_one_mem_triv_ideal ⟨k', hk.2⟩)))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
theorem smul_mem_level_ideal {G : Type} [Group G] {L : Level ℂ G} (c : ℂ) {x : MonoidAlgebra ℂ G} (hx : x ∈ L.ideal) : c • x ∈ L.ideal := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
theorem prod_congr {P P' : MonoidAlgebra ℂ 𝒢} {Q Q' : MonoidAlgebra ℂ 𝒢'} (h1 : P - P' ∈ (Level.triv ℂ K).ideal)
    (h2 : Q - Q' ∈ (Level.triv ℂ K').ideal) (hQ : Q ∈ (Level.triv ℂ K').hecke) :
    monoidAlgebraInl 𝒢 𝒢' P * monoidAlgebraInr 𝒢 𝒢' Q - monoidAlgebraInl 𝒢 𝒢' P' * monoidAlgebraInr 𝒢 𝒢' Q' ∈ (prodL K K').ideal := by
  have e : monoidAlgebraInl 𝒢 𝒢' P * monoidAlgebraInr 𝒢 𝒢' Q - monoidAlgebraInl 𝒢 𝒢' P' * monoidAlgebraInr 𝒢 𝒢' Q' =
      monoidAlgebraInl 𝒢 𝒢' (P - P') * monoidAlgebraInr 𝒢 𝒢' Q + monoidAlgebraInl 𝒢 𝒢' P' * monoidAlgebraInr 𝒢 𝒢' (Q - Q') := by
    simp only [map_sub, sub_mul, mul_sub]; abel
  rw [e]
  exact add_mem (inr_hecke hQ _ (inl_ideal h1)) (Ideal.mul_mem_left _ _ (inr_ideal h2))
section poly
variable {V α β : Type}
abbrev cL : V × α → V × (α ⊕ β) := Prod.map id Sum.inl
abbrev cR : V × β → V × (α ⊕ β) := Prod.map id Sum.inr
theorem cL_inj : Function.Injective (cL (V := V) (α := α) (β := β)) :=
  Function.Injective.prodMap Function.injective_id Sum.inl_injective
theorem cR_injective : Function.Injective (cR (V := V) (α := α) (β := β)) :=
  Function.Injective.prodMap Function.injective_id Sum.inr_injective
def pL : ((V × (α ⊕ β)) →₀ ℕ) →+ ((V × α) →₀ ℕ) := Finsupp.comapDomain.addMonoidHom cL_inj
def pR : ((V × (α ⊕ β)) →₀ ℕ) →+ ((V × β) →₀ ℕ) := Finsupp.comapDomain.addMonoidHom cR_injective
theorem pL_mapDomain_cL (u : (V × α) →₀ ℕ) : pL (u.mapDomain (cL (β := β))) = u := by
  ext x
  show (u.mapDomain (cL (β := β))) (cL x) = u x
  exact Finsupp.mapDomain_apply_of_injective cL_inj _ _
theorem pR_mapDomain_cR (u : (V × β) →₀ ℕ) : pR (u.mapDomain (cR (α := α))) = u := by
  ext x
  show (u.mapDomain (cR (α := α))) (cR x) = u x
  exact Finsupp.mapDomain_apply_of_injective cR_injective _ _
theorem pR_mapDomain_cL (u : (V × α) →₀ ℕ) : pR (u.mapDomain (cL (β := β))) = 0 := by
  ext x
  show (u.mapDomain (cL (β := β))) (cR x) = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; simp [Prod.ext_iff] at hy)
theorem pL_mapDomain_cR (u : (V × β) →₀ ℕ) : pL (u.mapDomain (cR (α := α))) = 0 := by
  ext x
  show (u.mapDomain (cR (α := α))) (cL x) = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; simp [Prod.ext_iff] at hy)
theorem act_one {G ι : Type} [Group G] {L : Level ℂ G} (a : L.Act (MvPolynomial ι ℂ)) :
    a.op (MvPolynomial.monomial 0 1) - 1 ∈ L.ideal := by
  have := a.alg 1
  rw [map_one, map_one] at this
  simpa using this
theorem act_mon {G ι : Type} [Group G] {L : Level ℂ G} (a : L.Act (MvPolynomial ι ℂ)) (u : ι →₀ ℕ) (c : ℂ) :
    a.op (MvPolynomial.monomial u c) - c • a.op (MvPolynomial.monomial u 1) ∈ L.ideal := by
  have h1 := a.mul (algebraMap ℂ _ c) (MvPolynomial.monomial u 1)
  have h3 := a.mem (MvPolynomial.monomial u 1) _ (a.alg c)
  have e : (MvPolynomial.monomial u c : MvPolynomial ι ℂ) = algebraMap ℂ _ c * MvPolynomial.monomial u 1 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  rw [e, Algebra.smul_def]
  convert add_mem h1 h3 using 1
  rw [sub_mul]; abel
variable (a₁ : (Level.triv ℂ K).Act (MvPolynomial (V × α) ℂ)) (a₂ : (Level.triv ℂ K').Act (MvPolynomial (V × β) ℂ))
def mono (m : (V × (α ⊕ β)) →₀ ℕ) : MonoidAlgebra ℂ (𝒢 × 𝒢') :=
  monoidAlgebraInl 𝒢 𝒢' (a₁.op (MvPolynomial.monomial (pL m) 1)) * monoidAlgebraInr 𝒢 𝒢' (a₂.op (MvPolynomial.monomial (pR m) 1))
def opP : MvPolynomial (V × (α ⊕ β)) ℂ →ₗ[ℂ] MonoidAlgebra ℂ (𝒢 × 𝒢') :=
  (MvPolynomial.basisMonomials _ ℂ).constr ℂ (mono a₁ a₂)
theorem opP_monomial (m : (V × (α ⊕ β)) →₀ ℕ) (c : ℂ) : opP a₁ a₂ (MvPolynomial.monomial m c) = c • mono a₁ a₂ m := by
  have e : (MvPolynomial.monomial m c : MvPolynomial _ ℂ) = c • MvPolynomial.basisMonomials _ ℂ m := by
    simp [MvPolynomial.smul_monomial]
  rw [e, map_smul, opP, Module.Basis.constr_basis]
theorem mono_add (u v : (V × (α ⊕ β)) →₀ ℕ) : mono a₁ a₂ (u + v) - mono a₁ a₂ u * mono a₁ a₂ v ∈ (prodL K K').ideal := by
  have h1 := a₁.mul (MvPolynomial.monomial (pL u) 1) (MvPolynomial.monomial (pL v) 1)
  have h2 := a₂.mul (MvPolynomial.monomial (pR u) 1) (MvPolynomial.monomial (pR v) 1)
  rw [MvPolynomial.monomial_mul, one_mul] at h1 h2
  have key : ∀ A C B D : MonoidAlgebra ℂ (𝒢 × 𝒢'), B * C = C * B → (A * B) * (C * D) = (A * C) * (B * D) := by
    intro A C B D h
    rw [mul_assoc, ← mul_assoc B, h]; simp only [mul_assoc]
  have e : mono a₁ a₂ u * mono a₁ a₂ v =
      monoidAlgebraInl 𝒢 𝒢' (a₁.op (MvPolynomial.monomial (pL u) 1) * a₁.op (MvPolynomial.monomial (pL v) 1)) *
        monoidAlgebraInr 𝒢 𝒢' (a₂.op (MvPolynomial.monomial (pR u) 1) * a₂.op (MvPolynomial.monomial (pR v) 1)) := by
    simp only [mono, map_mul]
    exact key _ _ _ _ (inl_inr_comm _ _).symm
  rw [e, mono, map_add, map_add]
  exact prod_congr h1 h2 (a₂.mem _)
theorem opP_mul_sub_mul_mem_ideal (s t : MvPolynomial (V × (α ⊕ β)) ℂ) :
    opP a₁ a₂ (s * t) - opP a₁ a₂ s * opP a₁ a₂ t ∈ (prodL K K').ideal := by
  induction s using MvPolynomial.induction_on' with
  | monomial u c =>
    induction t using MvPolynomial.induction_on' with
    | monomial v d =>
      rw [MvPolynomial.monomial_mul, opP_monomial, opP_monomial, opP_monomial, smul_mul_smul_comm, ← smul_sub]
      exact smul_mem_level_ideal _ (mono_add a₁ a₂ u v)
    | add p q hp hq => rw [mul_add, map_add, map_add, mul_add, add_sub_add_comm]; exact add_mem hp hq
  | add p q hp hq => rw [add_mul, map_add, map_add, add_mul, add_sub_add_comm]; exact add_mem hp hq
theorem mono_zero : mono a₁ a₂ 0 - 1 ∈ (prodL K K').ideal := by
  have := prod_congr (act_one a₁) (act_one a₂) (a₂.mem _)
  rw [inl_one, inr_one, mul_one] at this
  simp only [mono, map_zero]; exact this
def productLevelAction₂ : (prodL K K').Act (MvPolynomial (V × (α ⊕ β)) ℂ) where
  op t := opP a₁ a₂ t
  mem t := by
    induction t using MvPolynomial.induction_on' with
    | monomial u c =>
      rw [opP_monomial]
      exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (inl_hecke (a₁.mem _)) (inr_hecke (a₂.mem _))) c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
  add s t := by simp [map_add]
  mul s t := opP_mul_sub_mul_mem_ideal a₁ a₂ s t
  alg s := by
    have e : algebraMap ℂ (MvPolynomial (V × (α ⊕ β)) ℂ) s = MvPolynomial.monomial 0 s := rfl
    rw [e, opP_monomial, Algebra.algebraMap_eq_smul_one, ← smul_sub]
    exact smul_mem_level_ideal _ (mono_zero a₁ a₂)
theorem opP_rename_sub_inl_mem_ideal (t : MvPolynomial (V × α) ℂ) :
    opP a₁ a₂ (MvPolynomial.rename cL t) - monoidAlgebraInl 𝒢 𝒢' (a₁.op t) ∈ (prodL K K').ideal := by
  induction t using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [MvPolynomial.rename_monomial, opP_monomial, mono, pL_mapDomain_cL, pR_mapDomain_cL]
    have h := inl_ideal (K' := K') (act_mon a₁ u c)
    have h2 := prod_congr (K := K) (P := a₁.op (MvPolynomial.monomial u 1)) (P' := a₁.op (MvPolynomial.monomial u 1))
      (by simp) (act_one a₂) (a₂.mem _)
    rw [inr_one, mul_one] at h2
    rw [map_sub, map_smul] at h
    convert sub_mem (smul_mem_level_ideal c h2) h using 1
    rw [smul_sub]; abel
  | add p q hp hq =>
    have h := inl_ideal (K' := K') (a₁.add p q)
    rw [map_sub, map_add] at h
    rw [map_add, map_add]
    convert sub_mem (add_mem hp hq) h using 1
    abel
theorem opP_rename_cR_sub_mem_ideal (t : MvPolynomial (V × β) ℂ) :
    opP a₁ a₂ (MvPolynomial.rename cR t) - monoidAlgebraInr 𝒢 𝒢' (a₂.op t) ∈ (prodL K K').ideal := by
  induction t using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [MvPolynomial.rename_monomial, opP_monomial, mono, pL_mapDomain_cR, pR_mapDomain_cR]
    have h := inr_ideal (K := K) (act_mon a₂ u c)
    have h2 := prod_congr (K' := K') (Q := a₂.op (MvPolynomial.monomial u 1)) (Q' := a₂.op (MvPolynomial.monomial u 1))
      (act_one a₁) (by simp) (a₂.mem _)
    rw [inl_one, one_mul] at h2
    rw [map_sub, map_smul] at h
    convert sub_mem (smul_mem_level_ideal c h2) h using 1
    rw [smul_sub]; abel
  | add p q hp hq =>
    have h := inr_ideal (K := K) (a₂.add p q)
    rw [map_sub, map_add] at h
    rw [map_add, map_add]
    convert sub_mem (add_mem hp hq) h using 1
    abel
theorem exists_act : ∃ B : (prodL K K').Act (MvPolynomial (V × (α ⊕ β)) ℂ),
    (∀ t, B.op (MvPolynomial.rename cL t) - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a₁.op t) ∈ (prodL K K').ideal) ∧
    ∀ t, B.op (MvPolynomial.rename cR t) - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a₂.op t) ∈ (prodL K K').ideal :=
  ⟨productLevelAction₂ a₁ a₂, opP_rename_sub_inl_mem_ideal a₁ a₂, opP_rename_cR_sub_mem_ideal a₁ a₂⟩
end poly
end ProductLevelAction
end AutomorphicCohomology
end
end
section
open MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialScalingEuler
variable {κ : Type}
def sc (w : ℕ) : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial κ ℂ :=
  (basisMonomials κ ℂ).constr ℂ fun α => (((α.degree + w : ℕ) : ℂ)⁻¹) • monomial α (1 : ℂ)
theorem sc_monomial (w : ℕ) (α : κ →₀ ℕ) (a : ℂ) :
    sc w (monomial α a) = (((α.degree + w : ℕ) : ℂ)⁻¹) • monomial α a := by
  have h : monomial α a = a • basisMonomials κ ℂ α := by simp [smul_monomial]
  rw [h, map_smul, sc, Module.Basis.constr_basis, smul_comm]
  simp
theorem degree_sub (α : κ →₀ ℕ) (i : κ) (h : α i ≠ 0) : (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have e : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
    classical
    ext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Ne.symm hk]
  conv_rhs => rw [e]
  rw [map_add, Finsupp.degree_single]
theorem pderiv_sc (w : ℕ) (i : κ) (p : MvPolynomial κ ℂ) : pderiv i (sc w p) = sc (w + 1) (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial α a =>
    rw [sc_monomial, Derivation.map_smul, pderiv_monomial, sc_monomial]
    by_cases h : α i = 0
    · simp [h]
    · have := degree_sub α i h
      congr 3
      omega
variable [Fintype κ]
theorem euler_monomial (α : κ →₀ ℕ) (a : ℂ) :
    ∑ i, X i * pderiv i (monomial α a) = (α.degree : ℂ) • (monomial α a : MvPolynomial κ ℂ) := by
  have := (isHomogeneous_monomial (R := ℂ) (d := α) a (n := α.degree) rfl).sum_X_mul_pderiv
  rw [this, Nat.cast_smul_eq_nsmul]
theorem euler_sc (w : ℕ) (hw : 0 < w) (p : MvPolynomial κ ℂ) :
    ∑ i, X i * pderiv i (sc w p) + (w : ℂ) • sc w p = p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    conv_rhs => rw [← hp, ← hq]
    simp only [map_add, mul_add, Finset.sum_add_distrib, smul_add]
    abel
  | monomial α a =>
    have hn : ((α.degree + w : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]; omega
    rw [sc_monomial]
    simp only [Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum, euler_monomial]
    have hn' : (α.degree : ℂ) + w ≠ 0 := by simpa using hn
    simp only [smul_smul]
    rw [← add_smul]
    have e : ((((α.degree + w : ℕ) : ℂ)⁻¹) * (α.degree : ℂ) + (w : ℂ) * (((α.degree + w : ℕ) : ℂ)⁻¹)) = 1 := by
      push_cast; field_simp
    rw [e, one_smul]
theorem euler_sc_zero_eq_sub_constantCoeff (p : MvPolynomial κ ℂ) : ∑ i, X i * pderiv i (sc 0 p) = p - C (coeff 0 p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq, CompatibilityTheory.MvPolynomial.coeff_add]
    abel
  | monomial α a =>
    rw [sc_monomial]
    simp only [Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum, euler_monomial]
    by_cases h : α = 0
    · subst h; simp
    · have hn : ((α.degree + 0 : ℕ) : ℂ) ≠ 0 := by
        rw [Nat.cast_ne_zero, add_zero]; exact fun e => h ((Finsupp.degree_eq_zero_iff α).1 e)
      have h0 : coeff 0 (monomial α a) = 0 := by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg h]
      rw [h0, map_zero, sub_zero, smul_smul]
      rw [add_zero] at hn ⊢
      rw [inv_mul_cancel₀ hn, one_smul]
theorem pderiv_comm (i j : κ) (p : MvPolynomial κ ℂ) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  have h : (⁅(pderiv i : Derivation ℂ (MvPolynomial κ ℂ) (MvPolynomial κ ℂ)), (pderiv j : Derivation ℂ (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))⁆ : Derivation ℂ (MvPolynomial κ ℂ) (MvPolynomial κ ℂ)) = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply]
    simp [pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have := congrArg (fun D : Derivation ℂ (MvPolynomial κ ℂ) (MvPolynomial κ ℂ) => D p) h
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.1 this
end PolynomialScalingEuler
end AutomorphicCohomology
end
end
section
open MvPolynomial Matrix
open UnitaryBaseChange (eps)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialFormHomotopy
open PolynomialScalingEuler
variable {κ : Type} [Fintype κ] [LinearOrder κ]
abbrev GradedPolynomialForms (κ : Type) : Type := Finset κ → MvPolynomial κ ℂ
def mA : Matrix (Finset κ) (Finset κ) ℂ →ₐ[ℂ] Module.End ℂ (GradedPolynomialForms κ) :=
  AlgHom.ofLinearMap
    { toFun := fun M =>
        { toFun := fun c P => ∑ s, M P s • c s
          map_add' := fun c c' => funext fun P => by simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun t c => funext fun P => by simp [Finset.smul_sum, smul_comm t] }
      map_add' := fun M M' => LinearMap.ext fun c => funext fun P => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t M => LinearMap.ext fun c => funext fun P => by simp [Finset.smul_sum, mul_smul] }
    (LinearMap.ext fun c => funext fun P => by simp [Matrix.one_apply, ite_smul])
    (fun M M' => LinearMap.ext fun c => funext fun P => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm)
theorem matrixAction_apply₃ (M : Matrix (Finset κ) (Finset κ) ℂ) (c : GradedPolynomialForms κ) (P : Finset κ) : mA M c P = ∑ s, M P s • c s := rfl
def pA : Module.End ℂ (MvPolynomial κ ℂ) →ₐ[ℂ] Module.End ℂ (GradedPolynomialForms κ) :=
  AlgHom.ofLinearMap
    { toFun := fun f =>
        { toFun := fun c P => f (c P)
          map_add' := fun c c' => funext fun P => by simp
          map_smul' := fun t c => funext fun P => by simp }
      map_add' := fun f f' => LinearMap.ext fun c => funext fun P => by simp
      map_smul' := fun t f => LinearMap.ext fun c => funext fun P => by simp }
    (LinearMap.ext fun c => funext fun P => by simp)
    (fun f f' => LinearMap.ext fun c => funext fun P => by simp)
theorem componentwiseAction_apply (f : Module.End ℂ (MvPolynomial κ ℂ)) (c : GradedPolynomialForms κ) (P : Finset κ) : pA f c P = f (c P) := rfl
theorem pA_mul_mA_comm (f : Module.End ℂ (MvPolynomial κ ℂ)) (M : Matrix (Finset κ) (Finset κ) ℂ) : pA f * mA M = mA M * pA f :=
  LinearMap.ext fun c => funext fun P => by
    simp only [Module.End.mul_apply, componentwiseAction_apply, matrixAction_apply₃, map_sum, map_smul]
theorem term_mul (a b : Matrix (Finset κ) (Finset κ) ℂ) (f g : Module.End ℂ (MvPolynomial κ ℂ)) :
    mA a * pA f * (mA b * pA g) = mA (a * b) * pA (f * g) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (pA f), pA_mul_mA_comm]
  simp only [mul_assoc]
def dd (i : κ) : Module.End ℂ (MvPolynomial κ ℂ) := (pderiv i).toLinearMap
def xx (i : κ) : Module.End ℂ (MvPolynomial κ ℂ) := LinearMap.mulLeft ℂ (X i)
theorem dd_apply_eq_pderiv (i : κ) (p : MvPolynomial κ ℂ) : dd i p = pderiv i p := rfl
theorem xx_apply_eq_X_mul (i : κ) (p : MvPolynomial κ ℂ) : xx i p = X i * p := rfl
theorem partialDerivEnd_comm (i j : κ) : dd i * dd j = dd j * dd (κ := κ) i :=
  LinearMap.ext fun p => pderiv_comm i j p
theorem dd_mul_xx_commutation (i j : κ) : dd i * xx j = xx j * dd i + (if i = j then 1 else 0 : Module.End ℂ (MvPolynomial κ ℂ)) :=
  LinearMap.ext fun p => by
    simp only [Module.End.mul_apply, dd_apply_eq_pderiv, xx_apply_eq_X_mul, LinearMap.add_apply, pderiv_mul, pderiv_X, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]
def D : Module.End ℂ (GradedPolynomialForms κ) := ∑ i, mA (eps ℂ i) * pA (dd i)
def In : Module.End ℂ (GradedPolynomialForms κ) := ∑ i, mA (eps ℂ i)ᵀ * pA (xx i)
theorem D_apply (c : GradedPolynomialForms κ) (P : Finset κ) : D c P = ∑ i, ∑ s, eps ℂ i P s • pderiv i (c s) := by
  simp [D, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, matrixAction_apply₃, componentwiseAction_apply, dd_apply_eq_pderiv]
theorem In_apply (c : GradedPolynomialForms κ) (P : Finset κ) : In c P = ∑ i, ∑ s, eps ℂ i s P • (X i * c s) := by
  simp [In, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, matrixAction_apply₃, componentwiseAction_apply, xx_apply_eq_X_mul, Matrix.transpose_apply]
theorem D_sq : (D : Module.End ℂ (GradedPolynomialForms κ)) * D = 0 := by
  have h1 : (D : Module.End ℂ (GradedPolynomialForms κ)) * D = ∑ i, ∑ j, mA (eps ℂ i * eps ℂ j) * pA (dd i * dd j) := by
    simp only [D, Finset.sum_mul, Finset.mul_sum, term_mul]
    exact Finset.sum_comm
  have h2 : ∀ i j : κ, (mA (eps ℂ i * eps ℂ j) * pA (dd i * dd j) : Module.End ℂ (GradedPolynomialForms κ)) =
      -(mA (eps ℂ j * eps ℂ i) * pA (dd j * dd i)) := fun i j =>
    eq_neg_of_add_eq_zero_left (by rw [partialDerivEnd_comm j i, ← add_mul, ← map_add, UnitaryBaseChange.eps_eps]; simp)
  have h3 : (D : Module.End ℂ (GradedPolynomialForms κ)) * D = -(D * D) := by
    conv_lhs => rw [h1]
    conv_rhs => rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h2 i j
  have h4 : (2 : ℂ) • ((D : Module.End ℂ (GradedPolynomialForms κ)) * D) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h3]; simp
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
def EulerOperator₂ : Module.End ℂ (MvPolynomial κ ℂ) := ∑ i, xx i * dd i
theorem eulerOperator_apply (p : MvPolynomial κ ℂ) : EulerOperator₂ p = ∑ i, X i * pderiv i p := by
  simp [EulerOperator₂, LinearMap.sum_apply, Module.End.mul_apply, xx_apply_eq_X_mul, dd_apply_eq_pderiv]
theorem sum_eps_eps : ∑ i : κ, eps ℂ i * (eps ℂ i)ᵀ = diagonal fun P : Finset κ => (P.card : ℂ) := by
  rw [← UnitaryBaseChange.dLam_one, UnitaryBaseChange.dLam]
  simp [Matrix.one_apply, ite_smul]
theorem cartan : (D : Module.End ℂ (GradedPolynomialForms κ)) * In + In * D = pA EulerOperator₂ + mA (diagonal fun P : Finset κ => (P.card : ℂ)) := by
  have h1 : (D : Module.End ℂ (GradedPolynomialForms κ)) * In = ∑ i, ∑ j, mA (eps ℂ i * (eps ℂ j)ᵀ) * pA (dd i * xx j) := by
    simp only [D, In, Finset.sum_mul, Finset.mul_sum, term_mul]
    exact Finset.sum_comm
  have h2 : (In : Module.End ℂ (GradedPolynomialForms κ)) * D = ∑ i, ∑ j, mA ((eps ℂ j)ᵀ * eps ℂ i) * pA (xx j * dd i) := by
    simp only [D, In, Finset.sum_mul, Finset.mul_sum, term_mul]
  have h3 : ∀ i j : κ, (mA (eps ℂ i * (eps ℂ j)ᵀ) * pA (dd i * xx j) + mA ((eps ℂ j)ᵀ * eps ℂ i) * pA (xx j * dd i) : Module.End ℂ (GradedPolynomialForms κ)) =
      if i = j then pA (xx j * dd i) + mA (eps ℂ i * (eps ℂ j)ᵀ) else 0 := fun i j => by
    rw [dd_mul_xx_commutation, map_add, mul_add, add_right_comm, ← add_mul, ← map_add, UnitaryBaseChange.eps_iota]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, h3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_add_distrib, ← sum_eps_eps, map_sum, EulerOperator₂, map_sum]
def HomotopyWeights : Module.End ℂ (GradedPolynomialForms κ) where
  toFun c s := sc s.card (c s)
  map_add' c c' := funext fun s => by simp
  map_smul' t c := funext fun s => by simp
theorem Hm_apply_eq_sc (c : GradedPolynomialForms κ) (s : Finset κ) : HomotopyWeights c s = sc s.card (c s) := rfl
theorem D_homotopyWeights_comm (c : GradedPolynomialForms κ) : D (HomotopyWeights c) = HomotopyWeights (D c) := by
  funext P
  rw [D_apply, Hm_apply_eq_sc, D_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : eps ℂ i P s = 0
  · simp [h]
  · rw [map_smul, Hm_apply_eq_sc, pderiv_sc, UnitaryBaseChange.eps_deg i P s h]
theorem homotopy (c : GradedPolynomialForms κ) : D (In (HomotopyWeights c)) + In (D (HomotopyWeights c)) = fun s => ∑ i, X i * pderiv i (sc s.card (c s)) + (s.card : ℂ) • sc s.card (c s) := by
  have := LinearMap.congr_fun cartan (HomotopyWeights c)
  simp only [LinearMap.add_apply, Module.End.mul_apply] at this
  rw [this]
  funext s
  simp only [Pi.add_apply, componentwiseAction_apply, eulerOperator_apply, matrixAction_apply₃, Hm_apply_eq_sc, Matrix.diagonal_apply, ite_smul, zero_smul]
  simp
theorem key_pos (c : GradedPolynomialForms κ) (h0 : c ∅ = 0) : D (In (HomotopyWeights c)) + In (HomotopyWeights (D c)) = c := by
  rw [← D_homotopyWeights_comm, homotopy]
  funext s
  by_cases hs : s = ∅
  · subst hs; simp [h0]
  · exact euler_sc _ (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)) _
theorem key_zero (c : GradedPolynomialForms κ) : (D (In (HomotopyWeights c)) + In (HomotopyWeights (D c))) ∅ = c ∅ - C (coeff 0 (c ∅)) := by
  rw [← D_homotopyWeights_comm, homotopy]
  simpa using euler_sc_zero_eq_sub_constantCoeff (c ∅)
end PolynomialFormHomotopy
end AutomorphicCohomology
end
end
