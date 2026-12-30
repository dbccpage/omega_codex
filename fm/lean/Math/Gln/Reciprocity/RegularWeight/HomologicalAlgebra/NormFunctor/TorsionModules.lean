import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.ChangeOfWeight

open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi fixedVectors₂ hkG diamondElementPi piQ permElementPi HyperspecialFactorData TaylorWilesLocalData₂ WQ ratioNormIdeal diamondEliminationIdeal diamondAugmentationIdeal)
open Classicality NormFunctor.DoubleCosetFunctionSum NormFunctor.NormSubfunctorInclusion CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
attribute [local instance 2000] Pi.addCommGroup Pi.module
namespace NormFunctor.NormsAsLevelFunctions
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}

theorem prime_pow_nsmul_coefficient_eq_zero (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) (y : CoefficientReduction Λ J n X) : (l ^ n) • y = 0 := by
  have h1 : ((l ^ n : ℕ) : A ⧸ J ^ Λ.κ n) = 0 := by
    have := hg.2 n
    rw [← map_natCast (MvPolynomial.C (σ := 𝒬.I n) (R := A ⧸ J ^ Λ.κ n))] at this
    exact MvPolynomial.C_injective _ _ (this.trans (map_zero _).symm)
  rw [← Nat.cast_smul_eq_nsmul (A ⧸ J ^ Λ.κ n), h1, zero_smul]

@[reducible] def coefficientZModModule (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) : Module (ZMod (l ^ n)) (CoefficientReduction Λ J n X) :=
  AddCommGroup.zmodModule (prime_pow_nsmul_coefficient_eq_zero hg n X)

abbrev zmodFunctionRep (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) :=
  letI := coefficientZModModule hg n X; NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep (𝒬.D n) Z (ZMod (l ^ n)) (CoefficientReduction Λ J n X)

theorem e_mem (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    letI := coefficientZModModule hg n X; e n X x ∈ NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬.D n) Z (ZMod (l ^ n)) (CoefficientReduction Λ J n X) :=
  fun k hk hp z => ((hC.rng n X _).1 ⟨x, rfl⟩ k (lev_K0 n hk hp) z)

def eFun (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    letI := coefficientZModModule hg n X; NormFunctor.HSetFunctionStatements.kernelInvariantFunctions (𝒬.D n) Z (ZMod (l ^ n)) (CoefficientReduction Λ J n X) :=
  ⟨e n X x, e_mem hC hg n X x⟩

theorem eFun_fix (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J) (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    eFun hC hg n X x ∈ fixedVectors₂ (zmodFunctionRep hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) := by
  simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  intro g hg'
  apply Subtype.ext; funext z
  exact (hC.rng n X _).1 ⟨x, rfl⟩ _ (inv_mem (lev_j n hg' (k1_le n))) z

section
variable {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem P_zero (hC : IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0)
    (i : PlaceRankIndex q m) (w : ((𝒞.F n).obj X).V) : 𝒬.P J η c n i • w = 0 := by
  have ho : ∀ a, 𝒬.o J n (η a) • w = 0 := by
    intro a
    have h1 := 𝒞.smul n X (η a) w
    rw [hC.s n] at h1
    rw [← h1]
    have h0 : (η a • LinearMap.id : X →ₗ[A] X) = 0 := LinearMap.ext fun v => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, hη a v, LinearMap.zero_apply]
    rw [h0]
    have := 𝒞.add n
    unfold fm
    rw [show ModuleCat.ofHom (0 : X →ₗ[A] X) = 0 from rfl, (𝒞.F n).map_zero]; rfl
  unfold GlobalLevelData.P
  rw [Finset.sum_smul]
  exact Finset.sum_eq_zero fun a _ => by rw [mul_comm, mul_smul, ho a, smul_zero]

theorem span_smul_top {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] (g : ι → R) (x : M)
    (hx : x ∈ (Ideal.span (Set.range g) • ⊤ : Submodule R M)) : ∃ w : ι → M, x = ∑ i, g i • w i := by
  refine Submodule.smul_induction_on hx (fun r hr v _ => ?_) (fun x y hx hy => ?_)
  · obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hr
    exact ⟨fun i => a i • v, by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]⟩
  · obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
end

section
variable [Fact l.Prime] [SMulCommClass Γ ℋ Z] (hC : IsC 𝒬 J Γ Z 𝒞 e) (hg : HeckeValueSums.Good 𝒬 J)
  {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem nrm_eFun (n : ℕ) (X : ModuleCat.{0} A) (y : ((𝒞.F n).obj X).V) :
    eFun hC hg n X ((levelWithWeylOperators hC hg n).nrm X y) =
      ∑ σ : NormFunctor.WQ q m, hkG (zmodFunctionRep hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (permElementPi σ) (eFun hC hg n X y) := by
  let _ := coefficientZModModule hg n X
  apply Subtype.ext; funext z
  rw [Submodule.coe_sum, Finset.sum_apply]
  refine (congrArg (fun v => e n X v z) ((levelWithWeylOperators hC hg n).nrm_apply X y)).trans ?_
  erw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ (WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (permElementPi σ))
  exact (WeylValueOnFunctions.wey_apply_eq_sum_translates hC n X hg σ Y hY y z).trans
    (heckeOperator_apply_eq_doubleCoset_sum (𝒬.D n) Z _ _ Y hY (WeylValueOnFunctions.finite_iwahoriPower_quotient_cap n hg (permElementPi σ)) _ (eFun_fix hC hg n X y) z).symm

theorem trace_eq_hkG_norm (n : ℕ) (X : ModuleCat.{0} A) (y : ((𝒞.F n).obj X).V) :
    hkG (zmodFunctionRep hg n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (eFun hC hg n X y) =
      hkG (zmodFunctionRep hg n X) (IwQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (eFun hC hg n X ((levelWithWeylOperators hC hg n).nrm X y)) := by
  let _ := coefficientZModModule hg n X
  obtain ⟨h1, h2⟩ := (NormFunctor.hLevel_holds _ q (Λ.w n) m (l ^ n) (Λ.π n) (Λ.u n) (ZMod (l ^ n)) _ (zmodFunctionRep hg n X) (Λ.tw n)
    hg.1).1 (eFun hC hg n X y) (eFun_fix hC hg n X y)
  rw [h2, nrm_eFun, map_sum]
  exact Finset.sum_congr rfl fun σ _ => (h1 (permElementPi σ) (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi σ)).symm

theorem eFun_add (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eFun hC hg n X (x + y) = eFun hC hg n X x + eFun hC hg n X y := Subtype.ext (map_add (e n X) x y)

theorem eFun_sub (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eFun hC hg n X (x - y) = eFun hC hg n X x - eFun hC hg n X y := Subtype.ext (map_sub (e n X) x y)

theorem eFun_sum (n : ℕ) (X : ModuleCat.{0} A) {ι : Type} (s : Finset ι) (x : ι → ((𝒞.F n).obj X).V) :
    eFun hC hg n X (∑ i ∈ s, x i) = ∑ i ∈ s, eFun hC hg n X (x i) := by
  let _ := coefficientZModModule hg n X
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact map_sum (e n X) x s

theorem eFun_delta_smul (n : ℕ) (X : ModuleCat.{0} A) (z : PlaceRankIndex q m) (w : ((𝒞.F n).obj X).V) :
    eFun hC hg n X ((𝒬.δ J n z : 𝒬.R J n) • w) = zmodFunctionRep hg n X (diamondElementPi (Λ.u n) z) (eFun hC hg n X w) :=
  Subtype.ext (funext fun z' => hC.dia n X z w z')

theorem eFun_inj (n : ℕ) (X : ModuleCat.{0} A) {x y : ((𝒞.F n).obj X).V} (h : eFun hC hg n X x = eFun hC hg n X y) : x = y :=
  hC.inj n X (congrArg Subtype.val h)

theorem eFun_surj (n : ℕ) (X : ModuleCat.{0} A) (f) (hf : f ∈ fixedVectors₂ (zmodFunctionRep hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))) :
    ∃ x, eFun hC hg n X x = f := by
  let _ := coefficientZModModule hg n X
  obtain ⟨x, hx⟩ := (hC.rng n X f.1).2 fun k hk z => by
    obtain ⟨hkK, hkp⟩ := hk
    simp only [fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hf
    set g := (𝒬.D n).p k
    have hjg : (𝒬.D n).j g ∈ 𝒬.K := (𝒬.D n).jK _ (k1_le n hkp)
    have h1 : k * ((𝒬.D n).j g)⁻¹ ∈ 𝒬.K := mul_mem hkK (inv_mem hjg)
    have h2 : (𝒬.D n).p (k * ((𝒬.D n).j g)⁻¹) = 1 := by simp [g, (𝒬.D n).pj]
    have e1 := congrArg (fun v => v.1 z) (hf g⁻¹ (inv_mem hkp))
    simp only [NormFunctor.HSetFunctionStatements.kernelInvariantFunctionsRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_inv, inv_inv,
      Module.End.one_apply] at e1
    have e2 := f.2 _ h1 h2 ((𝒬.D n).j g • z)
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] at e2
    rw [e2, e1]
  exact ⟨x, Subtype.ext hx⟩

theorem elim_iSup (n : ℕ) (X : ModuleCat.{0} A) (hη : ∀ a (v : X), η a • v = 0) (v : ((𝒞.F n).obj X).V)
    (hv : v ∈ (diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) :
    eFun hC hg n X v ∈ ⨆ z, (fixedVectors₂ (zmodFunctionRep hg n X) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))).map (zmodFunctionRep hg n X (diamondElementPi (Λ.u n) z) - 1) := by
  let _ := coefficientZModModule hg n X
  obtain ⟨w, rfl⟩ := span_smul_top _ v hv
  rw [eFun_sum]
  refine Submodule.sum_mem _ fun z _ => Submodule.mem_iSup_of_mem z ?_
  refine ⟨eFun hC hg n X (w z), eFun_fix hC hg n X (w z), ?_⟩
  rw [sub_smul, sub_smul, P_zero hC n X hη, sub_zero, one_smul, eFun_sub, eFun_delta_smul]
  rfl
end

end NormFunctor.NormsAsLevelFunctions

end
