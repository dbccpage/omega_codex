import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CocycleSubspace
open PadicHodge NormedDualRepresentation BoundedScaling
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem alg_apply (c : E) (σ : Sg E) : (algebraMap E (DDr E) c) σ = G.fD p (σ c) := rfl

theorem componentwiseGaloisAction_apply (g : Γ p) (x : DDr E) (σ : Sg E) : componentwiseGaloisAction E g x σ = σDp g (x σ) := rfl

theorem apply_embedding_of_mem_conjugatesFixer {g : Γ p} (hg : g ∈ conjugatesFixer E) (σ : Sg E) (a : E) : g (σ a) = σ a := hg σ a

theorem componentwiseGaloisAction_algebraMap {g : Γ p} (hg : g ∈ conjugatesFixer E) (c : E) :
    componentwiseGaloisAction E g (algebraMap E (DDr E) c) = algebraMap E (DDr E) c := by
  funext σ
  rw [componentwiseGaloisAction_apply, alg_apply, G.galois_algClosureToBdRPlus, apply_embedding_of_mem_conjugatesFixer hg σ c]

section
variable {ι : Type} [Fintype ι]

theorem deRhamTensorAction_add (W : Γ p → Matrix ι ι E) (g : Γ p) (a b : ι → DDr E) :
    deRhamTensorAction W g (a + b) = deRhamTensorAction W g a + deRhamTensorAction W g b := by
  simp only [deRhamTensorAction, Pi.add_apply, map_add]
  exact Matrix.mulVec_add _ _ _

theorem deRhamTensorAction_sub₂ (W : Γ p → Matrix ι ι E) (g : Γ p) (a b : ι → DDr E) :
    deRhamTensorAction W g (a - b) = deRhamTensorAction W g a - deRhamTensorAction W g b := by
  simp only [deRhamTensorAction, Pi.sub_apply, map_sub]
  exact Matrix.mulVec_sub _ _ _

theorem deRhamTensorAction_smul (W : Γ p → Matrix ι ι E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (c : E) (b : ι → DDr E) :
    deRhamTensorAction W g (c • b) = c • deRhamTensorAction W g b := by
  have : (fun i => componentwiseGaloisAction E g ((c • b) i)) = c • fun i => componentwiseGaloisAction E g (b i) := by
    funext i; simp only [Pi.smul_apply, Algebra.smul_def, map_mul, componentwiseGaloisAction_algebraMap hg]
  rw [deRhamTensorAction, deRhamTensorAction, this, Matrix.mulVec_smul]
end

section
variable {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B) {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B} {δ : Γ p → E}

theorem isContinuousCocycleOn_zero {V : Γ p → Matrix ι ι E} : IsContinuousCocycleOn H V (0 : Γ p → ι → E) :=
  ⟨fun _ _ => rfl, fun a _ b _ => by simp, tendstoZeroAtOne_zero⟩

theorem isContinuousCocycleOn_add {V : Γ p → Matrix ι ι E} {y1 y2 : Γ p → ι → E} (h1 : IsContinuousCocycleOn H V y1) (h2 : IsContinuousCocycleOn H V y2) :
    IsContinuousCocycleOn H V (y1 + y2) :=
  ⟨fun g hg => by simp [h1.1 g hg, h2.1 g hg], fun a ha b hb => by
    simp only [Pi.add_apply, h1.2.1 a ha b hb, h2.2.1 a ha b hb, Matrix.mulVec_add]; abel,
    tendstoZeroAtOne_add h1.2.2 h2.2.2⟩

theorem isContinuousCocycleOn_smul {V : Γ p → Matrix ι ι E} {y : Γ p → ι → E} (h : IsContinuousCocycleOn H V y) (c : E) : IsContinuousCocycleOn H V (c • y) :=
  ⟨fun g hg => by simp [h.1 g hg], fun a ha b hb => by
    simp only [Pi.smul_apply, h.2.1 a ha b hb, Matrix.mulVec_smul, smul_add], tendstoZeroAtOne_const_mul h.2.2 c⟩

theorem inY_zero : InY R H W τ δ 0 :=
  ⟨isContinuousCocycleOn_zero, 0, fun g _ i => by
    simp only [deRhamTensorAction, map_zero, Pi.zero_apply, zero_smul, sub_zero]
    exact (congrFun (Matrix.mulVec_zero _) i).symm⟩

theorem inY_add {y1 y2 : Γ p → ι → E} (h1 : InY R H W τ δ y1) (h2 : InY R H W τ δ y2) :
    InY R H W τ δ (y1 + y2) := by
  obtain ⟨z1, b1, e1⟩ := h1
  obtain ⟨z2, b2, e2⟩ := h2
  refine ⟨isContinuousCocycleOn_add z1 z2, b1 + b2, fun g hg i => ?_⟩
  simp only [Pi.add_apply, add_smul, e1 g hg i, e2 g hg i, deRhamTensorAction_add]
  abel

theorem inY_smul (hH : H ≤ conjugatesFixer E) {y : Γ p → ι → E} (h : InY R H W τ δ y) (c : E) :
    InY R H W τ δ (c • y) := by
  obtain ⟨z, b, e⟩ := h
  refine ⟨isContinuousCocycleOn_smul z c, c • b, fun g hg i => ?_⟩
  rw [deRhamTensorAction_smul W (hH hg)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, e g hg i, smul_sub]

def ySub (hH : H ≤ conjugatesFixer E) : Submodule E (Γ p → ι → E) where
  carrier := {y | InY R H W τ δ y}
  zero_mem' := inY_zero R
  add_mem' := inY_add R
  smul_mem' c _ h := inY_smul R hH h c

def cobd (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) : (ι → E) →ₗ[E] (Γ p → ι → E) where
  toFun v g := if g ∈ H then V g *ᵥ v - v else 0
  map_add' a b := by
    funext g; by_cases h : g ∈ H <;> simp [h, Matrix.mulVec_add, sub_add_sub_comm]
  map_smul' c a := by
    funext g; by_cases h : g ∈ H <;> simp [h, Matrix.mulVec_smul, smul_sub]
end

end
end CocycleSubspace
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace BasisModCoboundaries
open PadicHodge NormedDualRepresentation BoundedScaling CocycleSubspace
noncomputable section
set_option linter.unusedSectionVars false

theorem bmod {K M : Type} [Field K] [AddCommGroup M] [Module K M] (S B1 : Submodule K M)
    [FiniteDimensional K S] [FiniteDimensional K B1] :
    ∃ (s : ℕ) (z : Fin s → M), (∀ l, z l ∈ S) ∧ (∀ c : Fin s → K, ∑ l, c l • z l ∈ B1 → c = 0) ∧
      Module.finrank K S ≤ Module.finrank K B1 + s := by
  let f := B1.mkQ ∘ₗ S.subtype
  have : FiniteDimensional K (LinearMap.range f) := LinearMap.finiteDimensional_range f
  let bQ := Module.finBasis K (LinearMap.range f)
  choose y0 hy0 using fun l => (bQ l).2
  refine ⟨_, fun l => (y0 l : M), fun l => (y0 l).2, fun c hc => ?_, ?_⟩
  · have h0 : ∑ l, c l • bQ l = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, ← hy0, ← map_smul, ← map_sum]
      exact (Submodule.Quotient.mk_eq_zero B1).2 (by simpa using hc)
    funext l; exact Fintype.linearIndependent_iff.1 bQ.linearIndependent c h0 l
  · have h2 := LinearMap.finrank_range_add_finrank_ker f
    have h3 : Module.finrank K (LinearMap.ker f) ≤ Module.finrank K B1 := by
      let j : LinearMap.ker f →ₗ[K] B1 := (S.subtype ∘ₗ (LinearMap.ker f).subtype).codRestrict B1 fun x =>
        (Submodule.Quotient.mk_eq_zero B1).1 (LinearMap.mem_ker.1 x.2)
      have hj : Function.Injective j := fun a b h => by
        have := congrArg Subtype.val h
        simp only [j, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
        exact Subtype.ext (Subtype.ext this)
      exact LinearMap.finrank_le_finrank_of_injective hj
    omega

theorem card_le {F K M : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [AddCommGroup M]
    [Module K M] [Module F M] [IsScalarTower F K M] (S : Submodule K M) [FiniteDimensional K S] {κ : Type}
    [Fintype κ] (y : κ → M) (hy : ∀ k, y k ∈ S) (hli : LinearIndependent F y) :
    Fintype.card κ ≤ Module.finrank F K * Module.finrank K S := by
  have hli' : LinearIndependent F (fun k => (⟨y k, hy k⟩ : S)) :=
    LinearIndependent.of_comp (S.subtype.restrictScalars F) hli
  have : Module.Finite F S := Module.Finite.trans K S
  rw [Module.finrank_mul_finrank F K S]
  exact hli'.fintype_card_le_finrank

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B} {δ : Γ p → E}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pick [FiniteDimensional ℚ_[p] E] (hH : H ≤ conjugatesFixer E) (hs : IsCongruentOneModP H (twistAux₂ δ W)) {κ : Type} [Fintype κ]
    (y : κ → Γ p → ι → E) (hli : LinearIndependent ℚ_[p] y) (hy : ∀ k, InY R H W τ δ (y k)) :
    ∃ (s : ℕ) (y' : Fin s → Γ p → ι → E), (∀ l, InY R H W τ δ (y' l)) ∧
      (∀ l, ∀ g ∈ H, ∀ i, ‖(y' l g i : Qp p)‖ ≤ ‖(p : Qp p)‖) ∧
      (∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y' l g = twistAux₂ δ W g *ᵥ v - v) → c = 0) ∧
      Fintype.card κ ≤ Module.finrank ℚ_[p] E * (Fintype.card ι + s) := by
  let S := Submodule.span E (Set.range y)
  have hSY : S ≤ ySub R (W := W) (τ := τ) (δ := δ) hH := Submodule.span_le.2 (Set.range_subset_iff.2 hy)
  let B1 := LinearMap.range (cobd H (twistAux₂ δ W))
  have : FiniteDimensional E S := FiniteDimensional.span_of_finite E (Set.finite_range y)
  have : FiniteDimensional E B1 := LinearMap.finiteDimensional_range _
  obtain ⟨s, z, zS, zB, zr⟩ := bmod S B1
  have hz : ∀ l, IsContinuousCocycleOn H (twistAux₂ δ W) (z l) := fun l => (hSY (zS l)).1
  choose n hn using fun l => scale hs (hz l)
  refine ⟨s, fun l => ((p : E) ^ n l) • z l, fun l => (ySub R hH).smul_mem _ (hSY (zS l)),
    fun l g hg i => hn l g hg i, fun c v hc => ?_, ?_⟩
  · have hB : (∑ l, (c l * (p : E) ^ n l) • z l) ∈ B1 := by
      refine ⟨v, funext fun g => ?_⟩
      by_cases hg : g ∈ H
      · simp only [cobd, LinearMap.coe_mk, AddHom.coe_mk, if_pos hg]
        rw [← hc g hg]; simp [Finset.sum_apply, mul_smul]
      · simp only [cobd, LinearMap.coe_mk, AddHom.coe_mk, if_neg hg]
        simp [Finset.sum_apply, (hz _).1 g hg]
    have h0 := zB (fun l => c l * (p : E) ^ n l) hB
    funext l
    have h0l : c l * (p : E) ^ n l = 0 := congrFun h0 l
    exact (mul_eq_zero.1 h0l).resolve_right
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  · have h1 := card_le (F := ℚ_[p]) S y (fun k => Submodule.subset_span ⟨k, rfl⟩) hli
    have h3 : Module.finrank E B1 ≤ Fintype.card ι :=
      (LinearMap.finrank_range_le _).trans (Module.finrank_fintype_fun_eq_card E).le
    calc Fintype.card κ ≤ Module.finrank ℚ_[p] E * Module.finrank E S := h1
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end
end BasisModCoboundaries
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ComplementaryEigenElement
open PadicHodge NormedDualRepresentation CocycleSubspace
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

theorem eig_mul {a b : ℕ} {x y : B} (hx : R.Eig a x) (hy : R.Eig b y) : R.Eig (a + b) (x * y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_mul, hx, hy, smul_mul_smul_comm, pow_add]

theorem eig_smul {a : ℕ} {x : B} (hx : R.Eig a x) (c : E) : R.Eig a (c • x) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_smul, hx, smul_comm]

theorem deRhamTensor_mul_apply₂ (a b : DDr E) (σ : Sg E) : (a * b) σ = a σ * b σ := rfl

theorem dvd_D {a b : DDr E} (h : ∀ σ, a σ ∣ b σ) : a ∣ b := by
  choose c hc using h
  exact ⟨c, funext fun σ => hc σ⟩

theorem finsum_one_sub_add_finsum_eq_card (hfin : Finite (Sg E)) {e : ℕ} (hcard : Nat.card (Sg E) = e) (ks : Sg E → ℕ)
    (hks : ∀ σ, ks σ ≤ 1) : (∑ᶠ σ, (1 - ks σ)) + ∑ᶠ σ, ks σ = e ∧ ∑ᶠ _ : Sg E, (1 : ℕ) = e := by
  let _ : Fintype (Sg E) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  have h1 : ∑ σ : Sg E, ((1 - ks σ) + ks σ) = ∑ _ : Sg E, (1 : ℕ) :=
    Finset.sum_congr rfl fun σ _ => by have := hks σ; omega
  rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hcard]
  exact ⟨rfl, rfl⟩

theorem periodRing_nontrivial₂ (hR : R.Ok) (hB : PeriodDataBasicProperties R) : Nontrivial B := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hc : 0 < Nat.card (Sg E) := by rw [hB.card]; exact hR.e_pos
  have : Nonempty (Sg E) := (Nat.card_pos_iff.1 hc).1
  obtain ⟨σ⟩ := this
  have ht := hR.t_ι σ
  rw [Subsingleton.elim R.t 0, map_zero] at ht
  exact G.xB_ne_zero ((ht.eq_zero_iff).1 rfl)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E}
  {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E}

theorem cplt (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (hks : ∀ σ, ks σ ≤ 1)
    (hk : ∑ᶠ σ, ks σ < R.e) :
    ∃ (τ' : B) (δ' : Γ p → E), R.Eig (R.e - ∑ᶠ σ, ks σ) τ' ∧ τ' ∈ nonZeroDivisors B ∧
      (∀ g ∈ H, R.s g τ' = δ' g • τ') ∧ ∀ g ∈ H, (δ g * δ' g - cyclotomicCharacterCoeffField E g) • τ' = 0 := by
  obtain ⟨h1, h2⟩ := finsum_one_sub_add_finsum_eq_card hB.fin hB.card ks hks
  have hpos : 0 < ∑ᶠ σ, (1 - ks σ) := by omega
  obtain ⟨τ', hτ'⟩ := hR.fs (fun σ => 1 - ks σ) hpos
  obtain ⟨δ', hδ'⟩ := hB.del _ τ' hτ'
  have nz := (hB.nzd ks τ hS.fs).2
  have nz' := (hB.nzd _ τ' hτ').2
  have heig : R.Eig (∑ᶠ _ : Sg E, (1 : ℕ)) (τ * τ') := by
    have := eig_mul R hS.fs.eig hτ'.eig
    rwa [show ∑ᶠ σ, ks σ + ∑ᶠ σ, (1 - ks σ) = ∑ᶠ _ : Sg E, (1 : ℕ) by omega] at this
  have hdvd : R.ι R.t ∣ R.ι (τ * τ') := dvd_D fun σ => by
    rw [map_mul, deRhamTensor_mul_apply₂]
    have a3 : Associated (R.ι τ σ * R.ι τ' σ) (G.xiBdRPlus p) := by
      have := (hS.fs.div σ).mul_mul (hτ'.div σ)
      rwa [← pow_add, show ks σ + (1 - ks σ) = 1 by have := hks σ; omega, pow_one] at this
    exact (hR.t_ι σ).dvd.trans a3.symm.dvd
  obtain ⟨a, ha⟩ := hB.fst.ker _ heig hdvd
  refine ⟨τ', δ', ?_, nz', fun g hg => hδ'.eq g (hS.le hg), fun g hg => ?_⟩
  · have : ∑ᶠ σ, (1 - ks σ) = R.e - ∑ᶠ σ, ks σ := by omega
    rw [← this]; exact hτ'.eig
  · have e1 : R.s g (τ * τ') = (δ g * δ' g) • (τ * τ') := by
      rw [map_mul, hS.del.eq g hg, hδ'.eq g (hS.le hg), smul_mul_smul_comm]
    have e2 : R.s g (τ * τ') = cyclotomicCharacterCoeffField E g • (τ * τ') := by
      rw [ha, map_smul, hR.t_s, smul_comm]
    have e3 : ((δ g * δ' g - cyclotomicCharacterCoeffField E g) • τ') * τ = 0 := by
      rw [sub_smul, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_comm τ' τ, ← e1, ← e2, sub_self]
    exact (mem_nonZeroDivisors_iff.1 nz).2 _ e3
end

end
end ComplementaryEigenElement
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace TwistInvariantsVanish
open PadicHodge NormedDualRepresentation CocycleSubspace ComplementaryEigenElement
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι]

def transposeUnit {A : Type} [CommRing A] (u : GL ι A) : GL ι A :=
  ⟨u.valᵀ, u⁻¹.valᵀ, by rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, u.mul_inv, Matrix.transpose_one]⟩

theorem matrix_map_mul_periodAction (g : Γ p) (M N : Matrix ι ι B) :
    (M * N).map (R.s g) = M.map (R.s g) * N.map (R.s g) :=
  Matrix.map_mul (f := ((R.s g : B →ₐ[E] B) : B →+* B))

theorem matrix_map_algebraMap_periodAction (g : Γ p) (M : Matrix ι ι E) :
    (M.map (algebraMap E B)).map (R.s g) = M.map (algebraMap E B) := by
  ext i j; simp [AlgHom.commutes]

theorem triv_inv (hR : R.Ok) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} (u : GL ι B)
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) :
    ∀ g ∈ H, (dualMatrixRep₃ W g).map (algebraMap E B) * (transposeUnit u⁻¹).val.map (R.s g) = (transposeUnit u⁻¹).val := by
  intro g hg
  have h1 : ((W g⁻¹).map (algebraMap E B) * u.val.map (R.s g⁻¹)).map (R.s g) = u.val.map (R.s g) := by
    rw [hu g⁻¹ (H.inv_mem hg)]
  rw [matrix_map_mul_periodAction, matrix_map_algebraMap_periodAction, Matrix.map_map] at h1
  have hid : (R.s g ∘ R.s g⁻¹) = id := funext fun x => by
    rw [Function.comp_apply, ← hR.s_mul, mul_inv_cancel, hR.s_one]; rfl
  rw [hid, Matrix.map_id] at h1
  have h3 : u⁻¹.val.map (R.s g) * u.val.map (R.s g) = 1 := by
    rw [← matrix_map_mul_periodAction, u.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : u⁻¹.val.map (R.s g) * (W g⁻¹).map (algebraMap E B) = u⁻¹.val := by
    calc u⁻¹.val.map (R.s g) * (W g⁻¹).map (algebraMap E B)
        = u⁻¹.val.map (R.s g) * ((W g⁻¹).map (algebraMap E B) * u.val) * u⁻¹.val := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = u⁻¹.val := by rw [h1, h3, Matrix.one_mul]
  show ((W g⁻¹)ᵀ).map (algebraMap E B) * (u⁻¹.valᵀ).map (R.s g) = u⁻¹.valᵀ
  rw [Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul, h2]

variable {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E}

theorem eq_zero_of_eigen_of_dual_twist_invariant (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (hks : ∀ σ, ks σ ≤ 1)
    (hk : ∑ᶠ σ, ks σ < R.e) (x : ι → B) (hx : ∀ i, R.Eig R.e (x i))
    (hinv : ∀ g ∈ H, R.ac (dualMatrixRep₃ (twistAux₂ δ W)) g x = x) : x = 0 := by
  obtain ⟨τ', δ', e', nz', sτ', hδδ⟩ := cplt R hR hB hS hks hk
  obtain ⟨u, hu⟩ := hS.triv
  have hW' : ∀ g ∈ H, (dualMatrixRep₃ W g).map (algebraMap E B) *ᵥ (fun i => R.s g (x i)) = δ g • x := by
    intro g hg
    have h := hinv g hg
    have hd : δ g * δ g⁻¹ = 1 := by rw [← hS.del.mul g hg _ (H.inv_mem hg), mul_inv_cancel, hS.del.one]
    have ed : (dualMatrixRep₃ (twistAux₂ δ W) g).map (algebraMap E B) =
        algebraMap E B (δ g⁻¹) • (dualMatrixRep₃ W g).map (algebraMap E B) := by
      ext i j
      simp only [dualMatrixRep₃, twistAux₂, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    unfold SemistablePeriodData.ac at h
    rw [ed, Matrix.smul_mulVec] at h
    conv_rhs => rw [← h]
    rw [← algebraMap_smul B (δ g), smul_smul, ← map_mul, hd, map_one, one_smul]
  let x' : ι → B := fun i => τ' * x i
  have hac : ∀ g ∈ H, R.ac (dualMatrixRep₃ W) g x' = cyclotomicCharacterCoeffField E g ^ 1 • x' := by
    intro g hg
    have hsx : (fun i => R.s g (x' i)) = (δ' g • τ') • fun i => R.s g (x i) := by
      funext i; simp only [x', map_mul, sτ' g hg, Pi.smul_apply, smul_eq_mul]
    have hc := hδδ g hg
    rw [sub_smul, sub_eq_zero] at hc
    unfold SemistablePeriodData.ac
    rw [hsx, Matrix.mulVec_smul, hW' g hg]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, pow_one, x']
    rw [smul_mul_smul_comm, mul_comm (δ' g), ← smul_mul_assoc, hc, smul_mul_assoc]
  have h0 := hB.inv0 ι H (dualMatrixRep₃ W) (transposeUnit u⁻¹) x' (R.e - ∑ᶠ σ, ks σ) 1 hS.rp.op (triv_inv R hR u hu)
    (by omega) (fun i => by rw [one_mul]; exact eig_mul R e' (hx i)) hac
  funext i
  exact (mem_nonZeroDivisors_iff.1 nz').1 _ (congrFun h0 i)

theorem eq_zero_of_twist_invariant (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (v : ι → E)
    (hv : ∀ g ∈ H, twistAux₂ δ W g *ᵥ v = v) : v = 0 := by
  obtain ⟨u, hu⟩ := hS.triv
  have nz := (hB.nzd ks τ hS.fs).2
  let x : ι → B := fun i => v i • τ
  have hac : ∀ g ∈ H, R.ac W g x = cyclotomicCharacterCoeffField E g ^ 0 • x := by
    intro g hg
    rw [pow_zero, one_smul]
    have hsx : (fun i => R.s g (x i)) = (δ g • τ) • fun i => algebraMap E B (v i) := by
      funext i
      show R.s g (v i • τ) = ((δ g • τ) • fun i => algebraMap E B (v i)) i
      rw [map_smul, hS.del.eq g hg, Pi.smul_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def]
    unfold SemistablePeriodData.ac
    rw [hsx, Matrix.mulVec_smul]
    have : (W g).map (algebraMap E B) *ᵥ (fun i => algebraMap E B (v i)) =
        fun i => algebraMap E B ((W g *ᵥ v) i) := by
      funext i; rw [RingHom.map_mulVec]; rfl
    rw [this]
    funext i
    have hv' := congrFun (hv g hg) i
    simp only [twistAux₂, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hv'
    simp only [Pi.smul_apply, smul_eq_mul, x, Algebra.smul_def]
    rw [← hv', map_mul]; ring
  have h0 := hB.inv0 ι H W u x (∑ᶠ σ, ks σ) 0 hS.rp.op hu hS.pos
    (fun i => by rw [zero_mul, add_zero]; exact eig_smul R hS.fs.eig (v i)) hac
  funext i
  have h1 : algebraMap E B (v i) * τ = 0 := by rw [← Algebra.smul_def]; exact congrFun h0 i
  have := periodRing_nontrivial₂ R hR hB
  exact (algebraMap E B).injective (((mem_nonZeroDivisors_iff.1 nz).2 _ h1).trans (map_zero _).symm)

end
end TwistInvariantsVanish
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ExtendedRowMatrix
open PadicHodge NormedDualRepresentation CocycleSubspace TwistInvariantsVanish
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_map_mul_algHom₂ {A C : Type} [CommRing A] [CommRing C] [Algebra E A] [Algebra E C] (f : A →ₐ[E] C)
    {m n o : Type} [Fintype n] (M : Matrix m n A) (N : Matrix n o A) :
    (M * N).map f = M.map f * N.map f :=
  Matrix.map_mul (f := (f : A →+* C))

theorem inv_map_s_eq_inv_mul {g : Γ p} {M : Matrix ι ι E} (u : GL ι B)
    (hu : M.map (algebraMap E B) * u.val.map (R.s g) = u.val) :
    u⁻¹.val.map (R.s g) = u⁻¹.val * M.map (algebraMap E B) := by
  have h3 : u.val.map (R.s g) * u⁻¹.val.map (R.s g) = 1 := by
    rw [← matrix_map_mul_periodAction, u.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  calc u⁻¹.val.map (R.s g)
      = u⁻¹.val * (M.map (algebraMap E B) * u.val.map (R.s g)) * u⁻¹.val.map (R.s g) := by
        rw [hu, u.inv_mul, Matrix.one_mul]
    _ = u⁻¹.val * M.map (algebraMap E B) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_one]

def mappedInverseMatrix (u : GL ι B) : Matrix ι ι (DDr E) := u⁻¹.val.map R.ι

variable {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B} {δ : Γ p → E}

theorem Gm_s (hR : R.Ok) (hH : H ≤ conjugatesFixer E) (u : GL ι B)
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) {g : Γ p} (hg : g ∈ H) :
    (mappedInverseMatrix R u).map (componentwiseGaloisAction E g) = mappedInverseMatrix R u * (W g).map (algebraMap E (DDr E)) := by
  have h1 : (mappedInverseMatrix R u).map (componentwiseGaloisAction E g) = (u⁻¹.val.map (R.s g)).map R.ι := by
    ext i j; simp only [mappedInverseMatrix, Matrix.map_apply]; exact (hR.ι_s g (hH hg) _).symm
  rw [h1, inv_map_s_eq_inv_mul R u (hu g hg), matrix_map_mul_algHom₂]
  congr 1
  ext i j; simp [AlgHom.commutes]

def BlockColumnMatrix {s : ℕ} (u : GL ι B) (τ : B) (b : Fin s → ι → DDr E) : Matrix ι (ι ⊕ Fin s) (DDr E) :=
  Matrix.fromCols (R.ι τ • mappedInverseMatrix R u) (mappedInverseMatrix R u * Matrix.of fun i l => b l i)

theorem Nmat_map_sigD (hR : R.Ok) (hH : H ≤ conjugatesFixer E) (hδ : IsDel R H τ δ) (u : GL ι B)
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) {s : ℕ}
    (y : Fin s → Γ p → ι → E) (b : Fin s → ι → DDr E)
    (hy : ∀ l, ∀ g ∈ H, ∀ i, y l g i • R.ι τ = deRhamTensorAction W g (b l) i - b l i) {g : Γ p} (hg : g ∈ H) :
    (BlockColumnMatrix R u τ b).map (componentwiseGaloisAction E g) = BlockColumnMatrix R u τ b * (extensionRep (twistAux₂ δ W) y g).map (algebraMap E (DDr E)) := by
  have hG := Gm_s R hR hH u hu hg
  have hτ : componentwiseGaloisAction E g (R.ι τ) = algebraMap E (DDr E) (δ g) * R.ι τ := by
    rw [← hR.ι_s g (hH hg), hδ.eq g hg, map_smul, Algebra.smul_def]
  have hV : (twistAux₂ δ W g).map (algebraMap E (DDr E)) =
      algebraMap E (DDr E) (δ g) • (W g).map (algebraMap E (DDr E)) := by
    ext i j; simp only [twistAux₂, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hWB : (W g).map (algebraMap E (DDr E)) * (Matrix.of fun i l => b l i).map (componentwiseGaloisAction E g) =
      (Matrix.of fun i l => b l i) + R.ι τ • (Matrix.of fun i l => y l g i).map (algebraMap E (DDr E)) := by
    ext i l
    have := hy l g hg i
    simp only [deRhamTensorAction, Matrix.mulVec, dotProduct, Algebra.smul_def, Matrix.map_apply] at this
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [eq_sub_iff_add_eq] at this
    rw [← this]; ring
  rw [BlockColumnMatrix, extensionRep, Matrix.fromCols_map, Matrix.fromBlocks_map, Matrix.fromCols_mul_fromBlocks]
  congr 1
  · rw [hV, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← hG]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hτ, Matrix.add_apply,
      Matrix.mul_apply, Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [Matrix.map_mul, hG, Matrix.mul_assoc, hWB]
    simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul]
    abel

end
end ExtendedRowMatrix
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace EigenLiftInvariant
open PadicHodge NormedDualRepresentation CocycleSubspace ComplementaryEigenElement TwistInvariantsVanish ExtendedRowMatrix
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

section
variable {k : ℕ}

theorem eig_sub {x y : B} (hx : R.Eig k x) (hy : R.Eig k y) : R.Eig k (x - y) := by
  unfold SemistablePeriodData.Eig at *; rw [map_sub, hx, hy, smul_sub]

theorem eig_s (hR : R.Ok) {x : B} (hx : R.Eig k x) (g : Γ p) : R.Eig k (R.s g x) := by
  unfold SemistablePeriodData.Eig at *; rw [hR.φ_s, hx, map_smul]

theorem eig_sum {α : Type} (s : Finset α) (f : α → B) (h : ∀ a, R.Eig k (f a)) : R.Eig k (∑ a ∈ s, f a) := by
  unfold SemistablePeriodData.Eig at *; rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => h a

theorem eig_ac (hR : R.Ok) {κ : Type} [Fintype κ] {x : κ → B} (hx : ∀ i, R.Eig k (x i))
    (M : Γ p → Matrix κ κ E) (g : Γ p) (j : κ) : R.Eig k (R.ac M g x j) := by
  unfold SemistablePeriodData.ac
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact eig_sum R _ _ fun i => by rw [← Algebra.smul_def]; exact eig_smul R (eig_s R hR (hx i) g) _
end

theorem ι_ac (hR : R.Ok) {κ : Type} [Fintype κ] {g : Γ p} (hg : g ∈ conjugatesFixer E) (M : Γ p → Matrix κ κ E)
    (x : κ → B) (j : κ) : R.ι (R.ac M g x j) = deRhamTensorAction M g (fun i => R.ι (x i)) j := by
  have h1 := RingHom.map_mulVec (R.ι : B →+* DDr E) ((M g).map (algebraMap E B)) (fun i => R.s g (x i)) j
  have h2 : ((M g).map (algebraMap E B)).map (R.ι : B →+* DDr E) = (M g).map (algebraMap E (DDr E)) := by
    ext a b; simp [AlgHom.commutes]
  have h3 : ((R.ι : B →+* DDr E) ∘ fun i => R.s g (x i)) = fun i => componentwiseGaloisAction E g (R.ι (x i)) :=
    funext fun i => hR.ι_s g hg (x i)
  rw [h2, h3] at h1
  exact h1

theorem lift (hR : R.Ok) (hB : PeriodDataBasicProperties R) {H : Subgroup (Γ p)} (hH : H ≤ conjugatesFixer E) {κ : Type} [Fintype κ]
    [DecidableEq κ] (M : Γ p → Matrix κ κ E) (hM : IsContinuousRepOn H M) (X : κ → DDr E)
    (hX : ∀ g ∈ H, deRhamTensorAction M g X = X) :
    ∃ (x : κ → B) (yc : Γ p → κ → E), (∀ j, R.Eig R.e (x j)) ∧ (∀ j, R.ι R.t ∣ R.ι (x j) - X j) ∧
      InY R H M R.t (cyclotomicCharacterCoeffField E) yc ∧ ∀ g ∈ H, ∀ j, R.ac M g x j - x j = yc g j • R.t := by
  have h2 := (finsum_one_sub_add_finsum_eq_card hB.fin hB.card (fun _ => 0) (fun _ => zero_le_one)).2
  choose x hx using fun j => hB.fst.surj (X j)
  have hE : ∀ j, R.Eig (∑ᶠ σ : Sg E, (fun _ => 1) σ) (x j) := fun j => (hx j).1
  have hdel : IsDel R H R.t (cyclotomicCharacterCoeffField E) := ⟨fun g _ => hB.chi.eq g (Subgroup.mem_top g), hB.chi.one,
    fun a _ b _ => hB.chi.mul a (Subgroup.mem_top a) b (Subgroup.mem_top b), fun ε hε => by
      obtain ⟨U, o, h⟩ := hB.chi.ct ε hε
      exact ⟨U, o, fun g _ hU i => h g (Subgroup.mem_top g) hU i⟩⟩
  obtain ⟨yc, hyc, hz⟩ := hB.conn κ H M (fun _ => 1) R.t (cyclotomicCharacterCoeffField E) (fun g j => R.ac M g x j - x j)
    (fun j => R.ι (x j) - X j) hH hM hB.fst hdel
    (fun g _ j => eig_sub R (eig_ac R hR hE M g j) (hE j)) (fun j => (hx j).2)
    (fun g hg j => by
      have e : (fun j => R.ι (x j) - X j) = (fun j => R.ι (x j)) - X := rfl
      rw [e, deRhamTensorAction_sub₂, hX g hg, map_sub, ι_ac R hR (hH hg)]
      simp only [Pi.sub_apply]; abel)
  refine ⟨x, yc, fun j => ?_, fun j => (hx j).2, hyc, fun g hg j => hz g hg j⟩
  have := hE j
  beta_reduce at this
  rwa [h2] at this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B}
  {δ : Γ p → E}

theorem X_inv (hR : R.Ok) (hH : H ≤ conjugatesFixer E) (hδ : IsDel R H τ δ) (u : GL ι B)
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) {s : ℕ}
    (y : Fin s → Γ p → ι → E) (b : Fin s → ι → DDr E)
    (hy : ∀ l, ∀ g ∈ H, ∀ i, y l g i • R.ι τ = deRhamTensorAction W g (b l) i - b l i) (hρ : IsContinuousRepOn H (extensionRep (twistAux₂ δ W) y))
    (κ : ι → DDr E) (hκ : ∀ g ∈ H, ∀ j, componentwiseGaloisAction E g (κ j) = κ j) :
    ∀ g ∈ H, deRhamTensorAction (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g (κ ᵥ* BlockColumnMatrix R u τ b) = κ ᵥ* BlockColumnMatrix R u τ b := by
  intro g hg
  have hk' : (⇑(componentwiseGaloisAction E g) ∘ κ) = κ := funext fun j => hκ g hg j
  have e1 : (fun j => componentwiseGaloisAction E g ((κ ᵥ* BlockColumnMatrix R u τ b) j)) =
      κ ᵥ* (BlockColumnMatrix R u τ b * (extensionRep (twistAux₂ δ W) y g).map (algebraMap E (DDr E))) := by
    funext j
    rw [RingHom.map_vecMul, ← Nmat_map_sigD R hR hH hδ u hu y b hy hg, hk']
  have e2 : (extensionRep (twistAux₂ δ W) y g).map (algebraMap E (DDr E)) *
      (extensionRep (twistAux₂ δ W) y g⁻¹).map (algebraMap E (DDr E)) = 1 := by
    rw [← Matrix.map_mul, ← hρ.mul g hg _ (H.inv_mem hg), mul_inv_cancel, hρ.one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  unfold deRhamTensorAction
  rw [e1, dualMatrixRep₃, Matrix.transpose_map, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.mul_assoc, e2,
    Matrix.mul_one]

end
end EigenLiftInvariant
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CyclotomicTrivialSetting
open PadicHodge NormedDualRepresentation BoundedScaling CocycleSubspace ComplementaryEigenElement TwistInvariantsVanish
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

theorem cyclotomicCharacter_isCharacter_of_t (hB : PeriodDataBasicProperties R) (H : Subgroup (Γ p)) : IsDel R H R.t (cyclotomicCharacterCoeffField E) :=
  ⟨fun g _ => hB.chi.eq g (Subgroup.mem_top g), hB.chi.one,
    fun a _ b _ => hB.chi.mul a (Subgroup.mem_top a) b (Subgroup.mem_top b), fun ε hε => by
      obtain ⟨U, o, h⟩ := hB.chi.ct ε hε
      exact ⟨U, o, fun g _ hU i => h g (Subgroup.mem_top g) hU i⟩⟩

theorem chi_ne (hB : PeriodDataBasicProperties R) (g : Γ p) : cyclotomicCharacterCoeffField E g ≠ 0 := by
  have h : cyclotomicCharacterCoeffField E g * cyclotomicCharacterCoeffField E g⁻¹ = 1 := by
    rw [← hB.chi.mul g (Subgroup.mem_top g) _ (Subgroup.mem_top _), mul_inv_cancel, hB.chi.one]
  exact left_ne_zero_of_mul_eq_one h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E}
  {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E} {s : ℕ}

def TwistedDualExtensionMatrix (δ : Γ p → E) (W : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) :
    Γ p → Matrix (ι ⊕ Fin s) (ι ⊕ Fin s) E :=
  twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y))

theorem cocycleCountSetting_twist_isContinuousRepOn (hS : CocycleCountSetting R H W ks τ δ) : IsContinuousRepOn H (twistAux₂ δ W) := isContinuousRepOn_twist hS.rp hS.del.one hS.del.mul hS.del.ct

theorem cocycleCountSetting_twist_isSmall (hS : CocycleCountSetting R H W ks τ δ) : IsCongruentOneModP H (twistAux₂ δ W) := isSmall_twist hS.sm hS.normCharacterSubOneLe

theorem extensionRep_twist_isContinuousRepOn (hS : CocycleCountSetting R H W ks τ δ) {y : Fin s → Γ p → ι → E} (hy : ∀ l, InY R H W τ δ (y l)) :
    IsContinuousRepOn H (extensionRep (twistAux₂ δ W) y) := isContinuousRepOn_extensionRep (cocycleCountSetting_twist_isContinuousRepOn R hS) fun l => (hy l).1

theorem twistedDualExtensionMatrix_isContinuousRepOn (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) {y : Fin s → Γ p → ι → E}
    (hy : ∀ l, InY R H W τ δ (y l)) : IsContinuousRepOn H (TwistedDualExtensionMatrix δ W y) :=
  let hc := cyclotomicCharacter_isCharacter_of_t R hB H
  isContinuousRepOn_twist (isContinuousRepOn_dualMatrixRep (extensionRep_twist_isContinuousRepOn R hS hy)) hc.one hc.mul hc.ct

theorem twistedDualExtensionMatrix_isSmall (hS : CocycleCountSetting R H W ks τ δ) {y : Fin s → Γ p → ι → E}
    (hsm : ∀ l, ∀ g ∈ H, ∀ i, ‖(y l g i : Qp p)‖ ≤ ‖(p : Qp p)‖) : IsCongruentOneModP H (TwistedDualExtensionMatrix δ W y) :=
  isSmall_twist (isSmall_dualMatrixRep (isSmall_extensionRep (cocycleCountSetting_twist_isSmall R hS) hsm)) hS.normCyclotomicSubOneLe

theorem U_inr (y : Fin s → Γ p → ι → E) (g : Γ p) (z : Fin s → E) :
    TwistedDualExtensionMatrix δ W y g *ᵥ Sum.elim (0 : ι → E) z = Sum.elim (0 : ι → E) (cyclotomicCharacterCoeffField E g • z) := by
  ext (i | l) <;> simp [TwistedDualExtensionMatrix, twistAux₂, Matrix.smul_mulVec, dualMatrixRep_extensionRep, Matrix.fromBlocks_mulVec]

theorem U_inl (y : Fin s → Γ p → ι → E) (g : Γ p) (a : ι → E) (i : ι) :
    (TwistedDualExtensionMatrix δ W y g *ᵥ Sum.elim a 0) (Sum.inl i) = cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ a) i := by
  rw [TwistedDualExtensionMatrix, twistAux₂, Matrix.smul_mulVec, dualMatrixRep_extensionRep, Matrix.fromBlocks_mulVec]
  simp [dualMatrixRep₃]

theorem ac_inl (y : Fin s → Γ p → ι → E) (g : Γ p) (x : ι ⊕ Fin s → B) (i : ι) :
    R.ac (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g x (Sum.inl i) = R.ac (dualMatrixRep₃ (twistAux₂ δ W)) g (fun i => x (Sum.inl i)) i := by
  unfold SemistablePeriodData.ac
  rw [dualMatrixRep_extensionRep, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec]
  simp [dualMatrixRep₃, Function.comp_def]

theorem dInv_bot (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) {y : Fin s → Γ p → ι → E}
    (hind : ∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y l g = twistAux₂ δ W g *ᵥ v - v) → c = 0) :
    dInv H (TwistedDualExtensionMatrix δ W y) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have h1 : ∀ g ∈ H, extensionRep (twistAux₂ δ W) y g *ᵥ f = f := by
    intro g hg
    have := hf g⁻¹ (H.inv_mem hg)
    rw [TwistedDualExtensionMatrix, twistAux₂, Matrix.vecMul_smul, dualMatrixRep₃, inv_inv, Matrix.vecMul_transpose] at this
    exact smul_right_injective _ (chi_ne R hB g⁻¹) this
  set a : ι → E := fun i => f (Sum.inl i)
  set c : Fin s → E := fun l => f (Sum.inr l)
  have hf' : f = Sum.elim a c := by ext (i | l) <;> rfl
  have h2 : ∀ g ∈ H, twistAux₂ δ W g *ᵥ a + (Matrix.of fun i l => y l g i) *ᵥ c = a := by
    intro g hg; funext i
    have := congrFun (h1 g hg) (Sum.inl i)
    rw [hf'] at this
    simpa [extensionRep, Matrix.fromBlocks_mulVec] using this
  have hc : c = 0 := hind c (-a) fun g hg => by
    have := h2 g hg
    have e : (Matrix.of fun i l => y l g i) *ᵥ c = ∑ l, c l • y l g := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e] at this
    rw [Matrix.mulVec_neg, eq_sub_of_add_eq' this]; abel
  have ha : a = 0 := eq_zero_of_twist_invariant R hR hB hS a fun g hg => by
    have := h2 g hg; rwa [hc, Matrix.mulVec_zero, add_zero] at this
  rw [hf', ha, hc]; ext (i | l) <;> rfl

theorem setting_trivial_cyclotomic (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (s : ℕ) :
    CocycleCountSetting R H (fun _ => (1 : Matrix (Fin s) (Fin s) E)) (fun _ => 1) R.t (cyclotomicCharacterCoeffField E) where
  le := hS.le
  rp := { op := hS.rp.op, one := rfl, mul := fun _ _ _ _ => (mul_one 1).symm,
          ct := fun ε hε => ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ _ _ => by simp [hε.le]⟩ }
  sm := fun _ _ _ _ => by simp
  triv := ⟨1, fun g _ => by simp⟩
  pos := by
    have := (finsum_one_sub_add_finsum_eq_card hB.fin hB.card (fun _ => 0) (fun _ => zero_le_one)).2
    rw [this]; exact hR.e_pos
  fs := hB.fst
  del := cyclotomicCharacter_isCharacter_of_t R hB H
  normCharacterSubOneLe := hS.normCyclotomicSubOneLe
  normCyclotomicSubOneLe := hS.normCyclotomicSubOneLe

end
end CyclotomicTrivialSetting
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace ActionAdditivity
open PadicHodge
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {κ : Type} [Fintype κ] (M : Γ p → Matrix κ κ E) (g : Γ p)

theorem ac_zero : R.ac M g 0 = 0 := by
  unfold SemistablePeriodData.ac
  simp only [Pi.zero_apply, map_zero]
  exact Matrix.mulVec_zero _

theorem ac_add (x y : κ → B) : R.ac M g (x + y) = R.ac M g x + R.ac M g y := by
  unfold SemistablePeriodData.ac
  simp only [Pi.add_apply, map_add]
  exact Matrix.mulVec_add _ _ _

theorem ac_sub (x y : κ → B) : R.ac M g (x - y) = R.ac M g x - R.ac M g y := by
  unfold SemistablePeriodData.ac
  simp only [Pi.sub_apply, map_sub]
  exact Matrix.mulVec_sub _ _ _

theorem ac_smul (d : E) (x : κ → B) : R.ac M g (d • x) = d • R.ac M g x := by
  unfold SemistablePeriodData.ac
  have : (fun i => R.s g ((d • x) i)) = d • fun i => R.s g (x i) := by
    funext i; simp only [Pi.smul_apply, map_smul]
  rw [this, Matrix.mulVec_smul]

theorem ac_sum {α : Type} (s : Finset α) (f : α → κ → B) :
    R.ac M g (∑ a ∈ s, f a) = ∑ a ∈ s, R.ac M g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_zero R M g
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ac_add, ih]

theorem action_smul_t_eq_cyclotomic_mul_smul_t (hR : R.Ok) (v : κ → E) :
    R.ac M g (fun i => v i • R.t) = fun j => (cyclotomicCharacterCoeffField E g * (M g *ᵥ v) j) • R.t := by
  unfold SemistablePeriodData.ac
  funext j
  simp only [hR.t_s, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def, map_mul,
    Finset.mul_sum, Finset.sum_mul, map_sum, AlgHom.commutes]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end ActionAdditivity
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CocycleFamilyConstruction
open PadicHodge NormedDualRepresentation CocycleSubspace ComplementaryEigenElement TwistInvariantsVanish EigenLiftInvariant CyclotomicTrivialSetting ActionAdditivity
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E}
  {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E} {s : ℕ}

def threePartCocycleFamily (δ : Γ p → E) (W : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (H : Subgroup (Γ p))
    {Ka Kb Kc : Type} (Fa : Ka → Γ p → Fin s → E) (vb : Kb → ι → E) (yc : Kc → Γ p → ι ⊕ Fin s → E) :
    Ka ⊕ (Kb ⊕ Kc) → Γ p → ι ⊕ Fin s → E
  | Sum.inl a => fun g => Sum.elim 0 (Fa a g)
  | Sum.inr (Sum.inl b) => fun g =>
      if g ∈ H then TwistedDualExtensionMatrix δ W y g *ᵥ Sum.elim (vb b) 0 - Sum.elim (vb b) 0 else 0
  | Sum.inr (Sum.inr c) => yc c

theorem eig_add {k : ℕ} {x y : B} (hx : R.Eig k x) (hy : R.Eig k y) : R.Eig k (x + y) := by
  unfold SemistablePeriodData.Eig at *; rw [map_add, hx, hy, smul_add]

theorem inl_coordinate_eq_zero_of_combination_eq_zero (y : Fin s → Γ p → ι → E) {Ka Kb Kc : Type} [Fintype Ka] [Fintype Kb] [Fintype Kc]
    (Fa : Ka → Γ p → Fin s → E) (vb : Kb → ι → E) (yc : Kc → Γ p → ι ⊕ Fin s → E)
    (c : Ka ⊕ (Kb ⊕ Kc) → ℚ_[p]) (hc : ∑ k, c k • threePartCocycleFamily δ W y H Fa vb yc k = 0) {g : Γ p} (hg : g ∈ H) (i : ι) :
    cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ ∑ b, c (Sum.inr (Sum.inl b)) • vb b) i -
      (∑ b, c (Sum.inr (Sum.inl b)) • vb b) i + ∑ k, c (Sum.inr (Sum.inr k)) • yc k g (Sum.inl i) = 0 := by
  have h0 := congrFun (congrFun hc g) (Sum.inl i)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
  have e2 : ∀ b, threePartCocycleFamily δ W y H Fa vb yc (Sum.inr (Sum.inl b)) g (Sum.inl i) =
      cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ vb b) i - vb b i := fun b => by
    simp only [threePartCocycleFamily, if_pos hg, Pi.sub_apply, U_inl, Sum.elim_inl]
  simp only [threePartCocycleFamily, Sum.elim_inl, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add] at h0
  simp only [threePartCocycleFamily] at e2
  rw [← h0, Finset.sum_congr rfl fun b _ => congrArg _ (e2 b)]
  congr 1
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]

theorem inl_part_add_smul_t_eq_zero (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (hks : ∀ σ, ks σ ≤ 1)
    (hk : ∑ᶠ σ, ks σ < R.e) (y : Fin s → Γ p → ι → E) {Kc : Type} [Fintype Kc]
    (x : Kc → ι ⊕ Fin s → B) (yc : Kc → Γ p → ι ⊕ Fin s → E) (hx1 : ∀ k j, R.Eig R.e (x k j))
    (hx3 : ∀ k, ∀ g ∈ H, ∀ j, R.ac (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g (x k) j - x k j = yc k g j • R.t)
    (d : Kc → E) (vbar : ι → E)
    (hA : ∀ g ∈ H, ∀ i, cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ vbar) i - vbar i +
      ∑ k, d k * yc k g (Sum.inl i) = 0) (i : ι) :
    (∑ k, d k • x k) (Sum.inl i) + vbar i • R.t = 0 := by
  let x' : ι → B := fun i => (∑ k, d k • x k) (Sum.inl i) + vbar i • R.t
  have hx' : ∀ i, R.Eig R.e (x' i) := fun i => eig_add R
    (by simp only [Finset.sum_apply, Pi.smul_apply]; exact eig_sum R _ _ fun k => eig_smul R (hx1 k _) _)
    (eig_smul R hR.t_φ _)
  have hinv : ∀ g ∈ H, R.ac (dualMatrixRep₃ (twistAux₂ δ W)) g x' = x' := by
    intro g hg
    have e1 : x' = (fun i => (∑ k, d k • x k) (Sum.inl i)) + fun i => vbar i • R.t := rfl
    rw [e1, ac_add, action_smul_t_eq_cyclotomic_mul_smul_t R _ g hR]
    funext i
    simp only [Pi.add_apply]
    rw [← ac_inl R y g _ i]
    have h1 : R.ac (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g (∑ k, d k • x k) - ∑ k, d k • x k =
        ∑ k, d k • (R.ac (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g (x k) - x k) := by
      rw [ac_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [ac_smul, smul_sub]
    have h1' := congrFun h1 (Sum.inl i)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hx3 _ g hg, smul_smul] at h1'
    rw [← Finset.sum_smul] at h1'
    have h3 : ∑ k, d k * yc k g (Sum.inl i) = vbar i - cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ vbar) i := by
      linear_combination hA g hg i
    rw [h3, sub_eq_iff_eq_add'] at h1'
    rw [h1', sub_smul]
    simp only [Finset.sum_apply, Pi.smul_apply]
    abel
  exact congrFun (eq_zero_of_eigen_of_dual_twist_invariant R hR hB hS hks hk x' hx' hinv) i

end
end CocycleFamilyConstruction
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CocycleFamilyIndependence
open PadicHodge NormedDualRepresentation CocycleSubspace ComplementaryEigenElement TwistInvariantsVanish CyclotomicTrivialSetting ActionAdditivity CocycleFamilyConstruction
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E}
  {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E} {s : ℕ}

theorem threePartCocycleFamily_linearIndependent (hR : R.Ok) (hB : PeriodDataBasicProperties R) (hS : CocycleCountSetting R H W ks τ δ) (hks : ∀ σ, ks σ ≤ 1)
    (hk : ∑ᶠ σ, ks σ < R.e) (y : Fin s → Γ p → ι → E) {Ka Kb Kc : Type} [Fintype Ka] [Fintype Kb]
    [Fintype Kc] (Fa : Ka → Γ p → Fin s → E) (hFa : LinearIndependent ℚ_[p] Fa)
    (vb : Kb → ι → E) (hvb : LinearIndependent ℚ_[p] vb)
    (x : Kc → ι ⊕ Fin s → B) (yc : Kc → Γ p → ι ⊕ Fin s → E) (X : Kc → ι ⊕ Fin s → DDr E)
    (hx1 : ∀ k j, R.Eig R.e (x k j)) (hx2 : ∀ k j, R.ι R.t ∣ R.ι (x k j) - X k j)
    (hx3 : ∀ k, ∀ g ∈ H, ∀ j, R.ac (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) g (x k) j - x k j = yc k g j • R.t)
    (hX : ∀ d : Kc → ℚ_[p], (∀ i, R.ι R.t ∣ ∑ k, algebraMap ℚ_[p] E (d k) • X k (Sum.inl i)) → d = 0) :
    LinearIndependent ℚ_[p] (threePartCocycleFamily δ W y H Fa vb yc) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cb : Kb → ℚ_[p] := fun b => c (Sum.inr (Sum.inl b))
  let cc : Kc → ℚ_[p] := fun k => c (Sum.inr (Sum.inr k))
  let d : Kc → E := fun k => algebraMap ℚ_[p] E (cc k)
  let vbar : ι → E := ∑ b, cb b • vb b
  have hA : ∀ g ∈ H, ∀ i, cyclotomicCharacterCoeffField E g * (dualMatrixRep₃ (twistAux₂ δ W) g *ᵥ vbar) i - vbar i +
      ∑ k, d k * yc k g (Sum.inl i) = 0 := by
    intro g hg i
    have := inl_coordinate_eq_zero_of_combination_eq_zero (δ := δ) (W := W) (H := H) y Fa vb yc c hc hg i
    have e : ∑ k, d k * yc k g (Sum.inl i) = ∑ k, c (Sum.inr (Sum.inr k)) • yc k g (Sum.inl i) :=
      Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm
    rw [e]; exact this
  have hC := inl_part_add_smul_t_eq_zero R hR hB hS hks hk y x yc hx1 hx3 d vbar hA
  have hcc : cc = 0 := hX cc fun i => by
    have h1 : R.ι R.t ∣ R.ι ((∑ k, d k • x k) (Sum.inl i)) := by
      rw [eq_neg_of_add_eq_zero_left (hC i), map_neg, map_smul, dvd_neg, Algebra.smul_def]
      exact dvd_mul_left _ _
    have h2 : R.ι R.t ∣ R.ι ((∑ k, d k • x k) (Sum.inl i)) - ∑ k, d k • X k (Sum.inl i) := by
      rw [Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun k _ => by
        rw [Pi.smul_apply, map_smul, ← smul_sub, Algebra.smul_def]; exact (hx2 k _).mul_left _
    have := dvd_sub h1 h2
    rwa [sub_sub_cancel] at this
  have hcc' : ∀ k, c (Sum.inr (Sum.inr k)) = 0 := fun k => congrFun hcc k
  have hxs : (∑ k, d k • x k) = 0 := by
    simp only [d, cc, hcc', map_zero, zero_smul, Finset.sum_const_zero]
  have hv : vbar = 0 := funext fun i => by
    have h := hC i
    rw [hxs, Pi.zero_apply, zero_add, Algebra.smul_def] at h
    have h' := (mem_nonZeroDivisors_iff.1 (hB.nzd _ _ hB.fst).2).2 _ h
    have := periodRing_nontrivial₂ R hR hB
    exact (algebraMap E B).injective (h'.trans (map_zero _).symm)
  have hcb : ∀ b, c (Sum.inr (Sum.inl b)) = 0 := Fintype.linearIndependent_iff.1 hvb cb hv
  have hca : ∀ a, c (Sum.inl a) = 0 := by
    have h0 : ∑ a, c (Sum.inl a) • Fa a = 0 := by
      funext g l
      have := congrFun (congrFun hc g) (Sum.inr l)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hcb, hcc', zero_smul,
        Finset.sum_const_zero, add_zero] at this
      simpa [threePartCocycleFamily] using this
    exact Fintype.linearIndependent_iff.1 hFa _ h0
  rintro (a | b | k)
  · exact hca a
  · exact hcb b
  · exact hcc' k

end
end CocycleFamilyIndependence
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace FixedFieldIndependent
open PadicHodge NormedDualRepresentation BoundedScaling CyclotomicTrivialSetting
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
  {W : Γ p → Matrix ι ι E} {δ : Γ p → E} {s : ℕ}

theorem isContinuousCocycleOn_sum_elim_zero {y : Fin s → Γ p → ι → E} {Fa : Γ p → Fin s → E}
    (hF : IsContinuousCocycleOn H (twistAux₂ (cyclotomicCharacterCoeffField E) fun _ => (1 : Matrix (Fin s) (Fin s) E)) Fa) :
    IsContinuousCocycleOn H (TwistedDualExtensionMatrix δ W y) (fun g => Sum.elim (0 : ι → E) (Fa g)) := by
  refine ⟨fun g hg => by simp [hF.1 g hg], fun a ha b hb => ?_, ?_⟩
  · show Sum.elim (0 : ι → E) (Fa (a * b)) = Sum.elim (0 : ι → E) (Fa a) + TwistedDualExtensionMatrix δ W y a *ᵥ Sum.elim (0 : ι → E) (Fa b)
    rw [U_inr, hF.2.1 a ha b hb]
    ext (i | l) <;> simp [twistAux₂, Matrix.smul_mulVec]
  · intro ε hε
    obtain ⟨U, o, h⟩ := hF.2.2 ε hε
    refine ⟨U, o, fun g hg hU j => ?_⟩
    rcases j with i | l
    · simp [hε.le]
    · simpa using h g hg hU l

theorem isContinuousCocycleOn_coboundary {M : Γ p → Matrix (ι ⊕ Fin s) (ι ⊕ Fin s) E} (hU : IsContinuousRepOn H M) (w : ι ⊕ Fin s → E) :
    IsContinuousCocycleOn H M (fun g => if g ∈ H then M g *ᵥ w - w else 0) := by
  refine ⟨fun g hg => if_neg hg, fun a ha b hb => ?_, ?_⟩
  · simp only [if_pos (H.mul_mem ha hb), if_pos ha, if_pos hb, hU.mul a ha b hb, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub]
    abel
  · intro ε hε
    obtain ⟨U, o, h⟩ := Ct_mulVec_of_entries (M := fun g => M g - 1) hU.ct w ε hε
    refine ⟨U, o, fun g hg hUg j => ?_⟩
    have e : M g *ᵥ w - w = (M g - 1) *ᵥ w := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [if_pos hg, e]
    exact h g hg hUg j

theorem exists_linearIndependent_fixedField_index (hop : IsOpen (H : Set (Γ p))) :
    ∃ (r : ℕ) (bK : Fin r → Qp p), r = H.index ∧ (∀ m, ∀ g ∈ H, g (bK m) = bK m) ∧
      LinearIndependent ℚ_[p] bK := by
  let K := IntermediateField.fixedField H
  have h1 : Module.finrank ℚ_[p] K = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    have := InfiniteGalois.fixingSubgroup_fixedField
      (⟨H, Subgroup.isClosed_of_isOpen H hop⟩ : ClosedSubgroup (Γ p))
    exact congrArg Subgroup.index this
  have hfin : Finite (Γ p ⧸ H) := Subgroup.quotient_finite_of_isOpen H hop
  have h2 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : FiniteDimensional ℚ_[p] K := Module.finite_of_finrank_pos (by omega)
  let bK := Module.finBasis ℚ_[p] K
  refine ⟨_, fun m => (bK m : Qp p), h1, fun m g hg => (IntermediateField.mem_fixedField_iff _ _).1 (bK m).2 g hg,
    ?_⟩
  exact bK.linearIndependent.map' (K.val.toLinearMap.restrictScalars ℚ_[p])
    (LinearMap.ker_eq_bot.2 K.val.injective)

end
end FixedFieldIndependent
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace InvariantBasisVectors
open PadicHodge CocycleSubspace ExtendedRowMatrix
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : Sg E → ℕ} {r : ℕ}

theorem deRhamTensor_sum_apply₂ {α : Type} (s : Finset α) (f : α → DDr E) (σ : Sg E) : (∑ k ∈ s, f k) σ = ∑ k ∈ s, f k σ :=
  Finset.sum_apply σ s f

theorem deRhamTensor_smul_apply (c : E) (x : DDr E) (σ : Sg E) : (c • x) σ = G.fD p (σ c) * x σ := by
  rw [Algebra.smul_def]; rfl

def fixedFieldBasisVector (bK : Fin r → Qp p) (k : {σ : Sg E // ks σ = 0} × ι × Fin r) : ι → DDr E :=
  fun j σ => if k.2.1 = j then (if (k.1 : Sg E) = σ then G.fD p (bK k.2.2) else 0) else 0

theorem fixedFieldBasisVector_apply (bK : Fin r → Qp p) (k : {σ : Sg E // ks σ = 0} × ι × Fin r) (j : ι) (σ : Sg E) :
    fixedFieldBasisVector bK k j σ = if k.2.1 = j then (if (k.1 : Sg E) = σ then G.fD p (bK k.2.2) else 0) else 0 := rfl

theorem fixedFieldBasisVector_invariant {H : Subgroup (Γ p)} {bK : Fin r → Qp p} (hbK : ∀ m, ∀ g ∈ H, g (bK m) = bK m)
    (k : {σ : Sg E // ks σ = 0} × ι × Fin r) : ∀ g ∈ H, ∀ j, componentwiseGaloisAction E g (fixedFieldBasisVector bK k j) = fixedFieldBasisVector bK k j := by
  intro g hg j
  funext σ
  rw [componentwiseGaloisAction_apply]
  simp only [fixedFieldBasisVector]
  split_ifs
  · rw [G.galois_algClosureToBdRPlus, hbK _ g hg]
  · exact map_zero _
  · exact map_zero _

theorem sum_smul_fixedFieldBasisVector_apply [Fintype (Sg E)] (bK : Fin r → Qp p) (d : {σ : Sg E // ks σ = 0} × ι × Fin r → ℚ_[p]) (j : ι) {σ0 : Sg E}
    (h0 : ks σ0 = 0) :
    (∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) j σ0 = G.fD p (∑ m, d (⟨σ0, h0⟩, j, m) • bK m) := by
  rw [Finset.sum_apply, deRhamTensor_sum_apply₂]
  have e : ∀ k, ((algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) j) σ0 =
      G.fD p (algebraMap ℚ_[p] (Qp p) (d k)) * fixedFieldBasisVector bK k j σ0 := fun k => by
    rw [Pi.smul_apply, deRhamTensor_smul_apply, AlgHom.commutes]
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [fixedFieldBasisVector_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨σ0, h0⟩ : {σ : Sg E // ks σ = 0})]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [if_true, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Algebra.smul_def, map_mul]
    · intro j' _ hj; simp [hj]
    · simp
  · intro σ' _ hσ
    have : (σ' : Sg E) ≠ σ0 := fun h => hσ (Subtype.ext h)
    simp [this]
  · simp

end
end InvariantBasisVectors
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CoefficientVanishingOfDivisibility
open PadicHodge CocycleSubspace ComplementaryEigenElement ExtendedRowMatrix InvariantBasisVectors
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E}
  {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E} {r : ℕ}

theorem detect [Fintype (Sg E)] (hR : R.Ok) (hS : CocycleCountSetting R H W ks τ δ) (u : GL ι B) (bK : Fin r → Qp p)
    (hbKi : LinearIndependent ℚ_[p] bK) {s : ℕ} (b : Fin s → ι → DDr E)
    (d : {σ : Sg E // ks σ = 0} × ι × Fin r → ℚ_[p])
    (h : ∀ i, R.ι R.t ∣ ∑ k, algebraMap ℚ_[p] E (d k) • (fixedFieldBasisVector bK k ᵥ* BlockColumnMatrix R u τ b) (Sum.inl i)) : d = 0 := by
  have e1 : ∀ i, ∑ k, algebraMap ℚ_[p] E (d k) • (fixedFieldBasisVector bK k ᵥ* BlockColumnMatrix R u τ b) (Sum.inl i) =
      R.ι τ * ((∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) ᵥ* mappedInverseMatrix R u) i := by
    intro i
    simp only [BlockColumnMatrix, Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    simp only [Algebra.smul_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  funext k
  obtain ⟨⟨σ0, h0⟩, j, m⟩ := k
  have hu1 : IsUnit (R.ι τ σ0) := by
    have := hS.fs.div σ0
    rw [h0, pow_zero] at this
    exact associated_one_iff_isUnit.1 this
  have hx1 : ∀ i, G.xiBdRPlus p ∣ ((∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) ᵥ* mappedInverseMatrix R u) i σ0 := by
    intro i
    obtain ⟨c, hc⟩ := h i
    rw [e1] at hc
    have hc' : R.ι τ σ0 * ((∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) ᵥ* mappedInverseMatrix R u) i σ0 =
        R.ι R.t σ0 * c σ0 := by
      rw [← deRhamTensor_mul_apply₂, ← deRhamTensor_mul_apply₂, hc]
    have : G.xiBdRPlus p ∣ R.ι τ σ0 * ((∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) ᵥ* mappedInverseMatrix R u) i σ0 := by
      rw [hc']; exact ((hR.t_ι σ0).symm.dvd).mul_right _
    exact hu1.dvd_mul_left.1 this
  have hG1 : mappedInverseMatrix R u * u.val.map R.ι = 1 := by
    rw [mappedInverseMatrix, ← matrix_map_mul_algHom₂, u.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hx2 : G.xiBdRPlus p ∣ (∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) j σ0 := by
    have e2 : (∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) =
        ((∑ k, algebraMap ℚ_[p] E (d k) • fixedFieldBasisVector bK k) ᵥ* mappedInverseMatrix R u) ᵥ* u.val.map R.ι := by
      rw [Matrix.vecMul_vecMul, hG1, Matrix.vecMul_one]
    rw [e2]
    simp only [Matrix.vecMul, dotProduct]
    rw [deRhamTensor_sum_apply₂]
    exact Finset.dvd_sum fun i _ => by rw [deRhamTensor_mul_apply₂]; exact (hx1 i).mul_right _
  rw [sum_smul_fixedFieldBasisVector_apply bK d j h0, ← G.thetaBdR_eq_zero_iff_xi_dvd, G.thetaBdR_algClosureToBdRPlus] at hx2
  have ha : (∑ m', d (⟨σ0, h0⟩, j, m') • bK m') = 0 := by
    have h' := congrArg norm hx2
    rw [PadicComplex.norm_extends, norm_zero] at h'
    exact norm_eq_zero.1 h'
  exact Fintype.linearIndependent_iff.1 hbKi _ ha m

end
end CoefficientVanishingOfDivisibility
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace UpperBoundArithmetic
open PadicHodge NormedDualRepresentation CocycleSubspace BasisModCoboundaries ComplementaryEigenElement ExtendedRowMatrix EigenLiftInvariant CyclotomicTrivialSetting CocycleFamilyConstruction CocycleFamilyIndependence FixedFieldIndependent InvariantBasisVectors CoefficientVanishingOfDivisibility
noncomputable section
set_option linter.unusedSectionVars false

theorem arith (e s r w k : ℕ) (hk : k ≤ e)
    (h : e * s + r * s * e + e * s + w * e + (e - k) * (w * r) ≤ e * ((w + s) * (r + 1) + 0)) :
    e * s ≤ r * w * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at h
  nlinarith [h]

variable {p : ℕ} [Fact p.Prime]

theorem card_zero {E : PadicCoeffField p} [Fintype (Sg E)] {e : ℕ} (hfin : Finite (Sg E))
    (hcard : Nat.card (Sg E) = e) (ks : Sg E → ℕ) (hks : ∀ σ, ks σ ≤ 1) :
    Fintype.card {σ : Sg E // ks σ = 0} + ∑ᶠ σ, ks σ = e := by
  have h := (ComplementaryEigenElement.finsum_one_sub_add_finsum_eq_card hfin hcard ks hks).1
  rw [finsum_eq_sum_of_fintype] at h
  rw [Fintype.card_subtype, Finset.card_filter]
  rwa [Finset.sum_congr rfl fun σ _ => show (if ks σ = 0 then 1 else 0) = 1 - ks σ by
    have := hks σ; split_ifs <;> omega]


theorem core (he : EulerCharacteristicInequality p) (hl : CocycleLowerBound p) {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
    (hR : R.Ok) (hB : PeriodDataBasicProperties R) {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E} (hS : CocycleCountSetting R H W ks τ δ)
    (hks : ∀ σ, ks σ ≤ 1) (hk : ∑ᶠ σ, ks σ < R.e) {s : ℕ} (y : Fin s → Γ p → ι → E)
    (hy : ∀ l, InY R H W τ δ (y l)) (hsm : ∀ l, ∀ g ∈ H, ∀ i, ‖(y l g i : Qp p)‖ ≤ ‖(p : Qp p)‖)
    (hind : ∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y l g = twistAux₂ δ W g *ᵥ v - v) → c = 0) :
    R.e * s ≤ H.index * Fintype.card ι * ∑ᶠ σ, ks σ := by
  have := hR.fd
  let _ : Fintype (Sg E) := Fintype.ofFinite _
  have hU := twistedDualExtensionMatrix_isContinuousRepOn R hB hS hy
  have hUs := twistedDualExtensionMatrix_isSmall R hS hsm
  have hdI := dInv_bot R hR hB hS hind
  obtain ⟨Ka, hKa, Fa, hFa, hFaY, hcA⟩ :=
    hl E B R hR (Fin s) H (fun _ => 1) (fun _ => 1) R.t (cyclotomicCharacterCoeffField E) (setting_trivial_cyclotomic R hR hB hS s)
  let bE := Module.finBasis ℚ_[p] E
  let vb := Pi.basis fun _ : ι => bE
  obtain ⟨r, bK, hr, hbK, hbKi⟩ := exists_linearIndependent_fixedField_index hS.rp.op
  choose b hb using fun l => (hy l).2
  obtain ⟨u, hu⟩ := hS.triv
  have hρ := extensionRep_twist_isContinuousRepOn R hS hy
  let X : {σ : Sg E // ks σ = 0} × ι × Fin r → ι ⊕ Fin s → DDr E := fun k => fixedFieldBasisVector bK k ᵥ* BlockColumnMatrix R u τ b
  choose x yc hx1 hx2 hyc hx3 using fun k => lift R hR hB hS.le (dualMatrixRep₃ (extensionRep (twistAux₂ δ W) y)) (isContinuousRepOn_dualMatrixRep hρ) (X k)
    (X_inv R hR hS.le hS.del u hu y b hb hρ (fixedFieldBasisVector bK k) (fixedFieldBasisVector_invariant hbK k))
  have hI := threePartCocycleFamily_linearIndependent R hR hB hS hks hk y Fa hFa vb vb.linearIndependent x yc X hx1 hx2 hx3
    (fun d hd => detect R hR hS u bK hbKi b d hd)
  have hZ : ∀ k, IsContinuousCocycleOn H (TwistedDualExtensionMatrix δ W y) (threePartCocycleFamily δ W y H Fa vb yc k) := by
    rintro (a | b' | k)
    · exact isContinuousCocycleOn_sum_elim_zero (hFaY a).1.1
    · exact isContinuousCocycleOn_coboundary hU _
    · exact (hyc k).1
  have hEC := he E (ι ⊕ Fin s) H (TwistedDualExtensionMatrix δ W y) hU hUs _ _ hZ hI
  have h1 : Nat.card {σ : Sg E // 0 < 1} = R.e := by
    rw [← hB.card]; exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Nat.one_pos)
  have h2 : Module.finrank E (rInv H fun _ => (1 : Matrix (Fin s) (Fin s) E)) = s := by
    have : rInv H (fun _ => (1 : Matrix (Fin s) (Fin s) E)) = ⊤ := by
      rw [eq_top_iff]; intro a _ g _; exact Matrix.one_mulVec a
    rw [this, finrank_top, Module.finrank_fin_fun]
  have h4 := card_zero hB.fin hB.card ks hks
  rw [hdI, finrank_bot, hR.rank] at hEC
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hEC
  rw [hcA, if_pos (fun _ => rfl), h1, h2, Fintype.card_fin] at hEC
  have h5 : Fintype.card {σ : Sg E // ks σ = 0} = R.e - ∑ᶠ σ, ks σ := by omega
  rw [h5, ← hr] at hEC
  have := arith R.e s r (Fintype.card ι) (∑ᶠ σ, ks σ) hk.le (by linarith [hEC])
  rw [← hr]; linarith

end
end UpperBoundArithmetic

theorem slopeBelowOneUpperBound_of (p : ℕ) [Fact p.Prime] (hb : Bas p) (he : EulerCharacteristicInequality p) (hl : CocycleLowerBound p) : SlopeBelowOneUpperBound p := by
  intro E B _ _ R hR ι _ _ H W ks τ δ hS hks hk κ _ y hli hy
  have hB := hb E B R hR
  have := hR.fd
  obtain ⟨s, y', hy', hsm, hind, hcard⟩ := BasisModCoboundaries.pick R hS.le (CyclotomicTrivialSetting.cocycleCountSetting_twist_isSmall R hS) y hli hy
  have hc := UpperBoundArithmetic.core he hl R hR hB hS hks hk y' hy' hsm hind
  rw [hR.rank, Nat.mul_add] at hcard
  omega

end PhiModuleTheory.X
end
