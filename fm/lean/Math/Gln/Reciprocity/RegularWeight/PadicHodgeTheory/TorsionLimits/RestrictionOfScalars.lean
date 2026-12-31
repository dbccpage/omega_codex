import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.DeepLevelAction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
section
open scoped TensorProduct Matrix
open PadicHodge BreuilKisin.LimitsOfData EichlerShimuraIwahori.KilledTateTwist EichlerShimuraIwahori.KilledConjugatePeriodRing EichlerShimuraIwahori.DeterminantNonvanishingKilling
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ScalarRestrictionFrobeniusRelation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def autExtendingEmbedding {K : PadicCoeffField p} (τ : K →ₐ[ℚ_[p]] Qp p) : Qp p ≃ₐ[ℚ_[p]] Qp p :=
  AlgEquiv.ofBijective (τ.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _)

theorem ext_coe {K : PadicCoeffField p} (τ : K →ₐ[ℚ_[p]] Qp p) (x : K) : autExtendingEmbedding τ (x : Qp p) = τ x :=
  AlgHom.liftNormal_commutes τ (Qp p) x

theorem algEquiv_apply_algebraMap_padicInt (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (z : ℤ_[p]) : s (algebraMap ℤ_[p] (Qp p) z) = algebraMap ℤ_[p] (Qp p) z := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes]

theorem qM_map_mul_rM_map {K : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE K)) (s : Qp p ≃ₐ[ℚ_[p]] Qp p)
    (a : Matrix (Fin n) (Fin n) (OE K)) :
    (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s * (rM e a).map (algebraMap ℤ_[p] (Qp p)) =
      a.map (fun y => s (y : Qp p)) * (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s := by
  have h := congrArg (fun M => M.map s) (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.qM_mul_restrictScalarsMatrix₂ e a)
  simp only [Matrix.map_mul] at h
  rw [Matrix.map_map, Matrix.map_map] at h
  convert h using 2
  ext i j; simp [algEquiv_apply_algebraMap_padicInt]
  rfl

theorem cmap_map_mulVec_comm (f : Bcris p →ₐ[ℤ_[p]] Bcris p) {a : ℕ} (M : Matrix (Fin n) (Fin a) (Qp p)) (v : Fin a → BQ p) :
    (fun l => coeffTensorMap (Qp p) f ((M.map (algebraMap _ (BQ p)) *ᵥ v) l)) = M.map (algebraMap _ (BQ p)) *ᵥ fun l => coeffTensorMap (Qp p) f (v l) := by
  funext l; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes]

theorem phi_mulVec (k : ℕ) {a : ℕ} (M : Matrix (Fin n) (Fin a) (Qp p)) (v : Fin a → BQ p) :
    phi k (M.map (algebraMap _ (BQ p)) *ᵥ v) = M.map (algebraMap _ (BQ p)) *ᵥ phi k v := by
  funext l
  simp only [phi, Matrix.mulVec, dotProduct, Matrix.map_apply, ← bcrisComponentPow_eq_frobenius_apply, map_sum, map_mul, AlgHom.commutes]

theorem row_eq {K : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE K)) (s : Qp p ≃ₐ[ℚ_[p]] Qp p)
    (w : Fin (n * d) → BQ p) (i : Fin n) :
    (((FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s).map (algebraMap _ (BQ p)) *ᵥ w) i =
      ∑ k, algebraMap (Qp p) (BQ p) (s (e k : Qp p)) * w (finProdFinEquiv (i, k)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [bb_finProdFinEquiv_eq_single, Pi.single_eq_same]
  · intro b _ hb; rw [bb_finProdFinEquiv_eq_single, Pi.single_eq_of_ne (Ne.symm hb)]; simp
  · simp

theorem qM_mulVec_mem_dsp_conjugateLocalRep {K : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE K)) (s : Qp p ≃ₐ[ℚ_[p]] Qp p)
    {H : Subgroup (Γ p)} {σ' : Γ p → GL (Fin n) (OE K)} {σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]}
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) {x : Fin (n * d) → BQ p} (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H (PerfectRingCohomology.toQ σ₀)) :
    (((FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s).map (algebraMap _ (BQ p)) *ᵥ x) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H (conjugateLocalRep s (toL σ')) := by
  intro g hg
  have hxg := hx g hg
  set Q := (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s
  show (conjugateLocalRep s (toL σ') g).val.map _ *ᵥ (fun l => coeffTensorMap _ (σB g) ((Q.map _ *ᵥ x) l)) = Q.map _ *ᵥ x
  rw [cmap_map_mulVec_comm, Matrix.mulVec_mulVec, ← Matrix.map_mul]
  have e1 : (conjugateLocalRep s (toL σ') g).val * Q = Q * (rM e (σ' g).val).map (algebraMap ℤ_[p] (Qp p)) := by
    rw [qM_map_mul_rM_map, conjugateLocalRep_val]; rfl
  rw [e1, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← h0]
  congr 1

theorem smul_one_map {K : PadicCoeffField p} (s : Qp p ≃ₐ[ℚ_[p]] Qp p) (b : OE K) :
    (b • (1 : Matrix (Fin n) (Fin n) (OE K))).map (fun y => s (y : Qp p)) = s (b : Qp p) • (1 : Matrix (Fin n) (Fin n) (Qp p)) := by
  ext i l
  by_cases h : i = l <;> simp [h]

theorem killed_restrictScalars {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE K))
    {H : Subgroup (Γ p)} {σ' : Γ p → GL (Fin n) (OE K)} {σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]}
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) {f E : ℕ} (b : ℕ → OE K)
    (hk : EichlerShimuraIwahori.ScalarFrobeniusSumKills H (toL σ') f E fun j => (b j : Qp p)) :
    EichlerShimuraIwahori.MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ σ₀) f E fun j =>
      (rM e (b j • (1 : Matrix (Fin n) (Fin n) (OE K)))).map (algebraMap ℤ_[p] (Qp p)) := by
  intro x hx
  set w := ∑ j ∈ Finset.range E, ((rM e (b j • (1 : Matrix (Fin n) (Fin n) (OE K)))).map
    (algebraMap ℤ_[p] (Qp p))).map (algebraMap (Qp p) (BQ p)) *ᵥ phi (f * j) x with hw
  have key : ∀ τ : K →ₐ[ℚ_[p]] Qp p, ((FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map (autExtendingEmbedding τ)).map (algebraMap _ (BQ p)) *ᵥ w = 0 := by
    intro τ
    set s := autExtendingEmbedding τ
    set Q := (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.basisExpansionMatrix n e).map s
    have hy := kilC_conjR s hk _ (qM_mulVec_mem_dsp_conjugateLocalRep e s h0 hx)
    rw [hw, Matrix.mulVec_sum, ← hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, qM_map_mul_rM_map, smul_one_map, Matrix.smul_mul, Matrix.one_mul, phi_mulVec]
    have e3 : (s (b j : Qp p) • Q).map (algebraMap (Qp p) (BQ p)) =
        algebraMap (Qp p) (BQ p) (s (b j : Qp p)) • Q.map (algebraMap (Qp p) (BQ p)) := by
      ext i l; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [e3, Matrix.smul_mulVec, algebraMap_smul]
  funext c
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective c
  have := kill e (B := BQ p) (fun k => w (finProdFinEquiv (i, k))) fun τ => by
    have h := congrFun (key τ) i
    rw [row_eq] at h
    refine (Finset.sum_congr rfl fun k _ => ?_).trans h
    rw [← ext_coe τ (evE e k)]; rfl
  exact congrFun this k

end EichlerShimuraIwahori.ScalarRestrictionFrobeniusRelation
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.RestrictedScalarMatrix
variable {p : ℕ} [Fact p.Prime]

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)

theorem restrictScalarsMatrix_one₄ : rM e (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  rw [rM, Matrix.toLin'_one]
  exact LinearMap.toMatrix_id (bb n e)

def restrictScalarsMulMatrix (n : ℕ) (c : A) : Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] := rM e (c • (1 : Matrix (Fin n) (Fin n) A))

theorem rMs_mul (c c' : A) : restrictScalarsMulMatrix e n (c * c') = restrictScalarsMulMatrix e n c * restrictScalarsMulMatrix e n c' := by
  rw [restrictScalarsMulMatrix, restrictScalarsMulMatrix, restrictScalarsMulMatrix, ← restrictScalarsMatrix_mul₂, smul_mul_smul_comm, Matrix.one_mul]

theorem rMs_one : restrictScalarsMulMatrix e n (1 : A) = 1 := by rw [restrictScalarsMulMatrix, one_smul, restrictScalarsMatrix_one₄]

theorem rMs_comm (c : A) (M : Matrix (Fin n) (Fin n) A) : rM e M * restrictScalarsMulMatrix e n c = restrictScalarsMulMatrix e n c * rM e M := by
  rw [restrictScalarsMulMatrix, ← restrictScalarsMatrix_mul₂, ← restrictScalarsMatrix_mul₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

def monomialValue (c : ℕ → A) (z : ℕ →₀ ℕ) : A := z.prod fun e k => c e ^ k

theorem mon_zero (c : ℕ → A) : monomialValue c 0 = 1 := by simp [monomialValue]

theorem mon_add (c : ℕ → A) (z : ℕ →₀ ℕ) (e : ℕ) : monomialValue c (z + Finsupp.single e 1) = c e * monomialValue c z := by
  rw [monomialValue, monomialValue, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), mul_comm]
  congr 1
  simp [Finsupp.prod_single_index]

theorem mon_map {B : Type} [CommRing B] (φ : A →+* B) (c : ℕ → A) (z : ℕ →₀ ℕ) :
    φ (monomialValue c z) = monomialValue (fun e => φ (c e)) z := by
  simp [monomialValue, Finsupp.prod, map_prod, map_pow]

theorem rMs_mulVec (c : A) (y : Fin (n * d) → ℤ_[p]) :
    restrictScalarsMulMatrix e n c *ᵥ y = (bb n e).equivFun (c • (bb n e).equivFun.symm y) := by
  rw [restrictScalarsMulMatrix, FramedDeformation.CrystallineBox.NormDivisibilityMatrices.restrictScalarsMatrix_mulVec₂, Matrix.smul_mulVec, Matrix.one_mulVec]

end
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d s : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
open FramedDeformation.CrystallineBox.NormDivisibilityMatrices FramedDeformation.CrystallineBox.AdmissiblePushforward

theorem sum_U' (w : Fin s → Fin n → A) (c' : ℕ → A) (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) :
    (c.sum fun z y => (restrictScalarsMulMatrix e n (monomialValue c' z.2) * (σ₀ z.1).val) *ᵥ (CoordinateMatrix₂ e w *ᵥ y)) =
      (bb n e).equivFun (c.sum fun z y => monomialValue c' z.2 • ((σ' z.1).val *ᵥ ∑ i, y i • w i)) := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [← Matrix.mulVec_mulVec, h0, restrictScalarsMatrix_mulVec₂, coordinateMatrix_mulVec₂, LinearEquiv.symm_apply_apply, rMs_mulVec,
    LinearEquiv.symm_apply_apply]

theorem sum_R' (c' : ℕ → A) (σ' : Γ p → GL (Fin n) A) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (h0 : ∀ g, (σ₀ g).val = rM e (σ' g).val) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin (n * d) → ℤ_[p])) :
    (c.sum fun z y => (restrictScalarsMulMatrix e n (monomialValue c' z.2) * (σ₀ z.1).val) *ᵥ y) =
      (bb n e).equivFun (c.sum fun z y => monomialValue c' z.2 • ((σ' z.1).val *ᵥ ∑ i, y i • bb n e i)) := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [← Matrix.mulVec_mulVec, h0, restrictScalarsMatrix_mulVec₂, rMs_mulVec, LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
end

theorem sum_coe' {K : PadicCoeffField p} {n s : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} {σ' : Γ p → GL (Fin n) (OE K)}
    (he : ∀ g ∈ H, toL σ' g = σ g) (w : Fin s → Fin n → OE K) (u : Fin s → Fin n → Qp p)
    (hw : ∀ i a, ((w i a : OE K) : Qp p) = u i a) (c' : ℕ → OE K) (b : ℕ → Qp p) (hb : ∀ e, ((c' e : OE K) : Qp p) = b e)
    (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (hc : ∀ z ∈ c.support, z.1 ∈ H) :
    (c.sum fun z y => (z.2.prod fun e k => b e ^ k) • (σ z.1).val *ᵥ ∑ i, y i • u i) =
      fun a => (((c.sum fun z y => monomialValue c' z.2 • ((σ' z.1).val *ᵥ ∑ i, y i • w i)) a : OE K) : Qp p) := by
  funext a
  simp only [Finsupp.sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun z hz => by rw [← he z.1 (hc z hz)]]
  have hm : ∀ z : ℕ →₀ ℕ, ((monomialValue c' z : OE K) : Qp p) = z.prod fun e k => b e ^ k := fun z => by
    rw [show ((monomialValue c' z : OE K) : Qp p) = (OE K).val.toRingHom (monomialValue c' z) from rfl, mon_map]
    simp [monomialValue, hb]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Algebra.smul_def, ← hw, FramedDeformation.CrystallineBox.NormDivisibilityMatrices.toL_val_apply₂, hm,
    Finset.mul_sum, mul_assoc]

end EichlerShimuraIwahori.RestrictedScalarMatrix
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.NormDivisibilityMatrices EichlerShimuraIwahori.RestrictedScalarMatrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.KilledCongruence
variable {p : ℕ} [Fact p.Prime]

theorem kilC_congr_rep_coeff {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {f E : ℕ} {a a' : ℕ → Qp p}
    (h : ∀ g ∈ H, ρ' g = ρ g) (ha : ∀ e, a' e = a e) (hk : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ' f E a' := by
  intro x hx
  have hx' : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ := fun g hg => by rw [← h g hg]; exact hx g hg
  rw [show a' = a from funext ha]
  exact hk x hx'

theorem side' (hmax : EichlerShimuraIwahori.Max p) {n s h f E : ℕ} {H : Subgroup (Γ p)} {σ : LRep p n} (u : Fin s → Fin n → Qp p)
    (b : ℕ → Qp p) (hc : PerfectRingCohomology.IsCrystallineWithWeights H σ (Set.Icc 0 h)) (hi : IsIntegralRepOn H σ) (hu : ∀ i a, ‖u i a‖ ≤ 1) (hb : ∀ e, ‖b e‖ ≤ 1)
    (hb0 : ∀ e, E ≤ e → b e = 0) (hk : EichlerShimuraIwahori.ScalarFrobeniusSumKills H σ f E b) (hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) :
    ∃ (K : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] K) (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE K))
      (σ' : Γ p → GL (Fin n) (OE K)) (w : Fin s → Fin n → OE K) (bK : ℕ → OE K) (σ₀ : Γ p → GL (Fin (n * d)) ℤ_[p]),
      (∀ g ∈ H, toL σ' g = σ g) ∧ (∀ i a, ((w i a : OE K) : Qp p) = u i a) ∧ (∀ j, ((bK j : OE K) : Qp p) = b j) ∧
      (∀ g, (σ₀ g).val = rM e (σ' g).val) ∧ BreuilKisin.Hom H σ₀ ∧ IsCrystallineWithBasis H σ₀ h ∧
      EichlerShimuraIwahori.IntegralFrobeniusSumKills H σ₀ f E (fun j => restrictScalarsMulMatrix e n (bK j)) := by
  classical
  have hr : IsRepL H σ := hc.1.1
  set S : Set (Qp p) := Set.range (fun z : Fin s × Fin n => u z.1 z.2) ∪ Set.range (fun j : Fin E => b j) with hS
  have : Finite S := (Set.finite_range _ |>.union (Set.finite_range _)).to_subtype
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨K, σ', hK, fdK, he⟩ := (PadicHodge.trans p).fld n H σ hr hi _ fd0
  have := fdK
  have ff : FF p (OE K) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨σ₀, h0, hadm, -⟩ := res e (BreuilKisin.ops p) ((BreuilKisin.fn p) _ ff).1 σ' H h
  have hw : ∀ i a, u i a ∈ OE K := fun i a =>
    ⟨hK (IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, a), rfl⟩)), hu i a⟩
  let bK : ℕ → OE K := fun j => if hj : j < E then
    ⟨b j, hK (IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨j, hj⟩, rfl⟩)), hb j⟩ else 0
  have hbK : ∀ j, ((bK j : OE K) : Qp p) = b j := fun j => by
    by_cases hj : j < E
    · simp [bK, hj]
    · simp [bK, hj, hb0 j (not_lt.1 hj)]
  have hr' : IsRepL H (toL σ') := PerfectRingCohomology.PhiModuleAlgebra.rep_congr hr fun g hg => by rw [he g hg]
  have cw' : PerfectRingCohomology.IsCrystallineWithWeights H (toL σ') (Set.Icc 0 h) := PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := 1) (l := 1) (Matrix.one_mul 1)
    (fun g hg => by rw [he g hg, Matrix.mul_one, Matrix.one_mul]) hc
  have adm : IsCrystallineWithBasis H σ₀ h := hadm (((BreuilKisin.int' p) K n h H σ' fdK hr').2 ⟨cw'.1, fun γ i hi => cw'.2 γ i hi⟩)
  have hkK : EichlerShimuraIwahori.ScalarFrobeniusSumKills H (toL σ') f E fun j => ((bK j : OE K) : Qp p) := kilC_congr_rep_coeff he hbK hk
  have kt := ScalarRestrictionFrobeniusRelation.killed_restrictScalars e h0 bK hkK
  refine ⟨K, fdK, d, e, σ', fun i a => ⟨u i a, hw i a⟩, bK, σ₀, he, fun i a => rfl, hbK, h0,
    hom0 e h0 (hom_of hr he), adm, ?_⟩
  exact ((hmax (n * d) H σ₀ f E (fun j => restrictScalarsMulMatrix e n (bK j)) hr.1 hrd).1 h adm kt)

end EichlerShimuraIwahori.KilledCongruence
end
end
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.NormDivisibilityMatrices FramedDeformation.CrystallineBox.AdmissiblePushforward EichlerShimuraIwahori.RestrictedScalarMatrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CrystallineKilledRestrictScalars
variable {p : ℕ} [Fact p.Prime]

theorem crys_toQ {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {N d h : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N}
    {ρ' : Γ p → GL (Fin N) (OE E)} (hρ : IsRepL H ρ) (he : ∀ g ∈ H, toL ρ' g = ρ g)
    (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (ρ₀ : Γ p → GL (Fin (N * d)) ℤ_[p])
    (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (hom : BreuilKisin.Hom H ρ₀) (adm : IsCrystallineWithBasis H ρ₀ h) :
    Crys H (PerfectRingCohomology.toQ ρ₀) := by
  set x := Algebra.ofId ℤ_[p] (OE E)
  have hv : ∀ g, (toL (psh x.toRingHom ρ₀) g).val = (rM e (ρ' g).val).map (algebraMap ℤ_[p] (Qp p)) :=
    fun g => by ext i j; rw [toL_val_apply₂, ← h0]; rfl
  have hr : IsRepL H (toL (psh x.toRingHom ρ₀)) := by
    refine ⟨hρ.1, fun a ha b hb => ?_, ?_⟩
    · simp only [toL, psh, hom a ha b hb, map_mul]
    · intro g0 hg0
      rw [show (fun g => (toL (psh x.toRingHom ρ₀) g).val) =
        fun g => (rM e (ρ' g).val).map (algebraMap ℤ_[p] (Qp p)) from funext hv]
      refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (FramedDeformation.CrystallineBox.NormDivisibilityMatrices.norm_p_lt (p := p))
      filter_upwards [nhdsWithin_le_nhds (eventually_restrictScalarsMatrix_sub_pow_dvd hρ he e hg0 k)] with y hy
      obtain ⟨z, hz⟩ := hy.2 i j
      rw [dist_eq_norm, Matrix.map_apply, Matrix.map_apply, norm_sub_rev, ← map_sub, norm_algebraMap_padicInt₄,
        ← Matrix.sub_apply, hz, norm_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one) ?_
      rwa [norm_pow, ← norm_algebraMap_padicInt₄, map_natCast]
  obtain ⟨c1, c2⟩ := ((BreuilKisin.int' p) E (N * d) h H _ inferInstance hr).1 (admissible_map_algHom adm x)
  have eq : toL (psh x.toRingHom ρ₀) = PerfectRingCohomology.toQ ρ₀ := funext fun g => Units.ext (by ext i j; rfl)
  rw [← eq]; exact c1

theorem kilC_of_kilT_restrictScalars (h4 : EichlerShimuraIwahori.SubQ p) (h5 : EichlerShimuraIwahori.Laws p) {E : PadicCoeffField p} {N d f Ec : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N}
    {ρ' : Γ p → GL (Fin N) (OE E)} (he : ∀ g ∈ H, toL ρ' g = ρ g) (e : Module.Basis (Fin d) ℤ_[p] (OE E))
    (ρ₀ : Γ p → GL (Fin (N * d)) ℤ_[p]) (h0 : ∀ g, (ρ₀ g).val = rM e (ρ' g).val) (aK : ℕ → OE E) (a : ℕ → Qp p)
    (haK : ∀ j, ((aK j : OE E) : Qp p) = a j) (hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hcr : Crys H (PerfectRingCohomology.toQ ρ₀))
    (hk : EichlerShimuraIwahori.MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ₀) f Ec fun j => (restrictScalarsMulMatrix e N (aK j)).map (algebraMap ℤ_[p] (Qp p))) :
    EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f Ec a := by
  let π : (⊤ : Submodule (Qp p) (Fin (N * d) → Qp p)) →ₗ[Qp p] (Fin N → Qp p) :=
    (basisExpansionMatrix N e).mulVecLin ∘ₗ (⊤ : Submodule (Qp p) (Fin (N * d) → Qp p)).subtype
  have hπ : ∀ x, π x = basisExpansionMatrix N e *ᵥ (x : Fin (N * d) → Qp p) := fun x => rfl
  have hsurj : Function.Surjective π := fun y => ⟨⟨(uM e N).map (algebraMap ℤ_[p] (Qp p)) *ᵥ y, trivial⟩, by
    rw [hπ, Matrix.mulVec_mulVec, qM_mul_uM_eq_one₂, Matrix.one_mulVec]⟩
  refine (h5.scal N H ρ f Ec a).2 (h4 (N * d) N H (PerfectRingCohomology.toQ ρ₀) ρ f Ec _ (fun j => Matrix.scalar (Fin N) (a j)) ⊤ π hrd
    hsurj (fun g hg x => ⟨trivial, ?_⟩) (fun j hj x => ⟨trivial, ?_⟩) hcr hk)
  · rw [hπ, hπ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have : (PerfectRingCohomology.toQ ρ₀ g).val = (rM e (ρ' g).val).map (algebraMap ℤ_[p] (Qp p)) := by rw [← h0]; rfl
    rw [this, qM_mul_restrictScalarsMatrix₂, ← he g hg]; rfl
  · rw [hπ, hπ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, restrictScalarsMulMatrix, qM_mul_restrictScalarsMatrix₂]
    congr 1
    congr 1
    ext i l
    by_cases hil : i = l <;> simp [hil, Matrix.scalar_apply, Matrix.diagonal, haK]

end EichlerShimuraIwahori.CrystallineKilledRestrictScalars
end
end
section
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.BlockDiagonalSum
variable {p : ℕ} [Fact p.Prime]
variable {J : Type} [Fintype J] {n : J → ℕ} {s : ℕ}

def blockDiagonalSum₂ (I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p]) (R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p])
    (M : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]) : Matrix (Fin s) (Fin s) ℤ_[p] := ∑ j, I j * M j * R j

variable {I : ∀ j, Matrix (Fin s) (Fin (n j)) ℤ_[p]} {R : ∀ j, Matrix (Fin (n j)) (Fin s) ℤ_[p]}

theorem proj_mul_blockDiagonalSum (h3 : ∀ j, R j * I j = 1) (h4 : ∀ i j, i ≠ j → R i * I j = 0) (M : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℤ_[p])
    (i : J) : R i * blockDiagonalSum₂ I R M = M i * R i := by
  unfold blockDiagonalSum₂
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  · intro j _ hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4 i j (Ne.symm hj), Matrix.zero_mul, Matrix.zero_mul]
  · simp

theorem blockDiagonalSum_mul (h3 : ∀ j, R j * I j = 1) (h4 : ∀ i j, i ≠ j → R i * I j = 0)
    (M M' : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]) :
    blockDiagonalSum₂ I R M * blockDiagonalSum₂ I R M' = blockDiagonalSum₂ I R fun j => M j * M' j := by
  show (∑ i, I i * M i * R i) * blockDiagonalSum₂ I R M' = ∑ i, I i * (M i * M' i) * R i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, proj_mul_blockDiagonalSum h3 h4, ← Matrix.mul_assoc, Matrix.mul_assoc (I i)]

theorem blockDiagonalSum_one (h5 : ∑ j, I j * R j = 1) : blockDiagonalSum₂ I R (fun _ => 1) = 1 := by
  unfold blockDiagonalSum₂; simp only [Matrix.mul_one]; exact h5

theorem blockDiagonalSum_mul_comm (h3 : ∀ j, R j * I j = 1) (h4 : ∀ i j, i ≠ j → R i * I j = 0)
    {M M' : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]} (h : ∀ j, M j * M' j = M' j * M j) :
    blockDiagonalSum₂ I R M * blockDiagonalSum₂ I R M' = blockDiagonalSum₂ I R M' * blockDiagonalSum₂ I R M := by
  rw [blockDiagonalSum_mul h3 h4, blockDiagonalSum_mul h3 h4]; exact congrArg _ (funext h)

end EichlerShimuraIwahori.BlockDiagonalSum
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.KilledQuotientExtension
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees FramedDeformation.CrystallineBox.MatrixDivisibilityLattice FramedDeformation.CrystallineBox.DivisibilityFamily EichlerShimuraIwahori.IntegralKilledSum EichlerShimuraIwahori.BlockDiagonalSum
variable {p : ℕ} [Fact p.Prime]

theorem quoE {N h m f E : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin N) ℤ_[p]} {A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]}
    (Am : (ℕ →₀ ℕ) → Matrix (Fin N) (Fin N) ℤ_[p]) {J : Type} [Fintype J] {n : J → ℕ}
    {σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]} {T : ∀ j, ℕ → Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]}
    (Tm : ∀ j, (ℕ →₀ ℕ) → Matrix (Fin (n j)) (Fin (n j)) ℤ_[p]) {U : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]}
    {D : Set (Γ p)} (hρ : BreuilKisin.Hom H ρ) (hσ : ∀ j, BreuilKisin.Hom H (σ j) ∧ IsCrystallineWithBasis H (σ j) h ∧ EichlerShimuraIwahori.IntegralFrobeniusSumKills H (σ j) f E (T j))
    (hA0 : Am 0 = 1) (hA1 : ∀ g ∈ H, ∀ z, (ρ g).val * Am z = Am z * (ρ g).val)
    (hA2 : ∀ e < E, ∀ z, A e * Am z = Am (z + Finsupp.single e 1))
    (hT0 : ∀ j, Tm j 0 = 1) (hT1 : ∀ j, ∀ g ∈ H, ∀ z, (σ j g).val * Tm j z = Tm j z * (σ j g).val)
    (hT2 : ∀ j, ∀ e < E, ∀ z, T j e * Tm j z = Tm j (z + Finsupp.single e 1)) (hD : D ⊆ H)
    (hden : ∀ g ∈ H, ∀ M : ℕ, ∃ x ∈ D, DvdMatrix ((p : ℤ_[p]) ^ M) ((ρ g).val - (ρ x).val) ∧
      ∀ j, DvdMatrix ((p : ℤ_[p]) ^ M) ((σ j g).val - (σ j x).val))
    (hrel : ∀ c : Γ p × (ℕ →₀ ℕ) →₀ (Fin N → ℤ_[p]), (∀ z ∈ c.support, z.1 ∈ D) →
      (∀ j, (c.sum fun z x => (Tm j z.2 * (σ j z.1).val) *ᵥ (U j *ᵥ x)) = 0) →
      ∀ i, (p : ℤ_[p]) ^ m ∣ (c.sum fun z x => (Am z.2 * (ρ z.1).val) *ᵥ x) i) :
    EichlerShimuraIwahori.IsAdmissibleLatticeQuotient p H ρ f E A h m := by
  classical
  obtain ⟨s, τ, I, R, hadm, h1, h2, h3, h4, h5⟩ := (FramedDeformation.CrystallineBox.admissibleLatticeSum_holds p) J n h H σ fun j => (hσ j).2.1
  have hτ : ∀ g, (τ g).val = blockDiagonalSum₂ I R fun j => (σ j g).val := fun g => by
    calc (τ g).val = (τ g).val * ∑ j, I j * R j := by rw [h5, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, h1]
  have hom : BreuilKisin.Hom H τ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hτ, hτ, hτ, blockDiagonalSum_mul h3 h4]
    exact congrArg _ (funext fun j => by rw [(hσ j).1 x hx y hy, Units.val_mul]))
  set Tmτ : (ℕ →₀ ℕ) → Matrix (Fin s) (Fin s) ℤ_[p] := fun z => blockDiagonalSum₂ I R fun j => Tm j z with hTmτ
  set Tτ : ℕ → Matrix (Fin s) (Fin s) ℤ_[p] := fun e => blockDiagonalSum₂ I R fun j => T j e with hTτ
  have cT1 : ∀ g ∈ H, ∀ z, (τ g).val * Tmτ z = Tmτ z * (τ g).val := fun g hg z => by
    rw [hτ, hTmτ]; exact blockDiagonalSum_mul_comm h3 h4 fun j => hT1 j g hg z
  have cT2 : ∀ e < E, ∀ z, Tτ e * Tmτ z = Tmτ (z + Finsupp.single e 1) := fun e he z => by
    rw [hTτ, hTmτ]; simp only; rw [blockDiagonalSum_mul h3 h4]; exact congrArg _ (funext fun j => hT2 j e he z)
  have cT0 : Tmτ 0 = 1 := by rw [hTmτ]; simp only [hT0]; exact blockDiagonalSum_one h5
  let U' : Matrix (Fin s) (Fin N) ℤ_[p] := ∑ j, I j * U j
  have hEU : ∀ j, R j * U' = U j := fun j => by
    simp only [U']
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
    · intro i _ hi
      rw [← Matrix.mul_assoc, h4 j i hi.symm, Matrix.zero_mul]
    · simp
  let F := Finsupp.supported (Fin N → ℤ_[p]) ℤ_[p] {z : Γ p × (ℕ →₀ ℕ) | z.1 ∈ D}
  let Φ := fam fun z : Γ p × (ℕ →₀ ℕ) => Tmτ z.2 * (τ z.1).val * U'
  let Ψ := fam fun z : Γ p × (ℕ →₀ ℕ) => Am z.2 * (ρ z.1).val
  obtain ⟨M, hM⟩ := artin_rees_principal (F.map Φ) (p : ℤ_[p]) m
  have hAR : ∀ c ∈ F, ∀ w, Φ c = (p : ℤ_[p]) ^ M • w → ∃ c' ∈ F, Φ c = (p : ℤ_[p]) ^ m • Φ c' := by
    intro c hc w e
    obtain ⟨a', ⟨c', hc', rfl⟩, e2⟩ := hM _ (Submodule.mem_map_of_mem hc) w e
    exact ⟨c', hc', e2⟩
  have hrelF : ∀ c ∈ F, Φ c = 0 → ∃ v, Ψ c = (p : ℤ_[p]) ^ m • v := by
    intro c hc e
    have hs : ∀ z ∈ c.support, z.1 ∈ D := fun z hz => (Finsupp.mem_supported _ _).1 hc hz
    have := hrel c hs fun j => by
      have e2 : R j *ᵥ Φ c = 0 := by rw [e, Matrix.mulVec_zero]
      simp only [Φ] at e2
      rw [mul_fam, show (fun z : Γ p × (ℕ →₀ ℕ) => R j * (Tmτ z.2 * (τ z.1).val * U')) =
          fun z => Tm j z.2 * ((σ j z.1).val * U j) from funext fun z => by
        simp only [hTmτ, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R j), proj_mul_blockDiagonalSum h3 h4, Matrix.mul_assoc, ← Matrix.mul_assoc (R j), h2,
          Matrix.mul_assoc, hEU], fam_apply] at e2
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      exact e2
    choose v hv using this
    exact ⟨v, funext hv⟩
  let Λ := Lam F Φ Ψ ((p : ℤ_[p]) ^ M) ((p : ℤ_[p]) ^ m)
  have hnear : ∀ g ∈ H, ∀ z x, ((Tmτ z * (τ g).val) *ᵥ (U' *ᵥ x), (Am z * (ρ g).val) *ᵥ x) ∈ Λ := by
    intro g hg z x
    obtain ⟨e, he, d1, d2⟩ := hden g hg (max M m)
    have d3 : DvdMatrix ((p : ℤ_[p]) ^ (max M m)) ((τ g).val - (τ e).val) := by
      rw [hτ, hτ]; unfold blockDiagonalSum₂; rw [← Finset.sum_sub_distrib]
      refine DvdMatrix.sum fun j _ => ?_
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact ((d2 j).mul_l _).mul_r _
    obtain ⟨Z1, z1⟩ := (matrix_pow_dvd_of_le d3 (le_max_left _ _)).ex
    obtain ⟨Z2, z2⟩ := (matrix_pow_dvd_of_le d1 (le_max_right _ _)).ex
    have hF : Finsupp.single (e, z) x ∈ F := Finsupp.single_mem_supported _ _ he
    have t1 : (τ g).val = (τ e).val + (p : ℤ_[p]) ^ M • Z1 := by rw [← z1]; abel
    have t2 : (ρ g).val = (ρ e).val + (p : ℤ_[p]) ^ m • Z2 := by rw [← z2]; abel
    have e1 : ((Tmτ z * (τ g).val) *ᵥ (U' *ᵥ x), (Am z * (ρ g).val) *ᵥ x) =
        (Φ (Finsupp.single (e, z) x), Ψ (Finsupp.single (e, z) x)) +
        ((p : ℤ_[p]) ^ M • ((Tmτ z * Z1) *ᵥ (U' *ᵥ x)), 0) + (0, (p : ℤ_[p]) ^ m • ((Am z * Z2) *ᵥ x)) := by
      simp only [Φ, Ψ, fam_single]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]
        simp only [t1, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      · simp only [Prod.snd_add, zero_add, add_zero]
        simp only [t2, Matrix.mul_add, Matrix.add_mulVec, Matrix.mul_smul, Matrix.smul_mulVec]
    rw [e1]
    exact Submodule.add_mem _ (Submodule.add_mem _ (gen_mem hF) (left_mem _)) (right_mem _)
  have hst : ∀ g ∈ H, ∀ z ∈ Λ, ((τ g).val *ᵥ z.1, (ρ g).val *ᵥ z.2) ∈ Λ := by
    intro g hg z hz
    refine lam_stable (τ g).val.mulVecLin (ρ g).val.mulVecLin (fun c hc => ?_) hz
    refine sup_ind (((τ g).val.mulVecLin.prodMap (ρ g).val.mulVecLin).comp (Φ.prod Ψ)) Λ _
      (fun w hw x => ?_) hc
    have hw' : w.1 ∈ H := hD hw
    have := hnear (g * w.1) (H.mul_mem hg hw') w.2 x
    rw [hom g hg w.1 hw', hρ g hg w.1 hw', Units.val_mul, Units.val_mul] at this
    have e3 : Tmτ w.2 * ((τ g).val * (τ w.1).val) = (τ g).val * (Tmτ w.2 * (τ w.1).val) := by
      rw [← Matrix.mul_assoc, ← cT1 g hg w.2, Matrix.mul_assoc]
    have e4 : Am w.2 * ((ρ g).val * (ρ w.1).val) = (ρ g).val * (Am w.2 * (ρ w.1).val) := by
      rw [← Matrix.mul_assoc, ← hA1 g hg w.2, Matrix.mul_assoc]
    rw [e3, e4, Matrix.mulVec_mulVec, Matrix.mul_assoc (τ g).val] at this
    show ((τ g).val *ᵥ Φ (Finsupp.single w x), (ρ g).val *ᵥ Ψ (Finsupp.single w x)) ∈ Λ
    rw [show Φ (Finsupp.single w x) = (Tmτ w.2 * (τ w.1).val * U') *ᵥ x from fam_single _ _ _,
      show Ψ (Finsupp.single w x) = (Am w.2 * (ρ w.1).val) *ᵥ x from fam_single _ _ _,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact this
  have hstT : ∀ e < E, ∀ z ∈ Λ, (Tτ e *ᵥ z.1, A e *ᵥ z.2) ∈ Λ := by
    intro e he z hz
    refine lam_stable (Tτ e).mulVecLin (A e).mulVecLin (fun c hc => ?_) hz
    refine sup_ind (((Tτ e).mulVecLin.prodMap (A e).mulVecLin).comp (Φ.prod Ψ)) Λ _
      (fun w hw x => ?_) hc
    have hF : Finsupp.single (w.1, w.2 + Finsupp.single e 1) x ∈ F := Finsupp.single_mem_supported _ _ hw
    have := gen_mem (Φ := Φ) (Ψ := Ψ) (a := (p : ℤ_[p]) ^ M) (b := (p : ℤ_[p]) ^ m) hF
    rw [show Φ (Finsupp.single (w.1, w.2 + Finsupp.single e 1) x) =
        (Tmτ (w.2 + Finsupp.single e 1) * (τ w.1).val * U') *ᵥ x from fam_single _ _ _,
      show Ψ (Finsupp.single (w.1, w.2 + Finsupp.single e 1) x) =
        (Am (w.2 + Finsupp.single e 1) * (ρ w.1).val) *ᵥ x from fam_single _ _ _, ← cT2 e he, ← hA2 e he] at this
    show (Tτ e *ᵥ Φ (Finsupp.single w x), A e *ᵥ Ψ (Finsupp.single w x)) ∈ Λ
    rw [show Φ (Finsupp.single w x) = (Tmτ w.2 * (τ w.1).val * U') *ᵥ x from fam_single _ _ _,
      show Ψ (Finsupp.single w x) = (Am w.2 * (ρ w.1).val) *ᵥ x from fam_single _ _ _,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have hone : ∀ x, (U' *ᵥ x, x) ∈ Λ := fun x => by
    have := hnear 1 H.one_mem 0 x
    rwa [hom_one hom, hom_one hρ, Units.val_one, Units.val_one, cT0, hA0, Matrix.one_mul, Matrix.one_mul,
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  let L : Submodule ℤ_[p] (Fin s → ℤ_[p]) := Λ.map (LinearMap.fst ℤ_[p] _ _)
  have memL : ∀ x, x ∈ L ↔ ∃ y, (x, y) ∈ Λ := fun x => by
    constructor
    · rintro ⟨⟨x', y⟩, hz, rfl⟩
      exact ⟨y, hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
  obtain ⟨X, Y, σ', adm, hc, hXY, hYX, hL⟩ := (FramedDeformation.CrystallineBox.subLat_holds p) s h M H τ L hadm
    (fun x => (memL _).2 ⟨0, left_mem x⟩)
    (fun g hg x hx => by
      obtain ⟨y, hy⟩ := (memL x).1 hx
      refine ⟨(memL _).2 ⟨(ρ g).val *ᵥ y, hst g hg _ hy⟩, (memL _).2 ⟨(ρ g⁻¹).val *ᵥ y, ?_⟩⟩
      rw [← hom_inv hom hg]
      exact hst g⁻¹ (H.inv_mem hg) _ hy)
  have hT' : ∀ e, ∃ T' : Matrix (Fin s) (Fin s) ℤ_[p], e < E → Tτ e * X = X * T' := fun e => by
    by_cases he : e < E
    · obtain ⟨T', hT'⟩ := stab hL (Tτ e) fun x hx => by
        obtain ⟨y, hy⟩ := (memL x).1 hx
        exact (memL _).2 ⟨A e *ᵥ y, hstT e he _ hy⟩
      exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' he⟩
  choose T' hT' using hT'
  obtain ⟨G, hG⟩ := exists_G (Λ := Λ) (X := X) fun a => (memL _).1 ((hL _).2 ⟨a, rfl⟩)
  obtain ⟨Z, hZ⟩ := cols X (fun j i => U' i j) fun j => by
    obtain ⟨a, ha⟩ := (hL _).1 ((memL _).2 ⟨_, hone (Pi.single j 1)⟩)
    exact ⟨a, by rw [← ha]; ext i; simp⟩
  have eZ : U' = X * Z := by ext i j; rw [hZ]
  have hz : ∀ y, (0, y) ∈ Λ → ∃ v, y = (p : ℤ_[p]) ^ m • v := fun y hy => lam_zero hrelF hAR hy
  have kz : EichlerShimuraIwahori.IntegralFrobeniusSumKills H σ' f E T' :=
    integralFrobeniusSumKills_of_intertwining (fun g hg => hc g hg) hYX (fun e he => hT' e he) (kilZ_sum_of_intertwiners (I := I) h2 fun j => (hσ j).2.2)
  exact ⟨s, σ', T', G, Z, adm, kz, fun g hg i j => dvd_intertwine_sub_of_stable hz hG (hc g hg) (hst g hg) i j,
    fun e he i j => dvd_intertwine_sub_of_stable hz hG (hT' e he) (hstT e he) i j, fun i j => dvd_mul_sub_one_of_mem_lattice hz hG hone eZ i j⟩

end EichlerShimuraIwahori.KilledQuotientExtension
end
end
section
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.NormDivisibilityMatrices FramedDeformation.CrystallineBox.AdmissiblePushforward EichlerShimuraIwahori.RestrictedScalarMatrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IntegralKilledBaseCase
variable {p : ℕ} [Fact p.Prime]

def TorsionLimitHypothesisNonnegWeights (N h f E : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p N) (a : ℕ → Qp p) : Prop :=
  ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i l, ‖x i l‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p)
      (b : J → ℕ → Qp p) (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧
      (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc 0 (h : ℤ)) ∧ IsIntegralRepOn H (σ j) ∧ (∀ i l, ‖u j i l‖ ≤ 1) ∧ (∀ e, ‖b j e‖ ≤ 1) ∧
        EichlerShimuraIwahori.ScalarFrobeniusSumKills H (σ j) f E (b j) ∧ ∀ e, E ≤ e → b j e = 0) ∧
      ∀ c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p]), (∀ z ∈ c.support, z.1 ∈ D) →
        (∀ j, (c.sum fun z y => (z.2.prod fun e k => b j e ^ k) • (σ j z.1).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ l, ‖(c.sum fun z y => (z.2.prod fun e k => a e ^ k) • (ρ z.1).val *ᵥ ∑ i, y i • x i) l‖ ≤
          ‖(p : Qp p)‖ ^ m

theorem case0 (h0 : EichlerShimuraIwahori.TorsionLimitKeepsRelation p) (hmax : EichlerShimuraIwahori.Max p) (h4 : EichlerShimuraIwahori.SubQ p) (h5 : EichlerShimuraIwahori.Laws p) {N h f E : ℕ}
    {H : Subgroup (Γ p)} {ρ : LRep p N} {a : ℕ → Qp p} (hρ : IsRepL H ρ) (hi : IsIntegralRepOn H ρ) (hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (ha : ∀ e, ‖a e‖ ≤ 1) (ha0 : ∀ e, E ≤ e → a e = 0) (hcw : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 (h : ℤ)))
    (hy : TorsionLimitHypothesisNonnegWeights N h f E H ρ a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a := by
  classical
  set S : Set (Qp p) := Set.range (fun j : Fin E => a j) with hS
  have : Finite S := (Set.finite_range _).to_subtype
  have fd0 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨K, ρ', hK, fdK, he⟩ := (PadicHodge.trans p).fld N H ρ hρ hi _ fd0
  have := fdK
  let aK : ℕ → OE K := fun j => if hj : j < E then
    ⟨a j, hK (IntermediateField.subset_adjoin _ _ ⟨⟨j, hj⟩, rfl⟩), ha j⟩ else 0
  have haK : ∀ j, ((aK j : OE K) : Qp p) = a j := fun j => by
    by_cases hj : j < E
    · simp [aK, hj]
    · simp [aK, hj, ha0 j (not_lt.1 hj)]
  have ff : FF p (OE K) := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra ff
  obtain ⟨ρ₀, h0', hadm, -⟩ := res e (BreuilKisin.ops p) ((BreuilKisin.fn p) _ ff).1 ρ' H h
  have hr' : IsRepL H (toL ρ') := PerfectRingCohomology.PhiModuleAlgebra.rep_congr hρ fun g hg => by rw [he g hg]
  have cw' : PerfectRingCohomology.IsCrystallineWithWeights H (toL ρ') (Set.Icc 0 (h : ℤ)) := PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := 1) (l := 1) (Matrix.one_mul 1)
    (fun g hg => by rw [he g hg, Matrix.mul_one, Matrix.one_mul]) hcw
  have adm : IsCrystallineWithBasis H ρ₀ h := hadm (((BreuilKisin.int' p) K N h H ρ' fdK hr').2 ⟨cw'.1, fun γ i hi => cw'.2 γ i hi⟩)
  have hom : BreuilKisin.Hom H ρ₀ := hom0 e h0' (hom_of hρ he)
  have hcr := CrystallineKilledRestrictScalars.crys_toQ hρ he e ρ₀ h0' hom adm
  refine CrystallineKilledRestrictScalars.kilC_of_kilT_restrictScalars h4 h5 he e ρ₀ h0' aK a haK hrd hcr ?_
  refine h0 (N * d) h f E H ρ₀ (fun j => restrictScalarsMulMatrix e N (aK j)) hρ.1 hrd fun m => ?_
  obtain ⟨J, fJ, n, σ, u, b, D, hDH, hcl, hσ, hrel⟩ :=
    hy m (N * d) (fun i l => ((bb N e i l : OE K) : Qp p)) fun i l => (bb N e i l).2.2
  choose K' fd' d' e' σ' w bK σ₀ hs using fun j => KilledCongruence.side' hmax (u j) (b j) (hσ j).1 (hσ j).2.1
    (hσ j).2.2.1 (hσ j).2.2.2.1 (hσ j).2.2.2.2.2 (hσ j).2.2.2.2.1 hrd
  refine KilledQuotientExtension.quoE (fun z => restrictScalarsMulMatrix e N (monomialValue aK z)) (fun j z => restrictScalarsMulMatrix (e' j) (n j) (monomialValue (bK j) z))
    (U := fun j => CoordinateMatrix₂ (e' j) (w j)) (D := D) hom
    (fun j => ⟨(hs j).2.2.2.2.1, (hs j).2.2.2.2.2.1, (hs j).2.2.2.2.2.2⟩) ?_ ?_ ?_ ?_ ?_ ?_ hDH ?_ ?_
  · rw [mon_zero, rMs_one]
  · intro g hg z; rw [h0']; exact rMs_comm e _ _
  · intro j hj z; rw [← rMs_mul, mon_add]
  · intro j; rw [mon_zero, rMs_one]
  · intro j g hg z; rw [(hs j).2.2.2.1]; exact rMs_comm _ _ _
  · intro j j' hj z; rw [← rMs_mul, mon_add]
  · intro g hg M
    have evE := (eventually_restrictScalarsMatrix_sub_pow_dvd hρ he e hg M).and
      (Filter.eventually_all.2 fun j => eventually_restrictScalarsMatrix_sub_pow_dvd (hσ j).1.1.1 (hs j).1 (e' j) hg M)
    obtain ⟨x, hxD, h1, h2⟩ := ((mem_closure_iff_frequently.1 (hcl hg)).and_eventually evE).exists
    refine ⟨x, hxD, ?_, fun j => ?_⟩
    · rw [h0', h0']; exact h1.2
    · rw [(hs j).2.2.2.1, (hs j).2.2.2.1]; exact (h2 j).2
  · intro c hc hj i
    have hcH : ∀ z ∈ c.support, z.1 ∈ H := fun z hz => hDH (hc z hz)
    have hsig : ∀ j, (c.sum fun z y => (z.2.prod fun e k => b j e ^ k) • (σ j z.1).val *ᵥ ∑ i, y i • u j i) = 0 :=
      fun j => by
        have := hj j
        rw [sum_U' (e' j) (w j) (bK j) (σ' j) (σ₀ j) (hs j).2.2.2.1 c] at this
        rw [sum_coe' (hs j).1 (w j) (u j) (hs j).2.1 (bK j) (b j) (hs j).2.2.1 c hcH,
          (LinearEquiv.map_eq_zero_iff _).1 this]
        funext a; simp
    have hb := hrel c hc hsig
    have eq := sum_coe' he (fun i => bb N e i) (fun i l => ((bb N e i l : OE K) : Qp p)) (fun i l => rfl) aK a haK c hcH
    rw [eq] at hb
    choose z hz using fun l => dvd_of_norm _ m (hb l)
    rw [sum_R' e aK ρ' ρ₀ h0' c]
    have : (c.sum fun z y => monomialValue aK z.2 • ((ρ' z.1).val *ᵥ ∑ i, y i • bb N e i)) = ((p : ℤ_[p]) ^ m) • (fun l => z l) :=
      funext fun l => by rw [Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast, ← hz l]
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

end EichlerShimuraIwahori.IntegralKilledBaseCase
end
end
section
open scoped Matrix
open PadicHodge FramedDeformation.CrystallineBox.TorsionLiuTwist
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.KilledRangeScaling
variable {p : ℕ} [Fact p.Prime]

def scal (E : ℕ) (t : ℕ → ℕ) (β : ℕ → Qp p) : ℕ → Qp p := fun e => if e < E then (p : Qp p) ^ t e * β e else 0

def indP (E : ℕ) (t : ℕ → ℕ) (k : ℕ →₀ ℕ) : ℤ_[p] :=
  if k.support ⊆ Finset.range E then k.prod fun e j => (p : ℤ_[p]) ^ (t e * j) else 0

theorem mon_scale (E : ℕ) (t : ℕ → ℕ) (β : ℕ → Qp p) (k : ℕ →₀ ℕ) :
    (k.prod fun e j => scal E t β e ^ j) = algebraMap ℤ_[p] (Qp p) (indP E t k) * k.prod fun e j => β e ^ j := by
  unfold indP
  split_ifs with hk
  · rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    rw [scal, if_pos (Finset.mem_range.1 (hk he)), mul_pow, ← pow_mul, map_pow, map_natCast]
  · rw [map_zero, zero_mul]
    obtain ⟨e, he, he'⟩ := Finset.not_subset.1 hk
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero he ?_
    rw [scal, if_neg (fun h => he' (Finset.mem_range.2 h)), zero_pow (Finsupp.mem_support_iff.1 he)]

def cyclotomicPowerCoeff (E : ℕ) (t : ℕ → ℕ) (c : ℤ) (z : Γ p × (ℕ →₀ ℕ)) : ℤ_[p] :=
  ((cyclotomicCharacter (Qp p) p z.1.toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) * indP E t z.2

def scaledCoefficients {s : ℕ} (E : ℕ) (t : ℕ → ℕ) (c : ℤ) (f : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) :
    Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p]) :=
  Finsupp.onFinset f.support (fun z => cyclotomicPowerCoeff E t c z • f z)
    fun z hz => Finsupp.mem_support_iff.2 fun h0 => hz (by rw [h0, smul_zero])

theorem sum_mulVec_eq_sum_twist_mulVec {n s : ℕ} (E : ℕ) (t : ℕ → ℕ) (c : ℤ) (β : ℕ → Qp p) (σ : LRep p n) (u : Fin s → Fin n → Qp p)
    (f : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) :
    ((scaledCoefficients E t c f).sum fun z y => (z.2.prod fun e k => β e ^ k) • (σ z.1).val *ᵥ ∑ i, y i • u i) =
      f.sum fun z y => (z.2.prod fun e k => scal E t β e ^ k) • (FramedDeformation.CrystallineBox.TorsionLiuTwist.twL c σ z.1).val *ᵥ ∑ i, y i • u i := by
  rw [scaledCoefficients, Finsupp.onFinset_sum _ (fun z => by simp)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun z _ => ?_
  have hw : ∑ i, (cyclotomicPowerCoeff E t c z • f z) i • u i = algebraMap ℤ_[p] (Qp p) (cyclotomicPowerCoeff E t c z) • ∑ i, f z i • u i := by
    rw [algebraMap_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  beta_reduce
  rw [hw, FramedDeformation.CrystallineBox.TorsionLiuTwist.cyclotomicTwist_val₂, mon_scale, FramedDeformation.CrystallineBox.TorsionLiuTwist.eps_alg, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, smul_smul]
  congr 1
  simp only [cyclotomicPowerCoeff, map_mul]
  ring

theorem kilC_congr_of_lt {n f E : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {a a' : ℕ → Qp p} (h : ∀ e < E, a' e = a e)
    (hk : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a' := fun x hx => by
  rw [Finset.sum_congr rfl fun e he => by rw [h e (Finset.mem_range.1 he)]]
  exact hk x hx

theorem scalarFrobeniusSumKills_const_mul {n f E : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {a : ℕ → Qp p} (c : Qp p)
    (hk : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E fun e => c * a e := fun x hx => by
  simp only [mul_smul, ← Finset.smul_sum, hk x hx, smul_zero]

end EichlerShimuraIwahori.KilledRangeScaling
end
end
section
open scoped Matrix
open PadicHodge EichlerShimuraIwahori.KilledRangeScaling EichlerShimuraIwahori.IntegralKilledBaseCase
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.LiftedSumRelation
variable {p : ℕ} [Fact p.Prime]

def TorsionLimitHypothesis (N : ℕ) (lo hi : ℤ) (f E : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p N) (a : ℕ → Qp p) : Prop :=
  ∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i l, ‖x i l‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p) (b : J → ℕ → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧
      (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ (∀ i l, ‖u j i l‖ ≤ 1) ∧ (∀ e, ‖b j e‖ ≤ 1) ∧ EichlerShimuraIwahori.ScalarFrobeniusSumKills H (σ j) f E (b j)) ∧
      ∀ c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p]), (∀ z ∈ c.support, z.1 ∈ D) →
        (∀ j, (c.sum fun z y => (z.2.prod fun e k => b j e ^ k) • (σ j z.1).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ l, ‖(c.sum fun z y => (z.2.prod fun e k => a e ^ k) • (ρ z.1).val *ᵥ ∑ i, y i • x i) l‖ ≤ ‖(p : Qp p)‖ ^ m

theorem lift_sum {n s : ℕ} (σ : LRep p n) (u : Fin s → Fin n → Qp p) (β : ℕ → Qp p) (c : Γ p →₀ (Fin s → ℤ_[p])) :
    ((c.mapDomain fun g => (g, (0 : ℕ →₀ ℕ))).sum fun z y => (z.2.prod fun e k => β e ^ k) • (σ z.1).val *ᵥ ∑ i, y i • u i) =
      c.sum fun g y => (σ g).val *ᵥ ∑ i, y i • u i := by
  rw [Finsupp.sum_mapDomain_index]
  · simp
  · intro z; simp
  · intro z y1 y2; simp [add_smul, Finset.sum_add_distrib, Matrix.mulVec_add, smul_add]

theorem weights_in_Icc_of_torsionLimitHypothesis {N : ℕ} {lo hi : ℤ} {f E : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} {a : ℕ → Qp p}
    (hy : TorsionLimitHypothesis N lo hi f E H ρ a) (hl : lo ≤ hi) (hρ : IsRepL H ρ) (hI : IsIntegralRepOn H ρ) : PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc lo hi) :=
  FramedDeformation.CrystallineBox.torsionCrystallineLiu_holds p N lo hi H ρ hl hρ hI fun m s x hx => by
    classical
    obtain ⟨J, fJ, n, σ, u, b, D, hDH, hcl, hσ, hrel⟩ := hy m s x hx
    refine ⟨J, fJ, n, σ, u, D, hDH, hcl, fun j => ⟨(hσ j).1, (hσ j).2.1, (hσ j).2.2.1⟩, fun c hc hj l => ?_⟩
    have := hrel (c.mapDomain fun g => (g, (0 : ℕ →₀ ℕ))) (fun z hz => by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
        exact hc g hg)
      (fun j => by rw [lift_sum]; exact hj j) l
    rwa [lift_sum] at this

end EichlerShimuraIwahori.LiftedSumRelation
end
end
section
open scoped Matrix
open PadicHodge EichlerShimuraIwahori.KilledRangeScaling EichlerShimuraIwahori.IntegralKilledBaseCase EichlerShimuraIwahori.LiftedSumRelation EichlerShimuraIwahori.KilledTateTwist
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.TwistExponentNorm
variable {p : ℕ} [Fact p.Prime]

def twistExponent (lo : ℤ) (f E : ℕ) : ℕ → ℕ := fun e => (lo * ((f * e : ℕ) : ℤ) + ((lo.natAbs * f * E : ℕ) : ℤ)).toNat

theorem tt_nonneg {lo : ℤ} {f E e : ℕ} (he : e < E) : 0 ≤ lo * ((f * e : ℕ) : ℤ) + ((lo.natAbs * f * E : ℕ) : ℤ) := by
  have h1 : -(lo.natAbs : ℤ) ≤ lo := by rcases Int.natAbs_eq lo with h | h <;> omega
  have h2 : ((f * e : ℕ) : ℤ) ≤ ((f * E : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left f he.le
  have h3 : (0 : ℤ) ≤ ((f * e : ℕ) : ℤ) := by positivity
  have h4 : (0 : ℤ) ≤ (lo.natAbs : ℤ) := by positivity
  have e1 : ((lo.natAbs * f * E : ℕ) : ℤ) = (lo.natAbs : ℤ) * ((f * E : ℕ) : ℤ) := by push_cast; ring
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h3, mul_nonneg h4 (sub_nonneg.2 h2)]

theorem sc_eq {lo : ℤ} {f E e : ℕ} (β : ℕ → Qp p) (he : e < E) :
    scal E (twistExponent lo f E) β e = (p : Qp p) ^ (lo.natAbs * f * E) * β e * (((primeUnit₃ ^ (f * e)) ^ lo : (Qp p)ˣ) : Qp p) := by
  rw [scal, if_pos he]
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e1 : (p : Qp p) ^ (twistExponent lo f E e) = (p : Qp p) ^ (lo * ((f * e : ℕ) : ℤ) + ((lo.natAbs * f * E : ℕ) : ℤ)) := by
    rw [← zpow_natCast, twistExponent, Int.toNat_of_nonneg (tt_nonneg he)]
  have e2 : (((primeUnit₃ ^ (f * e)) ^ lo : (Qp p)ˣ) : Qp p) = (p : Qp p) ^ (((f * e : ℕ) : ℤ) * lo) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, primeUnit₃, Units.val_mk0, ← zpow_natCast, ← zpow_mul]
  rw [e1, e2, zpow_add₀ hp, zpow_natCast, mul_comm (((f * e : ℕ) : ℤ)) lo]
  ring

theorem norm_sc {E : ℕ} {t : ℕ → ℕ} {β : ℕ → Qp p} (h : ∀ e, ‖β e‖ ≤ 1) (e : ℕ) : ‖scal E t β e‖ ≤ 1 := by
  unfold scal
  split_ifs
  · rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) EichlerShimuraIwahori.DeterminantNonvanishingKilling.norm_p_lt.le) (norm_nonneg _) (h e)
  · simp

theorem main (h0 : EichlerShimuraIwahori.TorsionLimitKeepsRelation p) (h3 : EichlerShimuraIwahori.Max p) (h4 : EichlerShimuraIwahori.SubQ p) (h5 : EichlerShimuraIwahori.Laws p) {N : ℕ} {lo hi : ℤ} {f E : ℕ}
    {H : Subgroup (Γ p)} {ρ : LRep p N} {a : ℕ → Qp p} (hl : lo ≤ hi) (hρ : IsRepL H ρ) (hI : IsIntegralRepOn H ρ)
    (hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (ha : ∀ e, ‖a e‖ ≤ 1) (hy : TorsionLimitHypothesis N lo hi f E H ρ a) : EichlerShimuraIwahori.ScalarFrobeniusSumKills H ρ f E a := by
  have hcw := weights_in_Icc_of_torsionLimitHypothesis hy hl hρ hI
  have hp : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hS : {i : ℤ | i + lo ∈ Set.Icc lo hi} = Set.Icc 0 (((hi - lo).toNat : ℕ) : ℤ) := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; omega
  have hback : ∀ {n : ℕ} (σ : LRep p n), ∀ g ∈ H,
      (σ g).val = ((epsL g ^ (-lo) : (Qp p)ˣ) : Qp p) • (FramedDeformation.CrystallineBox.TorsionLiuTwist.twL lo σ g).val := fun σ g _ => by
    rw [FramedDeformation.CrystallineBox.TorsionLiuTwist.cyclotomicTwist_val₂, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  have hy0 : TorsionLimitHypothesisNonnegWeights N (hi - lo).toNat f E H (FramedDeformation.CrystallineBox.TorsionLiuTwist.twL lo ρ) (scal E (twistExponent lo f E) a) := by
    intro m s x hx
    obtain ⟨J, fJ, n, σ, u, b, D, hDH, hcl, hσ, hrel⟩ := hy m s x hx
    refine ⟨J, fJ, n, fun j => FramedDeformation.CrystallineBox.TorsionLiuTwist.twL lo (σ j), u, fun j => scal E (twistExponent lo f E) (b j), D, hDH, hcl,
      fun j => ⟨hS ▸ FramedDeformation.CrystallineBox.TorsionLiuTwist.crystalline_weights_cyclotomic_twist lo (fun g _ => FramedDeformation.CrystallineBox.TorsionLiuTwist.cyclotomicTwist_val₂ lo (σ j) g) (hσ j).1,
        FramedDeformation.CrystallineBox.TorsionLiuTwist.integral_cyclotomicTwist₂ lo (hσ j).2.1, (hσ j).2.2.1, norm_sc (hσ j).2.2.2.1, ?_,
        fun e he => if_neg (not_lt.2 he)⟩, fun c hc hj l => ?_⟩
    · have k := scalarFrobeniusSumKills_cyclotomic_twist (c := -lo) (hback (σ j)) (hσ j).2.2.2.2
      refine kilC_congr_of_lt (fun e he => ?_) (scalarFrobeniusSumKills_const_mul ((p : Qp p) ^ (lo.natAbs * f * E)) k)
      show scal E (twistExponent lo f E) (b j) e = _
      rw [sc_eq (b j) he, neg_neg]; ring
    · have := hrel (scaledCoefficients E (twistExponent lo f E) lo c) (fun z hz => hc z (Finsupp.support_onFinset_subset hz))
        (fun j => by rw [sum_mulVec_eq_sum_twist_mulVec]; exact hj j) l
      rwa [sum_mulVec_eq_sum_twist_mulVec] at this
  have k1 := case0 h0 h3 h4 h5 (FramedDeformation.CrystallineBox.TorsionLiuTwist.rep_tw lo hρ) (FramedDeformation.CrystallineBox.TorsionLiuTwist.integral_cyclotomicTwist₂ lo hI) hrd (norm_sc ha)
    (fun e he => if_neg (not_lt.2 he)) (hS ▸ FramedDeformation.CrystallineBox.TorsionLiuTwist.crystalline_weights_cyclotomic_twist lo (fun g _ => FramedDeformation.CrystallineBox.TorsionLiuTwist.cyclotomicTwist_val₂ lo ρ g) hcw) hy0
  have k2 := scalarFrobeniusSumKills_cyclotomic_twist (ρ := ρ) (τ := FramedDeformation.CrystallineBox.TorsionLiuTwist.twL lo ρ) (c := lo) (fun g _ => FramedDeformation.CrystallineBox.TorsionLiuTwist.cyclotomicTwist_val₂ lo ρ g) k1
  refine kilC_congr_of_lt (fun e he => ?_) (scalarFrobeniusSumKills_const_mul ((p : Qp p) ^ (lo.natAbs * f * E))⁻¹ k2)
  have hu : (((primeUnit₃ ^ (f * e)) ^ lo : (Qp p)ˣ) : Qp p) * (((primeUnit₃ ^ (f * e)) ^ (-lo) : (Qp p)ˣ) : Qp p) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [sc_eq a he, mul_assoc ((p : Qp p) ^ (lo.natAbs * f * E) * a e), hu, mul_one, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

end EichlerShimuraIwahori.TwistExponentNorm
end
end
section
namespace EichlerShimuraIwahori
theorem tLE (p : ℕ) [Fact p.Prime] (h0 : EichlerShimuraIwahori.TorsionLimitKeepsRelation p) (h3 : EichlerShimuraIwahori.Max p) (h4 : EichlerShimuraIwahori.SubQ p) (h5 : EichlerShimuraIwahori.Laws p) :
    EichlerShimuraIwahori.TorsionLimitEigenvalues p :=
  fun _ _ _ _ _ _ _ _ hl hρ hI hrd ha hy => TwistExponentNorm.main h0 h3 h4 h5 hl hρ hI hrd ha hy
end EichlerShimuraIwahori
end
