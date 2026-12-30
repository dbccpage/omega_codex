import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.KoszulComplex
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.UnitaryTrick
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.CasimirOperator
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ComplexPlaceStatements
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology
def ExteriorTensorAction {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (κ : GL (Fin N) ℂ) :
    Matrix (Finset (ιP N) × δ) (Finset (ιP N) × δ) ℂ := (Lam (adp κ)).map Complex.ofReal ⊗ₖ c.W κ
def HasTorusWeight {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (k : Fin N → ℤ) (v : Finset (ιP N) × δ → ℂ) : Prop :=
  ∀ z (hz : ∀ a, ‖z a‖ = 1), (∏ j, z j ^ k j) • (ExteriorTensorAction c (tz z hz) *ᵥ v) = v
def IsTensorCoefficientSystem {N d d' : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ) (s : ℝ)
    (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) : Prop :=
  ∀ g, c.W g = ((‖g.val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))
def ComplexFrobeniusReciprocity : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E)
  (k : Fin N → ℤ), u₀ ≠ 0 → Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) →
  (∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), F κ = c.W κ p q) →
  ((∃ v, v ≠ 0 ∧ HasTorusWeight c k v) → c.RelativeLieCochains (ur Y) ≠ ⊥) ∧
    ∀ x ∈ c.RelativeLieCochains (ur Y), ∀ p, x p ≠ 0 → ∃ v q, HasTorusWeight c k v ∧ v q ≠ 0 ∧ q.1.card = p.1.card
def WtA : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ) (s : ℝ)
  (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) (k : Fin N → ℤ) (π : Equiv.Perm (Fin N)), DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' → IsTensorCoefficientSystem ξ ξ' s c →
  (∀ i, k i = b (π i).rev - a (π i) - ((N : ℤ) - 1 - 2 * (π i))) →
  (∃ v, v ≠ 0 ∧ HasTorusWeight c k v) ∧ ∀ v q, HasTorusWeight c k v → v q ≠ 0 → N * (N - 1) / 2 ≤ q.1.card ∧ q.1.card ≤ N * (N + 1) / 2
def CasimirEigenvalueCoefficients : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ) (s : ℝ)
  (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) (k : Fin N → ℤ) (π : Equiv.Perm (Fin N)), DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' → IsTensorCoefficientSystem ξ ξ' s c →
  (∀ j, (a j + b j.rev : ℝ) = s) → (∀ i, k i = b (π i).rev - a (π i) - ((N : ℤ) - 1 - 2 * (π i))) →
  (c.cas : ℂ) = 2 * UnitaryWhittaker.pp (fun i => (0 : ℂ) + k i / 2) 2 + 2 * UnitaryWhittaker.pp (fun i => (0 : ℂ) - k i / 2) 2
def CasimirEigenvalue₃ : Prop := ∀ (N : ℕ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E) (k : Fin N → ℤ) (r : ℝ), u₀ ≠ 0 →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) →
  (r : ℂ) = 2 * UnitaryWhittaker.pp (fun i => (0 : ℂ) + k i / 2) 2 + 2 * UnitaryWhittaker.pp (fun i => (0 : ℂ) - k i / 2) 2 → (complexGLSymmetricSpace N).CasimirActsByScalar (ur Y) r
def UnitaryInfinitesimalHermitian : Prop := ∀ (N : ℕ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E) (φ : Multiset (ℤ × ℂ)), u₀ ≠ 0 →
  HasComplexParameter (MonoidHom.id _) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) φ → pz φ = (antiholomorphicExponents φ).map fun z => -star z
end AutomorphicCohomology.ComplexPlaceStatements
end
end
section
open Matrix Complex Module
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.PrincipalSeriesWeightVector
open SymplecticTransfer
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.Lr.G UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryBaseChange.ExteriorWeightCohomology AutomorphicCohomology.ComplexPlaceStatements
variable {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace n).CoefficientSystem δ)
theorem exteriorTensorAction_mul {x y} (hx : x ∈ UnitaryMaximalCompact ℂ (Fin n)) (hy : y ∈ UnitaryMaximalCompact ℂ (Fin n)) : ExteriorTensorAction c (x * y) = ExteriorTensorAction c x * ExteriorTensorAction c y := by
  have e : adp (x * y) = adp x * adp y := (complexGLSymmetricSpace n).adjointMatrix_mul₃ hx hy
  have m : ∀ k : GL (Fin n) ℂ, (Lam (adp k)).map Complex.ofReal = Complex.ofRealHom.mapMatrix (Lam (adp k)) := fun _ => rfl
  rw [ExteriorTensorAction, ExteriorTensorAction, ExteriorTensorAction, e, map_mul, ← mul_kronecker_mul, ← e, m, m, m, e, Lam_mul', map_mul]
theorem exteriorTensorAction_one : ExteriorTensorAction c 1 = 1 := by
  have e : adp (1 : GL (Fin n) ℂ) = 1 := (complexGLSymmetricSpace n).adjointMatrix_one₂
  rw [ExteriorTensorAction, e, map_one, Lam_one', Matrix.map_one _ (by simp) (by simp), one_kronecker_one]
theorem card_eq_of_exteriorTensorAction_ne_zero (x) {p q} (h : ExteriorTensorAction c x p q ≠ 0) : q.1.card = p.1.card := by
  by_contra e
  refine h ?_
  simp only [ExteriorTensorAction, kroneckerMap_apply, Matrix.map_apply]
  rw [Lam_deg' _ _ _ (Ne.symm e)]; simp
theorem smoothG_finset_sum {α : Type} (s : Finset α) (f : α → GL (Fin n) ℂ → ℂ) (h : ∀ a, SmoothG (f a)) : SmoothG fun g => ∑ a ∈ s, f a g := by
  have := Finset.sum_induction f SmoothG (fun _ _ => smoothG_add₂) (smoothG_const 0) (s := s) fun a _ => h a
  rwa [Finset.sum_fn] at this
theorem smoothG_finset_prod {α : Type} (s : Finset α) (f : α → GL (Fin n) ℂ → ℂ) (h : ∀ a, SmoothG (f a)) : SmoothG fun g => ∏ a ∈ s, f a g := by
  have := Finset.prod_induction f SmoothG (fun _ _ => smoothG_mul) (smoothG_const 1) (s := s) fun a _ => h a
  rwa [Finset.prod_fn] at this
theorem smoothG_entry (a b : Fin n) : SmoothG fun g : GL (Fin n) ℂ => g.val a b := ⟨fun x => x a b, by fun_prop, fun _ => rfl⟩
theorem smoothG_exteriorPower_entry {ι : Type} [Fintype ι] [LinearOrder ι] (A : GL (Fin n) ℂ → Matrix ι ι ℂ) (h : ∀ i j, SmoothG fun g => A g i j) (P Q) :
    SmoothG fun g => Lam (A g) P Q := by
  simp only [Lam_apply]
  split_ifs
  · simp only [det_apply']
    exact smoothG_finset_sum _ _ fun σ => smoothG_mul (smoothG_const _) (smoothG_finset_prod _ _ fun i => h _ _)
  · exact smoothG_const 0
theorem inv_val {x : GL (Fin n) ℂ} (hx : x ∈ UnitaryMaximalCompact ℂ (Fin n)) : (x⁻¹).val = x.valᴴ := by
  rw [coe_units_inv]; exact inv_eq_left_inv (mem_unitaryMaximalCompact.1 hx)
theorem exists_smoothG_eq_exteriorTensorAction_inv (hW : ∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), F κ = c.W κ p q) (p q) :
    ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), F κ = ExteriorTensorAction c κ⁻¹ p q := by
  obtain ⟨F, f1, f2⟩ := hW q.2 p.2
  let A : GL (Fin n) ℂ → Matrix (ιP n) (ιP n) ℂ := fun g => of fun i j => (HermitianBasisMatrix₂ i * (g.valᴴ * HermitianBasisMatrix₂ j * g.val)).trace
  have hA : ∀ i j, SmoothG fun g => A g i j := fun i j => by
    simp only [A, of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
    exact smoothG_finset_sum _ _ fun a => smoothG_finset_sum _ _ fun b => smoothG_mul (smoothG_const _) (smoothG_finset_sum _ _ fun d =>
      smoothG_mul (smoothG_finset_sum _ _ fun e => smoothG_mul (smoothG_star (smoothG_entry _ _)) (smoothG_const _)) (smoothG_entry _ _))
  refine ⟨_, smoothG_mul (smoothG_exteriorPower_entry A hA p.1 q.1) (smoothG_star f1), fun κ hκ => ?_⟩
  have e1 : A κ = (adp κ⁻¹).map Complex.ofReal := by
    ext i j
    simp only [A, of_apply, adp, Matrix.map_apply, inv_inv, inv_val hκ]
    refine tr_herm (hermitian_conjTranspose_Yv i) ?_
    simp [conjTranspose_mul, hermitian_conjTranspose_Yv, Matrix.mul_assoc]
  have e2 : c.W κ⁻¹ = (c.W κ)ᴴ := by
    rw [← one_mul (c.W κ⁻¹), ← c.unit κ hκ, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have e3 : (Lam (adp κ⁻¹)).map Complex.ofReal = Lam ((adp κ⁻¹).map Complex.ofReal) := Lam_map' Complex.ofRealHom _
  rw [ExteriorTensorAction, e3, e2, ← e1, kroneckerMap_apply, conjTranspose_apply, ← f2 κ hκ]
  rfl
theorem exists_eq_torus_of_unitary_blockTriangular {t : GL (Fin n) ℂ} (ht : t ∈ UnitaryMaximalCompact ℂ (Fin n)) (h : t.val.BlockTriangular id) : ∃ z hz, t = tz z hz := by
  obtain ⟨a, b⟩ := tri_inv h
  rw [inv_val ht] at a b
  refine ⟨fun c => t.val c c, fun c => ?_, Units.ext ?_⟩
  · have := congrArg Norm.norm (b c)
    have z := norm_pos_iff.2 (tri_ne h c)
    simp only [conjTranspose_apply, norm_star, norm_inv] at this
    field_simp at this; nlinarith
  · rw [diagonalUnit_val₄]
    ext c d
    rcases lt_trichotomy c d with l | rfl | l
    · simpa [l.ne] using a l
    · simp
    · simpa [l.ne'] using h l
theorem ex_fun (hW : ∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), F κ = c.W κ p q) {k v} (hv : HasTorusWeight c k v) (p) :
    ∃ f ∈ PP k 0, ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), f κ = (ExteriorTensorAction c κ⁻¹ *ᵥ v) p := by
  choose F f1 f2 using exists_smoothG_eq_exteriorTensorAction_inv c hW
  let Φ : Finset (ιP n) × δ → GL (Fin n) ℂ → ℂ := fun p g => ∑ q, F p q g * v q
  have e : ∀ p, ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), Φ p κ = (ExteriorTensorAction c κ⁻¹ *ᵥ v) p := fun p κ hκ => by
    simp only [Φ, f2 _ _ κ hκ]; rfl
  obtain ⟨f, -, a, -, b⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := ℂ) n).2.2 (ch k 0) (Φ p) (fun _ => qc _ _) fun t ht h x hx => by
    obtain ⟨z, hz, rfl⟩ := exists_eq_torus_of_unitary_blockTriangular ht h
    have q : ExteriorTensorAction c (tz z hz)⁻¹ *ᵥ v = (∏ j, z j ^ k j) • v := by
      conv_lhs => rw [← hv z hz, mulVec_smul, mulVec_mulVec, ← exteriorTensorAction_mul c (inv_mem ht) ht, inv_mul_cancel, exteriorTensorAction_one, one_mulVec]
    rw [e _ _ (mul_mem ht hx), e _ _ hx, _root_.mul_inv_rev, exteriorTensorAction_mul c (inv_mem hx) (inv_mem ht), ← mulVec_mulVec, q, mulVec_smul]
    show _ * _ = _ * _
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [diagonalUnit_val₄, hz a, chC]
  refine ⟨f, b (smoothG_finset_sum _ _ fun q => smoothG_mul (f1 p q) (smoothG_const _)) ?_, fun κ hκ => (a κ hκ).trans (e p κ hκ)⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q => fun x : MaximalCompactGL ℂ n => Φ q x)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun q => fun x : MaximalCompactGL ℂ n => Φ q x)) (Submodule.span_le.2 ?_)
  rintro _ ⟨y, rfl⟩
  have : (fun x : MaximalCompactGL ℂ n => Φ p (x.1 * y.1)) = ∑ q, ExteriorTensorAction c y.1⁻¹ p q • fun x : MaximalCompactGL ℂ n => Φ q x := funext fun x => by
    rw [e _ _ (mul_mem x.2 y.2), _root_.mul_inv_rev, exteriorTensorAction_mul c (inv_mem y.2) (inv_mem x.2), ← mulVec_mulVec]
    simp only [Finset.sum_apply, Pi.smul_apply, e _ _ x.2, smul_eq_mul]
    rfl
  show (fun x : MaximalCompactGL ℂ n => Φ p (x.1 * y.1)) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
end AutomorphicCohomology.PrincipalSeriesWeightVector
end
end
section
open Matrix Complex Module
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.FrobeniusReciprocityComplex
open SymplecticTransfer
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.Lr.G UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryBaseChange.ExteriorWeightCohomology AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.PrincipalSeriesWeightVector
variable {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (complexGLSymmetricSpace n).CoefficientSystem δ} {σ : URep (GL (Fin n) ℂ)} {k : Fin n → ℤ}
theorem co_iff {c} : c ∈ w.RelativeLieCochains (ur σ) ↔ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), ∀ p, ∑ q, ExteriorTensorAction w κ p q • σ.ρ κ (c q) = c p :=
  (SmoothVectorEstimates.mem_Co w).trans (forall₂_congr fun κ _ => funext_iff)
theorem ent_kf {c} (hc : c ∈ w.RelativeLieCochains (ur σ)) (p) : c p ∈ KFiniteVectorSpace σ := by
  have le : Submodule.span ℂ ((fun κ => σ.ρ κ (c p)) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) ≤ Submodule.span ℂ (Set.range c) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨κ, hκ, rfl⟩
    have e := co_iff.1 hc _ (inv_mem hκ) p
    show σ.ρ κ (c p) ∈ _
    rw [← e, map_sum]
    refine Submodule.sum_mem _ fun R _ => ?_
    rw [map_smul, show σ.ρ κ (σ.ρ κ⁻¹ (c R)) = c R from
      ((ur σ).mul κ κ⁻¹ _).symm.trans ((congrArg (fun g => σ.ρ g (c R)) (mul_inv_cancel κ)).trans ((ur σ).one _))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  exact Submodule.finiteDimensional_of_le le
theorem rel_iff (S : PP k 0 ≃ₗ[ℂ] KFiniteVectorSpace σ)
    (hS : ∀ κ (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (f : PP k 0) (hf : rt κ f.1 ∈ PP k 0), S ⟨rt κ f.1, hf⟩ = kV σ hκ (S f))
    (F : Finset (ιP n) × δ → PP k 0) {κ} (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (p) :
    ∑ q, ExteriorTensorAction w κ p q • σ.ρ κ (S (F q)).1 = (S (F p)).1 ↔ ∀ g, ∑ q, ExteriorTensorAction w κ p q * (F q).1 (g * κ) = (F p).1 g := by
  have hr : ∀ R, rt κ (F R).1 ∈ PP k 0 := fun R => ((LocalHarmonicAnalysis.Lr.E.gk _) _ (F R).2).2.2.1 κ hκ
  set Gs : PP k 0 := ∑ R, ExteriorTensorAction w κ p R • (⟨rt κ (F R).1, hr R⟩ : PP k 0) with hG
  have e : (S Gs).1 = ∑ q, ExteriorTensorAction w κ p q • σ.ρ κ (S (F q)).1 := by
    simp only [Gs, map_sum, map_smul, hS κ hκ]
    simp [kV]
  have e' : ∀ g, Gs.1 g = ∑ q, ExteriorTensorAction w κ p q * (F q).1 (g * κ) := fun g => by
    simp [Gs, rt]
    try rfl
  rw [← e, ← Subtype.ext_iff, S.injective.eq_iff, Subtype.ext_iff, funext_iff]
  simp only [e']
theorem sum_mv {J : Type} [Fintype J] (M : Matrix J J ℂ) (u : J → ℂ) (p) : ∑ q, M p q * u q = (M *ᵥ u) p := rfl
theorem fun_rel {v} (f : Finset (ιP n) × δ → GL (Fin n) ℂ → ℂ) (f1 : ∀ p, f p ∈ PP k 0)
    (f2 : ∀ p, ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), f p κ = (ExteriorTensorAction w κ⁻¹ *ᵥ v) p) {κ} (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (p) {b y : GL (Fin n) ℂ}
    (t : b.val.BlockTriangular id) (hy : y ∈ UnitaryMaximalCompact ℂ (Fin n)) : ∑ q, ExteriorTensorAction w κ p q * f q (b * y * κ) = f p (b * y) := by
  have e : ∀ q g, f q (b * g) = cB (ch k 0) b * f q g := fun q g => (f1 q).2.2 b g t
  have e' : ∀ q, ExteriorTensorAction w κ p q * f q (b * y * κ) = cB (ch k 0) b * (ExteriorTensorAction w κ p q * (ExteriorTensorAction w (y * κ)⁻¹ *ᵥ v) q) := fun q => by
    rw [mul_assoc b y κ, e q (y * κ), f2 q _ (mul_mem hy hκ)]; exact mul_left_comm _ _ _
  rw [Finset.sum_congr rfl fun q _ => e' q, ← Finset.mul_sum, e p y, f2 p y hy, sum_mv, mulVec_mulVec, ← exteriorTensorAction_mul w hκ (inv_mem (mul_mem hy hκ)), _root_.mul_inv_rev, mul_inv_cancel_left]
theorem complexFrobeniusReciprocity_holds : ComplexFrobeniusReciprocity := by
  intro n δ _ _ w σ a k ha m hW
  obtain ⟨S, hS⟩ := ex_iso (k := k) (u := 0) ha (fun _ => rfl) m
  refine ⟨fun ⟨v, v0, hv⟩ => ?_, fun x hx p hp => ?_⟩
  · choose f f1 f2 using ex_fun w hW hv
    let F : Finset (ιP n) × δ → PP k 0 := fun p => ⟨f p, f1 p⟩
    have mem : (fun p => (S (F p)).1) ∈ w.RelativeLieCochains (ur σ) := co_iff.2 fun κ hκ p => (rel_iff S hS F hκ p).2 fun g => by
      obtain ⟨b, y, hy, t, rfl⟩ := iwasawa_decomposition₂ g
      exact fun_rel f f1 f2 hκ p t hy
    intro z
    rw [z, Submodule.mem_bot] at mem
    refine v0 (funext fun p => ?_)
    have e : F p = 0 := (LinearEquiv.map_eq_zero_iff S).1 (Subtype.ext (congrFun mem p))
    have := f2 p 1 (one_mem _)
    rw [inv_one, exteriorTensorAction_one, one_mulVec] at this
    rw [← this]
    exact congrFun (congrArg Subtype.val e) 1
  · let F : Finset (ιP n) × δ → PP k 0 := fun q => S.symm ⟨x q, ent_kf hx q⟩
    have r : ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), ∀ p g, ∑ q, ExteriorTensorAction w κ p q * (F q).1 (g * κ) = (F p).1 g := fun κ hκ p =>
      (rel_iff S hS F hκ p).1 (by simpa only [F, LinearEquiv.apply_symm_apply] using co_iff.1 hx κ hκ p)
    have wt : HasTorusWeight w k fun q => (F q).1 1 := fun z hz => funext fun q => by
      rw [← r _ (tz_mem_KU z hz) q 1]
      rw [Finset.sum_congr rfl fun q' _ => by rw [one_mul, apply_tz_eq_prod_zpow_mul (F q').2, mul_left_comm], ← Finset.mul_sum]
      rfl
    by_contra! h
    refine hp ?_
    have e1 : (F p).1 = (0 : PP k 0).1 := principalSeries_ext_maximalCompact (F p).2 (Submodule.zero_mem _) fun y => by
      rw [← r _ (inv_mem y.2) p y.1]
      refine (Finset.sum_eq_zero fun q _ => ?_).trans rfl
      rw [mul_inv_cancel]
      by_contra! e
      exact h _ q wt (right_ne_zero_of_mul e) (card_eq_of_exteriorTensorAction_ne_zero w _ (left_ne_zero_of_mul e))
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff S.symm).1 (Subtype.ext e1 : F p = 0))
end AutomorphicCohomology.FrobeniusReciprocityComplex
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.GelfandInvariantValues
open UnitaryBaseChange UnitaryBaseChange.Wt AutomorphicCohomology.KroneckerCoefficientDerivative
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL (rhoB pz antiholomorphicExponents)
variable {n d e : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ}
  {a b : Fin n → ℤ} {s : ℝ} {D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ}
theorem gelfand_invariant_values (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (hD : ∀ Z, D Z = dV ξ ξ' s Z) (m : ℕ) :
    ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) D)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i) + (s : ℂ) / 2) m • 1 ∧
    ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) D)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => -((b i : ℂ) + rhoB n i) + (s : ℂ) / 2) m • 1 := by
  have f1 : ∀ (c : ℂ) x, k1 e (c • x : Matrix (Fin d) (Fin d) ℂ) = c • k1 e x := fun c x => smul_kronecker _ _ _
  have f2 : ∀ (c : ℂ) x, k2 d (c • x : Matrix (Fin e) (Fin e) ℂ) = c • k2 d x := fun c x => kronecker_smul _ _ _
  rw [sh_map (k1 e) f1 (MatrixUnitDerivativeMatrix ξ) (holomorphicPartMatrix (A := Matrix _ _ ℂ) D) ((s : ℂ) / 2) (holV h.1 h'.1 hD),
    sh_map (k2 d) f2 (MatrixUnitDerivativeMatrix ξ') (antiholomorphicPartMatrix (A := Matrix _ _ ℂ) D) ((s : ℂ) / 2) (antiV h.1 h'.1 hD), tr_map, tr_map,
    AutomorphicCohomology.DualWeightShift.trace_pow_dual_eq_smul_one h, AutomorphicCohomology.DualWeightShift.trace_pow_dual_eq_smul_one h', f1, f2, map_one, map_one]
  exact ⟨rfl, rfl⟩
section gen
variable {δ : Type} [Fintype δ] [DecidableEq δ] {N : ℕ}
theorem w3G (w : (complexGLSymmetricSpace N).CoefficientSystem δ) (dW : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix δ δ ℂ) (hw : ∀ Z, w.dW Z = dW Z.1)
    (hL : IsRealLieHom (A := Matrix _ _ ℂ) dW) (lam lam' : Fin N → ℂ)
    (v : ∀ m, ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam m • 1 ∧ ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam' m • 1)
    (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (ex : ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) w, x ≠ 0) (cl : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) w, SmoothVectorEstimates.dd (LocalHarmonicAnalysis.ur Y) w x = 0)
    (u₀) (hu : u₀ ≠ 0) (φ) (hp : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) :
    pz φ = Finset.univ.val.map lam ∧ antiholomorphicExponents φ = Finset.univ.val.map lam' := by
  obtain ⟨x, hx, x0⟩ := ex
  let c : Finset (ιP N) × δ → SmoothKFiniteVectors Y := fun p => ⟨⟨(x p).1, Cs_kf Y w hx p⟩, (x p).2⟩
  have ec : Fc Y c = x := funext fun p => Subtype.ext rfl
  have hi : (generalLinearCartanBases N).Inv (SmoothKFiniteLieAction Y) dW c := (inv_iff Y w _ hw c).2 fun b => by
    rw [ec]
    have := SmoothVectorEstimates.X_id w hx b
    exact (congrArg (· + _) this).trans (neg_add_cancel _)
  have clo : ∀ c', (generalLinearCartanBases N).Inv (SmoothKFiniteLieAction Y) dW c' → (generalLinearCartanBases N).d (SmoothKFiniteLieAction Y) dW c' = 0 := fun c' h' =>
    toSmoothCochain_injective Y (by
      rw [d_eq Y w _ hw, Fc_zero_eq]
      exact cl _ (csInf N _ w (LocalHarmonicAnalysis.ur Y) _ hw _ ((inv_iff Y w _ hw c').1 h')))
  obtain ⟨⟨S', q⟩, hp0⟩ : ∃ p, c p ≠ 0 := by
    by_contra! h
    exact x0 (by rw [← ec]; exact funext fun p => by simp [Fc, h p])
  have v0 : (c (S', q)).1 ≠ 0 := fun e => hp0 (Subtype.ext e)
  have tr : ∀ X (v : SmoothKFiniteVectors Y), (SmoothKFiniteVectors Y).subtype (SmoothKFiniteLieAction Y X v) = RealLieAction Y X ((SmoothKFiniteVectors Y).subtype v) := fun X v => rfl
  have w3 : ∀ m, ((holomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) ^ m).trace (c (S', q)) = UnitaryWhittaker.pp lam m • c (S', q) ∧
      ((antiholomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) ^ m).trace (c (S', q)) = UnitaryWhittaker.pp lam' m • c (S', q) := fun m => by
    obtain ⟨w1, w2⟩ := w1 (Fin N) _ _ δ _ (generalLinearCartanBases N) (SmoothKFiniteLieAction Y) dW (lieR_DQ Y) hL clo c hi m S' q
    obtain ⟨v1, v2⟩ := v m
    rw [v1] at w1
    rw [v2] at w2
    refine ⟨w1.trans ?_, w2.trans ?_⟩ <;>
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      simp
  refine par_eig Y hu ((kFiniteCoefficientSpan_eq Y u₀) ▸ hp) v0 (fun m => ?_) (fun m => ?_)
  · have t := intertwine_trace_pow (SmoothKFiniteVectors Y).subtype (E := holomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) (E' := holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace Y)) (RealLieAction Y))
      (fun a' b' v' => intertwines_holE (SmoothKFiniteVectors Y).subtype tr a' b' v') m (c (S', q))
    rw [(w3 m).1, map_smul] at t
    exact t.symm
  · have t := intertwine_trace_pow (SmoothKFiniteVectors Y).subtype (E := antiholomorphicPartMatrix (A := End ℂ (SmoothKFiniteVectors Y)) (SmoothKFiniteLieAction Y)) (E' := antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace Y)) (RealLieAction Y))
      (fun a' b' v' => intertwines_antiE (SmoothKFiniteVectors Y).subtype tr a' b' v') m (c (S', q))
    rw [(w3 m).2, map_smul] at t
    exact t.symm
end gen
theorem w3N (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep b ξ') (c : (complexGLSymmetricSpace n).CoefficientSystem (Fin d × Fin e))
    (hc : ∀ g, c.W g = ((‖g.val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g)))
    (Y : SymplecticTransfer.URep (GL (Fin n) ℂ)) (ex : ∃ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) c, x ≠ 0) (cl : ∀ x ∈ SmoothVectorEstimates.SmoothInvariantCochains (LocalHarmonicAnalysis.ur Y) c, SmoothVectorEstimates.dd (LocalHarmonicAnalysis.ur Y) c x = 0)
    (u₀) (hu : u₀ ≠ 0) (φ) (hp : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ) :
    pz φ = entryMultiset (fun j => -((a j : ℂ) + rhoB n j) + (s : ℂ) / 2) ∧ antiholomorphicExponents φ = entryMultiset (fun j => -((b j : ℂ) + rhoB n j) + (s : ℂ) / 2) := by
  obtain ⟨D, hD⟩ := exD (ξ := ξ) (ξ' := ξ') h.1 h'.1 s
  exact w3G c D (fun Z => (dW_eq_dV h.1 h'.1 s c hc Z).trans (hD _).symm) (lieD h.1 h'.1 s hD) _ _ (gelfand_invariant_values h h' hD) Y ex cl u₀ hu φ hp
end AutomorphicCohomology.GelfandInvariantValues
end
end
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CoefficientCasimirProof
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt AutomorphicCohomology.ComplexPlaceStatements
theorem trace_neg_transpose_sq {ι B : Type} [Fintype ι] [DecidableEq ι] [Ring B] (E : Matrix ι ι B) : ((-Eᵀ) ^ 2).trace = (E ^ 2).trace := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.neg_apply, transpose_apply, neg_mul_neg]
  exact Finset.sum_comm
theorem pos_of {N d : ℕ} {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : Nonempty (Fin d) := by
  obtain ⟨-, -, v, v0, -⟩ := h
  by_contra! q
  exact v0 (Subsingleton.elim _ _)
theorem casimirEigenvalueCoefficients_holds : CasimirEigenvalueCoefficients := by
  intro N d d' a b ξ ξ' s c k π ha hb hc hs hk
  obtain ⟨D, hD⟩ := AutomorphicCohomology.KroneckerCoefficientDerivative.exD ha.1 hb.1 s
  obtain ⟨v1, v2⟩ := AutomorphicCohomology.GelfandInvariantValues.gelfand_invariant_values ha hb hD 2
  rw [trace_neg_transpose_sq] at v1 v2
  have e := c.casimirEq
  simp only [AutomorphicCohomology.KroneckerCoefficientDerivative.dW_eq_dV ha.1 hb.1 s c hc, ← hD] at e
  have e' := (AutomorphicCohomology.CasimirEigenKFinite.casimir_eq_trace_sq_add_trace_sq (A := Matrix _ _ ℂ) D).symm.trans e
  rw [v1, v2] at e'
  obtain ⟨i⟩ := pos_of ha
  obtain ⟨j⟩ := pos_of hb
  have q := congrFun (congrFun e' (i, j)) (i, j)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at q
  have hsC : ∀ j, (a j : ℂ) + b j.rev = s := fun j => by exact_mod_cast congrArg Complex.ofReal (hs j)
  rw [← q, ← pp_comp_equiv π (fun i => -((a i : ℂ) + rhoB N i) + (s : ℂ) / 2),
    ← pp_comp_equiv (π.trans Fin.revPerm) (fun i => -((b i : ℂ) + rhoB N i) + (s : ℂ) / 2)]
  congr 3
  · funext i
    rw [hk i]
    simp only [rhoB]
    push_cast
    linear_combination (-1 / 2 : ℂ) * hsC (π i)
  · funext i
    have r : (((π i).rev : ℕ) : ℂ) = N - ((π i : ℕ) + 1) := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hk i]
    simp only [rhoB, Equiv.trans_apply, Fin.revPerm_apply, r]
    push_cast
    linear_combination (-1 / 2 : ℂ) * hsC (π i)
end AutomorphicCohomology.CoefficientCasimirProof
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LaplacianCasimirEntries
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.SP
open UnitaryBaseChange.Sw hiding ent_lap casimir_factor_entry_eq_smul
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {S : ∀ i, Sym (G i) (A i) (ι i) (κ i)} {s : ℝ} {hs : s = 1 ∨ s = -1} {hS : ∀ i, (S i).s = s}
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (S i).CoefficientSystem (δ i)} {π : UnitaryContinuousRep (∀ i, G i)}
theorem ent_lap {x} (hx : x ∈ SmoothInvariantCochains π (wp S s hs hS w)) (d0 : dd π (wp S s hs hS w) x = 0)
    (s0 : ds π (wp S s hs hS w) x = 0) (i : I)
    (e0 : ∀ i, Finset (ι i) × δ i) : ds (πi π i) (w i) (slS x i e0) = 0 ∧ dd (πi π i) (w i) (slS x i e0) = 0 := by
  let f : ∀ i, (∀ i, Finset (ι i) × δ i) → ℝ := fun i e => qf (w i) (ent i (x (eJ e)))
  let N : ∀ i, (∀ i, Finset (ι i) × δ i) → ℝ := fun i e => ∑ p, ‖ds (πi π i) (w i) (slS x i e) p‖ ^ 2 + ∑ p, ‖dd (πi π i) (w i) (slS x i e) p‖ ^ 2
  have hN : ∀ i e, 0 ≤ N i e := fun i e => add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hf : ∀ i e, ∑ q, f i (Function.update e i q) = N i e := fun i e => sum_quadraticForm_eq_norm_sq_add (w i) (slice_mem_cochains hx i e)
  have hs2 : ∀ i, ∑ e, N i e = (Fintype.card (Finset (ι i) × δ i) : ℝ) * ∑ e, f i e := fun i => by
    simp only [← hf]; exact sum_sum_update_eq_card_mul₂ i (f i)
  have hc : ∀ i, 0 < (Fintype.card (Finset (ι i) × δ i) : ℝ) := fun i => by
    haveI : Nonempty (Finset (ι i) × δ i) := ⟨e0 i⟩
    exact_mod_cast Fintype.card_pos
  have ha : ∀ i, 0 ≤ ∑ e, f i e := fun i => by
    have : 0 ≤ ∑ e, N i e := Finset.sum_nonneg fun e _ => hN i e
    rw [hs2] at this
    exact nonneg_of_mul_nonneg_right this (hc i)
  have h0 : ∑ i, ∑ e, f i e = 0 := by
    rw [Finset.sum_comm]
    simp only [f, sum_quadraticForm_factors]
    rw [Fintype.sum_equiv eJ _ (fun p => qf (wp S s hs hS w) (x p)) fun _ => rfl, sum_quadraticForm_eq_norm_sq_add _ hx, d0, s0]
    simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h0 i (Finset.mem_univ _)
  have h2 : ∑ e, N i e = 0 := by rw [hs2, h1, mul_zero]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hN i e).1 h2 e0 (Finset.mem_univ _)
  have n1 : 0 ≤ ∑ p, ‖ds (πi π i) (w i) (slS x i e0) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have n2 : 0 ≤ ∑ p, ‖dd (πi π i) (w i) (slS x i e0) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have z1 : ∑ p, ‖ds (πi π i) (w i) (slS x i e0) p‖ ^ 2 = 0 := by
    have : N i e0 = _ := rfl
    linarith
  have z2 : ∑ p, ‖dd (πi π i) (w i) (slS x i e0) p‖ ^ 2 = 0 := by
    have : N i e0 = _ := rfl
    linarith
  exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, z1]; simp), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, z2]; simp)⟩
theorem casimir_entry_of_harmonic {x} (hx : x ∈ SmoothInvariantCochains π (wp S s hs hS w)) (d0 : dd π (wp S s hs hS w) x = 0)
    (s0 : ds π (wp S s hs hS w) x = 0) (i : I) (p) :
    (CasimirOnSmoothVectors (S i) (πi π i) (ent i (x p))).1 = ((w i).cas : ℂ) • (x p).1 := by
  let e0 := eJ.symm p
  obtain ⟨a, b⟩ := ent_lap hx d0 s0 i e0
  have h := kuga_gen (w i) (slice_mem_cochains hx i e0)
  rw [a, b, map_zero, map_zero, add_zero] at h
  have h1 := congrArg Subtype.val (congrFun h (e0 i))
  have e : Function.update e0 i (e0 i) = e0 := Function.update_eq_self _ _
  have e' : slS x i e0 (e0 i) = ent i (x p) := by
    simp only [slS, e]
    show ent i (x (eJ (eJ.symm p))) = _
    rw [Equiv.apply_symm_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, PP_apply₂, e'] at h1
  exact (sub_eq_zero.1 h1.symm).symm
end LaplacianCasimirEntries
end AutomorphicCohomology
end
end
