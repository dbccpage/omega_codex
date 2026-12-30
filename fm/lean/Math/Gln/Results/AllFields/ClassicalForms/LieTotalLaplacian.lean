import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrum

set_option autoImplicit false

open NumberField Matrix
open scoped Matrix.Norms.Operator Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Spec
open RamanujanSelberg (G lie emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open FlathDecomposition.Groups (pR complexPlaceProjection₂ pR_apply_eq_fst complexPlaceProjection_apply arch_ext jRe_eq jCo_eq)
open AutomorphicRepComparison.Z.P (iR iC realPlaceInclusion_apply₂ iC_eq_zero_single)
open RamanujanSelberg.AdelicModelIsomorphism (map_emb_one map_emb_self)
open GeneralLinearForms.BorelJacquet (Lie D IsCasimirFamily CasimirOperator₃ IsSmoothWithLevel St_lie)
open GeneralLinearForms.BorelJacquet.CasimirBasis (sg mixedFunctional_star adj)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem map_exp {𝕜 : Type} [RCLike 𝕜] (p : InfiniteAdeleSpace F →+* 𝕜) (c : Continuous p) (Y : Lie F n) (Z : Matrix (Fin n) (Fin n) 𝕜) (h : Y.map p = Z) :
    GeneralLinearGroup.map p (Matrix.isUnit_exp Y).unit = (Matrix.isUnit_exp Z).unit :=
  Units.ext (h ▸ NormedSpace.map_exp (p.mapMatrix (m := Fin n)) (continuous_id.matrix_map c) Y)
theorem map_exp_zero {𝕜 : Type} [RCLike 𝕜] (p : InfiniteAdeleSpace F →+* 𝕜) (c : Continuous p) (Y : Lie F n) (h : Y.map p = 0) :
    1 = GeneralLinearGroup.map p (Matrix.isUnit_exp Y).unit :=
  Eq.symm ((map_exp p c Y 0 h).trans (Units.ext ((IsUnit.unit_spec _).trans (@NormedSpace.exp_zero _ _ _ (_)))))
omit [NumberField F] in
theorem cR (w : RealPlace F) : Continuous (pR w) := (continuous_apply w).comp continuous_fst
omit [NumberField F] in
theorem cC (w : ComplexPlace F) : Continuous (complexPlaceProjection₂ w) := (continuous_apply w).comp continuous_snd

theorem exp_real (w : RealPlace F) (X : Matrix (Fin n) (Fin n) ℝ) (Y : Lie F n) (h : X.map (iR w) = Y) :
    emb (iR w) (Matrix.isUnit_exp X).unit = (Matrix.isUnit_exp Y).unit := by
  subst h
  refine arch_ext (fun v => ?_) fun v => (map_emb_one (iR w) (complexPlaceProjection₂ v) (fun _ => rfl) _).trans (map_exp_zero _ (cC v) _ rfl)
  by_cases c : v = w
  · subst c
    have e : ∀ x, pR v (iR v x) = x := fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂]
    exact (map_emb_self _ _ e _).trans (map_exp _ (cR v) _ _ (Matrix.ext fun a b => e _)).symm
  · have e : ∀ x, pR v (iR w x) = 0 := fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂, c]
    exact (map_emb_one _ _ e _).trans (map_exp_zero _ (cR v) _ (Matrix.ext fun a b => e _))
theorem exp_complex (w : ComplexPlace F) (X : Matrix (Fin n) (Fin n) ℂ) (Y : Lie F n) (h : X.map (iC w) = Y) :
    emb (iC w) (Matrix.isUnit_exp X).unit = (Matrix.isUnit_exp Y).unit := by
  subst h
  refine arch_ext (fun v => (map_emb_one (iC w) (pR v) (fun _ => rfl) _).trans (map_exp_zero _ (cR v) _ rfl)) fun v => ?_
  by_cases c : v = w
  · subst c
    have e : ∀ x, complexPlaceProjection₂ v (iC v x) = x := fun x => by simp [complexPlaceProjection_apply, iC_eq_zero_single]
    exact (map_emb_self _ _ e _).trans (map_exp _ (cC v) _ _ (Matrix.ext fun a b => e _)).symm
  · have e : ∀ x, complexPlaceProjection₂ v (iC w x) = 0 := fun x => by simp [complexPlaceProjection_apply, iC_eq_zero_single, c]
    exact (map_emb_one _ _ e _).trans (map_exp_zero _ (cC v) _ (Matrix.ext fun a b => e _))

theorem lie_real (w : RealPlace F) (X : Matrix (Fin n) (Fin n) ℝ) (φ : G F n → ℂ) : lie (realPlaceEmbedding₂ w) X φ = D (X.map (iR w)) φ := by
  refine funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t : ℝ => congrArg (fun z => φ (g * z)) ?_)
  exact (jRe_eq w _).trans (congrArg jArch (exp_real w _ _ (Matrix.ext fun a b => AutomorphicRepComparison.Z.P.iR_map_smul w t _)))
theorem lie_complex (w : ComplexPlace F) (X : Matrix (Fin n) (Fin n) ℂ) (φ : G F n → ℂ) : lie (complexPlaceAdelicEmbedding w) X φ = D (X.map (iC w)) φ := by
  refine funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t : ℝ => congrArg (fun z => φ (g * z)) ?_)
  exact (jCo_eq w _).trans (congrArg jArch (exp_complex w _ _ (Matrix.ext fun a b => AutomorphicRepComparison.Z.P.iC_map_smul w t _)))
theorem lie_all : AtInf (F := F) (n := n) fun _ _ j => ∀ X, ∃ Y, ∀ φ, lie j X φ = D Y φ :=
  FlathDecomposition.Groups.atInf_of (fun w X => ⟨_, lie_real w X⟩) (fun w X => ⟨_, lie_complex w X⟩)
    fun w X => ⟨_, fun φ => (FlathDecomposition.Groups.lie_conj _ _ X φ).trans (lie_complex w _ φ)⟩

theorem rules {A : Type} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (c : ∀ x y, τ (x * y) = τ (y * x)) (s : ∀ x, τ (star x) = τ x) {r : ℕ} (e : Fin r → A) (h : ∀ x, x = ∑ i, τ (star x * e i) • e i) :
    Submodule.span ℝ (Set.range e) = ⊤ ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Φ : A →ₗ[ℝ] A →ₗ[ℝ] V),
      ∑ i, Φ (star (e i)) (star (e i)) = ∑ i, Φ (e i) (e i) ∧
      ∀ Y, ∑ i, Φ (Y * e i) (star (e i)) = ∑ i, Φ (e i) (star (e i) * Y) ∧ ∑ i, Φ (e i * Y) (star (e i)) = ∑ i, Φ (e i) (Y * star (e i)) := by
  let σ : A →ₗ[ℝ] A := { toFun := star, map_add' := star_add, map_smul' := fun a x => by simp }
  let B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ := ((LinearMap.mul ℝ A).comp σ).compr₂ τ
  have hB : ∀ x y, B x y = τ (star x * y) := fun _ _ => rfl
  replace h : ∀ x, x = ∑ i, B x (e i) • e i := h
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun V _ _ Φ => ⟨?_, fun Y => ⟨?_, ?_⟩⟩⟩
  · rw [h x]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simpa [σ] using adj h star star (fun x y => by rw [hB, hB, star_star, star_star, c]) (Φ.compl₂ σ)
  · simpa [σ] using adj h (Y * ·) (star Y * ·) (fun x y => by
      rw [hB, hB, ← s]; simp only [star_mul, star_star, mul_assoc]) (Φ.compl₂ σ)
  · simpa [σ] using adj h (· * Y) (· * star Y) (fun x y => by
      rw [hB, hB, ← s]; simp only [star_mul, star_star]; rw [← mul_assoc, c, mul_assoc]) (Φ.compl₂ σ)

def std : RealPlace F ⊕ ComplexPlace F ⊕ ComplexPlace F → InfiniteAdeleSpace F
  | .inl w => iR w 1
  | .inr (.inl w) => iC w 1
  | .inr (.inr w) => iC w Complex.I
theorem std_expand (x : InfiniteAdeleSpace F) : x = ∑ u, sg _ _ (star x * std u) • std u := by
  have a (w : RealPlace F) : sg _ _ (star x * iR w 1) = x.1 w := by simp [sg, realPlaceInclusion_apply₂, Pi.single_apply]
  have b (w : ComplexPlace F) (z : ℂ) : sg _ _ (star x * iC w z) = (star (x.2 w) * z).re := by
    simp [sg, iC_eq_zero_single, Pi.single_apply, apply_ite Complex.re]
  simp only [Fintype.sum_sum_type, std, a, b]
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · simp [Prod.fst_sum, realPlaceInclusion_apply₂, iC_eq_zero_single, Pi.single_apply]
  · simp [Prod.snd_sum, realPlaceInclusion_apply₂, iC_eq_zero_single, Pi.single_apply]

structure Frame {r : ℕ} (e : Fin r → Lie F n) : Prop where
  cas : IsCasimirFamily e
  place (i) : (∃ (w : _) (X : Matrix (Fin n) (Fin n) ℝ), e i = X.map (iR w)) ∨ ∃ (w : _) (X : Matrix (Fin n) (Fin n) ℂ), e i = X.map (iC w)
  casimir (φ) : IsSmoothWithLevel φ → CasimirOperator₃ e φ = (-2 : ℂ) • total φ

theorem single_map {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (a b : Fin n) (x : A) : (single a b x).map ι = single a b (ι x) :=
  Matrix.ext fun i j => by rw [map_apply, single_apply, single_apply, apply_ite ι, map_zero]

theorem frame [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties F] (h3 : St_lie F n) : ∃ (r : ℕ) (e : Fin r → Lie F n), Frame e := by
  let I := (RealPlace F ⊕ ComplexPlace F ⊕ ComplexPlace F) × Fin n × Fin n
  let E : I → Lie F n := fun i => single i.2.1 i.2.2 (std i.1)
  let s := (Fintype.equivFin I).symm
  refine ⟨_, fun i => E (s i), rules (A := Lie F n) ((sg _ _).comp (traceLinearMap (Fin n) ℝ _)) (fun x y => ?_) (fun x => ?_) _ fun x => ?_, fun i => ?_, fun φ c => ?_⟩
  · simp only [LinearMap.comp_apply, traceLinearMap_apply]; rw [trace_mul_comm]
  · simp only [LinearMap.comp_apply, traceLinearMap_apply]; rw [star_eq_conjTranspose, trace_conjTranspose, mixedFunctional_star]
  · rw [s.sum_comp fun i => ((sg _ _).comp (traceLinearMap (Fin n) ℝ _)) (star x * E i) • E i]
    have t (i : I) : ((sg _ _).comp (traceLinearMap (Fin n) ℝ _)) (star x * E i) = sg _ _ (star (x i.2.1 i.2.2) * std i.1) := by
      simp only [LinearMap.comp_apply, traceLinearMap_apply, E]
      rw [trace_mul_single]; rfl
    simp only [t]
    refine Matrix.ext fun a b => (std_expand (x a b)).trans ?_
    rw [Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
    · simp [E]
    · rintro ⟨a', b'⟩ - ne
      have : ¬(a' = a ∧ b' = b) := fun q => ne (Prod.ext q.1 q.2)
      simp [E, this]
    · simp
  · rcases h : s i with ⟨w | w | w, a, b⟩
    · exact .inl ⟨w, _, (single_map (iR w) a b 1).symm⟩
    · exact .inr ⟨w, _, (single_map (iC w) a b 1).symm⟩
    · exact .inr ⟨w, _, (single_map (iC w) a b Complex.I).symm⟩
  · obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
    lift φ to P using (hP _).2 c
    have st (a b : Fin n) (x : InfiniteAdeleSpace F) : star (single a b x : Lie F n) = single b a (star x) := conjTranspose_single ..
    have z (ψ : P) : D 0 ψ.1 = 0 := by rw [← hd, map_zero]; rfl
    have ng (X Y) : D X (D (-Y) φ.1) = -D X (D Y φ.1) := by
      rw [← hd, ← hd, ← hd, ← hd, map_neg, LinearMap.neg_apply, map_neg]; rfl
    have R (w : RealPlace F) : (-2 : ℂ) • laplacian (realPlaceEmbedding₂ w) φ.1 = ∑ p : Fin n × Fin n, D (E (.inl w, p)) (D (star (E (.inl w, p))) φ.1) := funext fun g => by
      simp only [Pi.smul_apply, smul_eq_mul, laplacian, lie_real, single_map, Fintype.sum_prod_type, Finset.sum_apply, E, std, st, ← FlathDecomposition.Groups.iR_map_star, star_one,
        RCLike.I_to_real, single_zero, Matrix.map_zero _ (map_zero (iR w)), z, show D (0 : Lie F n) (0 : G F n → ℂ) = 0 from z 0, Pi.zero_apply, sub_zero]
      ring
    have C (w : ComplexPlace F) : (-2 : ℂ) • laplacian (complexPlaceAdelicEmbedding w) φ.1 = ∑ p : Fin n × Fin n, D (E (.inr (.inl w), p)) (D (star (E (.inr (.inl w), p))) φ.1) +
        ∑ p : Fin n × Fin n, D (E (.inr (.inr w), p)) (D (star (E (.inr (.inr w), p))) φ.1) := funext fun g => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, laplacian, lie_complex, single_map, Fintype.sum_prod_type, Finset.sum_apply, E, std, st, ← FlathDecomposition.Groups.iC_map_star, star_one,
        RCLike.I_to_complex, Complex.star_def, Complex.conj_I, map_neg, ← single_neg, ng, Pi.neg_apply, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      ring
    rw [CasimirOperator₃, s.sum_comp fun i => D (E i) (D (star (E i)) φ.1), Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type, total, smul_add,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [R, C]

end MainClauses.ArithmeticGeometry.Congruence.Spec
