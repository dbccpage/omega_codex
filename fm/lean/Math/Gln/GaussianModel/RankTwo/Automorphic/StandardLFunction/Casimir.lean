import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.EntireContinuation
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Vectors ComplexConjugate MeasureTheory
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Complex (I)
open scoped Classical Matrix.Norms.Operator
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {φ : Fn F} {σ τ : F →+* ℂ} {ℓ : Fn F →ₗ[ℂ] ℂ} {a : ℂ} {μ ν : (F →+* ℂ) → ℂ}

theorem Base.lie (b : Base R φ) (σ X) : Base R (lie σ X φ) := ⟨b.has.lie σ X, fun g k m => by
  rw [← rightBy_apply, b.has.smooth.rightBy_lie, show rightBy k φ = φ from DFunLike.ext _ _ (b.right · m), map_inv, (mem_congruence.1 m).1]; simp⟩

theorem Base.arch (b : Base R φ) (y) : Base R (rightBy (archGL y) φ) := ⟨b.has.right (by simp), fun g k m => by
  rw [rightBy_apply, mul_assoc, ← archGL_comm (mem_congruence.1 m).1, ← mul_assoc, b.right _ m, rightBy_apply]⟩

def Weight (R : Space f) (ℓ : Fn F →ₗ[ℂ] ℂ) (σ : F →+* ℂ) (a : ℂ) : Prop := ∀ φ, R.Has ∅ φ → ℓ (lieH σ φ) = a * ℓ φ

theorem Weight.comp (w : Weight R ℓ σ a) (τ) : Weight R (ℓ ∘ₗ lieE τ) σ (if σ = τ then a - 2 else a) := fun φ m => by
  have e := congr(ℓ ($(lie_bracket σ τ !![1, 0; 0, -1] !![0, 1; 0, 0]) φ))
  rw [show (!![1, 0; 0, -1] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, -1] : Matrix _ _ ℂ) = (2 : ℂ) • !![0, 1; 0, 0] by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num, map_smul] at e
  replace w := w _ (m.lie τ !![0, 1; 0, 0])
  split_ifs at e ⊢ with h <;> simp only [lieE, lieH, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    map_sub, map_smul, map_zero, smul_eq_mul] at e w ⊢ <;> subst_vars <;> linear_combination w - e

def quadratic (R : Space f) (σ : F →+* ℂ) (a : ℂ) : ℂ := (R.casimir σ - a ^ 2 + 2 * a) / 4

theorem Weight.casimir (w : Weight R ℓ σ a) (m : R.Has ∅ φ) : ℓ (lieE σ (lieF σ φ)) = quadratic R σ a * ℓ φ := by
  have e := congrArg ℓ (m.casimir σ)
  simp [Vectors.casimir, w _ m, w (lieH σ φ) (m.lie ..)] at e
  rw [quadratic]; linear_combination e / 4

def twice (X : Matrix (Fin 2) (Fin 2) ℂ) (l : List (F →+* ℂ)) (φ : Fn F) : Fn F := l.foldr (fun σ φ => lie σ X (lie σ X φ)) φ

theorem Base.twice (b : Base R φ) (X l) : Base R (twice X l φ) := by
  induction l with
  | nil => exact b
  | cons σ l h => exact (h.lie σ X).lie σ X

theorem weight_twice {l : List (F →+* ℂ)} (n : l.Nodup) (w : ∀ σ ∈ l, Weight R ℓ σ (μ σ)) (m : R.Has ∅ φ) :
    ℓ (twice !![0, 1; 0, 0] l (twice !![0, 0; 1, 0] l.reverse φ)) = (l.map fun σ => quadratic R σ (μ σ - 2) * quadratic R σ (μ σ)).prod * ℓ φ := by
  induction n generalizing ℓ φ with
  | nil => simp [twice]
  | @cons σ l n _ ih =>
    have a := ih (ℓ := (ℓ ∘ₗ lieE σ) ∘ₗ lieE σ) (fun τ i => by simpa only [ite_eq_right (n τ i).symm] using ((w τ (.tail _ i)).comp σ).comp σ)
      ((m.lie σ !![0, 0; 1, 0]).lie σ !![0, 0; 1, 0])
    have b := ((w σ (.head _)).comp σ).casimir (m.lie σ !![0, 0; 1, 0])
    have c := (w σ (.head _)).casimir m
    simp only [twice, List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, LinearMap.comp_apply, lieE, lieF, ite_true, List.map_cons, List.prod_cons] at a b c ⊢
    rw [a, b, c]; ring

theorem Base.weyl_twice (b : Base R φ) (l) : rightBy (archGL weylGL) (Standard.twice !![0, 1; 0, 0] l φ) = Standard.twice !![0, 0; 1, 0] l (rightBy (archGL weylGL) φ) := by
  have e {φ : Fn F} (s : Smooth φ) (σ) : rightBy (archGL weylGL) (Vectors.lie σ !![0, 1; 0, 0] φ) = -Vectors.lie σ !![0, 0; 1, 0] (rightBy (archGL weylGL) φ) := by
    rw [s.rightBy_lie, map_inv, arch_archGL, ← LinearMap.neg_apply, ← map_neg]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, weylGL]
  induction l with
  | nil => rfl
  | cons σ l h => exact (e (smooth_lie σ _ (Standard.twice _ l φ)) σ).trans (by rw [e (b.twice _ l).has.smooth, h, map_neg, neg_neg]; rfl)

theorem prod_norm_embAt (y : mixedSpace F) : ∏ σ, ‖embAt σ y‖ = mixedEmbedding.norm y := by
  simp only [norm_embAt]
  rw [← Finset.prod_fiberwise' _ InfinitePlace.mk (mixedEmbedding.normAtPlace · y)]
  simp [mixedEmbedding.norm_apply, ← InfinitePlace.card_filter_mk_eq]

theorem Base.W_twice (b : Base R φ) {l : List (F →+* ℂ)} (p : l.Perm Finset.univ.toList) (y) : W (Standard.twice !![0, 1; 0, 0] l φ) (diagonalGL y 1) =
    (∏ _ : F →+* ℂ, 2 * Real.pi * I) ^ 2 * mixedEmbedding.norm (GaussianFoundations.Ideles.arch y.1) ^ 2 * W φ (diagonalGL y 1) := by
  have real (y : mixedSpace F) : conj (∏ σ, embAt σ y) = ∏ σ, embAt σ y := by
    simpa only [embAt_conjugate, map_prod] using (ComplexEmbedding.involutive_conjugate F).bijective.prod_comp (embAt · y)
  rw [← prod_norm_embAt, ← norm_prod, ← Complex.conj_mul', real, ← sq, ← mul_pow, ← Finset.prod_mul_distrib, ← Finset.prod_map_toList, ← (p.map _).prod_eq]
  refine l.rec (by simp [Standard.twice]) fun σ l h => (((b.twice !![0, 1; 0, 0] l).lie σ !![0, 1; 0, 0]).has.whittaker_lieE σ y).trans ?_
  rw [← lieE, (b.twice _ l).has.whittaker_lieE, h, List.map_cons, List.prod_cons]; ring

def expUnit (z : mixedSpace F) : (mixedSpace F)ˣ := (NormedSpace.isUnit_exp z).unit

theorem embAt_expUnit (σ) (z : mixedSpace F) : embAt σ (expUnit z).1 = (embAt σ z).exp :=
  (NormedSpace.map_exp (embAt σ) (embAt σ).toLinearMap.continuous_of_finiteDimensional z).trans (by rw [Complex.exp_eq_exp_ℂ])

theorem pos_expUnit (z : mixedSpace F) : pos (archIdele (expUnit z) : Class F) = -∑ σ, embAt σ z := by
  rw [← (Complex.conj_eq_iff_re (z := ∑ σ, embAt σ z)).1 (by
    simpa only [embAt_conjugate, map_sum] using (ComplexEmbedding.involutive_conjugate F).bijective.sum_comp (embAt · z)), pos_mk, inorm_eq]
  simp [← prod_norm_embAt, embAt_expUnit, Complex.norm_exp, ← Real.exp_sum]

def HasType (χ : Class F →ₜ* Circle) (μ : (F →+* ℂ) → ℂ) : Prop := ∀ z, χ (archIdele (expUnit z)) = Complex.exp (∑ σ, μ σ * embAt σ z)

theorem HasType.mul {χ χ'} (h : HasType χ μ) (k : HasType χ' ν) : HasType (χ * χ') (μ + ν) := fun z => by
  simp [h z, k z, add_mul, Finset.sum_add_distrib, Complex.exp_add]

theorem exists_hasType_of_atInf_eq {χ : Class F →ₜ* Circle} {t : _ → ℝ} {n : _ → ℤ} (h : ∀ w u, χ (atInf w u) = GaussianFoundations.HeckeCharacters₂.archimedeanCharacter₂ w (t w) (n w) u) :
    ∃ μ, HasType χ μ ∧ ∀ σ, ‖μ σ‖ ≤ |t (.mk σ)| + |(n (.mk σ) : ℝ)| := by
  refine ⟨fun σ => ∑ w : InfinitePlace F, ((if σ = w.embedding then (t w * I + n w) / 2 else 0) + if σ = ComplexEmbedding.conjugate w.embedding then (t w * I - n w) / 2 else 0),
    fun z => ?_, fun σ => ?_⟩
  · have e (w) (y : Idele F) : InfinitePlace.Completion.extensionEmbedding w (inf w y) = embAt w.embedding (arch y.1) := by
      obtain r | r := w.isReal_or_isComplex
      exacts [((embAt_real ⟨w, r⟩ _).trans (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply r _)).symm, (embAt_complex ⟨w, r⟩ (arch y.1)).symm]
    refine (congrArg Subtype.val (eq_prod (GaussianFoundations.HeckeCharacters₂.pull χ) _)).trans ?_
    replace h : ∀ w u, GaussianFoundations.HeckeCharacters₂.pull χ (atInf w u) = _ := h
    simp only [h, fin_archIdele, map_one, finprod_one, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm, Complex.exp_sum]
    refine (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun w _ => (GaussianFoundations.HeckeCharacters₂.waveAt_apply ..).trans ?_)
    rw [e, arch_archIdele, embAt_expUnit, GaussianFoundations.HeckeCharacters₂.unitaryChar_exp, Circle.coe_exp]
    simp [add_mul, Finset.sum_add_distrib, embAt_conjugate, Complex.re_eq_add_conj, Complex.im_eq_sub_conj]; congr 1; field
  have le (p : Prop) [Decidable p] (z : ℂ) : ‖if p then z else 0‖ ≤ ‖z‖ := by split_ifs <;> simp
  beta_reduce
  grw [Fintype.sum_eq_single (.mk σ) fun w n => by rw [ite_eq_right, ite_eq_right, add_zero] <;> rintro rfl <;> simp at n, norm_add_le, le, le, norm_div, norm_div, norm_add_le, norm_sub_le]
  simp

theorem torus_rep {S} (m : IsVector f S φ) (y : Idele F) : φ (diagonalGL (classRep y) 1) = φ (diagonalGL y 1) := by
  obtain ⟨b, (e : diag b = _)⟩ := QuotientGroup.eq_iff_div_mem.1 (mk_classRep (y : Class F))
  rw [← m.left (diagonalGL b 1) (diagonalGL y 1), map_diagonalGL, diagonalGL_mul, map_one, one_mul, ← mul_eq_of_eq_div e]; rfl

namespace Twist
variable (X : Twist f)

theorem exists_linear (R : Space f) (s) : ∃ ℓ : Fn F →ₗ[ℂ] ℂ, ∀ {φ}, R.Has X.S φ → ℓ φ = X.period φ s := by
  let ℓ : R.vectors X.S →ₗ[ℂ] ℂ :=
    { toFun φ := X.period φ s
      map_add' a b := by simpa [period, add_mul] using integral_add (X.integrable_period a.2.1 s) (X.integrable_period b.2.1 s)
      map_smul' c a := by simp [period, mul_assoc, integral_const_mul] }
  exact ℓ.exists_extend.imp fun _ e φ m => LinearMap.congr_fun e ⟨φ, m⟩

theorem period_der (h : HasType X.χ μ) (m : R.Has X.S φ) (z s) :
    X.period (der !![z, 0; 0, 0] φ) s = (∑ σ, (1 / 2 - s - μ σ) * embAt σ z) * X.period φ s := by
  let u (t : ℝ) := archIdele (expUnit (t • z))
  have e (t : ℝ) : X.quasi s (u t) * Complex.exp (t * ∑ σ, (1 / 2 - s - μ σ) * embAt σ z) = 1 := by
    simp only [quasi, u, h _, pos_expUnit, ← Complex.exp_add, map_smul, Complex.real_smul, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero fun _ _ => by ring, Complex.exp_zero]
  generalize ∑ σ, (1 / 2 - s - μ σ) * embAt σ z = a at e
  let G (φ : Fn F) (t : ℝ) (c) := φ (diagonalGL (classRep c) 1 * archGL (diagonalGL (expUnit (t • z)) 1)) * X.quasi s c
  have eq {φ} (m : R.Has X.S φ) (t) : G φ t = fun c => φ (diagonalGL (classRep (c * u t)) 1) * X.quasi s (c * u t) * Complex.exp (t * a) := funext fun c => by
    have := torus_rep m.1 (classRep c * u t)
    rw [QuotientGroup.mk_mul, mk_classRep] at this
    simp only [this, quasi_mul, mul_assoc, e, G, archGL_diagonal, diagonalGL_mul, map_one, mul_one]; rfl
  have i {φ} (m : R.Has X.S φ) (t) : Integrable (G φ t) := eq m t ▸ ((X.integrable_period m.1 s).comp_mul_right _).mul_const _
  obtain ⟨n, M, p, small⟩ := exists_small (m.der !![z, 0; 0, 0]).1 (A := |1 / 2 - s.re| + 1) (by positivity)
  have near := (Continuous.tendsto (f := fun t : ℝ => Real.exp ‖t * ∑ σ, embAt σ z‖ * ‖Complex.exp (t * a)‖) (by fun_prop) 0).eventually_le_const (u := 2) (by simp)
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G (der !![z, 0; 0, 0] φ)) near (.of_forall (i m · |>.1)) (i m 0) (i (m.der _) 0).1 (.of_forall fun c t l => ?_)
    ((integrable_exp_pos.const_mul M).mul_const 2) (.of_forall fun c t _ => (m.smooth.hasDerivAt (c := fun t => diagonalGL (expUnit (t • z)) 1) ?_ _).mul_const _)).2
  · have int {φ} (m : R.Has X.S φ) (t) : ∫ c, G φ t c = X.period φ s * Complex.exp (t * a) := by
      rw [eq m, integral_mul_const]; exact congrArg (· * _) (integral_mul_right_eq_self (fun c => φ (diagonalGL (classRep c) 1) * X.quasi s c) _)
    simp only [int m, int (m.der _)] at d
    simpa [mul_comm a] using d.unique ((hasDerivAt_mul_const a).cexp.const_mul (X.period φ s)).comp_ofReal
  · have le := X.torus_le small p le_rfl (classRep (c * u t))
    have : -|pos (c * (u t : Class F))| ≤ -|pos c| + ‖(pos (u t : Class F) : ℂ)‖ := by simp; grind
    grw [eq (m.der _), norm_mul, (congrArg (fun c' => ‖_ * X.quasi s c'‖) (mk_classRep _)).ge.trans le, mk_classRep, this, ← l.out, pos_expUnit, Real.exp_add]; simp [Finset.mul_sum, mul_assoc]
  simpa [expUnit, hasDerivAt_const] using hasDerivAt_exp_smul_const z t

theorem exists_weight (h : HasType X.χ μ) (R : Space f) {x} (l : Local X.S x) (s) : ∃ ℓ : Fn F →ₗ[ℂ] ℂ,
    (∀ {φ}, Base R φ → ℓ φ = X.period (rightBy (upperRightHom x) φ) s) ∧ ∀ σ, Weight R ℓ σ (2 * (1 / 2 - s - μ σ) - R.centre σ) := by
  obtain ⟨ℓ, e⟩ := X.exists_linear R s
  refine ⟨ℓ ∘ₗ (rightBy (upperRightHom x)).toLinearMap, fun b => e (b.upper l), fun σ φ m₀ => ?_⟩
  have m := (m₀.mono X.S.empty_subset).right (h := upperRightHom x) fun v n _ => by rw [map_upper, l.2 v n, AddChar.map_zero_eq_one]; exact one_mem _
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, lieH, m₀.smooth.rightBy_lie, map_inv, map_upper, l.1, AddChar.map_zero_eq_one, inv_one, Units.val_one,
    Matrix.map_one _ (map_zero (embAt σ)) (map_one _), one_mul, mul_one]
  generalize rightBy _ φ = φ at m
  have := Fintype.linearIndependent_iffₛ.1 ((linearIndependent_monoidHom F ℂ).comp (fun σ : F →+* ℂ => (σ : F →* ℂ)) RingHom.coe_monoidHom_injective)
    (fun σ => ℓ (lie σ !![1, 0; 0, 0] φ)) (fun σ => (1 / 2 - s - μ σ) * ℓ φ) (funext fun a => by
      have d := X.period_der h m (mixedEmbedding F a) s
      have k (σ) : !![mixedEmbedding F a, 0; 0, 0].map (embAt σ) = σ a • !![1, 0; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← e m, ← e (m.der _), der_eq_sum] at d
      simp only [k, map_smul] at d
      rw [Finset.sum_mul] at d; simpa [mul_comm, mul_left_comm, mul_assoc] using d) σ
  rw [show (!![1, 0; 0, -1] : Matrix _ _ ℂ) = (2 : ℂ) • !![1, 0; 0, 0] - 1 by ext i j; fin_cases i <;> fin_cases j <;> norm_num]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, m.centre, this, smul_eq_mul]; ring

end Automorphic.Standard.Twist
