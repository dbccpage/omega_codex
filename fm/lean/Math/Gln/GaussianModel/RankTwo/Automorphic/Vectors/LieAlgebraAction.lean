import Gln.GaussianModel.RankTwo.Automorphic.Vectors.RightDerivatives

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {φ : Fn F} (σ τ : F →+* ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ)

def atReal (w : {w : InfinitePlace F // w.IsReal}) : mixedSpace F →ₐ[ℝ] ℂ := (Algebra.ofId ℝ ℂ).comp ((Pi.evalAlgHom ℝ _ w).comp (.fst ..))
def atComplex (w : {w : InfinitePlace F // w.IsComplex}) : mixedSpace F →ₐ[ℝ] ℂ := (Pi.evalAlgHom ℝ _ w).comp (.snd ..)

theorem exists_embAt : ∃ e : mixedSpace F →ₐ[ℝ] ℂ, (∀ a, e (mixedEmbedding F a) = σ a) ∧ ∀ x, ‖e x‖ = mixedEmbedding.normAtPlace (.mk σ) x := by
  have (w : InfinitePlace F) : ∃ e : mixedSpace F →ₐ[ℝ] ℂ, (∀ a, e (mixedEmbedding F a) = w.embedding a) ∧ ∀ x, ‖e x‖ = mixedEmbedding.normAtPlace w x := by
    obtain h | h := w.isReal_or_isComplex
    · exact ⟨atReal ⟨w, h⟩, by simp [atReal, mixedEmbedding.normAtPlace_apply_of_isReal h]⟩
    · exact ⟨atComplex ⟨w, h⟩, by simp [atComplex, mixedEmbedding.normAtPlace_apply_of_isComplex h]⟩
  obtain ⟨e, a, b⟩ := this (.mk σ)
  obtain h | h := InfinitePlace.embedding_mk_eq σ <;> rw [h] at a
  exacts [⟨e, a, b⟩, ⟨Complex.conjAe.toAlgHom.comp e, by simp [a, b]⟩]

def embAt : mixedSpace F →ₐ[ℝ] ℂ := (exists_embAt σ).choose

@[simp] theorem embAt_embedding (a : F) : embAt σ (mixedEmbedding F a) = σ a := (exists_embAt σ).choose_spec.1 a
theorem norm_embAt (x) : ‖embAt σ x‖ = mixedEmbedding.normAtPlace (.mk σ) x := (exists_embAt σ).choose_spec.2 x

theorem embAt_eq (e : mixedSpace F →ₐ[ℝ] ℂ) (h : ∀ a, e (mixedEmbedding F a) = σ a) (x) : embAt σ x = e x :=
  congr($((mixedEmbedding.latticeBasis F).ext (f₁ := (embAt σ).toLinearMap) (f₂ := e.toLinearMap) (by simp [h])) x)

theorem embAt_real (w : {w : InfinitePlace F // w.IsReal}) (x) : embAt w.1.embedding x = x.1 w := embAt_eq _ (atReal w) (by simp [atReal]) x
theorem embAt_complex (w : {w : InfinitePlace F // w.IsComplex}) (x) : embAt w.1.embedding x = x.2 w := embAt_eq _ (atComplex w) (by simp [atComplex]) x
theorem embAt_conjugate (x) : embAt (ComplexEmbedding.conjugate σ) x = conj (embAt σ x) := embAt_eq _ (Complex.conjAe.toAlgHom.comp (embAt σ)) (by simp) x

variable (F) in
theorem independent_embAt : LinearIndependent ℂ fun σ : F →+* ℂ => (embAt σ).toLinearMap :=
  (linearIndependent_algHom_toLinearMap ℝ _ ℂ).comp embAt fun σ τ e => RingHom.ext fun a => by simpa using congr($e (mixedEmbedding F a))

variable (F) in
theorem exists_lie : ∃ L : (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (Fn F), ∀ X, der X = ∑ σ, L σ (X.map (embAt σ)) := by
  let b := Module.finBasis ℝ (mixedSpace F)
  choose c e using fun k => (Submodule.top_le_span_range_iff_forall_exists_fun ℂ).1 ((independent_embAt F).span_eq_top_of_card_eq_finrank
    (by rw [Module.finrank_linearMap_self, mixedEmbedding.finrank, Embeddings.card])).ge (Algebra.linearMap ℝ ℂ ∘ₗ b.coord k)
  have this (i j x) : der (Matrix.single i j x) = ∑ σ : F →+* ℂ, embAt σ x • ∑ k, c k σ • der (Matrix.single i j (b k)) := by
    have this (k) : ∑ σ, embAt σ x * c k σ = b.repr x k := by simpa [mul_comm] using congr($(e k) x)
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, this]
    exact (congrArg (der ∘ₗ Matrix.singleLinearMap ℝ i j) (b.sum_repr x).symm).trans (by simp only [map_sum, map_smul]; rfl)
  refine ⟨fun σ => ∑ i, ∑ j, (Matrix.entryLinearMap ℂ ℂ i j).smulRight (∑ k, c k σ • der (Matrix.single i j (b k))), fun X => ?_⟩
  nth_rw 1 [X.matrix_eq_sum_single]
  simp only [Fin.sum_univ_two, map_add, this _ _ (X _ _), ← Finset.sum_add_distrib]; rfl

def lie : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (Fn F) := (exists_lie F).choose σ

theorem der_eq_sum (X : Mat F) : der X = ∑ σ, lie σ (X.map (embAt σ)) := (exists_lie F).choose_spec X

def lieSum : ((F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] Module.End ℂ (Fn F) := ∑ σ, lie σ ∘ₗ .proj σ

def complexify : Mat F →+* (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ := RingHom.pi fun σ => (embAt σ).toRingHom.mapMatrix

theorem lieSum_single : lieSum (Pi.single σ X) = lie σ X := by simp [lieSum, Pi.single_apply, apply_ite]
theorem lieSum_complexify (X : Mat F) : lieSum (complexify X) = der X := by rw [der_eq_sum, lieSum, LinearMap.sum_apply]; rfl

@[elab_as_elim] theorem lie_induction {P : ((F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ) → Prop} (real : ∀ X, P (complexify X))
    (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (c : ℂ) a, P a → P (c • a)) (a) : P a := by
  have zero : P 0 := by simpa using real 0
  have (i j) (z : (F →+* ℂ) → ℂ) : P fun σ => Matrix.single i j (z σ) := by
    have i' : LinearIndependent ℂ fun (σ : F →+* ℂ) x => embAt σ x :=
      (independent_embAt F).map' (LinearMap.ltoFun ℝ _ ℂ ℂ) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
    induction (span_flip_eq_top_iff_linearIndependent.2 i').ge (Submodule.mem_top (x := z)) using Submodule.span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; convert real (Matrix.single i j x); simp [complexify, flip]
    | zero => simpa using! zero
    | add _ _ _ _ p q => simpa [Matrix.single_add] using! add _ _ p q
    | smul c _ _ p => simpa [Pi.smul_def] using smul c _ p
  convert Finset.sum_induction (s := .univ) _ P add zero fun i _ => Finset.sum_induction (s := .univ) _ P add zero fun j _ => this i j (a · i j)
  ext1 σ; simpa only [Finset.sum_apply] using (a σ).matrix_eq_sum_single

theorem lie_mem {M : Submodule ℂ (Fn F)} (m : ∀ X, der X φ ∈ M) : lie σ X φ ∈ M := by
  rw [← lieSum_single]; generalize Pi.single (M := fun _ => Matrix (Fin 2) (Fin 2) ℂ) σ X = a
  induction a using lie_induction <;> simp [lieSum_complexify, add_mem, M.smul_mem, *]

theorem smooth_lie (φ : Fn F) : Smooth (lie σ X φ) := lie_mem (M := smooth F) σ X (smooth_der · φ)

theorem lie_bracket : lie σ X * lie τ Y - lie τ Y * lie σ X = if σ = τ then lie σ (X * Y - Y * X) else 0 := by
  have this (a b) : lieSum (F := F) a * lieSum b - lieSum b * lieSum a = lieSum (a * b) - lieSum (b * a) := by
    induction a using lie_induction with
    | add _ _ p q => simp only [map_add, add_mul, mul_add]; linear_combination (norm := abel) p + q
    | smul c _ p => simp only [map_smul, smul_mul_assoc, mul_smul_comm]; linear_combination (norm := module) c • p
    | real X => induction b using lie_induction with
      | add _ _ p q => simp only [map_add, add_mul, mul_add]; linear_combination (norm := abel) p + q
      | smul c _ p => simp only [map_smul, smul_mul_assoc, mul_smul_comm]; linear_combination (norm := module) c • p
      | real Y => simp only [← map_mul, lieSum_complexify, der_bracket, map_sub]
  simp only [← lieSum_single, this]
  split_ifs with e
  · simp only [e, ← Pi.single_mul, Pi.single_sub, map_sub]
  · simp [← Pi.single_mul_left, e, Ne.symm e]

theorem Smooth.rightBy_lie (s : Smooth φ) (h : GA F) :
    rightBy h (lie σ X φ) = lie σ ((map arch h).1.map (embAt σ) * X * (map arch h⁻¹).1.map (embAt σ)) (rightBy h φ) := by
  have this (a) : rightBy h (lieSum a φ) = lieSum (complexify (map arch h).1 * a * complexify (map arch h⁻¹).1) (rightBy h φ) := by
    induction a using lie_induction with
    | add _ _ p q => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, p, q]
    | smul c _ p => simp only [map_smul, smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, p]
    | real X => simp only [← map_mul, lieSum_complexify, s.rightBy_der, ad]
  rw [← lieSum_single, this, ← Pi.single_mul_right, ← Pi.single_mul_left, lieSum_single]; rfl

def lieE := lie σ !![0, 1; 0, 0]
def lieF := lie σ !![0, 0; 1, 0]
def lieH := lie σ !![1, 0; 0, -1]
def casimir : Module.End ℂ (Fn F) := lieH σ * lieH σ - (2 : ℂ) • lieH σ + (4 : ℂ) • (lieE σ * lieF σ)

theorem lie_mul : lie σ X * lie σ Y = lie σ Y * lie σ X + lie σ (X * Y - Y * X) := eq_add_of_sub_eq' ((lie_bracket ..).trans (by simp))

section Algebra
variable {B : Type} [Ring B] [Algebra ℂ B] (L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] B)

theorem exists_entries : ∃ e : Fin 2 → Fin 2 → B, ∀ X, L X = ∑ i, ∑ j, X i j • e i j :=
  ⟨fun i j => L (.single i j 1), fun X => by simp only [← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one, ← X.matrix_eq_sum_single]⟩

theorem quadratic_conj : ∑ i, ∑ j, L (X * .single i j 1 * Y) * L (X * .single j i 1 * Y) =
    ∑ i, ∑ j, L (.single i j 1) * L (X * Y * .single j i 1 * (X * Y)) := by
  obtain ⟨e, h⟩ := exists_entries L
  simp [h, Matrix.mul_apply, mul_add, add_mul]; module

def quadratic : B := ∑ i, ∑ j, L (.single i j 1) * L (.single j i 1)

variable (m : ∀ X Y, L X * L Y = L Y * L X + L (X * Y - Y * X))
include m

theorem quadratic_eq : L !![1, 0; 0, -1] * L !![1, 0; 0, -1] - (2 : ℂ) • L !![1, 0; 0, -1] + (4 : ℂ) • (L !![0, 1; 0, 0] * L !![0, 0; 1, 0]) =
    (2 : ℂ) • quadratic L - L 1 * L 1 := by
  obtain ⟨e, h⟩ := exists_entries L
  have : e 0 1 * e 1 0 = e 1 0 * e 0 1 + (e 0 0 + -e 1 1) := by simpa [h] using m !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp [quadratic, h, this, mul_add, add_mul]; module

theorem commute_quadratic : Commute (quadratic L) (L X) := by
  obtain ⟨e, h⟩ := exists_entries L
  simp only [commute_iff_eq, quadratic, Finset.sum_mul, mul_assoc, m _ X, mul_add]
  simp only [← mul_assoc, m _ X]
  simp [h, Matrix.mul_apply, mul_add, add_mul, mul_assoc]; module

end Algebra

theorem casimir_eq : casimir σ = (2 : ℂ) • quadratic (lie σ) - lie σ 1 * lie σ 1 := quadratic_eq _ (lie_mul σ)

theorem Smooth.rightBy_centre (s : Smooth φ) (h : GA F) : rightBy h (lie σ 1 φ) = lie σ 1 (rightBy h φ) := by
  rw [s.rightBy_lie, mul_one, map_inv]; exact congr(lie σ $((map (embAt σ).toRingHom (map arch h)).mul_inv) _)

theorem Smooth.rightBy_casimir (s : Smooth φ) (h : GA F) : rightBy h (casimir σ φ) = casimir σ (rightBy h φ) := by
  have := congr($(quadratic_conj ((map arch h).1.map (embAt σ)) ((map arch h⁻¹).1.map (embAt σ)) (lie σ)) (rightBy h φ))
  rw [show (map arch h).1.map (embAt σ) * (map arch h⁻¹).1.map (embAt σ) = 1 from (map (embAt σ).toRingHom (map arch h)).mul_inv] at this
  simp only [LinearMap.sum_apply, Module.End.mul_apply, ← s.rightBy_lie, ← (smooth_lie _ _ _).rightBy_lie, one_mul, mul_one] at this
  simp only [casimir_eq, quadratic, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sub, map_smul, map_sum, this,
    (smooth_lie _ _ _).rightBy_centre, s.rightBy_centre]

theorem commute_centre : Commute (lie σ 1) (lie τ X) := sub_eq_zero.1 (by simp [lie_bracket])

variable {σ τ} in
theorem commute_lie (n : σ ≠ τ) : Commute (lie σ X) (lie τ Y) := sub_eq_zero.1 (by simp [lie_bracket, n])

theorem commute_casimir : Commute (casimir σ) (lie τ X) := by
  refine casimir_eq σ ▸ .sub_left (.smul_left ?_ _) (.mul_left (commute_centre ..) (commute_centre ..))
  obtain rfl | n := eq_or_ne σ τ
  · exact commute_quadratic X _ (lie_mul σ)
  · exact .sum_left _ _ _ fun _ _ => .sum_left _ _ _ fun _ _ => .mul_left (commute_lie _ _ n) (commute_lie _ _ n)

end Automorphic.Vectors
