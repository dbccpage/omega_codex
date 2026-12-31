import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.CoefficientModule
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.LocalizationQuotient
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.ClassicalSpaceComparison

theorem mapMatrix_Umat {R R' : Type*} [CommRing R] [CommRing R'] {m : ℕ} (f : R →+* R') (ϖ : R) (s : ℕ)
    (y : PositiveRoot m → R) : f.mapMatrix (ScaledUnipotentMatrix ϖ s y) = ScaledUnipotentMatrix (f ϖ) s (fun q => f (y q)) := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp only [RingHom.mapMatrix_apply, map_apply, umat_apply_of_lt _ _ _ h, map_mul, map_pow]
  · subst h
    simp only [RingHom.mapMatrix_apply, map_apply, (isUni_umat ϖ s y).2, (isUni_umat (f ϖ) s _).2, map_one]
  · simp only [RingHom.mapMatrix_apply, map_apply, (isUni_umat ϖ s y).1 h, (isUni_umat (f ϖ) s _).1 h,
      map_zero]

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def ptOf {s : ℕ} {T : Finset L.Emb} (x : Cos L s) (y : T → PositiveRoot L.m → O) : Pt L s T := (x, y)

def genericFibreMatrix {s : ℕ} {T : Finset L.Emb} (x : Cos L s) (e : T) :
    Matrix (Fin L.m) (Fin L.m) (MvPolynomial (T × PositiveRoot L.m) O) :=
  (MvPolynomial.C : O →+* MvPolynomial (T × PositiveRoot L.m) O).mapMatrix ((L.τ e).mapMatrix x.rep) *
    ScaledUnipotentMatrix (MvPolynomial.C (L.τ e L.ϖp)) s (fun q => MvPolynomial.X (e, q))

theorem genericFibreMatrix_map {s : ℕ} {T : Finset L.Emb} (x : Cos L s) (e : T) {R' : Type*} [CommRing R']
    (f : MvPolynomial (T × PositiveRoot L.m) O →+* R') :
    f.mapMatrix (genericFibreMatrix x e) = (f.comp MvPolynomial.C).mapMatrix ((L.τ e).mapMatrix x.rep) *
      ScaledUnipotentMatrix (f (MvPolynomial.C (L.τ e L.ϖp))) s (fun q => f (MvPolynomial.X (e, q))) := by
  rw [genericFibreMatrix, map_mul, mapMatrix_Umat]
  congr 1

def fibrePolynomial {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ) (x : Cos L s)
    (a : (∀ e : T, Mono (wMult (lam e))) →₀ O) : MvPolynomial (T × PositiveRoot L.m) O :=
  a.sum fun c r => MvPolynomial.C r * ∏ e : T, minorMonomial (wMult (lam e)) (c e) (genericFibreMatrix x e)

theorem fibrePolynomial_map {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ) (x : Cos L s)
    (a : (∀ e : T, Mono (wMult (lam e))) →₀ O) {R' : Type*} [CommRing R']
    (f : MvPolynomial (T × PositiveRoot L.m) O →+* R') :
    f (fibrePolynomial lam x a) = a.sum fun c r => f (MvPolynomial.C r) * ∏ e : T, minorMonomial (wMult (lam e)) (c e)
      ((f.comp MvPolynomial.C).mapMatrix ((L.τ e).mapMatrix x.rep) *
        ScaledUnipotentMatrix (f (MvPolynomial.C (L.τ e L.ϖp))) s (fun q => f (MvPolynomial.X (e, q)))) := by
  rw [fibrePolynomial, map_finsuppSum]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← minorMonomial_mapMatrix₂ f, genericFibreMatrix_map]

theorem eval_fibrePolynomial {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ) (x : Cos L s)
    (a : (∀ e : T, Mono (wMult (lam e))) →₀ O) (y : T × PositiveRoot L.m → O) :
    MvPolynomial.eval y (fibrePolynomial lam x a) =
      (a.sum fun c r => r • clFn lam s T c : PointFunctionSpace L s T O) (ptOf x fun e q => y (e, q)) := by
  have hC : ∀ A : Matrix (Fin L.m) (Fin L.m) O,
      ((MvPolynomial.eval y).comp MvPolynomial.C).mapMatrix A = A := fun A => by
    ext i j; simp
  rw [fibrePolynomial_map]
  simp only [Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, hC, Pi.smul_apply, smul_eq_mul]
  rfl

end
end ChangeOfWeight.ClassicalSpaceComparison
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.GoodLowerTriangular

namespace ChangeOfWeight.ClassicalSpaceComparison
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem infinite_integers_of_charZero [CharZero F] : Infinite O :=
  Infinite.of_injective (Nat.cast : ℕ → O) fun a b hab => by
    have h := congrArg (fun t : O => (t : F)) hab
    simpa using h

theorem exists_umat_eq_unitriangular {m : ℕ} {ϖ : F} (hϖ : ϖ ≠ 0) (s : ℕ) {W : Matrix (Fin m) (Fin m) F} (hW : IsUni W) :
    ScaledUnipotentMatrix ϖ s (fun q : PositiveRoot m => W q.1.1 q.1.2 / ϖ ^ (s * ((q.1.2 : ℕ) - q.1.1))) = W := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [umat_apply_of_lt _ _ _ h]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hϖ)
  · subst h; rw [(isUni_umat _ _ _).2, hW.2]
  · rw [(isUni_umat _ _ _).1 h, hW.1 h]

theorem fib_zero [CharZero F] {s : ℕ} {T : Finset L.Emb} (lam : L.Emb → Fin L.m → ℤ)
    (hτ : ∀ e, L.τ e L.ϖp ≠ 0) {h : PointFunctionSpace L s T O} (hh : h ∈ classicalSpace lam s T) (x : Cos L s)
    (h0 : ∀ y, h (ptOf x y) = 0) (p : Pt L s T) : h p = 0 := by
  have := infinite_integers_of_charZero (F := F) (O := O)
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hh
  have hQ : fibrePolynomial lam x a = 0 := MvPolynomial.funext fun y => by
    rw [eval_fibrePolynomial, map_zero]; exact h0 _
  have hAu : ∀ e : T, IsUni (omap O L.m ((L.τ e).mapMatrix x.rep)) :=
    fun e => uni_map' _ (uni_map' _ x.rep_uni)
  have hWu : ∀ e : T, IsUni ((omap O L.m ((L.τ e).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p e)) :=
    fun e => uni_mul (uni_inv (hAu e)) (uni_map' _ (pointMatrixIntegral_uni p e))
  have hϖ : ∀ e : T, ((L.τ e L.ϖp : O) : F) ≠ 0 := fun e h' => hτ e (Subtype.ext h')
  let z : T × PositiveRoot L.m → F := fun q =>
    ((omap O L.m ((L.τ q.1).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p q.1)) q.2.1.1 q.2.1.2 /
      ((L.τ q.1 L.ϖp : O) : F) ^ (s * ((q.2.1.2 : ℕ) - q.2.1.1))
  have key : ∀ e : T, omap O L.m ((L.τ e).mapMatrix x.rep) *
      ScaledUnipotentMatrix ((L.τ e L.ϖp : O) : F) s (fun q => z (e, q)) = omap O L.m (pointMatrixIntegral p e) := by
    intro e
    rw [show (fun q => z (e, q)) = fun q : PositiveRoot L.m =>
        ((omap O L.m ((L.τ e).mapMatrix x.rep))⁻¹ * omap O L.m (pointMatrixIntegral p e)) q.1.1 q.1.2 /
          ((L.τ e L.ϖp : O) : F) ^ (s * ((q.1.2 : ℕ) - q.1.1)) from rfl,
      exists_umat_eq_unitriangular (hϖ e) s (hWu e), ← Matrix.mul_assoc, uni_mul_inv (hAu e), Matrix.one_mul]
  have hE := congrArg (MvPolynomial.eval₂Hom O.subtype z) hQ
  rw [fibrePolynomial_map, map_zero] at hE
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← hE]
  change O.subtype ((a.sum fun c r => r • clFn lam s T c) p) = _
  simp only [Finsupp.sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, clFn, map_prod, MvPolynomial.eval₂Hom_comp_C,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← minorMonomial_mapMatrix₂]
  congr 1
  exact (key e).symm

end ChangeOfWeight.ClassicalSpaceComparison
end
end
section

open Matrix Finset

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

def IsPoly (f : Matrix (Fin m) (Fin m) ℂ → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m × Fin m) ℂ, ∀ g, f g = MvPolynomial.eval (fun p => g p.1 p.2) P

theorem isPoly_const (c : ℂ) : IsPoly (m := m) (fun _ => c) :=
  ⟨MvPolynomial.C c, fun g => by simp⟩

theorem isPoly_entry (i j : Fin m) : IsPoly (fun g => g i j) :=
  ⟨MvPolynomial.X (i, j), fun g => by simp⟩

theorem IsPoly.add {f g : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun x => by simp [hP, hQ]⟩

theorem IsPoly.mul {f g : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by simp [hP, hQ]⟩

theorem isPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) ℂ → ℂ)
    (h : ∀ i ∈ s, IsPoly (f i)) : IsPoly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_const (m := m) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) ℂ → ℂ)
    (h : ∀ i ∈ s, IsPoly (f i)) : IsPoly (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_const (m := m) 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem isPoly_pow {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (N : ℕ) :
    IsPoly (fun x => f x ^ N) := by
  simpa using isPoly_prod (univ : Finset (Fin N)) (fun _ => f) (fun _ _ => hf)

theorem isPoly_det {k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ a b, IsPoly (fun x => A x a b)) : IsPoly (fun x => (A x).det) := by
  simp only [det_apply']
  exact isPoly_sum _ _ fun σ _ => (isPoly_const _).mul (isPoly_prod _ _ fun i _ => h _ _)

theorem IsPoly.eq_zero {f q : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : IsPoly f) (hq : IsPoly q)
    (h : ∀ x, f x * q x = 0) (h1 : q 1 ≠ 0) : ∀ x, f x = 0 := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hq
  have hPQ : P * Q = 0 := MvPolynomial.funext fun x => by
    have e := h (Matrix.of fun i j => x (i, j))
    rw [hP, hQ] at e
    simpa using e
  have hQ0 : Q ≠ 0 := fun e => h1 (by rw [hQ, e, map_zero])
  have hP0 : P = 0 := (mul_eq_zero.1 hPQ).resolve_right hQ0
  intro x
  rw [hP, hP0, map_zero]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

def complexMinorMonomial (a : Fin m → ℕ) (c : Mono a) : Matrix (Fin m) (Fin m) ℂ → ℂ := fun g => minorMonomial a c g

def Wsp (a : Fin m → ℕ) : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ → ℂ) :=
  Submodule.span ℂ (Set.range (complexMinorMonomial a))

theorem complexMinorMonomial_mem (a : Fin m → ℕ) (c : Mono a) : complexMinorMonomial a c ∈ Wsp a :=
  Submodule.subset_span ⟨c, rfl⟩

theorem isPoly_complexMinorMonomial (a : Fin m → ℕ) (c : Mono a) : IsPoly (complexMinorMonomial a c) := by
  unfold complexMinorMonomial minorMonomial lastColumnsMinor
  exact isPoly_prod _ _ fun k _ => isPoly_prod _ _ fun r _ =>
    isPoly_det _ fun x y => isPoly_entry _ _

theorem isPoly_of_mem {a : Fin m → ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : f ∈ Wsp a) :
    IsPoly f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact isPoly_complexMinorMonomial a c
  | zero => exact isPoly_const 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx => exact (isPoly_const r).mul hx

theorem mem_mul_low {a : Fin m → ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : f ∈ Wsp a)
    (g : Matrix (Fin m) (Fin m) ℂ) {b : Matrix (Fin m) (Fin m) ℂ} (hb : b.IsLowerTriangular) :
    f (g * b) = minorMonomialLowerChar a b * f g := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact minorMonomial_mul_lowerTriangular a c g hb
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy, mul_add]
  | smul r x _ hx => simp only [Pi.smul_apply, smul_eq_mul, hx, mul_left_comm]

def leftTranslateTranspose (γ : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix (Fin m) (Fin m) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin m) ℂ → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun h => γᵀ * h)

theorem leftTranslate_transpose_apply (γ : Matrix (Fin m) (Fin m) ℂ) (f : Matrix (Fin m) (Fin m) ℂ → ℂ)
    (h : Matrix (Fin m) (Fin m) ℂ) : leftTranslateTranspose γ f h = f (γᵀ * h) := rfl

theorem ltr_monW_eq_sum_cmin_smul (a : Fin m → ℕ) (γ : Matrix (Fin m) (Fin m) ℂ) (c : Mono a) :
    leftTranslateTranspose γ (complexMinorMonomial a c) = ∑ c' : Mono a, (∏ k : Fin m, ∏ r : Fin (a k),
      sortedMinor₂ (c k r) (c' k r) γᵀ) • complexMinorMonomial a c' := by
  ext h
  simp only [leftTranslate_transpose_apply, complexMinorMonomial, minorMonomial_mul_cauchyBinet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem leftTranslate_transpose_mem (a : Fin m → ℕ) (γ : Matrix (Fin m) (Fin m) ℂ)
    {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : f ∈ Wsp a) : leftTranslateTranspose γ f ∈ Wsp a := by
  have hle : Wsp a ≤ (Wsp a).comap (leftTranslateTranspose γ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    show leftTranslateTranspose γ (complexMinorMonomial a c) ∈ Wsp a
    rw [ltr_monW_eq_sum_cmin_smul]
    exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (complexMinorMonomial_mem a c')
  exact hle hf

def rho (a : Fin m → ℕ) (γ : Matrix (Fin m) (Fin m) ℂ) : Wsp a →ₗ[ℂ] Wsp a :=
  (leftTranslateTranspose γ).restrict (fun _ hf => leftTranslate_transpose_mem a γ hf)

theorem rho_apply (a : Fin m → ℕ) (γ : Matrix (Fin m) (Fin m) ℂ) (f : Wsp a)
    (h : Matrix (Fin m) (Fin m) ℂ) : (rho a γ f : Matrix (Fin m) (Fin m) ℂ → ℂ) h =
      (f : Matrix (Fin m) (Fin m) ℂ → ℂ) (γᵀ * h) := rfl

theorem rho_mul (a : Fin m → ℕ) (γ δ : Matrix (Fin m) (Fin m) ℂ) :
    rho a (γ * δ) = rho a γ ∘ₗ rho a δ := by
  ext f h
  simp only [LinearMap.comp_apply, rho_apply, transpose_mul, Matrix.mul_assoc]

theorem rho_one (a : Fin m → ℕ) : rho a (1 : Matrix (Fin m) (Fin m) ℂ) = LinearMap.id := by
  ext f h
  simp only [rho_apply, transpose_one, Matrix.one_mul, LinearMap.id_apply]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m k : ℕ}

def lastIndexSubset (hk : k ≤ m) : CardSubset m k :=
  ⟨univ.image (lastColumns hk), by rw [card_image_of_injective _ (lastColumns_injective hk), card_univ, Fintype.card_fin]⟩

theorem lastC_strictMono (hk : k ≤ m) : StrictMono (lastColumns hk) := fun a b h => (lastColumns_lt_iff hk a b).2 h

theorem enumK_lastIndexSubset (hk : k ≤ m) : sortedEnum (lastIndexSubset hk) = lastColumns hk := by
  symm
  exact Finset.orderEmbOfFin_unique (lastIndexSubset hk).2 (fun x => mem_image_of_mem _ (mem_univ x))
    (lastC_strictMono hk)

theorem eq_lastIndexSubset (hk : k ≤ m) (J : CardSubset m k) (h : ∀ a, sortedEnum J a ∈ (lastIndexSubset hk).1) :
    J = lastIndexSubset hk := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [← image_sortedEnum J] at hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact h a
  · rw [J.2, (lastIndexSubset hk).2]

theorem dltI_one_eq_ite (hk : k ≤ m) (J : CardSubset m k) :
    lastColumnsMinor hk J (1 : Matrix (Fin m) (Fin m) ℂ) = if J = lastIndexSubset hk then 1 else 0 := by
  split_ifs with hJ
  · subst hJ
    rw [lastColumnsMinor, enumK_lastIndexSubset, submatrix_one _ (lastColumns_injective hk), det_one]
  · have : ∃ a, sortedEnum J a ∉ (lastIndexSubset hk).1 := by
      by_contra hc
      push Not at hc
      exact hJ (eq_lastIndexSubset hk J hc)
    obtain ⟨a, ha⟩ := this
    rw [lastColumnsMinor]
    apply det_eq_zero_of_row_eq_zero a
    intro x
    rw [submatrix_apply, one_apply_ne]
    intro e
    exact ha (e ▸ mem_image_of_mem _ (mem_univ x))

def cLast (a : Fin m → ℕ) : Mono a := fun k _ => lastIndexSubset k.isLt

theorem complexMinorMonomial_one (a : Fin m → ℕ) (c : Mono a) :
    complexMinorMonomial a c 1 = if c = cLast a then 1 else 0 := by
  split_ifs with hc
  · subst hc
    simp only [complexMinorMonomial, minorMonomial, cLast, dltI_one_eq_ite, if_true, prod_const_one]
  · have : ∃ k r, c k r ≠ lastIndexSubset k.isLt := by
      by_contra h
      push Not at h
      exact hc (funext fun k => funext fun r => h k r)
    obtain ⟨k, r, h⟩ := this
    simp only [complexMinorMonomial, minorMonomial]
    apply prod_eq_zero (mem_univ k)
    apply prod_eq_zero (mem_univ r)
    rw [dltI_one_eq_ite, if_neg h]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m k : ℕ}

def degJ (J : CardSubset m k) : ℕ := ∑ i ∈ J.1, (i : ℕ)

theorem degJ_eq_sum_enumK (J : CardSubset m k) : degJ J = ∑ a : Fin k, (sortedEnum J a : ℕ) := by
  rw [degJ, ← image_sortedEnum J, sum_image (fun a _ b _ h => sortedEnum_injective J h)]

theorem enumK_le (J : CardSubset m k) (a : Fin k) : (sortedEnum J a : ℕ) ≤ m - k + a := by
  classical
  have hsub : (Ici a).image (sortedEnum J) ⊆ Ici (sortedEnum J a) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact mem_Ici.2 ((J.1.orderEmbOfFin J.2).monotone (mem_Ici.1 hb))
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (sortedEnum_injective J), Fin.card_Ici, Fin.card_Ici] at hc
  have := a.isLt
  have := (sortedEnum J a).isLt
  omega

theorem degJ_lastIndexSubset (hk : k ≤ m) : degJ (lastIndexSubset hk) = ∑ a : Fin k, (m - k + a) := by
  rw [degJ_eq_sum_enumK, enumK_lastIndexSubset]
  rfl

theorem degJ_le_lastIndexSubset (hk : k ≤ m) (J : CardSubset m k) : degJ J ≤ degJ (lastIndexSubset hk) := by
  rw [degJ_eq_sum_enumK, degJ_lastIndexSubset]
  exact sum_le_sum fun a _ => enumK_le J a

theorem degJ_lt_lastIndexSubset (hk : k ≤ m) (J : CardSubset m k) (hJ : J ≠ lastIndexSubset hk) : degJ J < degJ (lastIndexSubset hk) := by
  rw [degJ_eq_sum_enumK, degJ_lastIndexSubset]
  have : ∃ a, sortedEnum J a ≠ lastColumns hk a := by
    by_contra hc
    push Not at hc
    exact hJ (eq_lastIndexSubset hk J fun a => hc a ▸ mem_image_of_mem _ (mem_univ a))
  obtain ⟨a, ha⟩ := this
  refine sum_lt_sum (fun a _ => enumK_le J a) ⟨a, mem_univ a, ?_⟩
  have h1 := enumK_le J a
  have h2 : (sortedEnum J a : ℕ) ≠ m - k + a := fun e => ha (Fin.ext e)
  omega

def minorRowDegree (a : Fin m → ℕ) (c : Mono a) : ℕ := ∑ k : Fin m, ∑ r : Fin (a k), degJ (c k r)

theorem minorRowDegree_lt_cLast (a : Fin m → ℕ) (c : Mono a) (hc : c ≠ cLast a) : minorRowDegree a c < minorRowDegree a (cLast a) := by
  have : ∃ k r, c k r ≠ lastIndexSubset k.isLt := by
    by_contra h
    push Not at h
    exact hc (funext fun k => funext fun r => h k r)
  obtain ⟨k, r, h⟩ := this
  refine sum_lt_sum (fun k _ => sum_le_sum fun r _ => degJ_le_lastIndexSubset k.isLt (c k r)) ⟨k, mem_univ k, ?_⟩
  exact sum_lt_sum (fun r _ => degJ_le_lastIndexSubset k.isLt (c k r)) ⟨r, mem_univ r, degJ_lt_lastIndexSubset k.isLt _ h⟩

theorem complexMinorMonomial_diagonal_pow_mul (a : Fin m → ℕ) (c : Mono a) (s : ℂ) (h : Matrix (Fin m) (Fin m) ℂ) :
    complexMinorMonomial a c (diagonal (fun i : Fin m => s ^ (i : ℕ)) * h) = s ^ minorRowDegree a c * complexMinorMonomial a c h := by
  have e := minorMonomial_diagonal_mul_diagonal a c h (fun i : Fin m => s ^ (i : ℕ)) (fun _ => 1)
  rw [diagonal_one, Matrix.mul_one] at e
  rw [complexMinorMonomial, e, complexMinorMonomial]
  congr 1
  simp only [torC, prod_const_one, mul_one, prod_pow_eq_pow_sum, minorRowDegree, degJ]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

def eW (a : Fin m → ℕ) : Wsp a := ⟨complexMinorMonomial a (cLast a), complexMinorMonomial_mem a (cLast a)⟩

theorem isPoly_det_self : IsPoly (fun x : Matrix (Fin m) (Fin m) ℂ => x.det) :=
  isPoly_det (fun x => x) fun i j => isPoly_entry i j

theorem exists_ne_zero (a : Fin m → ℕ) (F : Wsp a) (hF : F ≠ 0) :
    ∃ x : Matrix (Fin m) (Fin m) ℂ, x.det ≠ 0 ∧ (F : Matrix (Fin m) (Fin m) ℂ → ℂ) x ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hF
  have h0 := IsPoly.eq_zero (isPoly_of_mem F.2) isPoly_det_self
    (fun x => by by_cases h : x.det = 0 <;> simp [h, hc x]) (by simp)
  exact Subtype.ext (funext h0)

theorem rho_tor (a : Fin m → ℕ) (α : Mono a → ℂ) (s : ℂ) :
    rho a (diagonal fun i : Fin m => s ^ (i : ℕ))
        ⟨∑ c, α c • complexMinorMonomial a c, Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (complexMinorMonomial_mem a c)⟩ =
      ∑ c, (α c * s ^ minorRowDegree a c) • (⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ : Wsp a) := by
  apply Subtype.ext
  funext h
  rw [rho_apply, diagonal_transpose]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
    Submodule.coe_smul, complexMinorMonomial_diagonal_pow_mul, mul_assoc]

theorem eW_mem_of_invariant_ne_bot (a : Fin m → ℕ) (U : Submodule ℂ (Wsp a))
    (hU : ∀ γ : Matrix (Fin m) (Fin m) ℂ, γ.det ≠ 0 → ∀ f ∈ U, rho a γ f ∈ U) (hne : U ≠ ⊥) :
    eW a ∈ U := by
  obtain ⟨F, hFU, hF⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx, hFx⟩ := exists_ne_zero a F hF
  set G := rho a xᵀ F with hG
  have hGU : G ∈ U := hU _ (by rwa [det_transpose]) F hFU
  have hG1 : (G : Matrix (Fin m) (Fin m) ℂ → ℂ) 1 ≠ 0 := by
    rw [hG, rho_apply, transpose_transpose, Matrix.mul_one]; exact hFx
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 G.2
  have hGe : G = ⟨∑ c, α c • complexMinorMonomial a c,
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (complexMinorMonomial_mem a c)⟩ := Subtype.ext hα.symm
  have hα1 : α (cLast a) = (G : Matrix (Fin m) (Fin m) ℂ → ℂ) 1 := by
    rw [← hα]
    simp [Finset.sum_apply, complexMinorMonomial_one]
  by_contra hE
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ (Wsp a ⧸ U), ψ (U.mkQ (eW a)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hE ((Submodule.Quotient.mk_eq_zero U).1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h))
  set φ := ψ ∘ₗ U.mkQ with hφ
  have hφU : ∀ y ∈ U, φ y = 0 := fun y hy => by
    simp [φ, (Submodule.Quotient.mk_eq_zero U).2 hy]
  let P : Polynomial ℂ := ∑ c, Polynomial.C (α c * φ ⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩) *
    Polynomial.X ^ minorRowDegree a c
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have hmem := hU (diagonal fun i : Fin m => s ^ (i : ℕ))
      (by rw [det_diagonal]; exact prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hs0) G hGU
    rw [hGe, rho_tor] at hmem
    have h0 := hφU _ hmem
    rw [map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    show Polynomial.IsRoot P s
    simp only [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact sum_congr rfl fun c _ => by ring
  have hcoef := congrArg (fun p => Polynomial.coeff p (minorRowDegree a (cLast a))) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoef
  rw [sum_eq_single (cLast a)] at hcoef
  · rw [if_pos rfl, hα1] at hcoef
    exact hψ ((mul_eq_zero.1 hcoef).resolve_left hG1)
  · intro c _ hc
    rw [if_neg (ne_of_gt (minorRowDegree_lt_cLast a c hc))]
  · intro h
    exact absurd (mem_univ _) h

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice ComplexConjugate

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

theorem complexMinorMonomial_conj (a : Fin m → ℕ) (c : Mono a) (x : Matrix (Fin m) (Fin m) ℂ) :
    complexMinorMonomial a c (x.map (starRingEnd ℂ)) = starRingEnd ℂ (complexMinorMonomial a c x) := by
  simp only [complexMinorMonomial, minorMonomial, lastColumnsMinor, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]

theorem cmin_lastS_transpose_eq_dltI {k : ℕ} (hk : k ≤ m) (u : CardSubset m k) (x : Matrix (Fin m) (Fin m) ℂ) :
    sortedMinor₂ (lastIndexSubset hk) u xᵀ = lastColumnsMinor hk u x := by
  rw [sortedMinor₂, lastColumnsMinor, enumK_lastIndexSubset, ← transpose_submatrix, det_transpose]

theorem rho_eW_eq_sum (a : Fin m → ℕ) (x : Matrix (Fin m) (Fin m) ℂ) :
    rho a x (eW a) = ∑ c, complexMinorMonomial a c x • (⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ : Wsp a) := by
  apply Subtype.ext
  funext y
  rw [rho_apply]
  simp only [eW, complexMinorMonomial, minorMonomial_mul_cauchyBinet, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  simp only [minorMonomial, cLast, cmin_lastS_transpose_eq_dltI]

theorem sum_mem_W (a : Fin m → ℕ) (β : Mono a → ℂ) : ∑ c, β c • complexMinorMonomial a c ∈ Wsp a :=
  Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (complexMinorMonomial_mem a c)

theorem eq_sum_W (a : Fin m → ℕ) (f : Wsp a) : ∃ α : Mono a → ℂ,
    f = ∑ c, α c • (⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ : Wsp a) := by
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 f.2
  refine ⟨α, Subtype.ext ?_⟩
  rw [← hα]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

theorem dual_eq_zero (a : Fin m → ℕ) (φ : Module.Dual ℂ (Wsp a))
    (h : ∀ x : Matrix (Fin m) (Fin m) ℂ, x.det ≠ 0 → φ (rho a x (eW a)) = 0) : φ = 0 := by
  set β : Mono a → ℂ := fun c => φ ⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ with hβ
  have hH : ∀ x, (∑ c, β c • complexMinorMonomial a c) x = 0 := by
    refine IsPoly.eq_zero (isPoly_of_mem (sum_mem_W a β)) isPoly_det_self (fun x => ?_) (by simp)
    by_cases hx : x.det = 0
    · rw [hx, mul_zero]
    · have e := h x hx
      rw [rho_eW_eq_sum, map_sum] at e
      simp only [map_smul, smul_eq_mul] at e
      have e2 : (∑ c, β c • complexMinorMonomial a c) x = 0 := by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← e]
        exact sum_congr rfl fun c _ => mul_comm _ _
      rw [e2, zero_mul]
  have hH' : (⟨∑ c, starRingEnd ℂ (β c) • complexMinorMonomial a c, sum_mem_W a _⟩ : Wsp a) = 0 := by
    apply Subtype.ext
    funext x
    have e := congrArg (starRingEnd ℂ) (hH (x.map (starRingEnd ℂ)))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, complexMinorMonomial_conj,
      Complex.conj_conj, map_zero] at e
    simpa [Finset.sum_apply] using e
  have hsum : ∑ c, (Complex.normSq (β c) : ℂ) = 0 := by
    have e := congrArg φ hH'
    rw [map_zero] at e
    rw [← e]
    have : (⟨∑ c, starRingEnd ℂ (β c) • complexMinorMonomial a c, sum_mem_W a _⟩ : Wsp a) =
        ∑ c, starRingEnd ℂ (β c) • (⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ : Wsp a) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    rw [this, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, Complex.normSq_eq_conj_mul_self]
  have hβ0 : ∀ c, β c = 0 := by
    have e : ∑ c, Complex.normSq (β c) = 0 := by
      have e1 : ((∑ c, Complex.normSq (β c) : ℝ) : ℂ) = 0 := by push_cast; exact hsum
      exact Complex.ofReal_eq_zero.1 e1
    intro c
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg (β c)).1 e c
      (mem_univ c)
    exact Complex.normSq_eq_zero.1 this
  ext f
  obtain ⟨α, rfl⟩ := eq_sum_W a f
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.zero_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [show φ ⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ = β c from rfl, hβ0]

theorem irred_W (a : Fin m → ℕ) (U : Submodule ℂ (Wsp a))
    (hU : ∀ γ : Matrix (Fin m) (Fin m) ℂ, γ.det ≠ 0 → ∀ f ∈ U, rho a γ f ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hne : U = ⊥
  · exact Or.inl hne
  right
  have hE := eW_mem_of_invariant_ne_bot a U hU hne
  by_contra hT
  obtain ⟨f, hf⟩ : ∃ f, f ∉ U := by
    by_contra h
    push Not at h
    exact hT (eq_top_iff.2 fun f _ => h f)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ (Wsp a ⧸ U), ψ (U.mkQ f) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf ((Submodule.Quotient.mk_eq_zero U).1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h))
  have h0 := dual_eq_zero a (ψ ∘ₗ U.mkQ) fun x hx => by
    simp [(Submodule.Quotient.mk_eq_zero U).2 (hU x hx _ hE)]
  exact hψ (LinearMap.congr_fun h0 f)

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

def adjugateMinorProd (g : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ k : Fin (m + 1), ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor g.adjugate k (Nat.lt_succ_iff.1 k.isLt)

theorem isPoly_adj (i j : Fin m) : IsPoly (fun g : Matrix (Fin m) (Fin m) ℂ => g.adjugate i j) := by
  simp only [adjugate_apply]
  refine isPoly_det _ fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [updateRow_self]
    exact isPoly_const _
  · simp only [updateRow_ne h]
    exact isPoly_entry a b

theorem isPoly_adjugateMinorProd : IsPoly (adjugateMinorProd (m := m)) := by
  unfold adjugateMinorProd ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead
  exact isPoly_prod _ _ fun k _ => isPoly_det _ fun a b => isPoly_adj _ _

theorem adjugateMinorProd_one : adjugateMinorProd (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  unfold adjugateMinorProd ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead
  simp only [adjugate_one]
  exact prod_eq_one fun k _ => by
    rw [submatrix_one _ (Fin.castLE_injective _), det_one]

theorem leadingMinorsNeZero_inv (g : Matrix (Fin m) (Fin m) ℂ) (hd : g.det ≠ 0) (hq : adjugateMinorProd g ≠ 0) :
    ChangeOfWeight.IwahoriLUDecomposition.LeadingMinorsNeZero g⁻¹ := by
  intro k hk
  have h1 := (prod_ne_zero_iff.1 hq) ⟨k, Nat.lt_succ_of_le hk⟩ (mem_univ _)
  unfold ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead at h1 ⊢
  have e : (Ring.inverse g.det • g.adjugate).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Ring.inverse g.det • g.adjugate.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j; simp
  rw [Matrix.inv_def, e, det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (by rw [Ring.inverse_eq_inv']; exact inv_ne_zero hd)) h1

theorem eq_zero_of_uni {a : Fin m → ℕ} {f : Matrix (Fin m) (Fin m) ℂ → ℂ} (hf : f ∈ Wsp a)
    (h0 : ∀ n : Matrix (Fin m) (Fin m) ℂ, ChangeOfWeight.IwahoriLUDecomposition.IsUni n → f n = 0) : ∀ x, f x = 0 := by
  refine IsPoly.eq_zero (isPoly_of_mem hf) (isPoly_det_self.mul isPoly_adjugateMinorProd) (fun x => ?_)
    (by simp [adjugateMinorProd_one])
  by_cases hd : x.det = 0
  · simp [hd]
  by_cases hq : adjugateMinorProd x = 0
  · simp [hq]
  obtain ⟨hu, hl, -, he⟩ := eq_inv_up_inv_mul_inv_low_inv (isUnit_iff_ne_zero.2 hd) (leadingMinorsNeZero_inv x hd hq)
  rw [he, mem_mul_low hf _ hl, h0 _ hu, mul_zero, zero_mul]

def restrictUnitriangular (a : Fin m → ℕ) : Wsp a →ₗ[ℂ] (UpperUnitriangularMatrix m ℂ → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun n : UpperUnitriangularMatrix m ℂ => n.1) ∘ₗ (Wsp a).subtype

theorem restrictUnitriangular_apply (a : Fin m → ℕ) (f : Wsp a) (n : UpperUnitriangularMatrix m ℂ) :
    restrictUnitriangular a f n = (f : Matrix (Fin m) (Fin m) ℂ → ℂ) n.1 := rfl

theorem restrictUnitriangular_injective (a : Fin m → ℕ) : Function.Injective (restrictUnitriangular a) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_)
  exact eq_zero_of_uni f.2 (fun n hn => congrFun hf ⟨n, hn⟩) x

theorem range_restrictUnitriangular (a : Fin m → ℕ) : LinearMap.range (restrictUnitriangular a) = MinorMonomialSpan (F := ℂ) ℂ a := by
  rw [restrictUnitriangular, LinearMap.range_comp, Submodule.range_subtype, Wsp, Submodule.map_span, MinorMonomialSpan,
    ← Set.range_comp]
  rfl

noncomputable def eqV (a : Fin m → ℕ) : Wsp a ≃ₗ[ℂ] MinorMonomialSpan (F := ℂ) ℂ a :=
  (LinearEquiv.ofInjective _ (restrictUnitriangular_injective a)).trans (LinearEquiv.ofEq _ _ (range_restrictUnitriangular a))

theorem eqV_apply (a : Fin m → ℕ) (f : Wsp a) (n : UpperUnitriangularMatrix m ℂ) :
    (eqV a f : UpperUnitriangularMatrix m ℂ → ℂ) n = (f : Matrix (Fin m) (Fin m) ℂ → ℂ) n.1 := rfl

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m k : ℕ}

def firstS (hk : k ≤ m) : CardSubset m k :=
  ⟨univ.image (Fin.castLE hk), by
    rw [card_image_of_injective _ (Fin.castLE_injective hk), card_univ, Fintype.card_fin]⟩

theorem enumK_firstS (hk : k ≤ m) : sortedEnum (firstS hk) = Fin.castLE hk := by
  symm
  exact Finset.orderEmbOfFin_unique (firstS hk).2 (fun x => mem_image_of_mem _ (mem_univ x))
    (fun a b h => Fin.lt_def.2 (Fin.lt_def.1 h))

theorem sum_firstC (hk : k ≤ m) {M : Type*} [AddCommMonoid M] (f : Fin m → M)
    (hf : ∀ x : Fin m, k ≤ (x : ℕ) → f x = 0) :
    ∑ x, f x = ∑ a : Fin k, f (Fin.castLE hk a) := by
  classical
  rw [← sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => hf x ?_
  by_contra h
  push Not at h
  exact hx (mem_image.2 ⟨⟨x, h⟩, mem_univ _, Fin.ext rfl⟩)

theorem prod_firstC (hk : k ≤ m) {M : Type*} [CommMonoid M] (f : Fin m → M)
    (hf : ∀ x : Fin m, k ≤ (x : ℕ) → f x = 1) :
    ∏ x, f x = ∏ a : Fin k, f (Fin.castLE hk a) := by
  classical
  rw [← prod_image (fun a _ b _ h => Fin.castLE_injective hk h)]
  symm
  refine prod_subset (subset_univ _) fun x _ hx => hf x ?_
  by_contra h
  push Not at h
  exact hx (mem_image.2 ⟨⟨x, h⟩, mem_univ _, Fin.ext rfl⟩)

theorem low_mul_sub (hk : k ≤ m) {ι : Type*} (r : ι → Fin m)
    {L h : Matrix (Fin m) (Fin m) ℂ} (hL : L.IsLowerTriangular) :
    (L * h).submatrix (Fin.castLE hk) r =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) * h.submatrix (Fin.castLE hk) r := by
  ext a c
  simp only [submatrix_apply, mul_apply]
  apply sum_firstC hk (fun x => L (Fin.castLE hk a) x * h x (r c))
  intro x hx
  have hlt : Fin.castLE hk a < x := by
    rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
  rw [hL (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]

theorem dltI_firstS_lowerTriangular_mul (hk : k ≤ m) (h : Matrix (Fin m) (Fin m) ℂ)
    {L : Matrix (Fin m) (Fin m) ℂ} (hL : L.IsLowerTriangular) :
    lastColumnsMinor hk (firstS hk) (L * h) =
      (∏ a : Fin k, L (Fin.castLE hk a) (Fin.castLE hk a)) * lastColumnsMinor hk (firstS hk) h := by
  have hl : (L.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsLowerTriangular := fun a c hac =>
    hL (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 (Fin.lt_def.1 (OrderDual.toDual_lt_toDual.1 hac))))
  rw [lastColumnsMinor, lastColumnsMinor, enumK_firstS, low_mul_sub hk _ hL, det_mul, det_of_isLowerTriangular _ hl]
  rfl

def cFirst (a : Fin m → ℕ) : Mono a := fun k _ => firstS k.isLt

def leadingDiagonalCharacter (a : Fin m → ℕ) (L : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ k : Fin m, (∏ x : Fin ((k : ℕ) + 1), L (Fin.castLE k.isLt x) (Fin.castLE k.isLt x)) ^ a k

theorem complexMinorMonomial_cFirst_lowerTriangular_mul (a : Fin m → ℕ) (h : Matrix (Fin m) (Fin m) ℂ)
    {L : Matrix (Fin m) (Fin m) ℂ} (hL : L.IsLowerTriangular) :
    complexMinorMonomial a (cFirst a) (L * h) = leadingDiagonalCharacter a L * complexMinorMonomial a (cFirst a) h := by
  simp only [complexMinorMonomial, minorMonomial, cFirst, leadingDiagonalCharacter, dltI_firstS_lowerTriangular_mul _ h hL, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]

theorem det_zpow_mul_leadingDiagonalCharacter (lam : Fin m → ℤ) (hlam : Antitone lam) (L : Matrix (Fin m) (Fin m) ℂ)
    (h0 : ∀ i, L i i ≠ 0) :
    (∏ i, L i i) ^ wDet lam * leadingDiagonalCharacter (wMult lam) L = ∏ i, L i i ^ lam i := by
  have e1 : ∀ k : Fin m, ∏ x : Fin ((k : ℕ) + 1), L (Fin.castLE k.isLt x) (Fin.castLE k.isLt x) =
      ∏ i : Fin m, if i ≤ k then L i i else 1 := fun k => by
    rw [prod_firstC k.isLt (fun i => if i ≤ k then L i i else 1) (fun x hx => if_neg (by
      rw [Fin.le_def]; omega))]
    refine prod_congr rfl fun x _ => (if_pos ?_).symm
    rw [Fin.le_def]; simp only [Fin.val_castLE]; omega
  have e2 : ∀ (k i : Fin m), (if i ≤ k then L i i else 1) ^ wMult lam k =
      L i i ^ (if i ≤ k then (wMult lam k : ℤ) else 0) := fun k i => by
    split_ifs <;> simp
  rw [leadingDiagonalCharacter]
  simp_rw [e1, ← Finset.prod_pow, e2]
  rw [prod_comm, ← prod_zpow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_zpow_sum _ (h0 i), ← zpow_add₀ (h0 i), sum_weightMultiplicity_telescope lam hlam i, add_sub_cancel]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

instance instFinW (a : _root_.Fin m → ℕ) : FiniteDimensional ℂ (Wsp a) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

noncomputable def minorSpaceBasis (a : _root_.Fin m → ℕ) : Module.Basis (_root_.Fin (Module.finrank ℂ (Wsp a))) ℂ (Wsp a) :=
  Module.finBasis ℂ (Wsp a)

noncomputable def opX (a : _root_.Fin m → ℕ) (d : ℤ) (γ : GL (_root_.Fin m) ℂ) : Wsp a →ₗ[ℂ] Wsp a :=
  (γ.val.det ^ d) • _root_.ChangeOfWeight.PolynomialMatrixFunction.rho a γ.val

noncomputable def minorMatrixRepresentation (a : _root_.Fin m → ℕ) (d : ℤ) :
    GL (_root_.Fin m) ℂ →* Matrix (_root_.Fin (Module.finrank ℂ (Wsp a))) (_root_.Fin (Module.finrank ℂ (Wsp a))) ℂ where
  toFun γ := LinearMap.toMatrix (minorSpaceBasis a) (minorSpaceBasis a) (opX a d γ)
  map_one' := by
    simp only [opX, Units.val_one, det_one, _root_.one_zpow, one_smul, rho_one, LinearMap.toMatrix_id]
  map_mul' γ δ := by
    rw [← LinearMap.toMatrix_mul]
    congr 1
    simp only [opX, Units.val_mul, det_mul, mul_zpow, _root_.ChangeOfWeight.PolynomialMatrixFunction.rho_mul]
    ext f : 1
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, _root_.Module.End.mul_apply, map_smul,
      smul_smul, mul_comm]

theorem minorMatrixRepresentation_mulVec (a : _root_.Fin m → ℕ) (d : ℤ) (γ : GL (_root_.Fin m) ℂ) (f : Wsp a) :
    minorMatrixRepresentation a d γ *ᵥ (minorSpaceBasis a).equivFun f = (minorSpaceBasis a).equivFun (opX a d γ f) := by
  simp only [Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

theorem rho_complexMinorMonomial (a : _root_.Fin m → ℕ) (x : Matrix (_root_.Fin m) (_root_.Fin m) ℂ) (c : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a) :
    _root_.ChangeOfWeight.PolynomialMatrixFunction.rho a x ⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ = ∑ c' : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a, (∏ k : _root_.Fin m, ∏ r : _root_.Fin (a k),
      sortedMinor₂ (c k r) (c' k r) xᵀ) • (⟨complexMinorMonomial a c', complexMinorMonomial_mem a c'⟩ : Wsp a) := by
  apply _root_.Subtype.ext
  show leftTranslateTranspose x (complexMinorMonomial a c) = _
  rw [ltr_monW_eq_sum_cmin_smul]
  simp only [Submodule.coe_sum, _root_.Submodule.coe_smul]

theorem isPoly_coord (a : _root_.Fin m → ℕ) (f : Wsp a) (i : _root_.Fin (Module.finrank ℂ (Wsp a))) :
    IsPoly (fun x => (minorSpaceBasis a).equivFun (_root_.ChangeOfWeight.PolynomialMatrixFunction.rho a x f) i) := by
  obtain ⟨α, rfl⟩ := eq_sum_W a f
  have e : ∀ x, (minorSpaceBasis a).equivFun (_root_.ChangeOfWeight.PolynomialMatrixFunction.rho a x (∑ c, α c • (⟨complexMinorMonomial a c, complexMinorMonomial_mem a c⟩ : Wsp a))) i =
      ∑ c, α c * ∑ c' : _root_.ChangeOfWeight.MinorMonomialLattice.Mono a, (∏ k : _root_.Fin m, ∏ r : _root_.Fin (a k), sortedMinor₂ (c k r) (c' k r) xᵀ) *
        (minorSpaceBasis a).equivFun ⟨complexMinorMonomial a c', complexMinorMonomial_mem a c'⟩ i := fun x => by
    simp only [_root_.map_sum, map_smul, rho_complexMinorMonomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [e]
  refine isPoly_sum _ _ fun c _ => (isPoly_const _).mul (isPoly_sum _ _ fun c' _ =>
    (isPoly_prod _ _ fun k _ => isPoly_prod _ _ fun r _ => ?_).mul (isPoly_const _))
  unfold sortedMinor₂
  exact isPoly_det _ fun u v => isPoly_entry _ _

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m k : ℕ}

def reversalMatrix₂ : Matrix (Fin m) (Fin m) ℂ := of fun i j => if j = i.rev then 1 else 0

theorem dltI_firstS_revM (hk : k ≤ m) : lastColumnsMinor hk (firstS hk) (reversalMatrix₂ (m := m)) ≠ 0 := by
  have e : (reversalMatrix₂ (m := m)).submatrix (sortedEnum (firstS hk)) (lastColumns hk) =
      (Fin.revPerm : Equiv.Perm (Fin k)).permMatrix ℂ := by
    ext a c
    rw [enumK_firstS]
    simp only [submatrix_apply, reversalMatrix₂, of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    have := a.isLt
    have := c.isLt
    congr 1
    apply propext
    simp only [Fin.ext_iff, Fin.revPerm_apply, Fin.val_rev, lastColumns, Fin.val_castLE]
    constructor <;> intro h <;> omega
  rw [lastColumnsMinor, e, det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))) with h | h <;>
    simp [h]

theorem complexMinorMonomial_cFirst_reversalMatrix_ne_zero (a : Fin m → ℕ) : complexMinorMonomial a (cFirst a) reversalMatrix₂ ≠ 0 := by
  simp only [complexMinorMonomial, minorMonomial, cFirst]
  exact prod_ne_zero_iff.2 fun k _ => prod_ne_zero_iff.2 fun r _ => dltI_firstS_revM k.isLt

theorem det_ne_zero_GL (g : GL (Fin m) ℂ) : g.val.det ≠ 0 :=
  (Matrix.isUnits_det_units g).ne_zero

theorem minorMatrixRepresentation_mul_det_pow_polynomial (a : Fin m → ℕ) (d : ℤ) : ∃ (N : ℕ) (P : Fin (Module.finrank ℂ (Wsp a)) →
    Fin (Module.finrank ℂ (Wsp a)) → MvPolynomial (Fin m × Fin m) ℂ), ∀ g i j,
      minorMatrixRepresentation a d g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j) := by
  choose P hP using fun i j => (isPoly_coord a (minorSpaceBasis a j) i).mul (isPoly_pow isPoly_det_self d.toNat)
  refine ⟨(-d).toNat, P, fun g i j => ?_⟩
  rw [← hP i j]
  have hd := det_ne_zero_GL g
  have e : minorMatrixRepresentation a d g i j = g.val.det ^ d * (minorSpaceBasis a).equivFun (rho a g.val (minorSpaceBasis a j)) i := by
    show (LinearMap.toMatrix (minorSpaceBasis a) (minorSpaceBasis a) (opX a d g)) i j = _
    rw [LinearMap.toMatrix_apply]
    simp only [opX, LinearMap.smul_apply, map_smul, Module.Basis.equivFun_apply,
      Finsupp.smul_apply, smul_eq_mul]
  rw [e, mul_right_comm, mul_comm]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hd]
  congr 1
  omega

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

theorem minorMatrixRepresentation_irreducible (a : Fin m → ℕ) (d : ℤ) : 0 < Module.finrank ℂ (Wsp a) ∧
    ∀ V : Submodule ℂ (Fin (Module.finrank ℂ (Wsp a)) → ℂ),
      (∀ g, ∀ v ∈ V, minorMatrixRepresentation a d g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤ := by
  constructor
  · apply Module.finrank_pos_iff_exists_ne_zero.2
    refine ⟨eW a, fun h => ?_⟩
    have := congrArg (fun f : Wsp a => (f : Matrix (Fin m) (Fin m) ℂ → ℂ) 1) h
    simp [eW, complexMinorMonomial_one] at this
  · intro V hV
    set e := (minorSpaceBasis a).equivFun with he
    let U : Submodule ℂ (Wsp a) := V.comap e.toLinearMap
    have hU : ∀ γ : Matrix (Fin m) (Fin m) ℂ, γ.det ≠ 0 → ∀ f ∈ U, rho a γ f ∈ U := by
      intro γ hγ f hf
      let g : GL (Fin m) ℂ := ⟨γ, γ⁻¹, mul_nonsing_inv γ (isUnit_iff_ne_zero.2 hγ),
        nonsing_inv_mul γ (isUnit_iff_ne_zero.2 hγ)⟩
      have h1 := hV g (e f) hf
      rw [he, minorMatrixRepresentation_mulVec] at h1
      have h2 : rho a γ f = (γ.det ^ d)⁻¹ • opX a d g f := by
        simp only [opX, LinearMap.smul_apply, smul_smul]
        rw [inv_mul_cancel₀ (zpow_ne_zero _ hγ), one_smul]
      show e (rho a γ f) ∈ V
      rw [h2, map_smul]
      exact V.smul_mem _ h1
    rcases irred_W a U hU with h | h
    · left
      rw [eq_bot_iff]
      intro v hv
      have hm : e.symm v ∈ U := by
        show e (e.symm v) ∈ V
        simpa using hv
      rw [h, Submodule.mem_bot] at hm
      rw [Submodule.mem_bot]
      simpa using congrArg e hm
    · right
      rw [eq_top_iff]
      intro v _
      have hm : e.symm v ∈ U := by rw [h]; trivial
      simpa [U] using hm

theorem minorMatrixRepresentation_highestWeightVector (lam : Fin m → ℤ) (hlam : Antitone lam) :
    ∃ v ≠ 0, ∀ b : GL (Fin m) ℂ, b.val.BlockTriangular id →
      minorMatrixRepresentation (wMult lam) (wDet lam) b *ᵥ v = (∏ i, b.val i i ^ lam i) • v := by
  set a := wMult lam
  let F1 : Wsp a := ⟨complexMinorMonomial a (cFirst a), complexMinorMonomial_mem _ _⟩
  refine ⟨(minorSpaceBasis a).equivFun F1, ?_, ?_⟩
  · intro h
    apply complexMinorMonomial_cFirst_reversalMatrix_ne_zero a
    have h0 : F1 = 0 := (minorSpaceBasis a).equivFun.injective (h.trans (map_zero _).symm)
    exact congrArg (fun f : Wsp a => (f : Matrix (Fin m) (Fin m) ℂ → ℂ) reversalMatrix₂) h0
  · intro b hb
    rw [minorMatrixRepresentation_mulVec, ← map_smul]
    congr 1
    have hl : (b.val)ᵀ.IsLowerTriangular := hb.transpose
    have hdiag : ∀ i, b.val i i ≠ 0 := by
      have := det_ne_zero_GL b
      rw [det_of_isUpperTriangular hb] at this
      exact fun i => (prod_ne_zero_iff.1 this) i (mem_univ i)
    apply Subtype.ext
    funext h
    simp only [opX, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, rho_apply]
    show b.val.det ^ wDet lam * complexMinorMonomial a (cFirst a) ((b.val)ᵀ * h) = _ * complexMinorMonomial a (cFirst a) h
    rw [complexMinorMonomial_cFirst_lowerTriangular_mul a h hl, ← mul_assoc, det_of_isUpperTriangular hb]
    congr 1
    have := det_zpow_mul_leadingDiagonalCharacter lam hlam (b.val)ᵀ (fun i => by simpa [transpose_apply] using hdiag i)
    simpa [transpose_apply] using this

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialMatrixFunction

variable {m : ℕ}

theorem minorModel_highest_weight (lam : Fin m → ℤ) (hlam : Antitone lam) :
    ∃ (D : ℕ) (β : Module.Basis (Fin D) ℂ (MinorMonomialSpan (F := ℂ) ℂ (wMult lam)))
      (ξ : GL (Fin m) ℂ →* WeilDeligneTheory.Mat D ℂ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ ∧
      ∀ (γ : GL (Fin m) ℂ) (f : MinorMonomialSpan (F := ℂ) ℂ (wMult lam)) (n n' : UpperUnitriangularMatrix m ℂ)
        (b : Matrix (Fin m) (Fin m) ℂ), b.IsLowerTriangular → (γ.val)ᵀ * n.1 = n'.1 * b →
        (β.equivFun.symm (ξ γ *ᵥ β.equivFun f) : UpperUnitriangularMatrix m ℂ → ℂ) n =
          (∏ i, b i i ^ lam i.rev) * (f : UpperUnitriangularMatrix m ℂ → ℂ) n' := by
  set a := wMult lam with ha
  set β := (minorSpaceBasis a).map (eqV a) with hβ
  refine ⟨_, β, minorMatrixRepresentation a (wDet lam), ⟨minorMatrixRepresentation_mul_det_pow_polynomial a (wDet lam), minorMatrixRepresentation_irreducible a (wDet lam), minorMatrixRepresentation_highestWeightVector lam hlam⟩, ?_⟩
  intro γ f n n' b hb he
  set F := (eqV a).symm f with hF
  have hf : β.equivFun f = (minorSpaceBasis a).equivFun F := by
    ext i
    simp [β, F, Module.Basis.equivFun_apply]
  have key : ∀ X : Wsp a, β.equivFun.symm ((minorSpaceBasis a).equivFun X) = eqV a X := fun X => by
    apply β.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    simp [β, Module.Basis.equivFun_apply]
  rw [hf, minorMatrixRepresentation_mulVec, key, eqV_apply]
  simp only [opX, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, rho_apply]
  rw [he, mem_mul_low F.2 _ hb]
  have hFn' : (F : Matrix (Fin m) (Fin m) ℂ → ℂ) n'.1 = (f : UpperUnitriangularMatrix m ℂ → ℂ) n' := by
    rw [← eqV_apply, hF, LinearEquiv.apply_symm_apply]
  rw [hFn']
  have hdet : γ.val.det = ∏ i, b i i := by
    have := congrArg det he
    rw [det_mul, det_transpose, ChangeOfWeight.LowerUpperIntegrality.det_uni n.2, mul_one, det_mul, ChangeOfWeight.LowerUpperIntegrality.det_uni n'.2,
      one_mul, det_of_isLowerTriangular _ hb] at this
    exact this
  have h0 : ∀ i, b i i ≠ 0 := by
    have := det_ne_zero_GL γ
    rw [hdet] at this
    exact fun i => (prod_ne_zero_iff.1 this) i (mem_univ i)
  rw [← mul_assoc, ← lowerBorelChar_weight lam hlam b h0, lowerBorelChar, hdet, mul_comm (minorMonomialLowerChar _ _)]

end ChangeOfWeight.PolynomialMatrixFunction
end
section

open Matrix Finset

namespace ChangeOfWeight.MonomialEnumeration
open ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ}

def ofMono {k : ℕ} (f : Fin k → Fin m) (hf : StrictMono f) : CardSubset m k :=
  ⟨univ.image f, by rw [card_image_of_injective _ hf.injective]; simp⟩

theorem enumK_ofMono {k : ℕ} (f : Fin k → Fin m) (hf : StrictMono f) :
    sortedEnum (ofMono f hf) = f := by
  have h := Finset.orderEmbOfFin_unique (ofMono f hf).2 (f := f)
    (fun x => mem_image_of_mem f (mem_univ x)) hf
  funext a
  exact (congrFun h a).symm

theorem strictMono_lastC {k : ℕ} (hk : k ≤ m) : StrictMono (lastColumns hk) :=
  fun a b h => (lastColumns_lt_iff hk a b).2 h

def lastRowsSubset (k : Fin m) : CardSubset m ((k : ℕ) + 1) := ofMono (lastColumns k.isLt) (strictMono_lastC k.isLt)

theorem det_uniSub {R : Type*} [CommRing R] {k : ℕ} {n : Matrix (Fin m) (Fin m) R}
    (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) (f : Fin k → Fin m) (hf : StrictMono f) :
    (n.submatrix f f).det = 1 := by
  have hu : (n.submatrix f f).IsUpperTriangular := fun a b h => by
    exact hn.1 (hf h)
  rw [det_of_isUpperTriangular hu]
  exact prod_eq_one fun a _ => by simp [hn.2]

theorem dltI_extS_eq_one {R : Type*} [CommRing R] (k : Fin m) {n : Matrix (Fin m) (Fin m) R}
    (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) : lastColumnsMinor k.isLt (lastRowsSubset k) n = 1 := by
  rw [lastColumnsMinor, lastRowsSubset, enumK_ofMono]
  exact det_uniSub hn _ (strictMono_lastC k.isLt)

end ChangeOfWeight.MonomialEnumeration

namespace ChangeOfWeight.MonomialEnumeration
open ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ}

def entryMinorRows (i j : Fin m) {k : ℕ} (hk : k + 1 + j = m) : Fin (k + 1) → Fin m :=
  fun a => if h : (a : ℕ) = 0 then i else ⟨j + a, by omega⟩

theorem entryMinorRows_strictMono (i j : Fin m) (hij : i < j) {k : ℕ} (hk : k + 1 + j = m) :
    StrictMono (entryMinorRows i j hk) := by
  intro a b h
  have hb : (b : ℕ) ≠ 0 := by have := Fin.lt_def.1 h; omega
  simp only [entryMinorRows, dif_neg hb]
  by_cases ha : (a : ℕ) = 0
  · simp only [dif_pos ha, Fin.lt_def]; have := Fin.lt_def.1 hij; omega
  · simp only [dif_neg ha, Fin.lt_def]; have := Fin.lt_def.1 h; omega

def entryMinorRowSet (i j : Fin m) (hij : i < j) (k : ℕ) (hk : k + 1 + j = m) : CardSubset m (k + 1) :=
  ofMono (entryMinorRows i j hk) (entryMinorRows_strictMono i j hij hk)

theorem dltI_entS_eq_entry {R : Type*} [CommRing R] (i j : Fin m) (hij : i < j) {k : ℕ}
    (hk : k + 1 + j = m) (hk' : k + 1 ≤ m) {n : Matrix (Fin m) (Fin m) R}
    (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) : lastColumnsMinor hk' (entryMinorRowSet i j hij k hk) n = n i j := by
  rw [lastColumnsMinor, entryMinorRowSet, enumK_ofMono]
  have hu : (n.submatrix (entryMinorRows i j hk) (lastColumns hk')).IsUpperTriangular := fun a b h => by
    have h' : (b : ℕ) < a := Fin.lt_def.1 h
    have ha : (a : ℕ) ≠ 0 := by omega
    simp only [submatrix_apply, entryMinorRows, dif_neg ha]
    apply hn.1
    simp only [id, lastColumns, Fin.lt_def]
    omega
  rw [det_of_isUpperTriangular hu, Fin.prod_univ_succ]
  have h0 : (n.submatrix (entryMinorRows i j hk) (lastColumns hk')) 0 0 = n i j := by
    simp only [submatrix_apply, entryMinorRows, Fin.val_zero]
    congr 1
    ext; simp only [lastColumns, Fin.val_zero]; omega
  rw [h0, prod_eq_one, mul_one]
  intro c _
  have hc : ((Fin.succ c : Fin (k + 1)) : ℕ) ≠ 0 := by simp
  simp only [submatrix_apply, entryMinorRows, dif_neg hc]
  have e : (lastColumns hk' c.succ : Fin m) = ⟨j + (c.succ : ℕ), by omega⟩ := by
    ext; simp only [lastColumns]; omega
  rw [e, hn.2]

end ChangeOfWeight.MonomialEnumeration
end
section

open Matrix Finset

namespace ChangeOfWeight.MonomialEnumeration
open ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ} {F : Type*} [Field F] {O : Type*} [CommRing O] [Algebra O F]

def lastRowsMonomial (a : Fin m → ℕ) : Mono a := fun k _ => lastRowsSubset k

theorem genV_lastRowsMonomial (a : Fin m → ℕ) : genV (F := F) a (lastRowsMonomial a) = 1 := by
  funext n
  simp only [genV, Pi.one_apply, minorMonomial, lastRowsMonomial]
  exact prod_eq_one fun k _ => prod_eq_one fun r _ => dltI_extS_eq_one k n.2

theorem one_mem (a : Fin m → ℕ) : (1 : UpperUnitriangularMatrix m F → F) ∈ MinorMonomialSpan O a := by
  rw [← genV_lastRowsMonomial a]
  exact Submodule.subset_span ⟨lastRowsMonomial a, rfl⟩

def minorIndexOfColumn (j : Fin m) : Fin m := ⟨m - 1 - j, by omega⟩

def entM (a : Fin m → ℕ) (i j : Fin m) (hij : i < j) : Mono a := fun k _ =>
  if h : (k : ℕ) + 1 + j = m then entryMinorRowSet i j hij k h else lastRowsSubset k

theorem genV_entM (a : Fin m → ℕ) (i j : Fin m) (hij : i < j) :
    genV (F := F) a (entM a i j hij) = fun n => n.1 i j ^ a (minorIndexOfColumn j) := by
  funext n
  simp only [genV, minorMonomial]
  rw [prod_eq_single (minorIndexOfColumn j)]
  · have h : ((minorIndexOfColumn j : Fin m) : ℕ) + 1 + j = m := by simp only [minorIndexOfColumn]; omega
    simp only [entM, dif_pos h, dltI_entS_eq_entry i j hij h _ n.2, prod_const, card_univ,
      Fintype.card_fin]
  · intro k _ hk
    have h : ¬ ((k : ℕ) + 1 + j = m) := fun h => hk (Fin.ext (by simp only [minorIndexOfColumn]; omega))
    exact prod_eq_one fun r _ => by simp only [entM, dif_neg h]; exact dltI_extS_eq_one k n.2
  · intro h; exact absurd (mem_univ _) h

theorem entry_mem (i j : Fin m) (hij : i < j) (e : ℕ) :
    (fun n : UpperUnitriangularMatrix m F => n.1 i j ^ e) ∈ MinorMonomialSpan O (Pi.single (minorIndexOfColumn j) e) := by
  have h := genV_entM (F := F) (Pi.single (minorIndexOfColumn j) e) i j hij
  simp only [Pi.single_eq_same] at h
  rw [← h]
  exact Submodule.subset_span ⟨_, rfl⟩

def appendMonomial {a b : Fin m → ℕ} (c : Mono a) (c' : Mono b) : Mono (a + b) :=
  fun k => Fin.append (c k) (c' k)

theorem genV_appendMonomial {a b : Fin m → ℕ} (c : Mono a) (c' : Mono b) :
    genV (F := F) (a + b) (appendMonomial c c') = genV a c * genV b c' := by
  funext n
  simp only [genV, Pi.mul_apply, minorMonomial, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  show ∏ r : Fin (a k + b k), lastColumnsMinor k.isLt (Fin.append (c k) (c' k) r) n.1 = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem mul_mem {a b : Fin m → ℕ} {f h : UpperUnitriangularMatrix m F → F} (hf : f ∈ MinorMonomialSpan O a)
    (hh : h ∈ MinorMonomialSpan O b) : f * h ∈ MinorMonomialSpan O (a + b) := by
  have hm := Submodule.mul_mem_mul hf hh
  unfold MinorMonomialSpan at hm ⊢
  rw [Submodule.span_mul_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨x, ⟨c, rfl⟩, y, ⟨c', rfl⟩, rfl⟩
  exact ⟨appendMonomial c c', genV_appendMonomial c c'⟩

theorem mem_mono {a b : Fin m → ℕ} {f : UpperUnitriangularMatrix m F → F} (hf : f ∈ MinorMonomialSpan O a) (hab : a ≤ b) :
    f ∈ MinorMonomialSpan O b := by
  have e : a + (b - a) = b := funext fun k => by
    have h2 : a k ≤ b k := hab k
    simp only [Pi.add_apply, Pi.sub_apply]; omega
  have hm := mul_mem hf (one_mem (O := O) (F := F) (b - a))
  rw [mul_one, e] at hm
  exact hm

theorem prod_mem {ι : Type*} (s : Finset ι) (f : ι → UpperUnitriangularMatrix m F → F) (A : ι → Fin m → ℕ)
    (h : ∀ x ∈ s, f x ∈ MinorMonomialSpan O (A x)) : (∏ x ∈ s, f x) ∈ MinorMonomialSpan O (∑ x ∈ s, A x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem (O := O) (F := F) 0
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx]
    exact mul_mem (h x (mem_insert_self x s)) (ih fun y hy => h y (mem_insert_of_mem hy))

end ChangeOfWeight.MonomialEnumeration
end
section

open Matrix Finset

namespace ChangeOfWeight.MonomialEnumeration
open ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ} {F : Type*} [Field F] {O : Type*} [CommRing O] [Algebra O F]

def heightWeightedDegree (e : Fin m → Fin m → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j then e i j * ((j : ℕ) - i) else 0

def unitriangularEntryMonomial (e : Fin m → Fin m → ℕ) : UpperUnitriangularMatrix m F → F :=
  fun n => ∏ i, ∏ j, if i < j then n.1 i j ^ e i j else 1

def entryMinorMultiplicity (e : Fin m → Fin m → ℕ) : Fin m → ℕ :=
  ∑ i, ∑ j, if i < j then (Pi.single (minorIndexOfColumn j) (e i j) : Fin m → ℕ) else 0

theorem unitriangularEntryMonomial_mem (e : Fin m → Fin m → ℕ) : unitriangularEntryMonomial (F := F) e ∈ MinorMonomialSpan O (entryMinorMultiplicity e) := by
  have h : unitriangularEntryMonomial (F := F) e =
      ∏ i, ∏ j, (fun n : UpperUnitriangularMatrix m F => if i < j then n.1 i j ^ e i j else 1) := by
    funext n; simp only [unitriangularEntryMonomial, Finset.prod_apply]
  rw [h, entryMinorMultiplicity]
  refine prod_mem _ _ _ fun i _ => prod_mem _ _ _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]; exact entry_mem i j hij (e i j)
  · simp only [if_neg hij]; exact one_mem 0

theorem term_le (i j k : Fin m) (x : ℕ) :
    (if i < j then (Pi.single (minorIndexOfColumn j) x : Fin m → ℕ) else 0) k ≤
      if (k : ℕ) + 1 < m then (if i < j then x * ((j : ℕ) - i) else 0) else 0 := by
  by_cases hij : i < j
  · have hl : (i : ℕ) < j := hij
    simp only [if_pos hij]
    rw [Pi.single_apply]
    by_cases h1 : k = minorIndexOfColumn j
    · have h2 : (k : ℕ) + 1 < m := by rw [h1]; simp only [minorIndexOfColumn]; omega
      rw [if_pos h1, if_pos h2]
      exact Nat.le_mul_of_pos_right x (by omega)
    · rw [if_neg h1]; exact Nat.zero_le _
  · simp [hij]

theorem entryMinorMultiplicity_le (e : Fin m → Fin m → ℕ) (k : Fin m) :
    entryMinorMultiplicity e k ≤ if (k : ℕ) + 1 < m then heightWeightedDegree e else 0 := by
  have h1 : entryMinorMultiplicity e k ≤ ∑ i, ∑ j,
      (if (k : ℕ) + 1 < m then (if i < j then e i j * ((j : ℕ) - i) else 0) else 0) := by
    simp only [entryMinorMultiplicity, Finset.sum_apply]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => term_le i j k (e i j)
  by_cases hk : (k : ℕ) + 1 < m
  · simp only [if_pos hk] at h1 ⊢; exact h1
  · simp only [if_neg hk, sum_const_zero] at h1 ⊢; exact h1

end ChangeOfWeight.MonomialEnumeration

namespace ChangeOfWeight

open ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.MonomialEnumeration

theorem monomial_mem_vlam_of_le_multiplicity {m : ℕ} {F : Type*} [Field F] {O : Type*} [CommRing O] [Algebra O F]
    (a : Fin m → ℕ) (g : ℕ) (ha : ∀ k : Fin m, (k : ℕ) + 1 < m → g ≤ a k)
    (e : Fin m → Fin m → ℕ) (hdeg : heightWeightedDegree e ≤ g) :
    (fun n : UpperUnitriangularMatrix m F => ∏ i, ∏ j, if i < j then n.1 i j ^ e i j else 1) ∈ MinorMonomialSpan O a := by
  refine mem_mono (unitriangularEntryMonomial_mem (F := F) (O := O) e) fun k => (entryMinorMultiplicity_le e k).trans ?_
  by_cases hk : (k : ℕ) + 1 < m
  · rw [if_pos hk]; exact hdeg.trans (ha k hk)
  · rw [if_neg hk]; exact Nat.zero_le _

end ChangeOfWeight

end
section

noncomputable section
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm

namespace ChangeOfWeight.ClassicalEvaluationDivisibility

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem kapL_congr {lam lam' : L.Emb → Fin L.m → ℤ} {S : Finset L.Emb} (h : ∀ e ∈ S, lam e = lam' e) :
    algebraicWeightChar lam S = algebraicWeightChar lam' S := by
  refine MonoidHom.ext fun u => ?_
  show (∏ q : S × Fin L.m, u q ^ lam q.1 q.2.rev : Oˣ) = ∏ q : S × Fin L.m, u q ^ lam' q.1 q.2.rev
  exact Finset.prod_congr rfl fun q _ => by rw [h q.1.1 q.1.2]

theorem actL_congr {lam lam' : L.Emb → Fin L.m → ℤ} {s : ℕ} {S : Finset L.Emb} (h : ∀ e ∈ S, lam e = lam' e)
    (γ : L.IntegralMatrix₂) (f : PointFunctionSpace L s S O) : algebraicWeightAction lam s S γ f = algebraicWeightAction lam' s S γ f := by
  show actF ⊤ (algebraicWeightCharTop lam S) γ f = actF ⊤ (algebraicWeightCharTop lam' S) γ f
  unfold algebraicWeightCharTop
  rw [kapL_congr h]

def clG (s : ℕ) (S : Finset L.Emb) (μ : S → Fin L.m → ℤ) : Set (PointFunctionSpace L s S O) :=
  Set.range (fun c : ∀ e : S, Mono (wMult (μ e)) => fun p => ∏ e : S, minorMonomial (wMult (μ e)) (c e) (pointMatrixIntegral p e))

theorem classicalSpace_congr {lam lam' : L.Emb → Fin L.m → ℤ} {s : ℕ} {S : Finset L.Emb} (h : ∀ e ∈ S, lam e = lam' e) :
    classicalSpace lam s S = classicalSpace lam' s S := by
  have hf : (fun e : S => lam e) = (fun e : S => lam' e) := funext fun e => h e.1 e.2
  show Submodule.span O (clG s S (fun e : S => lam e)) = Submodule.span O (clG s S (fun e : S => lam' e))
  rw [hf]

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))

theorem basis_tr {lam lam' : L.Emb → Fin L.m → ℤ} {s : ℕ} {S : Finset L.Emb} (h : ∀ e ∈ S, lam e = lam' e)
    (hlam : ∀ e, Antitone (lam e)) (hlam' : ∀ e, Antitone (lam' e)) (hU : LowUp L s S) {β : Type}
    (b : Module.Basis β O (classicalSpace lam' s S)) :
    ∃ bs : Module.Basis β O (classicalSpace lam s S), ∀ γ b0 b',
      bs.repr (clAct hJ hϖ hτ hτu lam hlam s S hU γ (bs b0)) b' =
        b.repr (clAct hJ hϖ hτ hτu lam' hlam' s S hU γ (b b0)) b' := by
  let E := LinearEquiv.ofEq _ _ (classicalSpace_congr (s := s) h)
  refine ⟨b.map E.symm, fun γ b0 b' => ?_⟩
  rw [Module.Basis.map_repr, Module.Basis.map_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  congr 2
  apply Subtype.ext
  rw [LinearEquiv.coe_ofEq_apply]
  show algebraicWeightAction lam s S γ (E.symm (b b0)).1 = algebraicWeightAction lam' s S γ (b b0).1
  rw [actL_congr h]
  rfl
end

end ChangeOfWeight.ClassicalEvaluationDivisibility
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}

def IsPolynomialInMatrixTuple (f : (E → Matrix (Fin m) (Fin m) F) → F) : Prop :=
  IsPolynomialFunction (fun x : E × Fin m × Fin m → F => f (fun e => Matrix.of fun i j => x (e, i, j)))

theorem isPolynomialInMatrixTuple_entry (e : E) (i j : Fin m) : IsPolynomialInMatrixTuple (fun n : E → Matrix (Fin m) (Fin m) F => n e i j) :=
  isPolynomialFunction_var (e, i, j)

theorem isPolynomialInMatrixTuple_const (c : F) : IsPolynomialInMatrixTuple (E := E) (m := m) (fun _ => c) := isPolynomialFunction_const c

theorem IsPolynomialInMatrixTuple.mul {f g : (E → Matrix (Fin m) (Fin m) F) → F} (hf : IsPolynomialInMatrixTuple f) (hg : IsPolynomialInMatrixTuple g) :
    IsPolynomialInMatrixTuple (fun x => f x * g x) := IsPolynomialFunction.mul hf hg

theorem isPolynomialInMatrixTuple_sum {κ : Type*} (s : Finset κ) (f : κ → (E → Matrix (Fin m) (Fin m) F) → F)
    (h : ∀ k ∈ s, IsPolynomialInMatrixTuple (f k)) : IsPolynomialInMatrixTuple (fun x => ∑ k ∈ s, f k x) :=
  isPolynomialFunction_sum s (fun k x => f k (fun e => Matrix.of fun i j => x (e, i, j))) h

theorem isPolynomialInMatrixTuple_prod {κ : Type*} (s : Finset κ) (f : κ → (E → Matrix (Fin m) (Fin m) F) → F)
    (h : ∀ k ∈ s, IsPolynomialInMatrixTuple (f k)) : IsPolynomialInMatrixTuple (fun x => ∏ k ∈ s, f k x) :=
  isPolynomialFunction_prod s (fun k x => f k (fun e => Matrix.of fun i j => x (e, i, j))) h

theorem isPolynomialInMatrixTuple_det {k : ℕ} (A : (E → Matrix (Fin m) (Fin m) F) → Matrix (Fin k) (Fin k) F)
    (h : ∀ a b, IsPolynomialInMatrixTuple (fun x => A x a b)) : IsPolynomialInMatrixTuple (fun x => (A x).det) :=
  isPolynomialFunction_det (fun x => A (fun e => Matrix.of fun i j => x (e, i, j))) h

theorem IsPolynomialInMatrixTuple.eq_zero_mul [Infinite F] {f q : (E → Matrix (Fin m) (Fin m) F) → F} (hf : IsPolynomialInMatrixTuple f)
    (hq : IsPolynomialInMatrixTuple q) (h : ∀ n, f n * q n = 0) (n₀ : E → Matrix (Fin m) (Fin m) F) (h1 : q n₀ ≠ 0) :
    ∀ n, f n = 0 := by
  have key := IsPolynomialFunction.eq_zero_mul hf hq (fun x => h _) (fun p => n₀ p.1 p.2.1 p.2.2) h1
  intro n
  exact key (fun p => n p.1 p.2.1 p.2.2)

def monomialTupleCombination (a : E → Fin m → ℕ) (α : (∀ e, Mono (a e)) → F) (n : E → Matrix (Fin m) (Fin m) F) : F :=
  ∑ c, α c * ∏ e, minorMonomial (a e) (c e) (n e)

theorem monomialTupleCombination_low (a : E → Fin m → ℕ) (α : (∀ e, Mono (a e)) → F) (n b : E → Matrix (Fin m) (Fin m) F)
    (hb : ∀ e, (b e).IsLowerTriangular) :
    monomialTupleCombination a α (fun e => n e * b e) = (∏ e, minorMonomialLowerChar (a e) (b e)) * monomialTupleCombination a α n := by
  simp only [monomialTupleCombination, minorMonomial_mul_lowerTriangular _ _ _ (hb _), prod_mul_distrib, mul_sum]
  refine sum_congr rfl fun c _ => by ring

theorem isPolynomialInMatrixTuple_monoF (a : E → Fin m → ℕ) (e : E) (c : Mono (a e)) :
    IsPolynomialInMatrixTuple (fun n : E → Matrix (Fin m) (Fin m) F => minorMonomial (a e) c (n e)) := by
  unfold minorMonomial lastColumnsMinor
  exact isPolynomialInMatrixTuple_prod _ _ fun k _ => isPolynomialInMatrixTuple_prod _ _ fun r _ => isPolynomialInMatrixTuple_det _ fun x y => isPolynomialInMatrixTuple_entry _ _ _

theorem isPT_monomialTupleCombination (a : E → Fin m → ℕ) (α : (∀ e, Mono (a e)) → F) : IsPolynomialInMatrixTuple (monomialTupleCombination a α) := by
  unfold monomialTupleCombination
  exact isPolynomialInMatrixTuple_sum _ _ fun c _ => (isPolynomialInMatrixTuple_const _).mul (isPolynomialInMatrixTuple_prod _ _ fun e _ => isPolynomialInMatrixTuple_monoF a e (c e))

def adjugateMinorProdField (g : Matrix (Fin m) (Fin m) F) : F :=
  ∏ k : Fin (m + 1), ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor g.adjugate k (Nat.lt_succ_iff.1 k.isLt)

theorem isPolynomialInMatrixTuple_adjugate (e : E) (i j : Fin m) :
    IsPolynomialInMatrixTuple (fun n : E → Matrix (Fin m) (Fin m) F => (n e).adjugate i j) := by
  simp only [adjugate_apply]
  refine isPolynomialInMatrixTuple_det _ fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [updateRow_self]
    exact isPolynomialInMatrixTuple_const _
  · simp only [updateRow_ne h]
    exact isPolynomialInMatrixTuple_entry e a b

theorem isPT_adjugateMinorProd (e : E) : IsPolynomialInMatrixTuple (fun n : E → Matrix (Fin m) (Fin m) F => adjugateMinorProdField (n e)) := by
  unfold adjugateMinorProdField ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead
  exact isPolynomialInMatrixTuple_prod _ _ fun k _ => isPolynomialInMatrixTuple_det _ fun a b => isPolynomialInMatrixTuple_adjugate _ _ _

theorem adjugateMinorProdField_one : adjugateMinorProdField (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  unfold adjugateMinorProdField ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead
  simp only [adjugate_one]
  exact prod_eq_one fun k _ => by
    rw [submatrix_one _ (Fin.castLE_injective _), det_one]

theorem leadingMinorsNeZero_invF (g : Matrix (Fin m) (Fin m) F) (hd : g.det ≠ 0) (hq : adjugateMinorProdField g ≠ 0) :
    ChangeOfWeight.IwahoriLUDecomposition.LeadingMinorsNeZero g⁻¹ := by
  intro k hk
  have h1 := (prod_ne_zero_iff.1 hq) ⟨k, Nat.lt_succ_of_le hk⟩ (mem_univ _)
  unfold ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor ChangeOfWeight.IwahoriLUDecomposition.lead at h1 ⊢
  have e : (Ring.inverse g.det • g.adjugate).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Ring.inverse g.det • g.adjugate.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j; simp
  rw [Matrix.inv_def, e, det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (by rw [Ring.inverse_eq_inv']; exact inv_ne_zero hd)) h1

theorem monomialTupleCombination_zero_of_uni [Infinite F] (a : E → Fin m → ℕ) (α : (∀ e, Mono (a e)) → F)
    (h : ∀ u : E → Matrix (Fin m) (Fin m) F, (∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (u e)) → monomialTupleCombination a α u = 0) :
    ∀ n, monomialTupleCombination a α n = 0 := by
  refine IsPolynomialInMatrixTuple.eq_zero_mul (isPT_monomialTupleCombination a α)
    (isPolynomialInMatrixTuple_prod univ (fun e n => (n e).det * adjugateMinorProdField (n e))
      fun e _ => (isPolynomialInMatrixTuple_det _ fun i j => isPolynomialInMatrixTuple_entry e i j).mul (isPT_adjugateMinorProd e)) (fun n => ?_) 1
    (by simp [adjugateMinorProdField_one])
  by_cases hq : ∏ e, (n e).det * adjugateMinorProdField (n e) = 0
  · rw [hq, mul_zero]
  have hne : ∀ e, (n e).det ≠ 0 ∧ adjugateMinorProdField (n e) ≠ 0 := fun e => by
    have := (prod_ne_zero_iff.1 hq) e (mem_univ _)
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have hd := fun e => eq_inv_up_inv_mul_inv_low_inv (isUnit_iff_ne_zero.2 (hne e).1) (leadingMinorsNeZero_invF (n e) (hne e).1 (hne e).2)
  have hn : n = fun e => (ChangeOfWeight.IwahoriLUDecomposition.up (n e)⁻¹)⁻¹ * (ChangeOfWeight.IwahoriLUDecomposition.low (n e)⁻¹)⁻¹ := funext fun e => (hd e).2.2.2
  rw [hn, monomialTupleCombination_low a α _ _ fun e => (hd e).2.1, h _ fun e => (hd e).1, mul_zero, zero_mul]

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoCm

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}

theorem isPolynomialFunction_wm (w : PositiveRoot m → F) (e : E) (k j : Fin m) :
    IsPolynomialFunction (fun y : E × PositiveRoot m → F => UnitriangularOfCoords (fun q => w q * y (e, q)) k j) := by
  by_cases h : k < j
  · simp only [UnitriangularOfCoords, Matrix.of_apply, dif_pos h]
    exact (isPolynomialFunction_const _).mul (isPolynomialFunction_var _)
  · simp only [UnitriangularOfCoords, Matrix.of_apply, dif_neg h]
    exact isPolynomialFunction_const _

theorem monomialTupleCombination_zero_of_disc [Infinite F] (a : E → Fin m → ℕ) (α : (∀ e, Mono (a e)) → F)
    (r : E → Matrix (Fin m) (Fin m) F) (hr : ∀ e, IsUni (r e)) (w : E → PositiveRoot m → F)
    (hw : ∀ e q, w e q ≠ 0) (T : Set F) (hT : T.Infinite)
    (h : ∀ y : E → PositiveRoot m → F, (∀ e q, y e q ∈ T) →
      monomialTupleCombination a α (fun e => r e * UnitriangularOfCoords (fun q => w e q * y e q)) = 0) :
    ∀ n, monomialTupleCombination a α n = 0 := by
  refine monomialTupleCombination_zero_of_uni a α fun u hu => ?_
  have hpf : IsPolynomialFunction (fun y : E × PositiveRoot m → F =>
      monomialTupleCombination a α (fun e => r e * UnitriangularOfCoords (fun q => w e q * y (e, q)))) := by
    have := (isPT_monomialTupleCombination a α).comp
      (fun p y => (r p.1 * UnitriangularOfCoords (fun q => w p.1 q * y (p.1, q))) p.2.1 p.2.2) (fun p => ?_)
    · exact this
    · simp only [Matrix.mul_apply]
      exact isPolynomialFunction_sum _ _ fun k _ => (isPolynomialFunction_const _).mul (isPolynomialFunction_wm _ _ _ _)
  have h0 := hpf.eq_zero_set (fun _ => T) (fun _ => hT)
    (fun y hy => h (fun e q => y (e, q)) (fun e q => hy (e, q)))
  have hz : ∀ e, IsUni ((r e)⁻¹ * u e) := fun e => uni_mul (uni_inv (hr e)) (hu e)
  have key := h0 (fun p => ((r p.1)⁻¹ * u p.1) p.2.1.1 p.2.1.2 / w p.1 p.2)
  have hu' : (fun e => r e * UnitriangularOfCoords (fun q => w e q * (((r e)⁻¹ * u e) q.1.1 q.1.2 / w e q))) = u := by
    funext e
    have h1 : (fun q : PositiveRoot m => w e q * (((r e)⁻¹ * u e) q.1.1 q.1.2 / w e q)) =
        fun q => ((r e)⁻¹ * u e) q.1.1 q.1.2 := funext fun q => mul_div_cancel₀ _ (hw e q)
    rw [h1, of_uni (hz e), ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [det_uni (hr e)]; exact isUnit_one),
      Matrix.one_mul]
  rw [← hu']
  exact key

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem omap_umat_eq_unitriangularOfCoords (ϖ : O) (s : ℕ) (y : PositiveRoot L.m → O) :
    omap O L.m (ScaledUnipotentMatrix ϖ s y) = UnitriangularOfCoords (fun q => ((ϖ : F) ^ (s * q.ht)) * (y q : F)) := by
  ext i j
  simp only [omap, RingHom.mapMatrix_apply, Matrix.map_apply, Subring.coe_subtype]
  rcases lt_trichotomy i j with h | h | h
  · rw [umat_apply_of_lt _ _ _ h]
    simp only [UnitriangularOfCoords, Matrix.of_apply, dif_pos h, PositiveRoot.ht]
    push_cast; ring
  · subst h
    rw [(isUni_umat ϖ s y).2 i]
    simp [UnitriangularOfCoords]
  · rw [(isUni_umat ϖ s y).1 h]
    simp [UnitriangularOfCoords, not_lt.2 (le_of_lt h), ne_of_gt h]

variable [CharZero F]

theorem cl_rel_all (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb)
    (β : (∀ e : S, Mono (wMult (lam e))) → O) (h : ∀ q : Pt L s S, ∑ c, β c * clFn lam s S c q = 0)
    (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    ∑ c, β c * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e) = 0 := by
  let c₀ : Cos L s := Quotient.mk _ ⟨1, uni_one⟩
  have hT : (Set.range (fun x : O => (x : F))).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : F)) Nat.cast_injective
      (fun k => ⟨(k : O), by simp⟩)
  have hw : ∀ (e : S) (q : PositiveRoot L.m), ((L.τ e L.ϖp : O) : F) ^ (s * q.ht) ≠ 0 := fun e q =>
    pow_ne_zero _ fun h0 => hτ e (Subtype.ext h0)
  have key := monomialTupleCombination_zero_of_disc (F := F) (E := S) (fun e => wMult (lam e)) (fun c => (β c : F))
    (fun e => omap O L.m ((L.τ e).mapMatrix c₀.rep)) (fun e => uni_map' _ (uni_map' _ c₀.rep_uni))
    (fun e q => ((L.τ e L.ϖp : O) : F) ^ (s * q.ht)) hw _ hT ?_ (fun e => omap O L.m (n e))
  · apply Subtype.ext
    have e1 : O.subtype (∑ c, β c * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e)) = 0 := by
      simp only [map_sum, map_mul, map_prod, ← minorMonomial_mapMatrix₂]
      exact key
    simpa using e1
  · intro y hy
    choose o ho using hy
    have hp : ∀ e : S, omap O L.m ((L.τ e).mapMatrix c₀.rep) *
        UnitriangularOfCoords (fun q => ((L.τ e L.ϖp : O) : F) ^ (s * q.ht) * y e q) =
        omap O L.m (pointMatrixIntegral ((c₀, o) : Pt L s S) e) := by
      intro e
      simp only [pointMatrixIntegral, map_mul, omap_umat_eq_unitriangularOfCoords]
      congr 2
      funext q; rw [← ho e q]
    simp only [monomialTupleCombination, hp]
    have e2 := h (c₀, o)
    have e3 : O.subtype (∑ c, β c * clFn lam s S c (c₀, o)) = 0 := by rw [e2, map_zero]
    simp only [map_sum, map_mul, clFn, map_prod, ← minorMonomial_mapMatrix₂] at e3
    exact e3

variable (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb)

theorem exists_coef (f : classicalSpace lam s S) :
    ∃ β : (∀ e : S, Mono (wMult (lam e))) → O, f.1 = ∑ c, β c • clFn lam s S c := by
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 f.2
  exact ⟨β, hβ.symm⟩

def classicalCoefficients (f : classicalSpace lam s S) : (∀ e : S, Mono (wMult (lam e))) → O := (exists_coef lam s S f).choose

theorem eq_sum_classicalCoefficients (f : classicalSpace lam s S) : f.1 = ∑ c, classicalCoefficients lam s S f c • clFn lam s S c :=
  (exists_coef lam s S f).choose_spec

def classicalExtension (f : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) O) : O :=
  ∑ c, classicalCoefficients lam s S f c * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e)

theorem sum_clFn_apply (β : (∀ e : S, Mono (wMult (lam e))) → O) (q : Pt L s S) :
    (∑ c, β c • clFn lam s S c) q = ∑ c, β c * clFn lam s S c q := by
  simp [Finset.sum_apply]

theorem classicalExtension_eq_sum (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (f : classicalSpace lam s S) (β : (∀ e : S, Mono (wMult (lam e))) → O)
    (hβ : f.1 = ∑ c, β c • clFn lam s S c) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtension lam s S f n = ∑ c, β c * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e) := by
  have h := cl_rel_all hτ lam s S (fun c => classicalCoefficients lam s S f c - β c) (fun q => by
    have e1 := congrFun ((eq_sum_classicalCoefficients lam s S f).symm.trans hβ) q
    rw [sum_clFn_apply, sum_clFn_apply] at e1
    simp only [sub_mul, sum_sub_distrib, e1, sub_self]) n
  simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at h
  exact h

theorem classicalExtension_pointMatrixIntegral (f : classicalSpace lam s S) (q : Pt L s S) : classicalExtension lam s S f (fun e => pointMatrixIntegral q e) = f.1 q := by
  rw [eq_sum_classicalCoefficients lam s S f, sum_clFn_apply]
  rfl

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}
variable [CharZero F] (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb)

def cauchyBinetCoefficient (g : L.IntegralMatrix₂) (c c' : ∀ e : S, Mono (wMult (lam e))) : O :=
  ∏ e : S, ∏ k : Fin L.m, ∏ r : Fin (wMult (lam e) k), sortedMinor₂ (c e k r) (c' e k r) ((L.τ e).mapMatrix g)

theorem prod_mono_mul (g : L.IntegralMatrix₂) (c : ∀ e : S, Mono (wMult (lam e))) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    ∏ e : S, minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g * n e) =
      ∑ c', cauchyBinetCoefficient lam S g c c' * ∏ e : S, minorMonomial (wMult (lam e)) (c' e) (n e) := by
  simp only [minorMonomial_mul_cauchyBinet, cauchyBinetCoefficient]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun c' _ => ?_
  rw [prod_mul_distrib]

theorem classicalExtension_mapMatrix_mul (f : classicalSpace lam s S) (g : L.IntegralMatrix₂) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtension lam s S f (fun e => (L.τ e).mapMatrix g * n e) =
      ∑ c', (∑ c, classicalCoefficients lam s S f c * cauchyBinetCoefficient lam S g c c') * ∏ e : S, minorMonomial (wMult (lam e)) (c' e) (n e) := by
  simp only [classicalExtension, prod_mono_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun c' _ => sum_congr rfl fun c _ => by ring

def detUnitPartPower (g : L.IntegralMatrix₂) : O := ∏ e : S, ((upart (L.τ e L.ϖp) ((L.τ e g.det : O) : F) ^ wDet (lam e) : Oˣ) : O)

def classicalTranslateFun (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) : PointFunctionSpace L s S O :=
  fun q => detUnitPartPower lam S g * classicalExtension lam s S f (fun e => (L.τ e).mapMatrix g * pointMatrixIntegral q e)

def classicalTranslateCoeff (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) (c' : ∀ e : S, Mono (wMult (lam e))) : O :=
  detUnitPartPower lam S g * ∑ c, classicalCoefficients lam s S f c * cauchyBinetCoefficient lam S g c c'

theorem classicalTranslateFun_eq_sum (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) :
    classicalTranslateFun lam s S g f = ∑ c', classicalTranslateCoeff lam s S g f c' • clFn lam s S c' := by
  funext q
  rw [sum_clFn_apply]
  simp only [classicalTranslateFun, classicalTranslateCoeff, classicalExtension_mapMatrix_mul, mul_sum]
  exact sum_congr rfl fun c' _ => by rw [← mul_sum, mul_assoc]; rfl

theorem classicalTranslateFun_mem (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) : classicalTranslateFun lam s S g f ∈ classicalSpace lam s S := by
  rw [classicalTranslateFun_eq_sum]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

variable (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
include hτ

theorem classicalExtension_add (f f' : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtension lam s S (f + f') n = classicalExtension lam s S f n + classicalExtension lam s S f' n := by
  rw [classicalExtension_eq_sum lam s S hτ (f + f') (fun c => classicalCoefficients lam s S f c + classicalCoefficients lam s S f' c)]
  · simp only [classicalExtension, add_mul, sum_add_distrib]
  · rw [Submodule.coe_add, eq_sum_classicalCoefficients lam s S f, eq_sum_classicalCoefficients lam s S f']
    simp only [add_smul, sum_add_distrib]

theorem classicalExtension_smul (a : O) (f : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtension lam s S (a • f) n = a * classicalExtension lam s S f n := by
  rw [classicalExtension_eq_sum lam s S hτ (a • f) (fun c => a * classicalCoefficients lam s S f c)]
  · simp only [classicalExtension, mul_sum, mul_assoc]
  · rw [Submodule.coe_smul, eq_sum_classicalCoefficients lam s S f]
    simp only [smul_sum, smul_smul]

def rhoL (g : L.IntegralMatrix₂) : classicalSpace lam s S →ₗ[O] classicalSpace lam s S where
  toFun f := ⟨classicalTranslateFun lam s S g f, classicalTranslateFun_mem lam s S g f⟩
  map_add' f f' := Subtype.ext (funext fun q => by
    simp only [classicalTranslateFun, classicalExtension_add lam s S hτ, mul_add]; rfl)
  map_smul' a f := Subtype.ext (funext fun q => by
    show detUnitPartPower lam S g * classicalExtension lam s S (a • f) _ = a * (detUnitPartPower lam S g * classicalExtension lam s S f _)
    rw [classicalExtension_smul lam s S hτ]
    ring)

theorem classicalTranslate_apply (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) (q : Pt L s S) :
    (rhoL lam s S hτ g f).1 q = detUnitPartPower lam S g * classicalExtension lam s S f (fun e => (L.τ e).mapMatrix g * pointMatrixIntegral q e) := rfl

theorem classicalExtension_classicalTranslate (g : L.IntegralMatrix₂) (f : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtension lam s S (rhoL lam s S hτ g f) n =
      detUnitPartPower lam S g * classicalExtension lam s S f (fun e => (L.τ e).mapMatrix g * n e) := by
  rw [classicalExtension_eq_sum lam s S hτ _ (classicalTranslateCoeff lam s S g f) (classicalTranslateFun_eq_sum lam s S g f), classicalExtension_mapMatrix_mul]
  simp only [classicalTranslateCoeff, mul_sum, sum_mul, mul_assoc]

theorem classicalTranslate_clFn (g : L.IntegralMatrix₂) (c : ∀ e : S, Mono (wMult (lam e))) (q : Pt L s S) :
    (rhoL lam s S hτ g ⟨clFn lam s S c, Submodule.subset_span ⟨c, rfl⟩⟩).1 q =
      detUnitPartPower lam S g * ∏ e : S, minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g * pointMatrixIntegral q e) := by
  rw [classicalTranslate_apply, classicalExtension_eq_sum lam s S hτ _ (fun c' => if c' = c then 1 else 0)]
  · simp
  · simp [ite_smul]

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} [CharZero F]
variable (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb) (hτ : ∀ e, L.τ e L.ϖp ≠ 0)
  (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))

include hτ hτu in
theorem detUnitPartPower_mul (g h : L.IntegralMatrix₂) (hg : ∀ e : S, UpForm (L.τ e L.ϖp) ((L.τ e g.det : O) : F))
    (hh : ∀ e : S, UpForm (L.τ e L.ϖp) ((L.τ e h.det : O) : F)) :
    detUnitPartPower lam S (g * h) = detUnitPartPower lam S g * detUnitPartPower lam S h := by
  simp only [detUnitPartPower, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  rw [det_mul, map_mul, Subring.coe_mul, upart_mul hϖF (hτu e) (hg e) (hh e), mul_zpow, Units.val_mul]

include hτ hτu in
theorem detUnitPartPower_one : detUnitPartPower lam S (1 : L.IntegralMatrix₂) = 1 := by
  simp only [detUnitPartPower, det_one, map_one]
  refine prod_eq_one fun e _ => ?_
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  rw [OneMemClass.coe_one, upart_one hϖF (hτu e), _root_.one_zpow, Units.val_one]

include hτu in
theorem classicalTranslate_mul (g h : L.IntegralMatrix₂) (hg : ∀ e : S, UpForm (L.τ e L.ϖp) ((L.τ e g.det : O) : F))
    (hh : ∀ e : S, UpForm (L.τ e L.ϖp) ((L.τ e h.det : O) : F)) :
    rhoL lam s S hτ (g * h) = (rhoL lam s S hτ h).comp (rhoL lam s S hτ g) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun q => ?_)
  rw [LinearMap.comp_apply, classicalTranslate_apply, classicalTranslate_apply, classicalExtension_classicalTranslate, detUnitPartPower_mul lam S hτ hτu g h hg hh]
  simp only [map_mul, Matrix.mul_assoc]
  ring

include hτu in
theorem classicalTranslate_one : rhoL lam s S hτ (1 : L.IntegralMatrix₂) = LinearMap.id := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun q => ?_)
  rw [classicalTranslate_apply, detUnitPartPower_one lam S hτ hτu, one_mul]
  simp only [map_one, Matrix.one_mul]
  exact classicalExtension_pointMatrixIntegral lam s S f q

def classicalExtensionField (f : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) F) : F :=
  ∑ c, (classicalCoefficients lam s S f c : F) * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e)

theorem extMF_omap_eq_extM (f : classicalSpace lam s S) (n : S → Matrix (Fin L.m) (Fin L.m) O) :
    classicalExtensionField lam s S f (fun e => omap O L.m (n e)) = (classicalExtension lam s S f n : F) := by
  have e1 : O.subtype (classicalExtension lam s S f n) = classicalExtensionField lam s S f (fun e => omap O L.m (n e)) := by
    simp only [classicalExtension, classicalExtensionField, map_sum, map_mul, map_prod, ← minorMonomial_mapMatrix₂]
    rfl
  exact e1.symm

theorem classicalExtensionField_mul_lowerTriangular (f : classicalSpace lam s S) (n b : S → Matrix (Fin L.m) (Fin L.m) F)
    (hb : ∀ e, (b e).IsLowerTriangular) :
    classicalExtensionField lam s S f (fun e => n e * b e) = (∏ e : S, minorMonomialLowerChar (wMult (lam e)) (b e)) * classicalExtensionField lam s S f n := by
  simp only [classicalExtensionField, minorMonomial_mul_lowerTriangular _ _ _ (hb _), prod_mul_distrib, mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem classicalExtension_mul_lowerTriangular (f : classicalSpace lam s S) (n b : S → Matrix (Fin L.m) (Fin L.m) O)
    (hb : ∀ e, (b e).IsLowerTriangular) :
    classicalExtension lam s S f (fun e => n e * b e) = (∏ e : S, minorMonomialLowerChar (wMult (lam e)) (b e)) * classicalExtension lam s S f n := by
  simp only [classicalExtension, minorMonomial_mul_lowerTriangular _ _ _ (hb _), prod_mul_distrib, mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem scal_comm (t : O) (M : Matrix (Fin L.m) (Fin L.m) O) :
    diagonal (fun _ => t) * M = M * diagonal (fun _ => t) := by
  ext i j; simp [diagonal_mul, mul_diagonal, mul_comm]

def scalarMatrixEigenvalue (z : L.Op) : O :=
  detUnitPartPower lam S (diagonal fun _ => z) * ∏ e : S, minorMonomialLowerChar (wMult (lam e)) (diagonal fun _ : Fin L.m => L.τ e z)

theorem classicalTranslate_scalar (z : L.Op) (f : classicalSpace lam s S) :
    rhoL lam s S hτ (diagonal fun _ => z) f = scalarMatrixEigenvalue lam S z • f := by
  refine Subtype.ext (funext fun q => ?_)
  rw [classicalTranslate_apply]
  have h1 : (fun e : S => (L.τ e).mapMatrix (diagonal fun _ => z) * pointMatrixIntegral q e) =
      fun e => pointMatrixIntegral q e * diagonal (fun _ => L.τ e z) := by
    funext e
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _), scal_comm]
  rw [h1, classicalExtension_mul_lowerTriangular lam s S f _ _ (fun e => Matrix.blockTriangular_diagonal _), classicalExtension_pointMatrixIntegral]
  simp only [scalarMatrixEigenvalue, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_charM_scalar_eq_pow (a : Fin L.m → ℕ) (t : O) : ∃ N : ℕ, minorMonomialLowerChar a (diagonal fun _ : Fin L.m => t) = t ^ N :=
  ⟨∑ k : Fin L.m, ((k : ℕ) + 1) * a k, by
    simp only [minorMonomialLowerChar, diagonal_apply_eq, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      ← prod_pow_eq_pow_sum]⟩

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def HasLowerDiagonalExponents (s : ℕ) (S : Finset L.Emb) (γ : L.IntegralMatrix₂) (k : L.Emb → Fin L.m → ℕ) : Prop :=
  ∀ (p : Pt L s S) (e : S) (i : Fin L.m), ∃ u : Oˣ,
    lowB γ p e i i = ((u : O) : F) * ((L.τ e L.ϖp : O) : F) ^ k e i

theorem one_mem_iwahoriSet : (1 : L.IntegralMatrix₂) ∈ L.IwahoriSet₂ :=
  ⟨by simp, fun i j h => by rw [Matrix.one_apply_ne (ne_of_gt h)]; exact Ideal.zero_mem _⟩

theorem lowB_diagonal {s : ℕ} {S : Finset L.Emb} (d : Fin L.m → L.Op) (p : Pt L s S) (e : S)
    (hne : ∀ i, L.τ e (d i) ≠ 0) :
    lowB (diagonal d) p e = diagonal (fun i => ((L.τ e (d i) : O) : F)) := by
  set D : Matrix (Fin L.m) (Fin L.m) F := diagonal (fun i => ((L.τ e (d i) : O) : F)) with hD
  have hDi : ∀ i, ((L.τ e (d i) : O) : F) ≠ 0 := fun i h0 => hne i (Subtype.ext h0)
  have hg : embeddedMatrix (diagonal d) e = D := by
    rw [embeddedMatrix_diagonal, omap, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]; rfl
  have hU : IsUni (PointMatrix p e) := by rw [pointMatrix_eq_omap_pointMatrixIntegral]; exact uni_map' _ (pointMatrixIntegral_uni p e)
  set N : Matrix (Fin L.m) (Fin L.m) F :=
    Matrix.of fun i j => ((L.τ e (d i) : O) : F) * PointMatrix p e i j * (((L.τ e (d j) : O) : F))⁻¹ with hN
  have hNU : IsUni N := ⟨fun i j h => by simp [hN, hU.1 h], fun i => by
    simp only [hN, Matrix.of_apply, hU.2 i, mul_one]; exact mul_inv_cancel₀ (hDi i)⟩
  have hDG : IsRegularLowerTriangular D := ⟨Matrix.blockTriangular_diagonal _, fun i => by
    rw [hD, diagonal_apply_eq]; exact mem_nonZeroDivisors_of_ne_zero (hDi i)⟩
  have he : embeddedMatrix (diagonal d) e * PointMatrix p e = N * D := by
    rw [hg]; ext i j
    simp only [hD, hN, diagonal_mul, mul_diagonal, Matrix.of_apply]
    rw [mul_assoc, inv_mul_cancel₀ (hDi j), mul_one]
  exact (upper_lower_factors_eq_of_eq_mul hNU hDG he).2

variable [IsLocalRing O] (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem hasLowerDiagonalExponents_zero_of_iwahori {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) : HasLowerDiagonalExponents s S γ 0 := fun p e i => by
  obtain ⟨u, hu⟩ := lowB_diag_unit_of_mem_iwahori hJ hϖ hτ hτu hγ p e i
  exact ⟨u, by simp [hu]⟩

theorem hasLowerDiagonalExponents_mul {s : ℕ} {S : Finset L.Emb} {x y : L.IntegralMatrix₂} (hx : x ∈ L.IwahoriTorusMonoid) (hy : y ∈ L.IwahoriTorusMonoid)
    {kx ky : L.Emb → Fin L.m → ℕ} (h1 : HasLowerDiagonalExponents s S x kx) (h2 : HasLowerDiagonalExponents s S y ky) :
    HasLowerDiagonalExponents s S (x * y) (kx + ky) := fun p e i => by
  obtain ⟨u1, hu1⟩ := h1 (ptAct y p) e i
  obtain ⟨u2, hu2⟩ := h2 p e i
  refine ⟨u1 * u2, ?_⟩
  rw [(((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.1 x hx y hy p).2 e).2 i, hu1, hu2]
  simp only [Pi.add_apply, pow_add, Units.val_mul, Subring.coe_mul]
  ring

theorem exists_hasLowerDiagonalExponents (htd : ∀ (e : L.Emb) (x : L.Op) (k : ℕ), x ∣ L.ϖp ^ k →
      ∃ u : Oˣ, ∃ j : ℕ, L.τ e x = u * L.τ e L.ϖp ^ j) {s : ℕ} {S : Finset L.Emb} :
    ∀ γ ∈ L.IwahoriTorusMonoid, ∃ k, HasLowerDiagonalExponents s S γ k := by
  intro γ hγ
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
    · exact ⟨0, hasLowerDiagonalExponents_zero_of_iwahori hJ hϖ hτ hτu hx⟩
    · choose u j hj using fun (e : L.Emb) (i : Fin L.m) => htd e (d i) k (hk i)
      refine ⟨j, fun p e i => ⟨u e i, ?_⟩⟩
      rw [(ptAct_tor hJ hϖ hτ hτu hd hk p e).2.1, embeddedMatrix_diagonal]
      simp [omap, hj]
  | one => exact ⟨0, hasLowerDiagonalExponents_zero_of_iwahori hJ hϖ hτ hτu one_mem_iwahoriSet⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨kx, hkx⟩ := ihx
    obtain ⟨ky, hky⟩ := ihy
    exact ⟨kx + ky, hasLowerDiagonalExponents_mul hJ hϖ hτ hτu hx hy hkx hky⟩

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def basePt (s : ℕ) (S : Finset L.Emb) : Pt L s S := (Quotient.mk _ ⟨1, uni_one⟩, fun _ _ => 0)

open scoped Classical in
def kvF (s : ℕ) (γ : L.IntegralMatrix₂) : L.Emb → Fin L.m → ℕ :=
  if h : ∃ k, HasLowerDiagonalExponents s (Finset.univ : Finset L.Emb) γ k then h.choose else 0

def uniformizerNormalizationFactor (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (γ : L.IntegralMatrix₂) : O :=
  ∏ e, ∏ i, L.τ e L.ϖp ^ ((lam e i.rev - wDet (lam e)).toNat * kvF s γ e i)

section
variable (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hτ hτu

theorem hasLowerDiagonalExponents_unique {s : ℕ} {γ : L.IntegralMatrix₂} {k k' : L.Emb → Fin L.m → ℕ} (h1 : HasLowerDiagonalExponents s Finset.univ γ k)
    (h2 : HasLowerDiagonalExponents s Finset.univ γ k') : k = k' := by
  funext e i
  obtain ⟨u, hu⟩ := h1 (basePt s Finset.univ) ⟨e, mem_univ e⟩ i
  obtain ⟨u', hu'⟩ := h2 (basePt s Finset.univ) ⟨e, mem_univ e⟩ i
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  exact (upForm_uniq hϖF (hτu e) (hu.symm.trans hu')).2

theorem kvF_eq_of_hasLowerDiagonalExponents {s : ℕ} {γ : L.IntegralMatrix₂} {k : L.Emb → Fin L.m → ℕ} (hk : HasLowerDiagonalExponents s Finset.univ γ k) :
    kvF s γ = k := by
  have h : ∃ k, HasLowerDiagonalExponents s Finset.univ γ k := ⟨k, hk⟩
  rw [kvF, dif_pos h]
  exact hasLowerDiagonalExponents_unique hτ hτu h.choose_spec hk

theorem uniformizerNormalizationFactor_diagonal (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (d : Fin L.m → L.Op) (k : L.Emb → Fin L.m → ℕ)
    (hk : ∀ e i, ∃ u : Oˣ, L.τ e (d i) = u * L.τ e L.ϖp ^ k e i) :
    uniformizerNormalizationFactor lam s (diagonal d) = ∏ e, ∏ i, L.τ e L.ϖp ^ ((lam e i.rev - wDet (lam e)).toNat * k e i) := by
  have hK : HasLowerDiagonalExponents s Finset.univ (diagonal d) k := by
    intro p e i
    have hne : ∀ i, L.τ e (d i) ≠ 0 := fun i => by
      obtain ⟨u, hu⟩ := hk e i
      rw [hu]
      exact mul_ne_zero u.ne_zero (pow_ne_zero _ (hτ e))
    obtain ⟨u, hu⟩ := hk e i
    refine ⟨u, ?_⟩
    rw [lowB_diagonal d p e hne, diagonal_apply_eq, hu]
    push_cast; ring
  rw [uniformizerNormalizationFactor, kvF_eq_of_hasLowerDiagonalExponents hτ hτu hK]

variable [IsLocalRing O] (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
  (htd : ∀ (e : L.Emb) (x : L.Op) (k : ℕ), x ∣ L.ϖp ^ k → ∃ u : Oˣ, ∃ j : ℕ, L.τ e x = u * L.τ e L.ϖp ^ j)
include hJ hϖ htd

theorem hasLowerDiagonalExponents_kvF (s : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) : HasLowerDiagonalExponents s Finset.univ γ (kvF s γ) := by
  obtain ⟨k, hk⟩ := exists_hasLowerDiagonalExponents hJ hϖ hτ hτu htd (s := s) (S := Finset.univ) γ hγ
  rw [kvF_eq_of_hasLowerDiagonalExponents hτ hτu hk]; exact hk

theorem uniformizerNormalizationFactor_iwahori_biinvariant (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) {k δ k' : L.IntegralMatrix₂} (hk : k ∈ L.IwahoriSet₂) (hδ : δ ∈ L.IwahoriTorusMonoid)
    (hk' : k' ∈ L.IwahoriSet₂) : uniformizerNormalizationFactor lam s (k * δ * k') = uniformizerNormalizationFactor lam s δ := by
  have m1 : k ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hk)
  have m2 : k' ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hk')
  have h1 := hasLowerDiagonalExponents_mul hJ hϖ hτ hτu m1 hδ (hasLowerDiagonalExponents_zero_of_iwahori hJ hϖ hτ hτu hk) (hasLowerDiagonalExponents_kvF hτ hτu hJ hϖ htd s hδ)
  have h2 := hasLowerDiagonalExponents_mul hJ hϖ hτ hτu (Submonoid.mul_mem _ m1 hδ) m2 h1 (hasLowerDiagonalExponents_zero_of_iwahori hJ hϖ hτ hτu hk')
  rw [uniformizerNormalizationFactor, uniformizerNormalizationFactor, kvF_eq_of_hasLowerDiagonalExponents hτ hτu h2]
  simp

theorem uniformizerNormalizationFactor_one (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) : uniformizerNormalizationFactor lam s (1 : L.IntegralMatrix₂) = 1 := by
  rw [uniformizerNormalizationFactor, kvF_eq_of_hasLowerDiagonalExponents hτ hτu (hasLowerDiagonalExponents_zero_of_iwahori hJ hϖ hτ hτu (s := s) (S := Finset.univ) one_mem_iwahoriSet)]
  simp
end

theorem uniformizerNormalizationFactor_dvd_pow (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (γ : L.IntegralMatrix₂) (P : O)
    (hP : ∀ e, ∃ N : ℕ, L.τ e L.ϖp ∣ P ^ N) : ∃ N : ℕ, uniformizerNormalizationFactor lam s γ ∣ P ^ N := by
  choose N hN using hP
  refine ⟨∑ e, ∑ i, N e * ((lam e i.rev - wDet (lam e)).toNat * kvF s γ e i), ?_⟩
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun e _ => ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  have h := pow_dvd_pow_of_dvd (hN e) ((lam e i.rev - wDet (lam e)).toNat * kvF s γ e i)
  rwa [← pow_mul] at h

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type*} [Field F]

theorem wDet_le {m : ℕ} (lam : Fin m → ℤ) (hlam : Antitone lam) (i : Fin m) : wDet lam ≤ lam i.rev := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [wDet, dif_pos hm]
  exact hlam (show i.rev ≤ ⟨m - 1, by omega⟩ from Fin.le_def.2 (by simp; omega))

theorem charM_eq_prod {m : ℕ} (lam : Fin m → ℤ) (hlam : Antitone lam) (b : Matrix (Fin m) (Fin m) F)
    (hx : ∀ i, b i i ≠ 0) : minorMonomialLowerChar (wMult lam) b = ∏ i, b i i ^ (lam i.rev - wDet lam) := by
  have hB := lowerBorelChar_weight lam hlam b hx
  rw [lowerBorelChar] at hB
  have hX : (∏ i, b i i) ^ wDet lam ≠ 0 := zpow_ne_zero _ (prod_ne_zero_iff.2 fun i _ => hx i)
  refine mul_right_cancel₀ hX (hB.trans ?_)
  rw [← Finset.prod_zpow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (hx i), sub_add_cancel]

theorem key_field {m : ℕ} (lam : Fin m → ℤ) (hlam : Antitone lam) (b : Matrix (Fin m) (Fin m) F)
    (U : Fin m → F) (P : F) (k : Fin m → ℕ) (hU : ∀ i, U i ≠ 0) (hP : P ≠ 0)
    (hbd : ∀ i, b i i = U i * P ^ k i) :
    (∏ i, U i) ^ wDet lam * minorMonomialLowerChar (wMult lam) b =
      (∏ i, P ^ ((lam i.rev - wDet lam).toNat * k i)) * ∏ i, U i ^ lam i.rev := by
  have hx : ∀ i, b i i ≠ 0 := fun i => by rw [hbd]; exact mul_ne_zero (hU i) (pow_ne_zero _ hP)
  rw [charM_eq_prod lam hlam b hx, ← Finset.prod_zpow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hz : (0 : ℤ) ≤ lam i.rev - wDet lam := sub_nonneg.2 (wDet_le lam hlam i)
  have e1 : (P ^ k i) ^ (lam i.rev - wDet lam) = P ^ ((lam i.rev - wDet lam).toNat * k i) := by
    conv_lhs => rw [← Int.toNat_of_nonneg hz]
    rw [zpow_natCast, ← pow_mul, mul_comm]
  rw [hbd, mul_zpow, e1, ← mul_assoc, ← zpow_add₀ (hU i), add_sub_cancel, mul_comm]

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] [CharZero F] {O : Subring F} {L : LocalDataAtP O} [IsLocalRing O]
  (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
  (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
  (htd : ∀ (e : L.Emb) (x : L.Op) (k : ℕ), x ∣ L.ϖp ^ k → ∃ u : Oˣ, ∃ j : ℕ, L.τ e x = u * L.τ e L.ϖp ^ j)
include hJ hϖ hτ hτu htd

theorem scal_id (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) {δ : L.IntegralMatrix₂}
    (hδ : δ ∈ L.IwahoriTorusMonoid) (p : Pt L s Finset.univ) :
    ((detUnitPartPower lam Finset.univ δ : O) : F) * ∏ e : (Finset.univ : Finset L.Emb), minorMonomialLowerChar (wMult (lam e)) (lowB δ p e) =
      ((uniformizerNormalizationFactor lam s δ : O) : F) * (((algebraicWeightChar lam Finset.univ (lowerDiagonalUnits δ p) : Oˣ) : O) : F) := by
  choose u hu using hasLowerDiagonalExponents_kvF hτ hτu hJ hϖ htd s hδ p
  have hϖF : ∀ e : L.Emb, ((L.τ e L.ϖp : O) : F) ≠ 0 := fun e h0 => hτ e (Subtype.ext h0)
  have hdet : ∀ e : (Finset.univ : Finset L.Emb),
      upart (L.τ e L.ϖp) ((L.τ e δ.det : O) : F) = ∏ i, u e i := by
    intro e
    have h1 : ((L.τ e δ.det : O) : F) =
        (((∏ i, u e i : Oˣ) : O) : F) * ((L.τ e L.ϖp : O) : F) ^ (∑ i, kvF s δ e i) := by
      rw [← det_lowB hJ hϖ hτ hτu hδ p e,
        det_of_lowerTriangular _ ((monoid_action_lower_cocycle hJ hϖ hτ hτu).2.2 δ hδ p e).2.1]
      simp only [hu, prod_mul_distrib, prod_pow_eq_pow_sum, Units.coe_prod, coe_prod']
    rw [h1, upart_eq (hϖF e) (hτu e)]
  have hwv : ∀ e i, lowerDiagonalUnits δ p (e, i) = u e i := fun e i => by
    simp only [lowerDiagonalUnits]; rw [hu, upart_eq (hϖF e) (hτu e)]
  have hn : ((uniformizerNormalizationFactor lam s δ : O) : F) = ∏ e : (Finset.univ : Finset L.Emb),
      ∏ i, ((L.τ e L.ϖp : O) : F) ^ ((lam e i.rev - wDet (lam e)).toNat * kvF s δ e i) := by
    rw [uniformizerNormalizationFactor, coe_prod', ← Finset.prod_coe_sort]
    refine prod_congr rfl fun e _ => ?_
    rw [coe_prod']
    rfl
  rw [coe_algebraicWeightChar, Fintype.prod_prod_type, hn]
  simp only [detUnitPartPower, hdet, hwv, coe_prod', unit_zpow_coe, Units.coe_prod]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  exact key_field (lam e) (hlam e) (lowB δ p e) (fun i => ((u e i : O) : F)) _ (kvF s δ e)
    (fun i h0 => (u e i).ne_zero (Subtype.ext h0)) (hϖF e) (hu e)

theorem classicalTranslate_eq_smul_clAct (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ)
    (hU : LowUp L s Finset.univ) {δ : L.IntegralMatrix₂} (hδ : δ ∈ L.IwahoriTorusMonoid) (f : classicalSpace lam s Finset.univ) :
    rhoL lam s Finset.univ hτ δ f = uniformizerNormalizationFactor lam s δ • clAct hJ hϖ hτ hτu lam hlam s Finset.univ hU ⟨δ, hδ⟩ f := by
  refine Subtype.ext (funext fun p => Subtype.ext ?_)
  rw [classicalTranslate_apply]
  have hm : (fun e : (Finset.univ : Finset L.Emb) => omap O L.m ((L.τ e).mapMatrix δ * pointMatrixIntegral p e)) =
      fun e => PointMatrix (ptAct δ p) e * lowB δ p e := by
    funext e
    rw [map_mul, ← pointMatrix_eq_omap_pointMatrixIntegral]
    exact ((monoid_action_lower_cocycle hJ hϖ hτ hτu).2.2 δ hδ p e).1
  have h1 : ((detUnitPartPower lam Finset.univ δ * classicalExtension lam s Finset.univ f
      (fun e => (L.τ e).mapMatrix δ * pointMatrixIntegral p e) : O) : F) =
      ((detUnitPartPower lam Finset.univ δ : O) : F) * (∏ e : (Finset.univ : Finset L.Emb),
        minorMonomialLowerChar (wMult (lam e)) (lowB δ p e)) * ((f.1 (ptAct δ p) : O) : F) := by
    rw [Subring.coe_mul, ← extMF_omap_eq_extM, hm,
      classicalExtensionField_mul_lowerTriangular _ _ _ _ _ _ (fun e => ((monoid_action_lower_cocycle hJ hϖ hτ hτu).2.2 δ hδ p e).2.1)]
    have h2 : classicalExtensionField lam s Finset.univ f (PointMatrix (ptAct δ p)) = ((f.1 (ptAct δ p) : O) : F) := by
      rw [← classicalExtension_pointMatrixIntegral, ← extMF_omap_eq_extM]; rfl
    rw [h2]
    ring
  rw [h1, scal_id hJ hϖ hτ hτu htd lam hlam s hδ p]
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ = (((uniformizerNormalizationFactor lam s δ * algebraicWeightAction lam s Finset.univ δ f.1 p : O)) : F)
  simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF, wtFac_top, Subring.coe_mul]
  ring

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.LoSl

def trU {m : ℕ} (g : GL (Fin m) ℂ) : GL (Fin m) ℂ :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem transposeUnit_val {m : ℕ} (g : GL (Fin m) ℂ) : (trU g).val = g.valᵀ := rfl

theorem transposeUnit_mul {m : ℕ} (g h : GL (Fin m) ℂ) : trU (g * h) = trU h * trU g :=
  Units.ext (by simp [transposeUnit_val, transpose_mul])

theorem transposeUnit_one {m : ℕ} : trU (1 : GL (Fin m) ℂ) = 1 := Units.ext (by simp [transposeUnit_val])

def xiT {m : ℕ} (lam : Fin m → ℤ) :
    GL (Fin m) ℂ →* WeilDeligneTheory.Mat (Module.finrank ℂ (ChangeOfWeight.PolynomialMatrixFunction.Wsp (wMult lam))) ℂ where
  toFun g := (ChangeOfWeight.PolynomialMatrixFunction.minorMatrixRepresentation (wMult lam) (wDet lam) (trU g))ᵀ
  map_one' := by simp [transposeUnit_one]
  map_mul' g h := by rw [transposeUnit_mul, map_mul, transpose_mul]

end ChangeOfWeight.LoSl

namespace ChangeOfWeight.T

def HwT : Prop := ∀ (m : ℕ) (lam : Fin m → ℤ), Antitone lam → DefiniteUnitaryGroup.IsHighestWeightRep lam (ChangeOfWeight.LoSl.xiT lam)

def ProductIndependence : Prop := ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → Type) (D : ι → ℕ)
  (f : ∀ i, Fin (D i) → X i → K), (∀ i, LinearIndependent K (f i)) →
  LinearIndependent K (fun (p : ∀ i, Fin (D i)) (x : ∀ i, X i) => ∏ i, f i (p i) (x i))

def IndependenceBaseChange : Prop := ∀ (F : Type) [Field F] (O : Subring F) (K : Type) [Field K] (j : F →+* K) (X : Type) (d : ℕ)
  (v : Fin d → X → O), LinearIndependent O v → LinearIndependent K (fun i x => j (v i x : F))

def ClRelC : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb)
  (β : (∀ e : S, Mono (wMult (lam e))) → O), (∀ q : Pt L s S, ∑ c, β c * clFn lam s S c q = 0) →
  ∀ (K : Type) [Field K] (j : F →+* K) (n : S → Matrix (Fin L.m) (Fin L.m) K),
    ∑ c, j (β c : F) * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (n e) = 0

end ChangeOfWeight.T
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.LoSl
variable {F : Type} [Field F] [CharZero F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O}
variable (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb)

def extC (j : F →+* ℂ) (f : classicalSpace lam s S) (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) : ℂ :=
  ∑ c, j (ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c : F) * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (X e)

theorem extC_eq (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) (f : classicalSpace lam s S)
    (β : (∀ e : S, Mono (wMult (lam e))) → O) (hβ : f.1 = ∑ c, β c • clFn lam s S c)
    (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j f X = ∑ c, j (β c : F) * ∏ e : S, minorMonomial (wMult (lam e)) (c e) (X e) := by
  have hrel : ∀ q : Pt L s S, ∑ c, (ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c - β c) * clFn lam s S c q = 0 := by
    intro q
    have h1 := congrFun (ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S f) q
    have h2 := congrFun hβ q
    rw [ChangeOfWeight.PolynomialRepresentationEntries.sum_clFn_apply] at h1 h2
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, sub_self]
  have := hCl F O L s hτ lam S _ hrel ℂ j X
  push_cast at this
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this

theorem extC_add (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) (f g : classicalSpace lam s S)
    (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j (f + g) X = extC lam s S j f X + extC lam s S j g X := by
  rw [extC_eq lam s S hCl hτ j (f + g) (fun c => ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c + ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S g c)]
  · simp only [extC, Subring.coe_add, map_add, add_mul, Finset.sum_add_distrib]
  · rw [Submodule.coe_add, ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S f, ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S g]
    simp only [add_smul, Finset.sum_add_distrib]

theorem extC_smul (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) (o : O) (f : classicalSpace lam s S)
    (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j (o • f) X = j (o : F) * extC lam s S j f X := by
  rw [extC_eq lam s S hCl hτ j (o • f) (fun c => o * ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c)]
  · simp only [extC, Subring.coe_mul, map_mul, Finset.mul_sum, mul_assoc]
  · rw [Submodule.coe_smul, ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S f, Finset.smul_sum]
    simp only [smul_smul]

theorem extC_zero (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ)
    (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) : extC lam s S j 0 X = 0 := by
  have := extC_smul lam s S hCl hτ j 0 0 X
  rw [zero_smul] at this
  rw [this]; simp

theorem extC_clFn (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) (f : classicalSpace lam s S)
    (c₀ : ∀ e : S, Mono (wMult (lam e))) (hf : f.1 = clFn lam s S c₀) (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j f X = ∏ e : S, minorMonomial (wMult (lam e)) (c₀ e) (X e) := by
  classical
  rw [extC_eq lam s S hCl hτ j f (fun c => if c = c₀ then 1 else 0)]
  · simp only [apply_ite (fun x : O => j (x : F)), Subring.coe_one, Subring.coe_zero, map_one, map_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [hf]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem cmin_mapMatrix₃ {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {m k : ℕ} (t u : CardSubset m k)
    (M : Matrix (Fin m) (Fin m) R) : sortedMinor₂ t u (φ.mapMatrix M) = φ (sortedMinor₂ t u M) := by
  simp only [sortedMinor₂, RingHom.map_det]
  rfl

theorem extC_pt (j : F →+* ℂ) (f : classicalSpace lam s S) (q : Pt L s S) :
    extC lam s S j f (fun e => (j.comp O.subtype).mapMatrix (pointMatrixIntegral q e)) = j (f.1 q : F) := by
  have h1 := congrFun (ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S f) q
  rw [ChangeOfWeight.PolynomialRepresentationEntries.sum_clFn_apply] at h1
  rw [h1]
  simp only [extC, minorMonomial_mapMatrix₂, clFn, RingHom.comp_apply, Subring.coe_subtype]
  push_cast
  simp only [map_sum, map_mul, map_prod]

theorem prod_mono_mulC (G : S → Matrix (Fin L.m) (Fin L.m) ℂ) (c : ∀ e : S, Mono (wMult (lam e)))
    (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    ∏ e : S, minorMonomial (wMult (lam e)) (c e) (G e * X e) =
      ∑ c' : (∀ e : S, Mono (wMult (lam e))), (∏ e : S, ∏ k : Fin L.m, ∏ r : Fin (wMult (lam e) k),
        sortedMinor₂ (c e k r) (c' e k r) (G e)) * ∏ e : S, minorMonomial (wMult (lam e)) (c' e) (X e) := by
  simp only [minorMonomial_mul_cauchyBinet]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun c' _ => ?_
  rw [prod_mul_distrib]

theorem extC_act (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) (g : L.IntegralMatrix₂) (u : O)
    (ρg : classicalSpace lam s S →ₗ[O] classicalSpace lam s S)
    (hρ : ∀ (c : ∀ e : S, Mono (wMult (lam e))) (f : classicalSpace lam s S), f.1 = clFn lam s S c → ∀ q,
      (ρg f).1 q = u * ∏ e : S, minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g * pointMatrixIntegral q e))
    (f : classicalSpace lam s S) (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j (ρg f) X = j (u : F) *
      extC lam s S j f (fun e => (j.comp O.subtype).mapMatrix ((L.τ e).mapMatrix g) * X e) := by
  set cb := ChangeOfWeight.PolynomialRepresentationEntries.cauchyBinetCoefficient lam S g with hcbd
  have h1 : ∀ c, (ρg ⟨clFn lam s S c, Submodule.subset_span ⟨c, rfl⟩⟩).1 =
      ∑ c', (u * cb c c') • clFn lam s S c' := by
    intro c
    funext q
    rw [hρ c _ rfl q, ChangeOfWeight.PolynomialRepresentationEntries.sum_clFn_apply, ChangeOfWeight.PolynomialRepresentationEntries.prod_mono_mul, Finset.mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    simp only [clFn, mul_assoc, hcbd]
  have h2 : f = ∑ c, ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c •
      (⟨clFn lam s S c, Submodule.subset_span ⟨c, rfl⟩⟩ : classicalSpace lam s S) := by
    apply Subtype.ext
    rw [ChangeOfWeight.PolynomialRepresentationEntries.eq_sum_classicalCoefficients lam s S f]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  have h3 : (ρg f).1 = ∑ c', (∑ c, ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s S f c * (u * cb c c')) • clFn lam s S c' := by
    conv_lhs => rw [h2]
    rw [map_sum, Submodule.coe_sum]
    simp only [map_smul, Submodule.coe_smul, h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  have hcb : ∀ c c' : (∀ e : S, Mono (wMult (lam e))), (∏ e : S, ∏ k : Fin L.m, ∏ r : Fin (wMult (lam e) k),
      sortedMinor₂ (c e k r) (c' e k r) ((j.comp O.subtype).mapMatrix ((L.τ e).mapMatrix g))) =
        (j.comp O.subtype) (cb c c') := by
    intro c c'
    simp only [hcbd, ChangeOfWeight.PolynomialRepresentationEntries.cauchyBinetCoefficient, map_prod, cmin_mapMatrix₃]
  rw [extC_eq lam s S hCl hτ j _ _ h3]
  simp only [extC, prod_mono_mulC, hcb, RingHom.comp_apply, Subring.coe_subtype]
  push_cast
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end ChangeOfWeight.LoSl
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction

namespace ChangeOfWeight.LoSl
variable {m : ℕ} {Ix : Type} [Fintype Ix] [DecidableEq Ix] (lamC : Ix → Fin m → ℤ)

abbrev minorSpaceFinrank (e : Ix) : ℕ := Module.finrank ℂ (Wsp (wMult (lamC e)))

def theta (p : ∀ e, Fin (minorSpaceFinrank lamC e)) (X : Ix → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ e, ((minorSpaceBasis (wMult (lamC e)) (p e) : Wsp (wMult (lamC e))) : Matrix (Fin m) (Fin m) ℂ → ℂ) (X e)

def tensorMinorMatrix (h : Ix → GL (Fin m) ℂ) : Matrix (∀ e, Fin (minorSpaceFinrank lamC e)) (∀ e, Fin (minorSpaceFinrank lamC e)) ℂ :=
  fun p q => ∏ e, xiT (lamC e) (h e) (p e) (q e)

theorem tensorMinorMatrix_mul (h h' : Ix → GL (Fin m) ℂ) : tensorMinorMatrix lamC (h * h') = tensorMinorMatrix lamC h * tensorMinorMatrix lamC h' := by
  ext p r
  simp only [tensorMinorMatrix, Pi.mul_apply, map_mul, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

theorem tensorMinorMatrix_one : tensorMinorMatrix lamC (1 : Ix → GL (Fin m) ℂ) = 1 := by
  ext p r
  simp only [tensorMinorMatrix, Pi.one_apply, map_one, Matrix.one_apply]
  by_cases h : p = r
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [if_neg he])

theorem minorSpaceBasis_apply_mul (a : Fin m → ℕ) (d : ℤ) (h : GL (Fin m) ℂ) (p : Fin (Module.finrank ℂ (Wsp a)))
    (X : Matrix (Fin m) (Fin m) ℂ) :
    h.val.det ^ d * ((minorSpaceBasis a p : Wsp a) : Matrix (Fin m) (Fin m) ℂ → ℂ) (h.val * X) =
      ∑ q, (minorMatrixRepresentation a d (trU h))ᵀ p q * ((minorSpaceBasis a q : Wsp a) : Matrix (Fin m) (Fin m) ℂ → ℂ) X := by
  have e1 : h.val.det ^ d * ((minorSpaceBasis a p : Wsp a) : Matrix (Fin m) (Fin m) ℂ → ℂ) (h.val * X) =
      ((opX a d (trU h) (minorSpaceBasis a p) : Wsp a) : Matrix (Fin m) (Fin m) ℂ → ℂ) X := by
    simp only [opX, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, rho_apply,
      transposeUnit_val, transpose_transpose, det_transpose]
  rw [e1, ← (minorSpaceBasis a).sum_repr (opX a d (trU h) (minorSpaceBasis a p))]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    transpose_apply, minorMatrixRepresentation, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply]

theorem theta_act (h : Ix → GL (Fin m) ℂ) (p : ∀ e, Fin (minorSpaceFinrank lamC e)) (X : Ix → Matrix (Fin m) (Fin m) ℂ) :
    (∏ e, (h e).val.det ^ wDet (lamC e)) * theta lamC p (fun e => (h e).val * X e) =
      ∑ q, tensorMinorMatrix lamC h p q * theta lamC q X := by
  simp only [theta, ← Finset.prod_mul_distrib, minorSpaceBasis_apply_mul, tensorMinorMatrix]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.prod_mul_distrib]
  rfl

end ChangeOfWeight.LoSl
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction

namespace ChangeOfWeight.LoSl

theorem sum_sum_sum_reverse₂ {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem chg_basis {Y P : Type} [Fintype P] [DecidableEq P] {d : ℕ} (θ : P → Y → ℂ) (φ : Fin d → Y → ℂ)
    (hθ : LinearIndependent ℂ θ) (hφ : LinearIndependent ℂ φ)
    (h1 : ∀ i, φ i ∈ Submodule.span ℂ (Set.range θ)) (h2 : ∀ p, θ p ∈ Submodule.span ℂ (Set.range φ)) :
    ∃ (C : Matrix (Fin d) P ℂ) (C' : Matrix P (Fin d) ℂ), C * C' = 1 ∧ C' * C = 1 ∧
      ∀ (T : (Y → ℂ) →ₗ[ℂ] (Y → ℂ)) (A : Matrix P P ℂ) (B : Matrix (Fin d) (Fin d) ℂ),
        (∀ p, T (θ p) = ∑ q, A p q • θ q) → (∀ i, T (φ i) = ∑ j, B j i • φ j) → Bᵀ = C * A * C' := by
  choose C0 hC0 using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  choose C0' hC0' using fun p => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h2 p)
  set C : Matrix (Fin d) P ℂ := Matrix.of C0 with hCd
  set C' : Matrix P (Fin d) ℂ := Matrix.of C0' with hCd'
  have hC : ∀ i, ∑ p, C i p • θ p = φ i := hC0
  have hC' : ∀ p, ∑ j, C' p j • φ j = θ p := hC0'
  clear_value C C'
  have eφ : ∀ i, φ i = ∑ j, (C * C') i j • φ j := by
    intro i
    conv_lhs => rw [← hC i]
    simp only [← hC', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have eθ : ∀ p, θ p = ∑ q, (C' * C) p q • θ q := by
    intro p
    conv_lhs => rw [← hC' p]
    simp only [← hC, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hid1 : C * C' = 1 := by
    ext i j
    have := (Fintype.linearIndependent_iff.1 hφ) (fun j => (C * C') i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← eφ i, sub_self]) j
    exact sub_eq_zero.1 this
  have hid2 : C' * C = 1 := by
    ext p q
    have := (Fintype.linearIndependent_iff.1 hθ) (fun q => (C' * C) p q - (1 : Matrix P P ℂ) p q) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← eθ p, sub_self]) q
    exact sub_eq_zero.1 this
  refine ⟨C, C', hid1, hid2, fun T A B hA hB => ?_⟩
  ext i j
  have e1 : T (φ i) = ∑ j, (C * A * C') i j • φ j := by
    have s1 : T (φ i) = ∑ p, ∑ q, (C i p * A p q) • θ q := by
      rw [← hC i, map_sum]
      simp only [map_smul, hA, Finset.smul_sum, smul_smul]
    rw [s1]
    simp only [← hC', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul]
    rw [sum_sum_sum_reverse₂]
  have := (Fintype.linearIndependent_iff.1 hφ) (fun j => B j i - (C * A * C') i j) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hB i, ← e1, sub_self]) j
  rw [transpose_apply]
  exact sub_eq_zero.1 this


theorem card_eq_of_span {Y P : Type} [Fintype P] {d : ℕ} (θ : P → Y → ℂ) (φ : Fin d → Y → ℂ)
    (hθ : LinearIndependent ℂ θ) (hφ : LinearIndependent ℂ φ)
    (h1 : ∀ i, φ i ∈ Submodule.span ℂ (Set.range θ)) (h2 : ∀ p, θ p ∈ Submodule.span ℂ (Set.range φ)) :
    Fintype.card P = d := by
  have hs : Submodule.span ℂ (Set.range θ) = Submodule.span ℂ (Set.range φ) :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact h2 p))
      (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i))
  have e1 := finrank_span_eq_card hθ
  have e2 := finrank_span_eq_card hφ
  rw [hs, e2, Fintype.card_fin] at e1
  exact e1.symm

end ChangeOfWeight.LoSl
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.LoSl
section
variable {m : ℕ} {Ix : Type} [Fintype Ix] [DecidableEq Ix] (lamC : Ix → Fin m → ℤ)

def minorMonomialProduct (c : ∀ e, Mono (wMult (lamC e))) (X : Ix → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ e, minorMonomial (wMult (lamC e)) (c e) (X e)

theorem minorMonomialProduct_mem_span (c : ∀ e, Mono (wMult (lamC e))) :
    minorMonomialProduct lamC c ∈ Submodule.span ℂ (Set.range (theta lamC)) := by
  have hα : ∀ e, ∃ α : Fin (minorSpaceFinrank lamC e) → ℂ, ∀ Y, minorMonomial (wMult (lamC e)) (c e) Y =
      ∑ q, α q * ((minorSpaceBasis (wMult (lamC e)) q : Wsp (wMult (lamC e))) : Matrix (Fin m) (Fin m) ℂ → ℂ) Y := by
    intro e
    refine ⟨(minorSpaceBasis _).repr ⟨complexMinorMonomial _ (c e), complexMinorMonomial_mem _ _⟩, fun Y => ?_⟩
    have h0 := congrArg (fun F : Wsp (wMult (lamC e)) => (F : Matrix (Fin m) (Fin m) ℂ → ℂ) Y)
      ((minorSpaceBasis (wMult (lamC e))).sum_repr ⟨complexMinorMonomial _ (c e), complexMinorMonomial_mem _ _⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [h0]; rfl
  choose α hα using hα
  have e1 : minorMonomialProduct lamC c = ∑ p : (∀ e, Fin (minorSpaceFinrank lamC e)), (∏ e, α e (p e)) • theta lamC p := by
    funext X
    simp only [minorMonomialProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, theta, hα]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.prod_mul_distrib]
  rw [e1]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

theorem theta_mem (p : ∀ e, Fin (minorSpaceFinrank lamC e)) :
    theta lamC p ∈ Submodule.span ℂ (Set.range (minorMonomialProduct lamC)) := by
  have hα : ∀ e, ∃ α : Mono (wMult (lamC e)) → ℂ, ∀ Y,
      ((minorSpaceBasis (wMult (lamC e)) (p e) : Wsp (wMult (lamC e))) : Matrix (Fin m) (Fin m) ℂ → ℂ) Y =
        ∑ c, α c * minorMonomial (wMult (lamC e)) c Y := by
    intro e
    obtain ⟨α, hα⟩ := eq_sum_W (wMult (lamC e)) (minorSpaceBasis (wMult (lamC e)) (p e))
    refine ⟨α, fun Y => ?_⟩
    have h0 := congrArg (fun F : Wsp (wMult (lamC e)) => (F : Matrix (Fin m) (Fin m) ℂ → ℂ) Y) hα
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [h0]; rfl
  choose α hα using hα
  have e1 : theta lamC p = ∑ c : (∀ e, Mono (wMult (lamC e))), (∏ e, α e (c e)) • minorMonomialProduct lamC c := by
    funext X
    simp only [theta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, minorMonomialProduct, hα]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.prod_mul_distrib]
  rw [e1]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
end

section
variable {F : Type} [Field F] [CharZero F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O}
variable (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb)

theorem extC_sum (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (j : F →+* ℂ) {ι : Type} (t : Finset ι)
    (o : ι → O) (v : ι → classicalSpace lam s S) (X : S → Matrix (Fin L.m) (Fin L.m) ℂ) :
    extC lam s S j (∑ i ∈ t, o i • v i) X = ∑ i ∈ t, j (o i : F) * extC lam s S j (v i) X := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [extC_zero lam s S hCl hτ j X]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extC_add lam s S hCl hτ j, ih,
      extC_smul lam s S hCl hτ j]
end
end ChangeOfWeight.LoSl
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm

namespace ChangeOfWeight.LoSr

variable {R : Type} [CommRing R] {E : Type} [Fintype E] [DecidableEq E] {m : ℕ}

def genericMatrixTuple (e : E) : Matrix (Fin m) (Fin m) (MvPolynomial (E × Fin m × Fin m) R) :=
  Matrix.of fun i k => MvPolynomial.X (e, i, k)

def minorCombinationPolynomial (a : E → Fin m → ℕ) (β : (∀ e, Mono (a e)) → R) : MvPolynomial (E × Fin m × Fin m) R :=
  ∑ c, MvPolynomial.C (β c) * ∏ e, minorMonomial (a e) (c e) (genericMatrixTuple e)

theorem eval_minorCombinationPolynomial {R' : Type} [CommRing R'] (a : E → Fin m → ℕ) (β : (∀ e, Mono (a e)) → R)
    (f : R →+* R') (n : E → Matrix (Fin m) (Fin m) R') :
    MvPolynomial.eval₂Hom f (fun x : E × Fin m × Fin m => n x.1 x.2.1 x.2.2) (minorCombinationPolynomial a β) =
      ∑ c, f (β c) * ∏ e, minorMonomial (a e) (c e) (n e) := by
  have hg : ∀ e, (MvPolynomial.eval₂Hom f (fun x : E × Fin m × Fin m => n x.1 x.2.1 x.2.2)).mapMatrix
      (genericMatrixTuple e) = n e := by
    intro e
    ext i k
    simp [genericMatrixTuple]
  simp only [minorCombinationPolynomial, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C, ← minorMonomial_mapMatrix₂, hg]

end ChangeOfWeight.LoSr
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm

namespace ChangeOfWeight

theorem clRelCHolds : ChangeOfWeight.T.ClRelC := by
  intro F _ _ O _ L s hτ lam S β hβ K _ j n
  have hP : ChangeOfWeight.LoSr.minorCombinationPolynomial (fun e : S => wMult (lam e)) β = 0 := by
    have : Infinite O := Infinite.of_injective (fun k : ℕ => (k : O)) (fun a b h => by
      have h2 := congrArg (fun x : O => (x : F)) h
      simpa using h2)
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have h1 := ChangeOfWeight.LoSr.eval_minorCombinationPolynomial (fun e : S => wMult (lam e)) β (RingHom.id O)
      (fun e => Matrix.of fun i k => x (e, i, k))
    have h2 := ChangeOfWeight.PolynomialRepresentationEntries.cl_rel_all hτ lam s S β hβ (fun e => Matrix.of fun i k => x (e, i, k))
    exact h1.trans (by simpa using h2)
  have h3 := ChangeOfWeight.LoSr.eval_minorCombinationPolynomial (fun e : S => wMult (lam e)) β (j.comp O.subtype) n
  rw [hP, map_zero] at h3
  exact h3.symm

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight

theorem productIndependence_holds : ChangeOfWeight.T.ProductIndependence := fun K _ ι _ _ X D f hf => ChangeOfWeight.PointSpanDualIndependence.prod_ind K ι X D f hf

theorem independenceBaseChange_holds : ChangeOfWeight.T.IndependenceBaseChange := fun F _ O K _ j X d v hv => ChangeOfWeight.PointSpanDualIndependence.linearIndependent_field_extension F O K j X d v hv

end ChangeOfWeight
end
section

open Matrix

namespace ChangeOfWeight.LoSh

variable {m : ℕ}

theorem transposeUnit_transposeUnit (g : GL (Fin m) ℂ) : ChangeOfWeight.LoSl.trU (ChangeOfWeight.LoSl.trU g) = g :=
  Units.ext (by simp [ChangeOfWeight.LoSl.transposeUnit_val])

theorem poly_tr {d : ℕ} (ξ ξ' : GL (Fin m) ℂ →* Matrix (Fin d) (Fin d) ℂ)
    (he : ∀ g, ξ' g = (ξ (ChangeOfWeight.LoSl.trU g))ᵀ)
    (hp : ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin m) ℂ), ∀ g i j,
      ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) :
    ∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin m) ℂ), ∀ g i j,
      ξ' g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j) := by
  obtain ⟨N, P, hP⟩ := hp
  refine ⟨N, fun i j => MvPolynomial.rename Prod.swap (P j i), fun g i j => ?_⟩
  have h1 := hP (ChangeOfWeight.LoSl.trU g) j i
  rw [ChangeOfWeight.LoSl.transposeUnit_val, det_transpose] at h1
  rw [he, transpose_apply, h1, MvPolynomial.eval_rename]
  rfl

def orth {d : ℕ} (V : Submodule ℂ (Fin d → ℂ)) : Submodule ℂ (Fin d → ℂ) where
  carrier := {w | ∀ v ∈ V, w ⬝ᵥ v = 0}
  add_mem' := fun {x y} hx hy v hv => by rw [add_dotProduct, hx v hv, hy v hv, add_zero]
  zero_mem' := fun v _ => zero_dotProduct v
  smul_mem' := fun c x hx v hv => by rw [smul_dotProduct, hx v hv, smul_zero]

theorem eq_top_of_orth {d : ℕ} (V : Submodule ℂ (Fin d → ℂ)) (h : orth V = ⊥) : V = ⊤ := by
  by_contra hV
  obtain ⟨f, hf0, hfV⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hV)
  set w : Fin d → ℂ := fun i => f (fun j => if i = j then 1 else 0) with hw
  have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hwU : w ∈ orth V := fun v hv => by rw [← hfw]; exact hfV hv
  rw [h, Submodule.mem_bot] at hwU
  apply hf0
  ext v
  simp [hfw, hwU]

theorem eq_bot_of_orth {d : ℕ} (V : Submodule ℂ (Fin d → ℂ)) (h : orth V = ⊤) : V = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  funext i
  have := (show (Pi.single i 1 : Fin d → ℂ) ∈ orth V by rw [h]; trivial) v hv
  simpa [single_dotProduct] using this

theorem irred_tr {d : ℕ} (ξ ξ' : GL (Fin m) ℂ →* Matrix (Fin d) (Fin d) ℂ)
    (he : ∀ g, ξ' g = (ξ (ChangeOfWeight.LoSl.trU g))ᵀ)
    (hi : ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, ξ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, ξ' g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤ := by
  intro V hV
  have hU : ∀ g, ∀ w ∈ orth V, ξ g *ᵥ w ∈ orth V := by
    intro g w hw v hv
    have e : ξ g = (ξ' (ChangeOfWeight.LoSl.trU g))ᵀ := by rw [he, transposeUnit_transposeUnit, transpose_transpose]
    have hv' := hV (ChangeOfWeight.LoSl.trU g) v hv
    rw [e, mulVec_transpose, ← dotProduct_mulVec]
    exact hw _ hv'
  rcases hi (orth V) hU with h | h
  · exact Or.inr (eq_top_of_orth V h)
  · exact Or.inl (eq_bot_of_orth V h)

end ChangeOfWeight.LoSh
end
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction

namespace ChangeOfWeight.LoSh

variable {m : ℕ}

theorem mul_reversalMatrix (b : Matrix (Fin m) (Fin m) ℂ) :
    b * reversalMatrix₂ = reversalMatrix₂ * b.submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [mul_apply, reversalMatrix₂, of_apply, submatrix_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]
  have e : ∀ x : Fin m, (j = x.rev) = (x = j.rev) := fun x => by
    apply propext; constructor <;> intro h <;> subst h <;> simp
  simp only [e, Finset.sum_ite_eq', mem_univ, if_true, Fin.rev_rev]

theorem low_rev {b : Matrix (Fin m) (Fin m) ℂ} (hb : b.BlockTriangular id) :
    (b.submatrix Fin.rev Fin.rev).IsLowerTriangular := by
  intro i j hij
  simp only [submatrix_apply]
  apply hb
  have : i < j := hij
  simpa [Fin.rev_lt_rev] using this

theorem diag_ne {b : GL (Fin m) ℂ} (hb : b.val.BlockTriangular id) (i : Fin m) : b.val i i ≠ 0 := by
  have := det_ne_zero_GL b
  rw [det_of_isUpperTriangular hb] at this
  exact (prod_ne_zero_iff.1 this) i (mem_univ i)

theorem weight_rev (lam : Fin m → ℤ) (hlam : Antitone lam) {b : GL (Fin m) ℂ}
    (hb : b.val.BlockTriangular id) :
    b.val.det ^ wDet lam * minorMonomialLowerChar (wMult lam) (b.val.submatrix Fin.rev Fin.rev) =
      ∏ i, b.val i i ^ lam i := by
  have h := lowerBorelChar_weight lam hlam (b.val.submatrix Fin.rev Fin.rev) (fun i => diag_ne hb i.rev)
  have hp : ∏ i, (b.val.submatrix Fin.rev Fin.rev) i i = b.val.det := by
    rw [det_of_isUpperTriangular hb]
    exact Equiv.prod_comp Fin.revPerm (fun i => b.val i i)
  rw [lowerBorelChar, hp] at h
  rw [mul_comm, h]
  exact Equiv.prod_comp Fin.revPerm (fun i => b.val i i ^ lam i)

def evW (a : Fin m → ℕ) : Wsp a →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Matrix (Fin m) (Fin m) ℂ => ℂ) reversalMatrix₂).comp (Wsp a).subtype

theorem evW_apply (a : Fin m → ℕ) (F : Wsp a) :
    evW a F = (F : Matrix (Fin m) (Fin m) ℂ → ℂ) reversalMatrix₂ := rfl

theorem tr_mulVec (a : Fin m → ℕ) (d : ℤ) (γ : GL (Fin m) ℂ) :
    (minorMatrixRepresentation a d γ)ᵀ *ᵥ (fun j => evW a (minorSpaceBasis a j)) = fun i => evW a (opX a d γ (minorSpaceBasis a i)) := by
  funext i
  conv_rhs => rw [← (minorSpaceBasis a).sum_repr (opX a d γ (minorSpaceBasis a i))]
  simp only [mulVec, dotProduct, transpose_apply, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  show LinearMap.toMatrix (minorSpaceBasis a) (minorSpaceBasis a) (opX a d γ) j i * _ = _
  rw [LinearMap.toMatrix_apply]

theorem evW_minorSpaceBasis_ne_zero (a : Fin m → ℕ) : (fun j => evW a (minorSpaceBasis a j)) ≠ 0 := by
  intro h
  have h0 : evW a = 0 := (minorSpaceBasis a).ext fun j => by simpa using congrFun h j
  apply complexMinorMonomial_cFirst_reversalMatrix_ne_zero a
  have := LinearMap.congr_fun h0 ⟨complexMinorMonomial a (cFirst a), complexMinorMonomial_mem _ _⟩
  simpa [evW_apply] using this

theorem evW_opX_transpose_eq_weight_mul (lam : Fin m → ℤ) (hlam : Antitone lam) {b : GL (Fin m) ℂ}
    (hb : b.val.BlockTriangular id) (F : Wsp (wMult lam)) :
    evW (wMult lam) (opX (wMult lam) (wDet lam) (ChangeOfWeight.LoSl.trU b) F) =
      (∏ i, b.val i i ^ lam i) * evW (wMult lam) F := by
  simp only [evW_apply, opX, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    rho_apply, ChangeOfWeight.LoSl.transposeUnit_val, transpose_transpose, det_transpose]
  rw [mul_reversalMatrix, mem_mul_low F.2 _ (low_rev hb), ← mul_assoc, weight_rev lam hlam hb]

end ChangeOfWeight.LoSh

namespace ChangeOfWeight

open ChangeOfWeight.LoSh in
theorem transposedMinor_highestWeight_holds : ChangeOfWeight.T.HwT := fun m lam hlam => by
  refine ⟨poly_tr (minorMatrixRepresentation (wMult lam) (wDet lam)) (ChangeOfWeight.LoSl.xiT lam) (fun g => rfl)
      (minorMatrixRepresentation_mul_det_pow_polynomial _ _), ⟨(minorMatrixRepresentation_irreducible (wMult lam) (wDet lam)).1,
      irred_tr (minorMatrixRepresentation (wMult lam) (wDet lam)) (ChangeOfWeight.LoSl.xiT lam) (fun g => rfl)
        (minorMatrixRepresentation_irreducible (wMult lam) (wDet lam)).2⟩,
    fun j => evW (wMult lam) (minorSpaceBasis (wMult lam) j), evW_minorSpaceBasis_ne_zero _, fun b hb => ?_⟩
  show (minorMatrixRepresentation (wMult lam) (wDet lam) (ChangeOfWeight.LoSl.trU b))ᵀ *ᵥ _ = _
  rw [tr_mulVec]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, evW_opX_transpose_eq_weight_mul lam hlam hb]

end ChangeOfWeight
end
