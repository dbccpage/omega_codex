import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib
section
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicCohomology
namespace FiniteModuleEigenvector
variable {T : Type} [CommRing T] [Algebra ℂ T]
theorem eig (θ : T →ₐ[ℂ] ℂ) {M : Type} [AddCommGroup M] [Module ℂ M] [Module T M] [IsScalarTower ℂ T M]
    [FiniteDimensional ℂ M] (h : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) M) : ∃ x : M, x ≠ 0 ∧ ∀ t : T, t • x = θ t • x := by
  classical
  let D : Submodule T M → Prop := fun W => ∃ t, θ t ≠ 0 ∧ ∀ x ∈ W, t • x = 0
  haveI : IsArtinian T M := isArtinian_of_tower ℂ inferInstance
  have hne : {W : Submodule T M | ¬ D W}.Nonempty := ⟨⊤, fun ⟨t, ht, hk⟩ =>
    h ⟨t, fun hm => ht (RingHom.mem_ker.1 hm), fun x => hk x trivial⟩⟩
  obtain ⟨W, hW, hmin⟩ := (wellFounded_lt (α := Submodule T M)).has_min _ hne
  have hmin' : ∀ W', W' < W → D W' := fun W' hlt => by
    by_contra hc
    exact hmin W' hc hlt
  have hW' : ¬ D W := hW
  have hex : ∃ x ∈ W, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hW' ⟨1, by simp, fun x hx => by simp [hc x hx]⟩
  obtain ⟨x₀, hx₀, hx₀0⟩ := hex
  have key : ∀ u : T, θ u = 0 → ∀ x ∈ W, u • x = 0 := by
    intro u hu
    by_contra hc
    let f : M →ₗ[T] M := LinearMap.lsmul T M u
    have hlt1 : W ⊓ LinearMap.ker f < W := by
      refine lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_
      have : x ∈ W ⊓ LinearMap.ker f := by rw [e]; exact hx
      exact this.2
    obtain ⟨t₁, ht₁, hk₁⟩ := hmin' _ hlt1
    by_cases e2 : W.map f = W
    ·
      haveI : FiniteDimensional ℂ W :=
        FiniteDimensional.of_injective (W.subtype.restrictScalars ℂ) Subtype.val_injective
      let φ : T →ₐ[ℂ] Module.End ℂ W := Algebra.lsmul ℂ ℂ W
      have hsurj : Function.Surjective (φ u) := fun y => by
        have : (y : M) ∈ W.map f := by rw [e2]; exact y.2
        obtain ⟨z, hz, e⟩ := this
        exact ⟨⟨z, hz⟩, Subtype.ext e⟩
      have hinj : Function.Injective (φ u) := LinearMap.injective_iff_surjective.2 hsurj
      let p := minpoly ℂ (φ u)
      have hp : Polynomial.aeval (φ u) p = 0 := minpoly.aeval ℂ _
      have hp0 : Polynomial.aeval (0 : ℂ) p ≠ 0 := fun e => by
        have hr : p.IsRoot 0 := by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using e
        obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hr).exists_hasEigenvector
        have := hv.apply_eq_smul
        rw [zero_smul] at this
        exact hv.2 (hinj (by rw [this, map_zero]))
      refine hW' ⟨Polynomial.aeval u p, ?_, fun x hx => ?_⟩
      · rw [← Polynomial.aeval_algHom_apply, hu]; exact hp0
      · have e3 : φ (Polynomial.aeval u p) = 0 := by rw [← Polynomial.aeval_algHom_apply]; exact hp
        have := congrArg Subtype.val (LinearMap.congr_fun e3 ⟨x, hx⟩)
        exact this
    · have hlt2 : W.map f < W := by
        refine lt_of_le_of_ne ?_ e2
        rintro _ ⟨z, hz, rfl⟩
        exact W.smul_mem u hz
      obtain ⟨t₂, ht₂, hk₂⟩ := hmin' _ hlt2
      refine hW' ⟨t₁ * t₂, ?_, fun x hx => ?_⟩
      · rw [map_mul]; exact mul_ne_zero ht₁ ht₂
      · have e4 : t₂ • (u • x) = 0 := hk₂ _ ⟨x, hx, rfl⟩
        have e5 : t₂ • x ∈ W ⊓ LinearMap.ker f := ⟨W.smul_mem _ hx, by
          show u • t₂ • x = 0
          rw [smul_comm]; exact e4⟩
        rw [mul_smul]; exact hk₁ _ e5
  refine ⟨x₀, hx₀0, fun t => ?_⟩
  have := key (t - algebraMap ℂ T (θ t)) (by simp) x₀ hx₀
  rw [sub_smul, sub_eq_zero, algebraMap_smul] at this
  exact this
theorem finEig (θ : T →ₐ[ℂ] ℂ) {H : Type} [AddCommGroup H] [Module T H] (τ : T) (hτ : θ τ ≠ 0)
    (hD : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) H) {n : ℕ} (v : Fin n → H)
    (hv : ∀ x : H, ∃ z : Fin n → ℂ, τ • x = ∑ j, algebraMap ℂ T (z j) • v j) :
    ∃ y : H, τ • y ≠ 0 ∧ ∀ t : T, t • τ • y = algebraMap ℂ T (θ t) • τ • y := by
  classical
  letI : Module ℂ H := Module.compHom H (algebraMap ℂ T)
  haveI : IsScalarTower ℂ T H := ⟨fun s t x => by
    show (s • t) • x = algebraMap ℂ T s • t • x
    rw [Algebra.smul_def, mul_smul]⟩
  let M : Submodule T H := LinearMap.range (LinearMap.lsmul T H τ)
  have hle : M.restrictScalars ℂ ≤ Submodule.span ℂ (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, e⟩ := hv x
    show τ • x ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩)
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  haveI : FiniteDimensional ℂ (M.restrictScalars ℂ) := Submodule.finiteDimensional_of_le hle
  haveI : FiniteDimensional ℂ M :=
    Module.Finite.equiv ((Submodule.restrictScalarsEquiv ℂ T H M).restrictScalars ℂ)
  have hM : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) M := by
    rintro ⟨t, ht, hk⟩
    refine hD ⟨t * τ, fun hm => ht (RingHom.mem_ker.2 ?_), fun x => ?_⟩
    · have := RingHom.mem_ker.1 hm
      rw [map_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hτ
    · have := congrArg Subtype.val (hk ⟨τ • x, x, rfl⟩)
      rw [mul_smul]; exact this
  obtain ⟨⟨_, y, rfl⟩, h0, he⟩ := eig θ hM
  refine ⟨y, fun e => h0 (Subtype.ext e), fun t => ?_⟩
  exact congrArg Subtype.val (he t)
end FiniteModuleEigenvector
end AutomorphicCohomology
end
end
section
open NumberField

namespace AutomorphicCohomology
namespace QuadraticStarNorm

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

theorem star_qsmul' (q : ℚ) (x : K) : star (q • x) = q • star x := by
  rw [Rat.smul_def, Rat.smul_def, star_mul', star_ratCast]

def StarFixedSubmodule : Submodule ℚ K where
  carrier := {a | star a = a}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_add, ha, hb]
  zero_mem' := by simp
  smul_mem' q a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_qsmul', ha]

def Im : Submodule ℚ K where
  carrier := {a | star a = -a}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_add, ha, hb, neg_add]
  zero_mem' := by simp
  smul_mem' q a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_qsmul', ha, smul_neg]

variable {K}

def mulRe (r : K) (hr : star r = r) : StarFixedSubmodule K →ₗ[ℚ] StarFixedSubmodule K :=
  (LinearMap.mulLeft ℚ r).restrict (fun a (ha : star a = a) => show star (r * a) = r * a by
    rw [star_mul', hr, ha])

def mulIm (r : K) (hr : star r = r) : Im K →ₗ[ℚ] Im K :=
  (LinearMap.mulLeft ℚ r).restrict (fun a (ha : star a = -a) => show star (r * a) = -(r * a) by
    rw [star_mul', hr, ha, mul_neg])

theorem exists_theta : ∃ θ : K, θ ≠ 0 ∧ star θ = -θ := by
  have h := IsCMField.complexConj_ne_one K
  have : ∃ x : K, star x ≠ x := by
    by_contra hc
    push Not at hc
    exact h (AlgEquiv.ext fun x => hc x)
  obtain ⟨x, hx⟩ := this
  refine ⟨x - star x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
  rw [star_sub, star_star, neg_sub]


def thetaEquiv (θ : K) (h0 : θ ≠ 0) (hθ : star θ = -θ) : StarFixedSubmodule K ≃ₗ[ℚ] Im K where
  toFun a := ⟨θ * a.1, show star (θ * a.1) = -(θ * a.1) by
    rw [star_mul', hθ, show star a.1 = a.1 from a.2, neg_mul]⟩
  invFun b := ⟨θ⁻¹ * b.1, show star (θ⁻¹ * b.1) = θ⁻¹ * b.1 by
    rw [star_mul', star_inv₀, hθ, show star b.1 = -b.1 from b.2, inv_neg, neg_mul_neg]⟩
  map_add' a b := by apply Subtype.ext; simp [mul_add]
  map_smul' q a := by apply Subtype.ext; simp
  left_inv a := by apply Subtype.ext; simp [h0]
  right_inv b := by apply Subtype.ext; simp [h0]

theorem det_mulIm_eq (r : K) (hr : star r = r) :
    LinearMap.det (mulIm r hr) = LinearMap.det (mulRe r hr) := by
  obtain ⟨θ, h0, hθ⟩ := exists_theta (K := K)
  rw [← LinearMap.det_conj (mulRe r hr) (thetaEquiv θ h0 hθ)]
  congr 1
  refine LinearMap.ext fun b => Subtype.ext ?_
  simp only [LinearMap.comp_apply]
  change r * b.1 = θ * (r * (θ⁻¹ * b.1))
  field_simp

def reEquiv : StarFixedSubmodule K ≃ₗ[ℚ] maximalRealSubfield K where
  toFun a := ⟨a.1, (IsCMField.complexConj_eq_self_iff K a.1).mp a.2⟩
  invFun x := ⟨x.1, show star x.1 = x.1 from IsCMField.complexConj_apply_eq_self K x⟩
  map_add' a b := rfl
  map_smul' q a := by apply Subtype.ext; simp [Rat.smul_def]
  left_inv a := rfl
  right_inv x := rfl

theorem det_mulRe_eq (r : K) (hr : star r = r) (hm : r ∈ maximalRealSubfield K) :
    LinearMap.det (mulRe r hr) = Algebra.norm ℚ (⟨r, hm⟩ : maximalRealSubfield K) := by
  rw [Algebra.norm_apply, ← LinearMap.det_conj (mulRe r hr) reEquiv]
  congr 1

theorem norm_real (d : K) :
    ((Algebra.norm (maximalRealSubfield K) d : maximalRealSubfield K) : K) = d * star d := by
  classical
  have h := Algebra.norm_eq_prod_automorphisms (maximalRealSubfield K) d
  have hne := IsCMField.complexConj_ne_one K
  have huniv : (Finset.univ : Finset (K ≃ₐ[maximalRealSubfield K] K)) = {1, IsCMField.complexConj K} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  rw [huniv, Finset.prod_pair hne.symm, AlgEquiv.one_apply] at h
  exact h

theorem star_self_mul (d : K) : star (d * star d) = d * star d := by
  rw [star_mul', star_star, mul_comm]

theorem det_mulIm_norm (d : K) :
    LinearMap.det (mulIm (d * star d) (star_self_mul d)) = Algebra.norm ℚ d := by
  have hm : d * star d ∈ maximalRealSubfield K :=
    (IsCMField.complexConj_eq_self_iff K _).mp (star_self_mul d)
  rw [det_mulIm_eq, det_mulRe_eq _ _ hm]
  have : (⟨d * star d, hm⟩ : maximalRealSubfield K) = Algebra.norm (maximalRealSubfield K) d :=
    Subtype.ext (norm_real d).symm
  rw [this, Algebra.norm_norm]

theorem norm_star (d : K) : Algebra.norm ℚ (star d) = Algebra.norm ℚ d :=
  Algebra.norm_eq_of_algEquiv ((IsCMField.complexConj K).restrictScalars ℚ) d

end QuadraticStarNorm
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
namespace CommonEigenvector
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem commonEig [IsAlgClosed K] [FiniteDimensional K V] {X : Type} (f : X → Module.End K V)
    (hc : ∀ x x', f x * f x' = f x' * f x) (n : ℕ) :
    ∀ W : Submodule K V, finrank K W ≤ n → (∀ x, ∀ w ∈ W, f x w ∈ W) → W ≠ ⊥ →
      ∃ y ∈ W, y ≠ 0 ∧ ∃ χ : X → K, ∀ x, f x y = χ x • y := by
  induction n with
  | zero =>
    intro W hW _ hne
    exact absurd (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hW)) hne
  | succ n ih =>
    intro W hW hinv hne
    by_cases h : ∀ x, ∃ μ : K, ∀ w ∈ W, f x w = μ • w
    · choose μ hμ using h
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨w, hw, hw0, μ, fun x => hμ x w hw⟩
    · push Not at h
      obtain ⟨x, hx⟩ := h
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
      obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue ((f x).restrict (hinv x))
      obtain ⟨w0, hw0⟩ := hcv.exists_hasEigenvector
      let E : Submodule K V := W ⊓ (f x).eigenspace c
      have hEinv : ∀ x', ∀ w ∈ E, f x' w ∈ E := by
        intro x' w hw
        refine ⟨hinv x' w hw.1, ?_⟩
        have h1 : f x w = c • w := Module.End.mem_eigenspace_iff.mp hw.2
        show f x' w ∈ (f x).eigenspace c
        rw [Module.End.mem_eigenspace_iff]
        have h2 := congrArg (fun g : Module.End K V => g w) (hc x x')
        simp only [Module.End.mul_apply] at h2
        rw [h2, h1, map_smul]
      have hw0E : (w0 : V) ∈ E := by
        refine ⟨w0.2, Module.End.mem_eigenspace_iff.mpr ?_⟩
        have h3 := congrArg Subtype.val hw0.apply_eq_smul
        simpa [LinearMap.restrict_apply] using h3
      have hEne : E ≠ ⊥ := by
        intro hb
        have h4 : (w0 : V) = 0 := by
          have h5 := hw0E
          rw [hb] at h5
          exact (Submodule.mem_bot K).mp h5
        exact hw0.2 (Subtype.ext h4)
      have hlt : E < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        obtain ⟨w, hw, hne'⟩ := hx c
        have h6 : w ∈ E := heq ▸ hw
        exact hne' (Module.End.mem_eigenspace_iff.mp h6.2)
      have hfr : finrank K E ≤ n := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨y, hy, hy0, χ, hχ⟩ := ih E hfr hEinv hEne
      exact ⟨y, hy.1, hy0, χ, hχ⟩

variable {X : Type}

noncomputable def mvPolynomialPointIdeal (χ : X → K) : Ideal (MvPolynomial X K) :=
  Ideal.span (Set.range fun x => MvPolynomial.X x - MvPolynomial.C (χ x))

theorem eval_of_mem (χ : X → K) {q : MvPolynomial X K} (hq : q ∈ mvPolynomialPointIdeal χ) :
    MvPolynomial.eval χ q = 0 := by
  have hle : mvPolynomialPointIdeal χ ≤ RingHom.ker (MvPolynomial.eval χ) := by
    rw [mvPolynomialPointIdeal, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    simp
  exact hle hq

theorem apply_eigen (A : MvPolynomial X K →ₐ[K] Module.End K V) (y : V) (χ : X → K)
    (hy : ∀ x, A (MvPolynomial.X x) y = χ x • y) (p : MvPolynomial X K) :
    A p y = MvPolynomial.eval χ p • y := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
    simp
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p x hp =>
    rw [map_mul, Module.End.mul_apply, hy, map_smul, hp, smul_smul, map_mul,
      MvPolynomial.eval_X, mul_comm]

theorem lift_eigen (f : X → Module.End K V) (hc : ∀ x x', f x * f x' = f x' * f x)
    {y : V} (hy0 : y ≠ 0) {χ0 : X → K} (hy : ∀ x, f x y = χ0 x • y)
    {z : V} (hz : z ∉ K ∙ y) {χ : X → K} (hzχ : ∀ x, f x z - χ x • z ∈ K ∙ y) :
    ∃ y' : V, y' ≠ 0 ∧ ∀ x, f x y' = χ x • y' := by
  by_cases he : χ = χ0
  · subst he
    exact ⟨y, hy0, hy⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, χ x0 ≠ χ0 x0 := by
    by_contra h
    push Not at h
    exact he (funext h)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hzχ x0)
  have hd0 : χ0 x0 - χ x0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx0)
  obtain ⟨c, hac⟩ : ∃ c : K, a = c * (χ0 x0 - χ x0) :=
    ⟨a / (χ0 x0 - χ x0), (div_mul_cancel₀ a hd0).symm⟩
  have h1 : f x0 z = χ x0 • z + (c * (χ0 x0 - χ x0)) • y := by
    rw [← hac, ha]
    abel
  have e1 : f x0 (z - c • y) = χ x0 • (z - c • y) := by
    rw [map_sub, map_smul, h1, hy]
    module
  refine ⟨z - c • y, ?_, ?_⟩
  · intro h0
    apply hz
    rw [sub_eq_zero.mp h0]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
  intro x
  have hm : f x (z - c • y) - χ x • (z - c • y) ∈ K ∙ y := by
    have h7 : f x (z - c • y) - χ x • (z - c • y) =
        (f x z - χ x • z) - (c * (χ0 x - χ x)) • y := by
      rw [map_sub, map_smul, hy]
      module
    rw [h7]
    exact Submodule.sub_mem _ (hzχ x) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm
  have e2 : f x (z - c • y) = χ x • (z - c • y) + b • y := by
    rw [hb]
    abel
  have h2 := congrArg (fun g : Module.End K V => g (z - c • y)) (hc x0 x)
  simp only [Module.End.mul_apply] at h2
  simp only [e2, e1, map_add, map_smul, hy] at h2
  have h3 : (b * (χ0 x0 - χ x0)) • y = 0 := by
    linear_combination (norm := module) h2
  have hb0 : b = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact (mul_eq_zero.mp h).resolve_right hd0
    · exact absurd h hy0
  rw [e2, hb0, zero_smul, add_zero]

end CommonEigenvector
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
namespace QuotientActionNilpotent
open Module AutomorphicCohomology.CommonEigenvector

noncomputable def quotAct {K X V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : MvPolynomial X K →ₐ[K] Module.End K V) (U : Submodule K V)
    (hU : ∀ p, U ≤ U.comap (A p)) : MvPolynomial X K →ₐ[K] Module.End K (V ⧸ U) where
  toFun p := U.mapQ U (A p) (hU p)
  map_one' := by
    apply Submodule.linearMap_qext
    ext w
    simp
  map_mul' p q := by
    apply Submodule.linearMap_qext
    ext w
    simp [Module.End.mul_apply]
  map_zero' := by
    apply Submodule.linearMap_qext
    ext w
    simp
  map_add' p q := by
    apply Submodule.linearMap_qext
    ext w
    simp
  commutes' a := by
    apply Submodule.linearMap_qext
    ext w
    simp [Module.algebraMap_end_apply]

theorem quotAct_mk {K X V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : MvPolynomial X K →ₐ[K] Module.End K V) (U : Submodule K V)
    (hU : ∀ p, U ≤ U.comap (A p)) (p : MvPolynomial X K) (w : V) :
    quotAct A U hU p (Submodule.Quotient.mk w) = Submodule.Quotient.mk (A p w) := rfl

theorem main {K X : Type} [Field K] [IsAlgClosed K] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    finrank K V = n → ∀ A : MvPolynomial X K →ₐ[K] Module.End K V, ∃ Λ : Finset (X → K),
    Λ.card ≤ n ∧ (∀ χ ∈ Λ, ∃ y : V, y ≠ 0 ∧ ∀ x, A (MvPolynomial.X x) y = χ x • y) ∧
    ∏ χ ∈ Λ, mvPolynomialPointIdeal χ ^ n ≤ RingHom.ker A := by
  induction n with
  | zero =>
    intro V _ _ _ hV A
    refine ⟨∅, by simp, by simp, ?_⟩
    haveI : Subsingleton V := Module.finrank_zero_iff.mp hV
    intro p _
    rw [RingHom.mem_ker]
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  | succ n ih =>
    classical
    intro V _ _ _ hV A
    have hc : ∀ x x', A (MvPolynomial.X x) * A (MvPolynomial.X x') =
        A (MvPolynomial.X x') * A (MvPolynomial.X x) := by
      intro x x'
      rw [← map_mul, ← map_mul, mul_comm]
    have hne : (⊤ : Submodule K V) ≠ ⊥ := by
      intro h
      have h1 := finrank_top K V
      rw [h, finrank_bot] at h1
      omega
    obtain ⟨y, -, hy0, χ0, hy⟩ := commonEig (fun x => A (MvPolynomial.X x)) hc (finrank K V) ⊤
      (by rw [finrank_top]) (fun _ _ _ => trivial) hne
    have hU : ∀ p, (K ∙ y) ≤ (K ∙ y).comap (A p) := by
      intro p
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, apply_eigen A y χ0 hy p]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
    have hfr : finrank K (V ⧸ (K ∙ y)) = n := by
      have h1 := (K ∙ y).finrank_quotient_add_finrank
      rw [finrank_span_singleton hy0] at h1
      omega
    obtain ⟨Λ', hcard, heig, hker⟩ := ih (V ⧸ (K ∙ y)) hfr (quotAct A (K ∙ y) hU)
    refine ⟨insert χ0 Λ', ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | hχ
      · exact ⟨y, hy0, hy⟩
      · obtain ⟨z', hz'0, hz'⟩ := heig χ hχ
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (K ∙ y) z'
        refine lift_eigen (fun x => A (MvPolynomial.X x)) hc hy0 hy (z := z) ?_ ?_
        · intro hz
          exact hz'0 ((Submodule.Quotient.mk_eq_zero (K ∙ y)).mpr hz)
        · intro x
          rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul]
          exact hz' x
    · have hle : ∏ χ ∈ insert χ0 Λ', mvPolynomialPointIdeal χ ^ (n + 1) ≤ (∏ χ ∈ Λ', mvPolynomialPointIdeal χ ^ n) * mvPolynomialPointIdeal χ0 := by
        simp_rw [pow_succ]
        rw [Finset.prod_mul_distrib]
        refine Ideal.mul_mono ?_ ?_
        · by_cases hm : χ0 ∈ Λ'
          · rw [Finset.insert_eq_of_mem hm]
          · rw [Finset.prod_insert hm]
            apply Ideal.mul_le_right
        · exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_insert_self _ _))
      refine hle.trans ?_
      rw [Ideal.mul_le]
      intro p hp q hq
      have hp' : quotAct A (K ∙ y) hU p = 0 := (RingHom.mem_ker).mp (hker hp)
      rw [RingHom.mem_ker, mul_comm, map_mul]
      apply LinearMap.ext
      intro w
      have h1 : (Submodule.Quotient.mk (A p w) : V ⧸ (K ∙ y)) = 0 := by
        rw [← quotAct_mk A (K ∙ y) hU, hp']
        rfl
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ y)).mp h1)
      rw [Module.End.mul_apply, ← ha, map_smul, apply_eigen A y χ0 hy q, eval_of_mem χ0 hq]
      simp

theorem prod_pointIdeal_pow_le_ker : ∀ (K X V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : MvPolynomial X K →ₐ[K] Module.End K V), ∃ Λ : Finset (X → K),
    Λ.card ≤ finrank K V ∧ (∀ χ ∈ Λ, ∃ y : V, y ≠ 0 ∧ ∀ x, A (MvPolynomial.X x) y = χ x • y) ∧
    ∏ χ ∈ Λ, mvPolynomialPointIdeal χ ^ finrank K V ≤ RingHom.ker A :=
  fun K _ V _ _ _ _ _ A => main (finrank K V) V rfl A

end QuotientActionNilpotent
end AutomorphicCohomology
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IdealSupPower

theorem sup_pow_le {R : Type} [CommRing R] (I J : Ideal R) (k : ℕ) :
    ∀ n m, n + m = k → (I ⊔ J) ^ (k + 1) ≤ I ^ (n + 1) ⊔ J ^ (m + 1) := by
  induction k with
  | zero =>
    intro n m h
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    simp
  | succ k ih =>
    intro n m h
    rw [pow_succ', Ideal.sup_mul]
    apply sup_le
    · rcases n with _ | n
      · exact le_sup_of_le_left (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
      · calc I * (I ⊔ J) ^ (k + 1) ≤ I * (I ^ (n + 1) ⊔ J ^ (m + 1)) :=
              Ideal.mul_mono_right (ih n m (by omega))
          _ ≤ I ^ (n + 1 + 1) ⊔ J ^ (m + 1) := by
              rw [Ideal.mul_sup, ← pow_succ']
              exact sup_le_sup_left Ideal.mul_le_right _
    · rcases m with _ | m
      · exact le_sup_of_le_right (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
      · calc J * (I ⊔ J) ^ (k + 1) ≤ J * (I ^ (n + 1) ⊔ J ^ (m + 1)) :=
              Ideal.mul_mono_right (ih n m (by omega))
          _ ≤ I ^ (n + 1) ⊔ J ^ (m + 1 + 1) := by
              rw [Ideal.mul_sup, ← pow_succ']
              exact sup_le_sup_right Ideal.mul_le_right _

theorem finset_pow {R P : Type} [CommRing R] (A : P → Ideal R) (e : P → ℕ) (F : Finset P) :
    (⨆ i ∈ F, A i) ^ (1 + ∑ i ∈ F, (e i - 1)) ≤ ⨆ i ∈ F, A i ^ e i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.sum_insert hj]
    rcases hej : e j with _ | n
    · simp
    · calc (A j ⊔ ⨆ i ∈ F, A i) ^ (1 + (n + 1 - 1 + ∑ i ∈ F, (e i - 1)))
          = (A j ⊔ ⨆ i ∈ F, A i) ^ ((n + ∑ i ∈ F, (e i - 1)) + 1) := by congr 1; omega
        _ ≤ A j ^ (n + 1) ⊔ (⨆ i ∈ F, A i) ^ (∑ i ∈ F, (e i - 1) + 1) := sup_pow_le _ _ _ _ _ rfl
        _ ≤ A j ^ (n + 1) ⊔ ⨆ i ∈ F, A i ^ e i := sup_le_sup_left (by rw [add_comm]; exact ih) _

theorem iSup_pow {R P : Type} [CommRing R] (A : P → Ideal R) (e : P → ℕ) (F : Finset P)
    (hF : ∀ i ∉ F, e i ≤ 1) :
    (⨆ i, A i) ^ (1 + ∑ i ∈ F, (e i - 1)) ≤ ⨆ i, A i ^ e i := by
  have hout : ∀ i ∉ F, A i ≤ A i ^ e i := by
    intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hF i hi) with h | h <;> simp [h]
  have hsplit : (⨆ i, A i) ≤ (⨆ i, ⨆ (_ : i ∉ F), A i ^ e i) ⊔ ⨆ i ∈ F, A i := by
    refine iSup_le fun i => ?_
    by_cases hi : i ∈ F
    · exact le_sup_of_le_right (le_biSup A hi)
    · exact le_sup_of_le_left (le_trans (hout i hi) (le_biSup (fun i => A i ^ e i) hi))
  calc (⨆ i, A i) ^ (1 + ∑ i ∈ F, (e i - 1))
      ≤ ((⨆ i, ⨆ (_ : i ∉ F), A i ^ e i) ⊔ ⨆ i ∈ F, A i) ^ ((0 + ∑ i ∈ F, (e i - 1)) + 1) := by
        rw [show 1 + ∑ i ∈ F, (e i - 1) = (0 + ∑ i ∈ F, (e i - 1)) + 1 by omega]
        exact Ideal.pow_right_mono hsplit _
    _ ≤ (⨆ i, ⨆ (_ : i ∉ F), A i ^ e i) ^ (0 + 1) ⊔ (⨆ i ∈ F, A i) ^ (∑ i ∈ F, (e i - 1) + 1) :=
        sup_pow_le _ _ _ _ _ rfl
    _ ≤ ⨆ i, A i ^ e i := by
        apply sup_le
        · rw [zero_add, pow_one]
          exact iSup_le fun i => iSup_le fun _ => le_iSup (fun i => A i ^ e i) i
        · rw [add_comm]
          exact le_trans (finset_pow A e F)
            (iSup_le fun i => iSup_le fun _ => le_iSup (fun i => A i ^ e i) i)

end IdealSupPower
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PointIdealIdempotents
open MvPolynomial

def ptIdeal {K Y : Type} [Field K] (χ : Y → K) : Ideal (MvPolynomial Y K) :=
  Ideal.span (Set.range fun x => MvPolynomial.X x - MvPolynomial.C (χ x))

theorem sub_eval_mem {K Y : Type} [Field K] (χ : Y → K) (f : MvPolynomial Y K) :
    f - C (eval χ f) ∈ ptIdeal χ := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hpq : p + q - C (eval χ (p + q)) = (p - C (eval χ p)) + (q - C (eval χ q)) := by
      simp only [map_add]; ring
    rw [hpq]; exact Ideal.add_mem _ hp hq
  | mul_X p x hp =>
    have hpx : p * X x - C (eval χ (p * X x)) =
        (p - C (eval χ p)) * X x + C (eval χ p) * (X x - C (χ x)) := by
      simp only [map_mul, eval_X]; ring
    rw [hpx]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, rfl⟩))

theorem coprime {K Y : Type} [Field K] {χ χ' : Y → K} (h : χ ≠ χ') :
    IsCoprime (ptIdeal χ) (ptIdeal χ') := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  have hd : χ x - χ' x ≠ 0 := sub_ne_zero.mpr hx
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨-(C (χ x - χ' x)⁻¹ * (X x - C (χ x))),
    neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, rfl⟩)),
    C (χ x - χ' x)⁻¹ * (X x - C (χ' x)), Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨x, rfl⟩), ?_⟩
  have hs : -(X x - C (χ x)) + (X x - C (χ' x)) = (C (χ x - χ' x) : MvPolynomial Y K) := by
    rw [map_sub]; ring
  rw [← mul_neg, ← mul_add, hs, ← map_mul, inv_mul_cancel₀ hd, map_one]

theorem mem_prod_of_forall {K Y : Type} [Field K] (Λ : Finset (Y → K)) (f : MvPolynomial Y K)
    (h : ∀ χ ∈ Λ, f ∈ ptIdeal χ) : f ∈ ∏ χ ∈ Λ, ptIdeal χ := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun a _ b _ hab => coprime hab)]
  simpa only [Submodule.mem_iInf] using h

def lagrangeFactor {K Y : Type} [Field K] (χ χ' : Y → K) : MvPolynomial Y K :=
  open Classical in
  if h : ∃ x, χ x ≠ χ' x then C (χ h.choose - χ' h.choose)⁻¹ * (X h.choose - C (χ' h.choose)) else 1

theorem lagrangeFactor_mem {K Y : Type} [Field K] {χ χ' : Y → K} (h : χ ≠ χ') : lagrangeFactor χ χ' ∈ ptIdeal χ' := by
  have h' : ∃ x, χ x ≠ χ' x := Function.ne_iff.mp h
  rw [lagrangeFactor, dif_pos h']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

theorem lagrangeFactor_eval {K Y : Type} [Field K] {χ χ' : Y → K} (h : χ ≠ χ') : eval χ (lagrangeFactor χ χ') = 1 := by
  have h' : ∃ x, χ x ≠ χ' x := Function.ne_iff.mp h
  rw [lagrangeFactor, dif_pos h']
  simp only [map_mul, eval_C, map_sub, eval_X]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr h'.choose_spec)

def idem {K Y : Type} [Field K] [DecidableEq (Y → K)] (Λ : Finset (Y → K)) (χ : Y → K) :
    MvPolynomial Y K := ∏ χ' ∈ Λ.erase χ, lagrangeFactor χ χ'

theorem idem_eval {K Y : Type} [Field K] [DecidableEq (Y → K)] (Λ : Finset (Y → K)) (χ : Y → K) :
    eval χ (idem Λ χ) = 1 := by
  rw [idem, map_prod]
  exact Finset.prod_eq_one fun χ' h => lagrangeFactor_eval (Finset.ne_of_mem_erase h).symm

theorem idem_mem {K Y : Type} [Field K] [DecidableEq (Y → K)] {Λ : Finset (Y → K)} {χ χ' : Y → K}
    (h : χ' ∈ Λ) (hne : χ' ≠ χ) : idem Λ χ ∈ ptIdeal χ' := by
  rw [idem, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, h⟩)]
  exact Ideal.mul_mem_right _ _ (lagrangeFactor_mem hne.symm)

theorem idem_sum {K Y : Type} [Field K] [DecidableEq (Y → K)] (Λ : Finset (Y → K)) :
    (∑ χ ∈ Λ, idem Λ χ) - 1 ∈ ∏ χ ∈ Λ, ptIdeal χ := by
  apply mem_prod_of_forall
  intro χ0 h0
  rw [← Finset.add_sum_erase _ _ h0]
  have e1 : idem Λ χ0 - 1 ∈ ptIdeal χ0 := by
    have h1 := sub_eval_mem χ0 (idem Λ χ0)
    rwa [idem_eval, map_one] at h1
  have e2 : ∑ χ ∈ Λ.erase χ0, idem Λ χ ∈ ptIdeal χ0 :=
    Ideal.sum_mem _ fun χ hχ => idem_mem h0 (Finset.ne_of_mem_erase hχ).symm
  have h3 : idem Λ χ0 + ∑ χ ∈ Λ.erase χ0, idem Λ χ - 1 =
      (idem Λ χ0 - 1) + ∑ χ ∈ Λ.erase χ0, idem Λ χ := by ring
  rw [h3]; exact Ideal.add_mem _ e1 e2

theorem idem_kill {K Y : Type} [Field K] [DecidableEq (Y → K)] {Λ : Finset (Y → K)} {χ : Y → K}
    (h : χ ∈ Λ) (x : Y) : (X x - C (χ x)) * idem Λ χ ∈ ∏ χ' ∈ Λ, ptIdeal χ' := by
  apply mem_prod_of_forall
  intro χ' h'
  by_cases hc : χ' = χ
  · subst hc; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
  · exact Ideal.mul_mem_left _ _ (idem_mem h' hc)

end PointIdealIdempotents
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GridIdeal
open MvPolynomial PointIdealIdempotents

def gridIdeal₂ {K P : Type} [Field K] {Y : P → Type} (Λ : ∀ i, Finset (Y i → K)) :
    Ideal (MvPolynomial (Σ i, Y i) K) :=
  ⨆ i, (∏ χ ∈ Λ i, ptIdeal χ).map
    (rename (Sigma.mk i) : MvPolynomial (Y i) K →ₐ[K] MvPolynomial (Σ i, Y i) K)

theorem rename_mem_gridIdeal {K P : Type} [Field K] {Y : P → Type} (Λ : ∀ i, Finset (Y i → K)) (i : P)
    {f : MvPolynomial (Y i) K} (h : f ∈ ∏ χ ∈ Λ i, ptIdeal χ) :
    rename (Sigma.mk i) f ∈ gridIdeal₂ Λ :=
  Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ h)

def associatedPoint {K P : Type} {Y : P → Type} (d : ∀ i, Y i → K) : (Σ i, Y i) → K := fun s => d s.1 s.2

def idempotentProductWeight {K P : Type} [Field K] {Y : P → Type} [DecidableEq P] [∀ i, DecidableEq (Y i → K)]
    (Λ : ∀ i, Finset (Y i → K)) (F H : Finset P) (d : ∀ i, Y i → K) : MvPolynomial (Σ i, Y i) K :=
  ∏ i ∈ F \ H, rename (Sigma.mk i) (idem (Λ i) (d i))

theorem base {K P : Type} [Field K] {Y : P → Type} [DecidableEq P] [∀ i, DecidableEq (Y i → K)]
    (Λ : ∀ i, Finset (Y i → K)) (F : Finset P)
    (hF : ∀ i ∉ F, (Λ i).card ≤ 1) (Q : MvPolynomial (Σ i, Y i) K) (d : ∀ i, Y i → K)
    (hd : ∀ i, d i ∈ Λ i) (h0 : eval (associatedPoint d) Q = 0) : Q * idempotentProductWeight Λ F ∅ d ∈ gridIdeal₂ Λ := by
  have hQ : Q ∈ ptIdeal (associatedPoint d) := by
    have h1 := sub_eval_mem (associatedPoint d) Q
    rwa [h0, map_zero, sub_zero] at h1
  have hgen : ∀ s : Σ i, Y i, (MvPolynomial.X s - C (associatedPoint d s)) * idempotentProductWeight Λ F ∅ d ∈ gridIdeal₂ Λ := by
    rintro ⟨i, x⟩
    have hr : (MvPolynomial.X ⟨i, x⟩ - C (associatedPoint d ⟨i, x⟩) : MvPolynomial (Σ i, Y i) K) =
        rename (Sigma.mk i) (MvPolynomial.X x - C (d i x)) := by
      simp [associatedPoint, rename_X]
    rw [hr]
    by_cases hi : i ∈ F
    · rw [idempotentProductWeight, Finset.sdiff_empty, ← Finset.mul_prod_erase _ _ hi, ← mul_assoc, ← map_mul]
      exact Ideal.mul_mem_right _ _ (rename_mem_gridIdeal Λ i (idem_kill (hd i) x))
    · have hs : Λ i = {d i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hd i, fun b hb => Finset.card_le_one.mp (hF i hi) b hb _ (hd i)⟩
      refine Ideal.mul_mem_right _ _ (rename_mem_gridIdeal Λ i ?_)
      rw [hs, Finset.prod_singleton]
      exact Ideal.subset_span ⟨x, rfl⟩
  have hle : ptIdeal (associatedPoint d) * Ideal.span {idempotentProductWeight Λ F ∅ d} ≤ gridIdeal₂ Λ := by
    rw [ptIdeal, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, _, hw, rfl⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact hgen s
  exact hle (Ideal.mul_mem_mul hQ (Ideal.mem_span_singleton_self _))

end GridIdeal
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GridIdealVanishing
open MvPolynomial PointIdealIdempotents GridIdeal

theorem step {K P : Type} [Field K] {Y : P → Type} [DecidableEq P] [∀ i, DecidableEq (Y i → K)]
    (Λ : ∀ i, Finset (Y i → K)) (F : Finset P)
    (Q : MvPolynomial (Σ i, Y i) K) (H : Finset P) (j : P) (hj : j ∉ H)
    (ih : ∀ d : ∀ i, Y i → K, (∀ i, d i ∈ Λ i) →
      (∀ d' : ∀ i, Y i → K, (∀ i, d' i ∈ Λ i) → (∀ i ∉ H, d' i = d i) → eval (associatedPoint d') Q = 0) →
      Q * idempotentProductWeight Λ F H d ∈ gridIdeal₂ Λ)
    (d : ∀ i, Y i → K) (hd : ∀ i, d i ∈ Λ i)
    (hv : ∀ d' : ∀ i, Y i → K, (∀ i, d' i ∈ Λ i) → (∀ i ∉ insert j H, d' i = d i) →
      eval (associatedPoint d') Q = 0) :
    Q * idempotentProductWeight Λ F (insert j H) d ∈ gridIdeal₂ Λ := by
  by_cases hjF : j ∈ F
  · have hW : ∀ χ, idempotentProductWeight Λ F H (Function.update d j χ) =
        rename (Sigma.mk j) (idem (Λ j) χ) * idempotentProductWeight Λ F (insert j H) d := by
      intro χ
      have hset : F \ H = insert j (F \ insert j H) := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hjF, hj]
        · simp [hij]
      rw [idempotentProductWeight, idempotentProductWeight, hset, Finset.prod_insert (by simp), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := by
        intro h; subst h; simp at hi
      rw [Function.update_of_ne hij]
    have hχ : ∀ χ ∈ Λ j,
        Q * (rename (Sigma.mk j) (idem (Λ j) χ) * idempotentProductWeight Λ F (insert j H) d) ∈ gridIdeal₂ Λ := by
      intro χ hχ
      rw [← hW]
      apply ih
      · intro i
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; exact hχ
        · rw [Function.update_of_ne hij]; exact hd i
      · intro d' hd' hag
        apply hv d' hd'
        intro i hi
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [hag i (fun h => hi (Finset.mem_insert_of_mem h)), Function.update_of_ne hij]
    have hsum := Ideal.sum_mem (gridIdeal₂ Λ) hχ
    have hone := Ideal.mul_mem_left (gridIdeal₂ Λ) (Q * idempotentProductWeight Λ F (insert j H) d)
      (rename_mem_gridIdeal Λ j (idem_sum (Λ j)))
    have heq : Q * idempotentProductWeight Λ F (insert j H) d =
        ∑ χ ∈ Λ j, Q * (rename (Sigma.mk j) (idem (Λ j) χ) * idempotentProductWeight Λ F (insert j H) d) -
        Q * idempotentProductWeight Λ F (insert j H) d * rename (Sigma.mk j) ((∑ χ ∈ Λ j, idem (Λ j) χ) - 1) := by
      rw [map_sub, map_sum, map_one, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [heq]
    exact Ideal.sub_mem _ hsum hone
  · have hset : F \ insert j H = F \ H := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hij : i = j
      · subst hij; simp [hjF]
      · simp [hij]
    have hw : idempotentProductWeight Λ F (insert j H) d = idempotentProductWeight Λ F H d := by rw [idempotentProductWeight, idempotentProductWeight, hset]
    rw [hw]
    apply ih d hd
    intro d' hd' hag
    apply hv d' hd'
    intro i hi
    exact hag i (fun h => hi (Finset.mem_insert_of_mem h))

theorem mem_gridIdeal_of_eval_eq_zero {K P : Type} [Field K] {Y : P → Type} [DecidableEq P]
    [∀ i, DecidableEq (Y i → K)] (Λ : ∀ i, Finset (Y i → K)) (F : Finset P)
    (hF : ∀ i ∉ F, (Λ i).card ≤ 1) (Q : MvPolynomial (Σ i, Y i) K) (d : ∀ i, Y i → K)
    (hd : ∀ i, d i ∈ Λ i)
    (hQ : ∀ d' : ∀ i, Y i → K, (∀ i, d' i ∈ Λ i) → eval (associatedPoint d') Q = 0) : Q ∈ gridIdeal₂ Λ := by
  have key : ∀ H : Finset P, ∀ d : ∀ i, Y i → K, (∀ i, d i ∈ Λ i) →
      (∀ d' : ∀ i, Y i → K, (∀ i, d' i ∈ Λ i) → (∀ i ∉ H, d' i = d i) → eval (associatedPoint d') Q = 0) →
      Q * idempotentProductWeight Λ F H d ∈ gridIdeal₂ Λ := by
    intro H
    induction H using Finset.induction_on with
    | empty =>
      intro d hd hv
      exact base Λ F hF Q d hd (hv d hd fun _ _ => rfl)
    | insert j H hj ih => exact step Λ F Q H j hj ih
  have h1 := key F d hd (fun d' hd' _ => hQ d' hd')
  simpa [idempotentProductWeight] using h1

end GridIdealVanishing
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PointIdealPowerMembership
open MvPolynomial PointIdealIdempotents GridIdeal GridIdealVanishing

theorem core (K P : Type) [Field K] (X : P → Type) (Λ : ∀ i, Finset (X i → K)) (e : P → ℕ)
    (F : Finset P) (Q : MvPolynomial (Σ i, X i) K) (hF : ∀ i ∉ F, e i ≤ 1 ∧ (Λ i).card ≤ 1)
    (hQ : ∀ c : (Σ i, X i) → K, (∀ i, (fun x => c ⟨i, x⟩) ∈ Λ i) → MvPolynomial.eval c Q = 0) :
    Q ^ (1 + ∑ i ∈ F, (e i - 1)) ∈ ⨆ i, (∏ χ ∈ Λ i, ptIdeal χ ^ e i).map
      (MvPolynomial.rename (Sigma.mk i) : MvPolynomial (X i) K →ₐ[K] MvPolynomial (Σ i, X i) K) := by
  classical
  simp only [Finset.prod_pow, Ideal.map_pow]
  by_cases hne : ∀ i, (Λ i).Nonempty
  · choose d hd using hne
    have hQ' := mem_gridIdeal_of_eval_eq_zero Λ F (fun i hi => (hF i hi).2) Q (fun i => d i) hd
      (fun d' hd' => hQ (associatedPoint d') (fun i => hd' i))
    exact IdealSupPower.iSup_pow _ e F (fun i hi => (hF i hi).1) (Ideal.pow_mem_pow hQ' _)
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have htop : ⊤ ≤ (⨆ i, Ideal.map (rename (Sigma.mk i) :
        MvPolynomial (X i) K →ₐ[K] MvPolynomial (Σ i, X i) K) (∏ x ∈ Λ i, ptIdeal x) ^ e i) := by
      refine le_trans ?_ (le_iSup (fun i => Ideal.map (rename (Sigma.mk i) :
        MvPolynomial (X i) K →ₐ[K] MvPolynomial (Σ i, X i) K) (∏ x ∈ Λ i, ptIdeal x) ^ e i) i)
      rw [hi]
      simp only [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, Ideal.top_pow, le_refl]
    exact htop Submodule.mem_top
end PointIdealPowerMembership
end AutomorphicCohomology
end
end
