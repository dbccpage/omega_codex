import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Filter Topology NumberField
open NumberField.mixedEmbedding (mixedSpace)
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical

namespace MainClauses.ArithmeticGeometry.Eigen

theorem deriv_line {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {Φ : (Fin n → Fin n → 𝕜) → ℂ} (sm : ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0})
    (eq : ∀ h, f h = Φ h.val) (X : Matrix (Fin n) (Fin n) 𝕜) (c : ℝ → ℂ) (hc : ∀ (t : ℝ) (h : GL (Fin n) 𝕜), h.val = 1 + t • X → c t = f h) :
    deriv c 0 = deriv (fun t : ℝ => f (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) 0 := by
  have cd : Continuous fun x : Fin n → Fin n → 𝕜 => (Matrix.of x).det := Continuous.matrix_det continuous_id
  let o : Fin n → Fin n → 𝕜 := (1 : Matrix (Fin n) (Fin n) 𝕜)
  let x : Fin n → Fin n → 𝕜 := X
  have nb : {x : Fin n → Fin n → 𝕜 | (Matrix.of x).det ≠ 0} ∈ 𝓝 o := (isOpen_ne_fun cd continuous_const).mem_nhds (Matrix.det_one.trans_ne one_ne_zero)
  have d := ((sm.contDiffAt nb).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => o + t • x) x 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add o
  have ex : HasDerivAt (F := Fin n → Fin n → 𝕜) (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X) : Matrix (Fin n) (Fin n) 𝕜)) x 0 := by
    refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
    open scoped Matrix.Norms.Operator in
    have : CompleteSpace (Matrix (Fin n) (Fin n) 𝕜) := FiniteDimensional.complete ℝ _
    open scoped Matrix.Norms.Operator in
    have k := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 a b)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at k
    simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact k
  have ev : c =ᶠ[𝓝 0] Φ ∘ fun t : ℝ => o + t • x := by
    filter_upwards [l.continuousAt.preimage_mem_nhds (by simpa using nb)] with t ht
    exact (hc t (GeneralLinearGroup.mkOfDetNeZero _ ht) rfl).trans (eq _)
  rw [ev.deriv_eq, (d.comp_hasDerivAt_of_eq (0 : ℝ) l (by simp)).deriv]
  refine ((d.comp_hasDerivAt_of_eq (0 : ℝ) ex (by simp [o])).deriv).symm.trans (congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun t => ?_))
  exact (eq (Matrix.isUnit_exp ((t : 𝕜) • X)).unit).symm

theorem comp_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : F → ℂ} {U : Set F}
    (h : ContDiffOn ℝ ∞ Φ U) [FiniteDimensional ℝ E] (c : F) (T : E →ₗ[ℝ] F) (x₀ : E) {V : Set E} (m : ∀ x ∈ V, c + T (x - x₀) ∈ U) :
    ContDiffOn ℝ ∞ (fun x => Φ (c + T (x - x₀))) V :=
  h.comp (contDiff_const.add ((LinearMap.toContinuousLinearMap T).contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn m

section
open scoped Matrix.Norms.Operator
variable {k : Type} [Field k] {_ : Fintype {w : InfinitePlace k // w.IsReal}} {_ : Fintype {w : InfinitePlace k // w.IsComplex}} {n : ℕ}
  {Φ : Matrix (Fin n) (Fin n) (mixedSpace k) → ℂ}

theorem zero_smooth (U : Set (Matrix (Fin n) (Fin n) (mixedSpace k))) : ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) U := contDiffOn_const

theorem smooth_near (sm : ContDiffOn ℝ ∞ Φ {x | IsUnit x}) (f : (Fin n → Fin n → mixedSpace k) → ℂ)
    (eq : ∀ x, IsUnit (1 + Matrix.of x) → f x = Φ (1 + Matrix.of x)) : ContDiffAt ℝ 2 f 0 := by
  let V : Set (Fin n → Fin n → mixedSpace k) := {x | IsUnit (1 + Matrix.of x).det}
  have c : Continuous fun x : Fin n → Fin n → mixedSpace k => (1 + Matrix.of x).det := Continuous.matrix_det (continuous_const.add continuous_id)
  have nb : V ∈ 𝓝 0 := (Units.isOpen.preimage c).mem_nhds (by simp)
  have un (x) (m : x ∈ V) : IsUnit (1 + Matrix.of x) := (Matrix.isUnit_iff_isUnit_det _).2 m
  refine (((comp_affine sm 1 (Matrix.ofLinearEquiv ℝ).toLinearMap 0 (V := V) fun x m => ?_).contDiffAt nb).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).congr_of_eventuallyEq (mem_of_superset nb fun x m => ?_)
  · rw [sub_zero]
    exact un x m
  · show f x = Φ _
    rw [sub_zero]
    exact eq x (un x m)

theorem smooth_factor {𝕜 : Type} [RCLike 𝕜] (sm : ContDiffOn ℝ ∞ Φ {x | IsUnit x}) (L : 𝕜 →ₗ[ℝ] mixedSpace k) (un : ∀ h : GL (Fin n) 𝕜, IsUnit (1 + (h.val - 1).map L)) :
    ContDiffOn ℝ ∞ (fun x : Fin n → Fin n → 𝕜 => Φ (1 + (Matrix.of x - 1).map L)) {x | (Matrix.of x).det ≠ 0} :=
  comp_affine (E := Fin n → Fin n → 𝕜) sm 1 (L.mapMatrix.comp (Matrix.ofLinearEquiv ℝ).toLinearMap) (1 : Matrix (Fin n) (Fin n) 𝕜)
    fun _ m => un (GeneralLinearGroup.mkOfDetNeZero _ m)
end

variable {k : Type} [Field k]

theorem single_real (w : {w : InfinitePlace k // w.IsReal}) (y : w.1.Completion) :
    InfiniteAdeleRing.ringEquiv_mixedSpace k (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y) = (Pi.single w (ringEquivRealOfIsReal w.2 y), 0) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show extensionEmbeddingOfIsReal v.2 (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y v.1) = Pi.single (M := fun _ => ℝ) w _ v
    rcases eq_or_ne v w with rfl | ne
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne ne, Pi.single_eq_of_ne (Subtype.coe_ne_coe.2 ne), map_zero]
  · show extensionEmbedding v.1 (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y v.1) = 0
    rw [Pi.single_eq_of_ne fun q : v.1 = w.1 => InfinitePlace.not_isReal_iff_isComplex.2 v.2 (q ▸ w.2), map_zero]

theorem single_complex {_ : DecidableEq {w : InfinitePlace k // w.IsComplex}} (w : {w : InfinitePlace k // w.IsComplex}) (y : w.1.Completion) :
    InfiniteAdeleRing.ringEquiv_mixedSpace k (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y) = (0, Pi.single w (ringEquivComplexOfIsComplex w.2 y)) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show extensionEmbeddingOfIsReal v.2 (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y v.1) = 0
    rw [Pi.single_eq_of_ne fun q : v.1 = w.1 => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (q ▸ v.2), map_zero]
  · show extensionEmbedding v.1 (Pi.single (M := fun w : InfinitePlace k => w.Completion) w.1 y v.1) = Pi.single (M := fun _ => ℂ) w _ v
    rcases eq_or_ne v w with rfl | ne
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne ne, Pi.single_eq_of_ne (Subtype.coe_ne_coe.2 ne), map_zero]

theorem away {τ : k →+* ℂ} {v : InfinitePlace k} (h : v ≠ .mk τ) : v.embedding ≠ τ ∧ v.embedding ≠ ComplexEmbedding.conjugate τ :=
  ⟨fun q => h (by rw [← q, InfinitePlace.mk_embedding]), fun q => h (by rw [← InfinitePlace.mk_conjugate_eq, ← q, InfinitePlace.mk_embedding])⟩


end MainClauses.ArithmeticGeometry.Eigen
