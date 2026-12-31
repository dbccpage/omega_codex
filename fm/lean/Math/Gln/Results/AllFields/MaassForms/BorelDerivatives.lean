import Gln.Results.AllFields.MaassForms.SmoothLift
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Casimir
open RamanujanSelberg (G lie emb blockScalarDiagonal)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth atInf)
open AutomorphicRepComparison.Z.P (iR iC realPlaceInclusion_apply₂ iC_eq_zero_single iR_map_smul iC_map_smul)

variable {F : Type} [Field F] [NumberField F]

def secLin : Pt F →ₗ[ℝ] Mat F where
  toFun p := !![mixedSpaceOfRealSpace p.2, p.1; 0, 0]
  map_add' p q := Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp
  map_smul' c p := Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp
def sec (p : Pt F) : Mat F := !![mixedSpaceOfRealSpace p.2, p.1; 0, 1]
theorem sec_eq : sec = fun p : Pt F => secLin.toContinuousLinearMap p + single 1 1 1 :=
  funext fun p => Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp [sec, secLin]
theorem sec_der (p : Pt F) : HasFDerivAt sec secLin.toContinuousLinearMap p := by
  rw [sec_eq]; exact secLin.toContinuousLinearMap.hasFDerivAt.add_const _
theorem sec_smooth : ContDiff ℝ (⊤ : ℕ∞) (sec (F := F)) := by
  rw [sec_eq]; exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Pt F) (F := Mat F) secLin.toContinuousLinearMap).add contDiff_const

def Restricts (Ψ : Mat F → ℂ) (u : Pt F → ℂ) : Prop := ∀ p ∈ upper, Ψ (sec p) = u p

section
variable (hu : ∀ p ∈ upper (F := F), IsUnit (sec p)) {Ψ : Mat F → ℂ} {u : Pt F → ℂ} (s : IsSmoothFunction Ψ) (r : Restricts Ψ u)
include hu s r
theorem Restricts.smooth : ContDiffOn ℝ (⊤ : ℕ∞) u upper := (s.comp sec_smooth.contDiffOn hu).congr fun p m => (r p m).symm
variable {X : Mat F} {x : InfiniteAdeleSpace F} {y : InfinitePlace F → ℝ} {w : InfinitePlace F} (h : ∀ q : Pt F, sec q * X = q.2 w • secLin (x, y))
include h
theorem Restricts.first : Restricts (D X Ψ) fun p => p.2 w * along x y u p := fun p m => by
  have e : u =ᶠ[𝓝 p] Ψ ∘ sec := Filter.mem_of_superset (upper_open.mem_nhds m) fun q t => (r q t).symm
  have d := (((s.dif (hu p m)).hasFDerivAt.comp p (sec_der p)).congr_of_eventuallyEq e).fderiv
  have t : along x y u p = fderiv ℝ Ψ (sec p) (secLin (x, y)) := congrArg (fun T : Pt F →L[ℝ] ℂ => T (x, y)) d
  show fderiv ℝ Ψ (sec p) (sec p * X) = p.2 w * along x y u p
  rw [t, h, map_smul, real_smul]
theorem Restricts.second : Restricts (D X (D X Ψ)) fun p => p.2 w * (y w * along x y u p + p.2 w * along x y (along x y u) p) := fun p m => by
  rw [Restricts.first hu (s.D X) (r.first hu s h) h p m]
  have a : ContDiffAt ℝ (⊤ : ℕ∞) (along x y u) p :=
    (((r.smooth hu s).contDiffAt (upper_open.mem_nhds m)).fderiv_right (by simp)).clm_apply contDiffAt_const
  have b := (ofRealCLM.comp ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ (InfiniteAdeleSpace F) (InfinitePlace F → ℝ)))).hasFDerivAt (x := p)
  have c := (b.mul (a.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine congrArg (_ * ·) ((congrArg (fun T : Pt F →L[ℝ] ℂ => T (x, y)) c).trans ?_)
  show (p.2 w : ℂ) * along x y (along x y u) p + along x y u p * (y w : ℂ) = _
  ring
end

section
variable {𝕜 : Type} [RCLike 𝕜]
structure Slot (j : GL (Fin 2) 𝕜 →* G F 2) (ι : 𝕜 →ₙ+* InfiniteAdeleSpace F) (w : InfinitePlace F) : Prop where
  eq (h) : j h = jArch (emb ι h)
  smul (r : ℝ) (x) : ι (r • x) = r • ι x
  height (y c) : mixedSpaceOfRealSpace y * ι c = y w • ι c
  one : ι 1 = mixedSpaceOfRealSpace (Pi.single w 1)
variable {j : GL (Fin 2) 𝕜 →* G F 2} {ι : 𝕜 →ₙ+* InfiniteAdeleSpace F} {w : InfinitePlace F} (S : Slot j ι w)
def Slot.μ : Matrix (Fin 2) (Fin 2) 𝕜 →L[ℝ] Mat F :=
  (LinearMap.mapMatrix (⟨⟨ι, map_add ι⟩, S.smul⟩ : 𝕜 →ₗ[ℝ] InfiniteAdeleSpace F)).toContinuousLinearMap
theorem Slot.μ_apply (X : Matrix (Fin 2) (Fin 2) 𝕜) : S.μ X = X.map ι := rfl
theorem inf_arch (B : Basic F 2) (h : GL (Fin 2) (InfiniteAdeleSpace F)) : infPart (jArch h) = h := by
  have := (B.parts.2.1 h 1).1
  rwa [map_one, mul_one] at this
theorem Slot.chart (B : Basic F 2) : Chart j infPart S.μ :=
  ⟨fun h => by rw [S.eq, inf_arch B]; rfl, fun _ _ => Matrix.map_mul (f := ι)⟩
theorem Slot.diag (q : Pt F) : sec q * S.μ (single 0 0 1) = q.2 w • secLin (0, Pi.single w 1) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [sec, secLin, S.μ_apply, mul_apply, Fin.sum_univ_two, S.height, ← S.one]
theorem Slot.unip (c : 𝕜) (q : Pt F) : sec q * S.μ (single 0 1 c) = q.2 w • secLin (ι c, 0) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [sec, secLin, S.μ_apply, mul_apply, Fin.sum_univ_two, S.height]
include S in
theorem Slot.centre (B : Basic F 2) {φ : G F 2 → ℂ} {Φ : Mat F → ℂ} (r : Reads infPart φ Φ)
    (h : ∀ z : (InfiniteAdeleSpace F)ˣ, (∀ w, 0 < z.val.1 w) → rt (jArch (blockScalarDiagonal 2 z)) φ = φ) : lie j (single 0 0 1 + single 1 1 1) φ = (0 : ℂ) • φ := by
  have o : ∀ t : ℝ, ((Real.exp t : ℝ) : 𝕜) ≠ 0 := fun t => RCLike.ofReal_ne_zero.2 (Real.exp_ne_zero t)
  have v : ∀ t : ℝ, (blockScalarDiagonal 2 (Units.mk0 _ (o t)) : GL (Fin 2) 𝕜).val = Real.exp t • (single 0 0 1 + single 1 1 1) := fun t =>
    Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal, RCLike.real_smul_eq_coe_mul]
  have m : ∀ a b : 𝕜, a * b = 1 → (1 + ι (a - 1)) * (1 + ι (b - 1)) = 1 := fun a b e => by
    have : (a - 1) + (b - 1) + (a - 1) * (b - 1) = 0 := by linear_combination e
    have := congrArg ι this
    rw [map_add, map_add, map_mul, map_zero] at this
    linear_combination this
  refine lie_of_curve (S.chart B) r (fun t => blockScalarDiagonal 2 (Units.mk0 _ (o t))) ?_ ?_ (hasDerivAt_const 0 1) fun t g => ?_
  · have := (Real.hasDerivAt_exp 0).smul_const (single 0 0 1 + single 1 1 1 : Matrix (Fin 2) (Fin 2) 𝕜)
    rw [Real.exp_zero, one_smul] at this
    simp only [v]
    exact this
  · rw [v]; refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
  · let z : (InfiniteAdeleSpace F)ˣ := ⟨_, _, m _ _ (mul_inv_cancel₀ (o t)), m _ _ (inv_mul_cancel₀ (o t))⟩
    have e : emb ι (blockScalarDiagonal 2 (Units.mk0 _ (o t)) : GL (Fin 2) 𝕜) = blockScalarDiagonal 2 z := Units.ext (Matrix.ext fun a b => by
      fin_cases a <;> fin_cases b <;> simp [emb, blockScalarDiagonal, z])
    rw [S.eq, e, one_mul]
    refine congrFun (h z fun v => ?_) g
    have : ((Real.exp t : ℝ) : 𝕜) - 1 = (Real.exp t - 1) • (1 : 𝕜) := by simp [RCLike.real_smul_eq_coe_mul]
    show 0 < (1 + ι (((Real.exp t : ℝ) : 𝕜) - 1)).1 v
    rw [this, S.smul, S.one]
    show 0 < 1 + (Real.exp t - 1) * (Pi.single w (1 : ℝ) : InfinitePlace F → ℝ) v.1
    by_cases c : v.1 = w
    · simp [c, Real.exp_pos]
    · simp [c]
end

theorem slotRe (w : RealPlace F) : Slot (realPlaceEmbedding₂ w) (iR w) w.1 where
  eq := FlathDecomposition.Groups.jRe_eq w
  smul := iR_map_smul w
  height y c := Prod.ext (funext fun v => by
    by_cases e : v = w
    · subst e; simp [realPlaceInclusion_apply₂, mixedEmbedding.mixedSpaceOfRealSpace_apply]
    · simp [realPlaceInclusion_apply₂, e]) (by simp [realPlaceInclusion_apply₂])
  one := Prod.ext (funext fun v => by
    by_cases e : v = w
    · subst e; simp [realPlaceInclusion_apply₂, mixedEmbedding.mixedSpaceOfRealSpace_apply]
    · have : v.1 ≠ w.1 := fun t => e (Subtype.ext t)
      simp [realPlaceInclusion_apply₂, mixedEmbedding.mixedSpaceOfRealSpace_apply, e, this]) (funext fun v => by
    have : v.1 ≠ w.1 := fun t => InfinitePlace.not_isReal_iff_isComplex.2 v.2 (t ▸ w.2)
    simp [realPlaceInclusion_apply₂, mixedEmbedding.mixedSpaceOfRealSpace_apply, this])
theorem slotCo (w : ComplexPlace F) : Slot (complexPlaceAdelicEmbedding w) (iC w) w.1 where
  eq := FlathDecomposition.Groups.jCo_eq w
  smul := iC_map_smul w
  height y c := Prod.ext (by simp [iC_eq_zero_single]) (funext fun v => by
    by_cases e : v = w
    · subst e; simp [iC_eq_zero_single, mixedEmbedding.mixedSpaceOfRealSpace_apply]
    · simp [iC_eq_zero_single, e])
  one := Prod.ext (funext fun v => by
    have : v.1 ≠ w.1 := fun t => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (t ▸ v.2)
    simp [iC_eq_zero_single, mixedEmbedding.mixedSpaceOfRealSpace_apply, this]) (funext fun v => by
    by_cases e : v = w
    · subst e; simp [iC_eq_zero_single, mixedEmbedding.mixedSpaceOfRealSpace_apply]
    · have : v.1 ≠ w.1 := fun t => e (Subtype.ext t)
      simp [iC_eq_zero_single, mixedEmbedding.mixedSpaceOfRealSpace_apply, e, this])

theorem lie_rot (B : Basic F 2) {φ : G F 2 → ℂ} {Φ : Mat F → ℂ} (r : Reads infPart φ Φ) {w : RealPlace F} {m : ℤ} (h : HasWeight φ w m) :
    lie (realPlaceEmbedding₂ w) (single 0 1 1 - single 1 0 1) φ = (m * I) • φ := by
  have v : ∀ t : ℝ, (rot t).val = Real.cos t • 1 + Real.sin t • (single 0 1 1 - single 1 0 1) := fun t =>
    Matrix.ext fun a b => by fin_cases a <;> fin_cases b <;> simp [rot]
  refine lie_of_curve ((slotRe w).chart B) r rot ?_ (by simp [v]) (e := fun t => exp (m * t * I)) ?_ fun t g => congrFun (h t) g
  · have := ((Real.hasDerivAt_cos 0).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).fun_add
      ((Real.hasDerivAt_sin 0).smul_const (single 0 1 1 - single 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ))
    rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at this
    simp only [v]
    exact this
  · simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (m : ℂ)).mul_const I).cexp

end MainClauses.ArithmeticGeometry.Congruence.Casimir
