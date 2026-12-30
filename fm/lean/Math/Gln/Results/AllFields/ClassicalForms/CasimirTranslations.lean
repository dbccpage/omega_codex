import Gln.Results.AllFields.ClassicalForms.SmoothFunctions

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie emb elementaryLieDerivative capelli)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch rt IsSmoothAtInfinity)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)

namespace Basics
section algebra
variable {R V : Type} [CommRing R] [AddCommGroup V] {n : ℕ} (C : Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R →+ V)
  (bal : ∀ (c : R) X Y, C (c • X) Y = C X (c • Y))
include bal

theorem move (P Q S T : Matrix (Fin n) (Fin n) R) :
    ∑ a, ∑ b, C (P * single a b 1 * Q) (S * single b a 1 * T) = ∑ a, ∑ b, C (single a b 1 * Q) (S * (single b a 1 * P) * T) := by
  have l (a b : Fin n) : P * single a b 1 = ∑ c, P c a • single c b (1 : R) := Matrix.ext fun i k => by
    by_cases e : b = k <;> simp [Matrix.sum_apply, mul_apply, single_apply, e]
  have r (b c : Fin n) : single b c 1 * P = ∑ a, P c a • single b a (1 : R) := Matrix.ext fun i k => by
    by_cases e : b = i <;> simp [Matrix.sum_apply, mul_apply, single_apply, e]
  simp only [l, r, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, AddMonoidHom.finsetSum_apply, bal]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm) Finset.sum_comm

theorem invariant (q : GL (Fin n) R) : ∑ a, ∑ b, C ((q⁻¹).val * single a b 1 * q.val) ((q⁻¹).val * single b a 1 * q.val) = ∑ a, ∑ b, C (single a b 1) (single b a 1) := by
  have h := move C.flip (fun c X Y => (bal c Y X).symm) (q⁻¹).val 1 1 q.val
  rw [move C bal, Finset.sum_comm, Finset.sum_comm (f := fun a b => C (single a b 1) (single b a 1))]
  simpa only [mul_assoc, Units.inv_mul, mul_one, one_mul, AddMonoidHom.flip_apply] using h
end algebra

section casimir
variable {𝕜 A : Type} [RCLike 𝕜] [Ring A] [Algebra ℝ A] {n : ℕ} (L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] A)
def form : Matrix (Fin n) (Fin n) 𝕜 →+ Matrix (Fin n) (Fin n) 𝕜 →+ A := AddMonoidHom.mk'
  (fun X => AddMonoidHom.mk' (fun Y => L X * L Y - L ((RCLike.I : 𝕜) • X) * L ((RCLike.I : 𝕜) • Y)) fun Y Z => by
    simp only [smul_add, map_add, mul_add]; abel) fun X Y => AddMonoidHom.ext fun Z => by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, smul_add, map_add, add_mul]; abel
theorem form_apply (X Y) : form L X Y = L X * L Y - L ((RCLike.I : 𝕜) • X) * L ((RCLike.I : 𝕜) • Y) := rfl

theorem balanced (c : 𝕜) (X Y) : form L (c • X) Y = form L X (c • Y) := by
  have re (r : ℝ) (X Y) : form L (r • X) Y = form L X (r • Y) := by
    simp only [form_apply, smul_comm (RCLike.I : 𝕜) r, map_smul, smul_mul_assoc, mul_smul_comm]
  have im (X Y) : form L ((RCLike.I : 𝕜) • X) Y = form L X ((RCLike.I : 𝕜) • Y) := by
    rcases RCLike.I_mul_I (K := 𝕜) with h | h
    · simp only [h, zero_smul, map_zero, AddMonoidHom.zero_apply]
    · simp only [form_apply, smul_smul, h, neg_smul, one_smul, map_neg, neg_mul, mul_neg, sub_neg_eq_add, add_comm]
  have e (Z : Matrix (Fin n) (Fin n) 𝕜) : c • Z = RCLike.re c • Z + RCLike.im c • (RCLike.I : 𝕜) • Z := by
    simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← add_smul, RCLike.re_add_im]
  rw [e X, e Y, map_add, map_add, AddMonoidHom.add_apply, re, re, im, smul_comm]
end casimir

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (F n) in
def space : Submodule ℂ (G F n → ℂ) where
  carrier := {φ | IsSmoothAtInfinity φ}
  zero_mem' _ := ⟨0, contDiffOn_const, fun _ => rfl⟩
  add_mem' := AutomorphicRepComparison.Z.smoothAtInfinity_add
  smul_mem' c _ h := AutomorphicRepComparison.Z.L.smoothAtInfinity_smul h c

def der (Y : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) : Module.End ℂ (space F n) where
  toFun f := ⟨AutomorphicRepresentation.D Y f.1, AutomorphicRepComparison.Z.L.smoothAtInfinity_lieDeriv f.2 Y⟩
  map_add' f f' := Subtype.ext (funext fun g => AutomorphicRepComparison.Z.L.D_add f.2 f'.2 Y g)
  map_smul' c f := Subtype.ext (funext fun g => AutomorphicRepComparison.Z.L.D_smul f.2 c Y g)

namespace Factor
variable {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G F n} {ι : 𝕜 →ₙ+* InfiniteAdeleSpace F} {p : InfiniteAdeleSpace F →+* 𝕜} (f : Factor j ι p)
include f

theorem linear : ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Module.End ℂ (space F n), ∀ X φ, (L X φ).1 = lie j X φ.1 := by
  refine ⟨⟨⟨fun X => der (X.map ι), fun X Y => ?_⟩, fun r X => ?_⟩, fun X φ => (f.lie_eq φ.2 X).symm⟩
  · rw [Matrix.map_add _ (map_add ι)]
    exact LinearMap.ext fun φ => Subtype.ext (funext fun g => AutomorphicRepComparison.Z.L.D_addY φ.2 _ _ g)
  · show der ((r • X).map ι) = r • der (X.map ι)
    rw [show (r • X).map ι = r • X.map ι from Matrix.ext fun a b => f.smul r _]
    exact LinearMap.ext fun φ => Subtype.ext (funext fun g => AutomorphicRepComparison.Z.L.lieDeriv_smul_direction φ.2 r _ g)
end Factor

section
variable {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G F n} {L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Module.End ℂ (space F n)} (hL : ∀ X φ, (L X φ).1 = lie j X φ.1)
include hL

theorem form_val (X Y : Fin n → Fin n → Matrix (Fin n) (Fin n) 𝕜) (φ : space F n) (g) : ((∑ a, ∑ b, form L (X a b) (Y a b)) φ).1 g =
    ∑ a, ∑ b, (lie j (X a b) (lie j (Y a b) φ.1) g - lie j ((RCLike.I : 𝕜) • X a b) (lie j ((RCLike.I : 𝕜) • Y a b) φ.1) g) := by
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, form_apply, LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, Pi.sub_apply, hL]

theorem laplacian_linear : ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = laplacian j φ.1 :=
  ⟨(-(1 / 2) : ℂ) • ∑ a, ∑ b, form L (single a b 1) (single b a 1), fun φ => funext fun g => congrArg ((-(1 / 2) : ℂ) * ·) (by
    simpa only [smul_single, smul_eq_mul, mul_one] using form_val hL (fun a b => single a b 1) (fun a b => single b a 1) φ g)⟩

theorem laplacian_rightTranslate {y : G F n} {q : GL (Fin n) 𝕜} (h : ∀ X φ, lie j X (rt y φ) = rt y (lie j ((q⁻¹).val * X * q.val) φ)) (φ : space F n) :
    laplacian j (rt y φ.1) = rt y (laplacian j φ.1) := funext fun g => congrArg ((-(1 / 2) : ℂ) * ·) (by
  have e := congrArg (fun T : Module.End ℂ (space F n) => (T φ).1 (g * y)) (invariant (form L) (balanced L) q)
  have s (X : Matrix (Fin n) (Fin n) 𝕜) : (RCLike.I : 𝕜) • ((q⁻¹).val * X * q.val) = (q⁻¹).val * (RCLike.I : 𝕜) • X * q.val := by
    rw [mul_smul_comm, smul_mul_assoc]
  simp only [form_val hL, s, smul_single, smul_eq_mul, mul_one] at e
  simp only [h]
  exact e)

theorem capelli_linear (u : ℂ) : ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = capelli j u φ.1 := by
  have k (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) : ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 =
      l.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ.1 := by
    induction l with
    | nil => exact ⟨1, fun _ => rfl⟩
    | cons b l ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨((Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (L (single (σ b) b 1) - Complex.I • L (single (σ b) b RCLike.I)) +
        (if σ b = b then u + ((n : ℂ) - 1) / 2 - b.val else 0) • 1) * T, fun φ => funext fun g => ?_⟩
      rw [List.foldr_cons, ← hT, elementaryLieDerivative, ← hL, ← hL, div_eq_inv_mul _ (Module.finrank ℝ 𝕜 : ℂ), ← ite_zero_mul]
      rfl
  choose T hT using fun σ => k σ (List.finRange n)
  refine ⟨∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • T σ, fun φ => funext fun g => ?_⟩
  simp only [capelli, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hT]
end

theorem operators : AutomorphicRepresentation.AtInf fun _ _ j => (∀ X, ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = lie j X φ.1) ∧ (∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = laplacian j φ.1) ∧
    (∀ u, ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = capelli j u φ.1) ∧ ∀ φ ∈ space F n, ∀ y, laplacian j (rt y φ) = rt y (laplacian j φ) :=
  of_factor fun _ _ _ _ _ f => let ⟨L, hL⟩ := f.linear
    ⟨fun X => ⟨L X, hL X⟩, laplacian_linear hL, capelli_linear hL, fun φ m y => let ⟨_, h⟩ := f.lieDerivative_rightTranslation y; laplacian_rightTranslate hL h ⟨φ, m⟩⟩

theorem total_linear : ∃ T : Module.End ℂ (space F n), ∀ φ, (T φ).1 = total φ.1 := by
  obtain ⟨a, b⟩ := FlathDecomposition.Groups.of_atInf _ (operators (F := F) (n := n))
  choose T hT using fun w => (a w).2.1
  choose T' hT' using fun w => (b w).2.1
  refine ⟨∑ w, T w + ∑ w, T' w, fun φ => ?_⟩
  simp only [total, LinearMap.add_apply, LinearMap.sum_apply, Submodule.coe_add, Submodule.coe_sum, hT, hT']
end Basics
open Basics

theorem s_basic : St_basic := fun F _ _ n _ =>
  { parts := ⟨fun g => ⟨_, (split g).symm⟩, fun h y => ⟨inf_mul h y, comm h y⟩, rational, fun v x => (congrArg infPart (FlathDecomposition.Groups.adelicInclusion_finiteAdelicEmbedding v x).symm).trans (infPart_finiteAdelicEmbedding _),
      cont_arch, continuous_finiteAdelicEmbedding, cont_inf⟩
    place := of_factor fun _ _ _ ι _ f => ⟨fun h => (f.eq h).trans (congrArg jArch (f.inf h).symm), fun κ m => (f.inf κ).symm ▸ FlathDecomposition.Groups.emb_mem ι f.star m,
      f.lie_slice, f.laplacian_slice, fun φ s => ⟨f.smoothAt ((smooth_iff φ).1 s), fun X => (smooth_iff _).2 (f.smooth_lieDerivative₃ ((smooth_iff φ).1 s) X)⟩⟩
    named := FlathDecomposition.Groups.of_atInf
    smooth φ := ⟨⟨fun h => ⟨(smooth_iff φ).2 h.smooth, h.level, h.compactFinite⟩, fun h => ⟨h.2.1, (smooth_iff φ).1 h.1, h.2.2⟩⟩, level_iff φ,
      fun s => cont ((smooth_iff φ).1 s), by simp only [smooth_iff]; exact slices_iff φ⟩
    linear := ⟨space F n, fun φ => (smooth_iff φ).symm, fun _ s y => ⟨smooth_rightTranslation₂ s y, smooth_leftTranslation₂ s y⟩, total_linear, operators⟩ }

end MainClauses.ArithmeticGeometry.Congruence
