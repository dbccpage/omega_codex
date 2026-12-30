import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnitRankSurjection
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CochainAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.InducedModule
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelConvolutionAlgebra
open Classicality
section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)

abbrev KernelMonoidAlgebra : Type := MonoidAlgebra (Module.End A M.X) 𝒢

theorem endConvolution_eq (Z Z' : 𝒢 →₀ Module.End A M.X) :
    endConvolution P M Z Z' = ((MonoidAlgebra.ofCoeff Z : KernelMonoidAlgebra P M) * MonoidAlgebra.ofCoeff Z').coeff := by
  simp only [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum, MonoidAlgebra.coeff_single]
  rfl

theorem endConvolution_assoc (Z Z' Z'' : 𝒢 →₀ Module.End A M.X) :
    endConvolution P M (endConvolution P M Z Z') Z'' = endConvolution P M Z (endConvolution P M Z' Z'') := by
  rw [endConvolution_eq, endConvolution_eq, endConvolution_eq, endConvolution_eq, MonoidAlgebra.ofCoeff_coeff, MonoidAlgebra.ofCoeff_coeff]
  exact congrArg MonoidAlgebra.coeff (mul_assoc _ _ _)

theorem endConvolution_single (x y : 𝒢) (φ ψ : Module.End A M.X) :
    endConvolution P M (Finsupp.single x φ) (Finsupp.single y ψ) = Finsupp.single (x * y) (φ * ψ) := by
  rw [endConvolution_eq]
  exact congrArg MonoidAlgebra.coeff (MonoidAlgebra.single_mul_single x y φ ψ)

theorem kap_mem (g : 𝒢) : g⁻¹ * (QuotientGroup.mk g : 𝒢 ⧸ P.K).out ∈ P.K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm

theorem cosK_single_mul (g : 𝒢) (φ ψ : Module.End A M.X) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (Finsupp.single g (φ * ψ)) c = φ * cosetKernelSum P M (Finsupp.single g ψ) c := by
  rw [CosetKernelConvolution.kernelCosetSum_single, CosetKernelConvolution.kernelCosetSum_single]
  split_ifs <;> simp [mul_assoc]

theorem cosK_eq_sum (Z : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M Z c = Z.sum fun y ψ => cosetKernelSum P M (Finsupp.single y ψ) c := by
  unfold cosetKernelSum
  exact Finsupp.sum_congr fun y _ => (CosetKernelConvolution.kernelCosetSum_single P M y _ c).symm

theorem cosK_single_translate (x y : 𝒢) (φ ψ : Module.End A M.X) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (Finsupp.single (x * y) (φ * ψ)) c = φ * cosetKernelSum P M (Finsupp.single y ψ) (QuotientGroup.mk (x⁻¹ * c.out)) *
      M.act ⟨_, P.le _ (inv_mem (kap_mem P (x⁻¹ * c.out)))⟩ := by
  set d : 𝒢 ⧸ P.K := QuotientGroup.mk (x⁻¹ * c.out)
  have hk := kap_mem P (x⁻¹ * c.out)
  have e : y⁻¹ * d.out = (x * y)⁻¹ * c.out * ((x⁻¹ * c.out)⁻¹ * d.out) := by group
  rw [CosetKernelConvolution.kernelCosetSum_single, CosetKernelConvolution.kernelCosetSum_single]
  by_cases h1 : (x * y)⁻¹ * c.out ∈ P.K
  · have h2 : y⁻¹ * d.out ∈ P.K := by rw [e]; exact mul_mem h1 hk
    rw [dif_pos h1, dif_pos h2, mul_assoc φ, mul_assoc φ, mul_assoc ψ, ← map_mul]
    congr 3
    apply Subtype.ext
    show (x * y)⁻¹ * c.out = y⁻¹ * d.out * ((x⁻¹ * c.out)⁻¹ * d.out)⁻¹
    group
  · have h2 : y⁻¹ * d.out ∉ P.K := fun h => h1 (by
      have := mul_mem h (inv_mem hk)
      rwa [e, mul_inv_cancel_right] at this)
    rw [dif_neg h1, dif_neg h2]; simp

theorem cosK_endConvolution_eq_sum_cosK_act (Y Z : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (endConvolution P M Y Z) c = Y.sum fun x φ => φ * cosetKernelSum P M Z (QuotientGroup.mk (x⁻¹ * c.out)) *
      M.act ⟨_, P.le _ (inv_mem (kap_mem P (x⁻¹ * c.out)))⟩ := by
  rw [CosetKernelConvolution.cosK_endConvolution]
  refine Finsupp.sum_congr fun x _ => ?_
  simp only [cosK_single_translate]
  rw [cosK_eq_sum P M Z, Finsupp.mul_sum, Finsupp.sum_mul]

theorem kerEq_endConvolution_right (Y : 𝒢 →₀ Module.End A M.X) {Z Z' : 𝒢 →₀ Module.End A M.X} (h : KerEq P M Z Z') :
    KerEq P M (endConvolution P M Y Z) (endConvolution P M Y Z') := fun c => by
  rw [cosK_endConvolution_eq_sum_cosK_act, cosK_endConvolution_eq_sum_cosK_act]
  exact Finsupp.sum_congr fun x _ => by rw [h]
end

section
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)

def tV (Z : 𝒢 →₀ Module.End A M.X) (x : 𝒢) (c : 𝒢 ⧸ P.K) : Module.End A M.X :=
  cosetKernelSum P M (endConvolution P M (Finsupp.single x 1) Z) c

theorem cosK_endConvolution_eq_sum_tV (Y Z : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (endConvolution P M Y Z) c = Y.sum fun x φ => φ * tV P M Z x c := by
  rw [CosetKernelConvolution.cosK_endConvolution]
  refine Finsupp.sum_congr fun x _ => ?_
  unfold tV
  rw [CosetKernelConvolution.cosK_endConvolution, Finsupp.sum_single_index (by simp [CosetKernelConvolution.kernelCosetSum_zero]), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun y _ => by rw [← cosK_single_mul, one_mul]

variable {P M} in
theorem act_mul_tV_mul_eq (Z : 𝒢 →₀ Module.End A M.X)
    (hZ : ∀ k (hk : k ∈ P.K), KerEq P M (endConvolution P M (Finsupp.single k (M.act ⟨k, P.le k hk⟩)) Z) Z)
    (x k : 𝒢) (hk : k ∈ P.K) (c : 𝒢 ⧸ P.K) : M.act ⟨k, P.le k hk⟩ * tV P M Z (x * k) c = tV P M Z x c := by
  have h1 := kerEq_endConvolution_right P M (Finsupp.single x 1) (hZ k hk) c
  rw [← endConvolution_assoc, endConvolution_single, one_mul] at h1
  show _ = cosetKernelSum P M (endConvolution P M (Finsupp.single x 1) Z) c
  rw [← h1, cosK_endConvolution_eq_sum_tV, Finsupp.sum_single_index (by simp)]

variable {P M} in
theorem tV_eq_act_mul_tV_out (Z : 𝒢 →₀ Module.End A M.X)
    (hZ : ∀ k (hk : k ∈ P.K), KerEq P M (endConvolution P M (Finsupp.single k (M.act ⟨k, P.le k hk⟩)) Z) Z) (x : 𝒢) (c : 𝒢 ⧸ P.K) :
    tV P M Z x c = M.act ⟨x⁻¹ * (QuotientGroup.mk x : 𝒢 ⧸ P.K).out, P.le _ (kap_mem P x)⟩ *
      tV P M Z (QuotientGroup.mk x : 𝒢 ⧸ P.K).out c := by
  have := act_mul_tV_mul_eq Z hZ x (x⁻¹ * (QuotientGroup.mk x : 𝒢 ⧸ P.K).out) (kap_mem P x) c
  rw [mul_inv_cancel_left] at this
  exact this.symm

variable {P M} in
theorem cosK_endConvolution_eq_sum_cosets (Y Z : 𝒢 →₀ Module.End A M.X)
    (hZ : ∀ k (hk : k ∈ P.K), KerEq P M (endConvolution P M (Finsupp.single k (M.act ⟨k, P.le k hk⟩)) Z) Z)
    (S : Finset (𝒢 ⧸ P.K)) (hS : ∀ x ∈ Y.support, (QuotientGroup.mk x : 𝒢 ⧸ P.K) ∈ S) (c : 𝒢 ⧸ P.K) :
    cosetKernelSum P M (endConvolution P M Y Z) c = ∑ d ∈ S, cosetKernelSum P M Y d * tV P M Z d.out c := by
  rw [cosK_endConvolution_eq_sum_tV, show (∑ d ∈ S, cosetKernelSum P M Y d * tV P M Z d.out c) =
      ∑ d ∈ S, Y.sum fun x φ => cosetKernelSum P M (Finsupp.single x φ) d * tV P M Z d.out c from
    Finset.sum_congr rfl fun d _ => by rw [cosK_eq_sum P M Y, Finsupp.sum_mul]]
  unfold Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  beta_reduce
  rw [Finset.sum_eq_single (QuotientGroup.mk x : 𝒢 ⧸ P.K)]
  · rw [CosetKernelConvolution.kernelCosetSum_single, dif_pos (kap_mem P x), tV_eq_act_mul_tV_out Z hZ x c, mul_assoc]
  · intro d _ hd
    rw [CosetKernelConvolution.kernelCosetSum_single, dif_neg, zero_mul]
    intro h
    exact hd ((QuotientGroup.out_eq' d).symm.trans (QuotientGroup.eq.2 h).symm)
  · intro h; exact absurd (hS x hx) h

variable {P M} in
theorem kerEq_endConvolution_left {Y Y' : 𝒢 →₀ Module.End A M.X} (Z : 𝒢 →₀ Module.End A M.X)
    (hZ : ∀ k (hk : k ∈ P.K), KerEq P M (endConvolution P M (Finsupp.single k (M.act ⟨k, P.le k hk⟩)) Z) Z)
    (h : KerEq P M Y Y') : KerEq P M (endConvolution P M Y Z) (endConvolution P M Y' Z) := fun c => by
  rw [cosK_endConvolution_eq_sum_cosets Y Z hZ ((Y.support ∪ Y'.support).image QuotientGroup.mk)
      (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)) c,
    cosK_endConvolution_eq_sum_cosets Y' Z hZ ((Y.support ∪ Y'.support).image QuotientGroup.mk)
      (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx)) c]
  exact Finset.sum_congr rfl fun d _ => by rw [h d]

variable {P M} in
theorem isHk_endConvolution {Z Z' : 𝒢 →₀ Module.End A M.X} (h : IsCommutingHeckeKernel P M Z) (h' : IsCommutingHeckeKernel P M Z') : IsCommutingHeckeKernel P M (endConvolution P M Z Z') := by
  refine ⟨fun k hk c => ?_, fun a c => ?_⟩
  · rw [← endConvolution_assoc]; exact kerEq_endConvolution_left Z' h'.1 (h.1 k hk) c
  · rw [← endConvolution_assoc, endConvolution_assoc P M Z Z' (uOperatorKernel P M a), kerEq_endConvolution_left Z' h'.1 (h.2 a) c, endConvolution_assoc, kerEq_endConvolution_right P M Z (h'.2 a) c]
end
end KernelConvolutionAlgebra
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelFunctoriality
open Classicality KernelConvolutionAlgebra
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

theorem endAction_one (v : FX P F M) : fm F (1 : Module.End A M.X) v = v := by
  unfold fm; rw [show ModuleCat.ofHom (1 : Module.End A M.X) = 𝟙 (ModuleCat.of A M.X) from rfl, F.map_id]; rfl
theorem endAction_mul (φ ψ : Module.End A M.X) (v : FX P F M) : fm F (φ * ψ) v = fm F φ (fm F ψ v) := (functorMap_comp₂ F ψ φ v).symm
variable [F.Additive]
theorem endAction_zero (v : FX P F M) : fm F (0 : Module.End A M.X) v = 0 := by
  unfold fm; rw [show ModuleCat.ofHom (0 : Module.End A M.X) = 0 from rfl, F.map_zero]; rfl
theorem endAction_add (φ ψ : Module.End A M.X) (v : FX P F M) : fm F (φ + ψ) v = fm F φ v + fm F ψ v := by
  unfold fm; rw [show ModuleCat.ofHom (φ + ψ) = ModuleCat.ofHom φ + ModuleCat.ofHom ψ from rfl, F.map_add]; rfl

theorem kerF_single (x : 𝒢) (φ : Module.End A M.X) (f : 𝒢 → FX P F M) (g : 𝒢) :
    kernelConvolution P F M (Finsupp.single x φ) f g = fm F φ (f (g * x)) := by
  unfold kernelConvolution; exact Finsupp.sum_single_index (endAction_zero P F M _)
omit [F.Additive] in
theorem kerF_zero (f : 𝒢 → FX P F M) : kernelConvolution P F M 0 f = 0 := funext fun g => Finsupp.sum_zero_index
theorem kerF_add (Z Z' : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) :
    kernelConvolution P F M (Z + Z') f = kernelConvolution P F M Z f + kernelConvolution P F M Z' f :=
  funext fun g => Finsupp.sum_add_index' (fun _ => endAction_zero P F M _) (fun _ _ _ => endAction_add P F M _ _ _)
omit [F.Additive] in
theorem kerF_add_right (Z : 𝒢 →₀ Module.End A M.X) (f f' : 𝒢 → FX P F M) :
    kernelConvolution P F M Z (f + f') = kernelConvolution P F M Z f + kernelConvolution P F M Z f' :=
  funext fun g => by unfold kernelConvolution; rw [Pi.add_apply, ← Finsupp.sum_add]; exact Finsupp.sum_congr fun x _ => map_add _ _ _
omit [F.Additive] in
theorem kerF_apply_zero_fun (Z : 𝒢 →₀ Module.End A M.X) : kernelConvolution P F M Z 0 = 0 :=
  funext fun g => by simp [kernelConvolution]

theorem endConvolution_add_left (Z₁ Z₂ Z' : 𝒢 →₀ Module.End A M.X) : endConvolution P M (Z₁ + Z₂) Z' = endConvolution P M Z₁ Z' + endConvolution P M Z₂ Z' := by
  rw [endConvolution_eq, endConvolution_eq, endConvolution_eq, MonoidAlgebra.ofCoeff_add, add_mul]; rfl
theorem endConvolution_add_right (Z Z₁ Z₂ : 𝒢 →₀ Module.End A M.X) : endConvolution P M Z (Z₁ + Z₂) = endConvolution P M Z Z₁ + endConvolution P M Z Z₂ := by
  rw [endConvolution_eq, endConvolution_eq, endConvolution_eq, MonoidAlgebra.ofCoeff_add, mul_add]; rfl
theorem endConvolution_zero_left (Z' : 𝒢 →₀ Module.End A M.X) : endConvolution P M 0 Z' = 0 := Finsupp.sum_zero_index
theorem endConvolution_zero_right (Z : 𝒢 →₀ Module.End A M.X) : endConvolution P M Z 0 = 0 := by
  rw [endConvolution_eq, show (MonoidAlgebra.ofCoeff (0 : 𝒢 →₀ Module.End A M.X) : KernelMonoidAlgebra P M) = 0 from rfl, mul_zero]; rfl

theorem kerF_endConvolution₂ (Z Z' : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) :
    kernelConvolution P F M (endConvolution P M Z Z') f = kernelConvolution P F M Z (kernelConvolution P F M Z' f) := by
  induction Z using Finsupp.induction_linear with
  | zero => rw [endConvolution_zero_left, kerF_zero, kerF_zero]
  | add Z₁ Z₂ h₁ h₂ => rw [endConvolution_add_left, kerF_add, kerF_add, h₁, h₂]
  | single x φ =>
    induction Z' using Finsupp.induction_linear with
    | zero => rw [endConvolution_zero_right, kerF_zero, kerF_apply_zero_fun]
    | add Z₁ Z₂ h₁ h₂ => rw [endConvolution_add_right, kerF_add, kerF_add, h₁, h₂, kerF_add_right]
    | single y ψ =>
      rw [endConvolution_single]
      funext g
      rw [kerF_single, kerF_single, kerF_single, endAction_mul, mul_assoc]
end

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)
abbrev unitKernel : 𝒢 →₀ Module.End A M.X := Finsupp.single 1 1

theorem endConvolution_one_left (Z : 𝒢 →₀ Module.End A M.X) : endConvolution P M (unitKernel P M) Z = Z := by
  rw [endConvolution_eq, show (MonoidAlgebra.ofCoeff (unitKernel P M) : KernelMonoidAlgebra P M) = 1 by rw [MonoidAlgebra.one_def]; rfl, one_mul]
theorem endConvolution_one_right (Z : 𝒢 →₀ Module.End A M.X) : endConvolution P M Z (unitKernel P M) = Z := by
  rw [endConvolution_eq, show (MonoidAlgebra.ofCoeff (unitKernel P M) : KernelMonoidAlgebra P M) = 1 by rw [MonoidAlgebra.one_def]; rfl, mul_one]

theorem isHk_oneK : IsCommutingHeckeKernel P M (unitKernel P M) := by
  refine ⟨fun k hk c => ?_, fun a c => ?_⟩
  · rw [endConvolution_single]
    simp only [mul_one]
    rw [CosetKernelConvolution.kernelCosetSum_single, CosetKernelConvolution.kernelCosetSum_single]
    have iff : k⁻¹ * c.out ∈ P.K ↔ (1 : 𝒢)⁻¹ * c.out ∈ P.K := by
      rw [inv_one, one_mul, Subgroup.mul_mem_cancel_left _ (inv_mem hk)]
    by_cases h : (1 : 𝒢)⁻¹ * c.out ∈ P.K
    · rw [dif_pos (iff.2 h), dif_pos h, one_mul, ← map_mul]
      congr 1; apply Subtype.ext
      show k * (k⁻¹ * c.out) = 1⁻¹ * c.out
      group
    · rw [dif_neg (mt iff.1 h), dif_neg h]
  · rw [endConvolution_one_left, endConvolution_one_right]

def kernelListProduct {ι : Type} (K : ι → 𝒢 →₀ Module.End A M.X) : List ι → 𝒢 →₀ Module.End A M.X
  | [] => unitKernel P M
  | k :: l => endConvolution P M (K k) (kernelListProduct K l)

theorem isHk_kernelListProduct {ι : Type} (K : ι → 𝒢 →₀ Module.End A M.X) (h : ∀ k, IsCommutingHeckeKernel P M (K k)) :
    ∀ l, IsCommutingHeckeKernel P M (kernelListProduct P M K l)
  | [] => isHk_oneK P M
  | k :: l => isHk_endConvolution (h k) (isHk_kernelListProduct K h l)

variable (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive]
theorem kerF_unitKernel (f : 𝒢 → FX P F M) : kernelConvolution P F M (unitKernel P M) f = f := funext fun g => by
  rw [kerF_single, mul_one, endAction_one]

omit [F.Additive] in
theorem map_kerF_eq_kerF_mapRange {A' R' : Type} [CommRing A'] [CommRing R'] (F' : ModuleCat.{0} A' ⥤ Rep.{0} R' Γ) [F'.Additive]
    (M' : FiniteCoefficientModule A' P.Δ) (μ : Module.End A M.X →+ Module.End A' M'.X) (p : FX P F M →+ FX P F' M')
    (hp : ∀ φ v, p (fm F φ v) = fm F' (μ φ) (p v)) (Z : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) (g : 𝒢) :
    p (kernelConvolution P F M Z f g) = kernelConvolution P F' M' (Z.mapRange μ (map_zero μ)) (fun g => p (f g)) g := by
  unfold kernelConvolution
  rw [map_finsuppSum, Finsupp.sum_mapRange_index (h := fun x φ => fm F' φ ((fun g => p (f g)) (g * x)))
    (fun x => endAction_zero P F' M' _)]
  exact Finsupp.sum_congr fun x _ => hp _ _
end
end KernelFunctoriality
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelPolynomialAction
open Classicality KernelConvolutionAlgebra KernelFunctoriality

theorem decomp {ι S : Type} [CommRing S] (p : MvPolynomial ι S) : ∃ ls : List (S × List ι),
    p = (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨[(c, [])], by simp⟩
  | add p p' h h' =>
    obtain ⟨ls, rfl⟩ := h; obtain ⟨ls', rfl⟩ := h'
    exact ⟨ls ++ ls', by rw [List.map_append, List.sum_append]⟩
  | mul_X p k h =>
    obtain ⟨ls, rfl⟩ := h
    refine ⟨ls.map fun cl => (cl.1, k :: cl.2), ?_⟩
    rw [← List.sum_map_mul_right, List.map_map]
    congr 1
    refine List.map_congr_left fun cl _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.prod_cons]
    ring

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] (a : FiniteCoefficientModule A P.Δ)

abbrev toS (y : (indRep P F a).V) : IndS P F a := y

omit [F.Additive] in
theorem ind_C (r : R) (y : (indRep P F a).V) :
    (toS P F a ((MvPolynomial.C r : MvPolynomial σ R) • y)).1 = r • (toS P F a y).1 := by
  have h : toS P F a ((MvPolynomial.C r : MvPolynomial σ R) • y) = indA P F a (MvPolynomial.C r) (toS P F a y) := rfl
  rw [h, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
  rfl

theorem toS_sum_smul_eq_sum_smul_kerF {κ : Type} [Fintype κ] (τ : κ → R) (Zf : κ → 𝒢 →₀ Module.End A a.X)
    (β : κ → (indRep P F a ⟶ indRep P F a)) (hβ : ∀ j, IsKer P F a (Zf j) (β j)) (y : (indRep P F a).V) :
    (toS P F a ((∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R) • β j).hom y)).1 =
      ∑ j, τ j • kernelConvolution P F a (Zf j) (toS P F a y).1 := by
  have hs : ∀ (s : Finset κ) (f : κ → (indRep P F a ⟶ indRep P F a)), toS P F a ((∑ j ∈ s, f j).hom y) =
      ∑ j ∈ s, toS P F a ((f j).hom y) := fun s f => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl
  have h1 : toS P F a ((∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R) • β j).hom y) =
      ∑ j, toS P F a (((MvPolynomial.C (τ j) : MvPolynomial σ R) • β j).hom y) := hs _ _
  rw [h1, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (toS P F a ((MvPolynomial.C (τ j) : MvPolynomial σ R) • (β j).hom y)).1 = _
  rw [ind_C]
  exact congrArg _ (hβ j y)

theorem act_mono {ι S S₀ : Type} [CommRing S] [CommRing S₀] (c₀ : S₀ →+* S) (𝓜 : Rep.{0} (MvPolynomial ι S) Γ)
    (e : 𝓜.V ≃+ IndS P F a) (alg : S₀ →+* R)
    (Kz : ι → 𝒢 →₀ Module.End A a.X) (hcon : ∀ t x, e ((MvPolynomial.C (c₀ t) : MvPolynomial ι S) • x) = alg t • e x)
    (hvar : ∀ k x, (e ((MvPolynomial.X k : MvPolynomial ι S) • x)).1 = kernelConvolution P F a (Kz k) (e x).1) (c : S₀) (l : List ι) (x : 𝓜.V) :
    (e ((MvPolynomial.C (c₀ c) * (l.map MvPolynomial.X).prod) • x)).1 = alg c • kernelConvolution P F a (kernelListProduct P a Kz l) (e x).1 := by
  have key : ∀ (l : List ι) (x : 𝓜.V), (e ((l.map (MvPolynomial.X : ι → MvPolynomial ι S)).prod • x)).1 = kernelConvolution P F a (kernelListProduct P a Kz l) (e x).1 := by
    intro l
    induction l with
    | nil => intro x; rw [List.map_nil, List.prod_nil, one_smul]; exact (kerF_unitKernel P a F _).symm
    | cons k l ih =>
      intro x
      rw [List.map_cons, List.prod_cons, mul_smul, hvar, ih]
      exact (kerF_endConvolution₂ P F a _ _ _).symm
  rw [mul_smul, hcon, Submodule.coe_smul, key]

theorem act_poly {ι S S₀ : Type} [CommRing S] [CommRing S₀] (c₀ : S₀ →+* S) (𝓜 : Rep.{0} (MvPolynomial ι S) Γ)
    (e : 𝓜.V ≃+ IndS P F a) (alg : S₀ →+* R)
    (Kz : ι → 𝒢 →₀ Module.End A a.X) (hcon : ∀ t x, e ((MvPolynomial.C (c₀ t) : MvPolynomial ι S) • x) = alg t • e x)
    (hvar : ∀ k x, (e ((MvPolynomial.X k : MvPolynomial ι S) • x)).1 = kernelConvolution P F a (Kz k) (e x).1) (ls : List (S₀ × List ι)) (x : 𝓜.V) :
    (e ((ls.map fun cl => MvPolynomial.C (c₀ cl.1) * (cl.2.map MvPolynomial.X).prod).sum • x)).1 =
      (ls.map fun cl => alg cl.1 • kernelConvolution P F a (kernelListProduct P a Kz cl.2) (e x).1).sum := by
  induction ls with
  | nil => rw [List.map_nil, List.sum_nil, zero_smul, map_zero, List.map_nil, List.sum_nil]; rfl
  | cons cl ls ih =>
    rw [List.map_cons, List.sum_cons, add_smul, map_add, Submodule.coe_add, act_mono P F a c₀ 𝓜 e alg Kz hcon hvar, ih,
      List.map_cons, List.sum_cons]
end
end KernelPolynomialAction
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace BoundaryAnnihilation
open IntegralDuality Classicality
section
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]

def KillsRelativeCocycles (𝒮 : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) (φ : N.V → N.V) : Prop :=
  ∀ f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr N j, dCo _ _ N j f = 0 →
    ∃ g ∈ boundary₂ (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr N j, ∀ y, g.1 y = φ (f.1 y)

theorem B_cyC_eq_bdy (𝒜 ℬ : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) : NonnegCochainComplex.B (cyC 𝒜 ℬ N) j = boundary₂ 𝒜.fr ℬ.fr N j := by
  cases j <;> rfl

abbrev relativeToAbsoluteMor (𝒮 : InvariantDownwardFamily Γ Y) : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp InvariantDownwardFamily.all 𝒮 :=
  Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x

theorem relativeToAbsoluteMor_pull_val (𝒮 : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr N j) (y) :
    ((relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f).1 y = f.1 y := by
  show (if _ then _ else _) = _
  refine (if_pos ?_).trans ?_
  · exact trivial
  · rfl

theorem mapM_val (N : Rep.{0} T Γ) (β : N ⟶ N) (j : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr N j) (y) :
    ((Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := InvariantDownwardFamily.emp) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h).fr.pull β j f).1 y =
      β.hom (f.1 y) := by
  show (if _ then _ else _) = _
  refine (if_pos ?_).trans ?_
  · exact trivial
  · rfl

end

section
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]

theorem hm_quotient_mk {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (j : ℕ) (z : LinearMap.ker (C.d j)) :
    hm f j (Submodule.Quotient.mk z : ComplexCohomology C j) = (Submodule.Quotient.mk (f.cocycleMap₃ j z) : ComplexCohomology C' j) := rfl
theorem mk_zero {S : Type} [CommRing S] {C : NonnegCochainComplex S} {j : ℕ} (z : LinearMap.ker (C.d j)) :
    (Submodule.Quotient.mk z : ComplexCohomology C j) = 0 ↔ (z : C.X j) ∈ C.B j := Submodule.Quotient.mk_eq_zero _
theorem coe_zmap_apply {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (j : ℕ) (z : LinearMap.ker (C.d j)) :
    ((f.cocycleMap₃ j z : LinearMap.ker (C'.d j)) : C'.X j) = f.f j z := rfl

theorem kilC_of_coefEqv {Λ : Type} [CommRing Λ] {𝒮 : InvariantDownwardFamily Γ Y} {N : Rep.{0} T Γ} {N' : Rep.{0} Λ Γ} (E : CoefficientEquivalenceCochains.CoefEqv N N') {j : ℕ}
    {φ : N.V → N.V} {φ' : N'.V → N'.V} (hc : ∀ v, E.toEq (φ v) = φ' (E.toEq v)) (h : KillsRelativeCocycles 𝒮 N j φ) : KillsRelativeCocycles 𝒮 N' j φ' := by
  intro f hf
  have hf0 : dCo _ _ N j (CoefficientEquivalenceCochains.cochainTransport _ _ E.symm j f) = 0 := by rw [← CoefficientEquivalenceCochains.cochainTransport_dCo, hf, map_zero]
  obtain ⟨g, hg, hgv⟩ := h _ hf0
  refine ⟨CoefficientEquivalenceCochains.cochainTransport _ _ E j g, ?_, fun y => ?_⟩
  · apply CoefficientEquivalenceCochains.mem_bdy_of_cochT_mem_bdy E.symm; rwa [CoefficientEquivalenceCochains.cochainTransport_symm_apply]
  · rw [CoefficientEquivalenceCochains.cochainTransport_val, hgv, hc, CoefficientEquivalenceCochains.cochainTransport_val]
    exact congrArg φ' (E.toEq.apply_symm_apply _)

theorem killsInteriorClasses_of_kilC {𝒮 : InvariantDownwardFamily Γ Y} {N : Rep.{0} T Γ} {j : ℕ} (β : N ⟶ N) (h : KillsRelativeCocycles 𝒮 N j β.hom) : KillsInteriorClasses 𝒮 j β := by
  rintro x ⟨w, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective ((NonnegCochainComplex.B (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) 𝒮 N) j).submoduleOf
    (LinearMap.ker ((cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) 𝒮 N).d j))) w
  obtain ⟨g, hg, hgv⟩ := h z.1 (LinearMap.mem_ker.1 z.2)
  rw [hm_quotient_mk, hm_quotient_mk]
  refine (mk_zero _).2 ?_
  rw [B_cyC_eq_bdy]
  have e : g = (Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := InvariantDownwardFamily.emp) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h).fr.pull β j
      ((relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j z.1) :=
    (Subtype.ext (funext fun y => (mapM_val N β j _ y).trans ((congrArg β.hom (relativeToAbsoluteMor_pull_val 𝒮 N j z.1 y)).trans (hgv y).symm))).symm
  rw [e] at hg
  exact hg

theorem kilC_of_killsInteriorClasses {𝒮 : InvariantDownwardFamily Γ Y} {N : Rep.{0} T Γ} {j : ℕ} (β : N ⟶ N) (h : KillsInteriorClasses 𝒮 j β) : KillsRelativeCocycles 𝒮 N j β.hom := by
  intro f hf
  have h1 := h _ ⟨Submodule.Quotient.mk (⟨f, LinearMap.mem_ker.2 hf⟩ : LinearMap.ker ((cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) 𝒮 N).d j)), rfl⟩
  rw [hm_quotient_mk, hm_quotient_mk] at h1
  have h2 := (mk_zero _).1 h1
  rw [B_cyC_eq_bdy] at h2
  exact ⟨_, h2, fun y => (mapM_val N β j _ y).trans (congrArg β.hom (relativeToAbsoluteMor_pull_val 𝒮 N j f y))⟩

theorem smul_intH_eq_zero_of_kilC {𝒮 : InvariantDownwardFamily Γ Y} {N : Rep.{0} T Γ} {j : ℕ} (r : T) (h : KillsRelativeCocycles 𝒮 N j (r • ·)) : ∀ v ∈ interiorCohomology₂ 𝒮 N j, r • v = 0 := by
  rintro x ⟨w, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective ((NonnegCochainComplex.B (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) 𝒮 N) j).submoduleOf
    (LinearMap.ker ((cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) 𝒮 N).d j))) w
  obtain ⟨g, hg, hgv⟩ := h z.1 (LinearMap.mem_ker.1 z.2)
  refine ((hm _ j).map_smul r _).symm.trans ?_
  show hm _ j (Submodule.Quotient.mk (r • z)) = 0
  rw [hm_quotient_mk]
  refine (mk_zero _).2 ?_
  rw [B_cyC_eq_bdy]
  have e : g = (relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j (r • z.1) :=
    Subtype.ext (funext fun y => (hgv y).trans (relativeToAbsoluteMor_pull_val 𝒮 N j (r • z.1) y).symm)
  rw [e] at hg
  exact hg
end

section
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]

abbrev restrictionToDownsetMor (𝒮 : InvariantDownwardFamily Γ Y) : Mor 𝒮 InvariantDownwardFamily.emp (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp :=
  Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := InvariantDownwardFamily.emp) (𝒜' := 𝒮) (ℬ' := InvariantDownwardFamily.emp) (fun _ _ => trivial) fun _ _ h => h

theorem pull_mem_bdy_of_mem_bdy (𝒮 : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr N j)
    (hf : f ∈ boundary₂ _ _ N j) : (restrictionToDownsetMor 𝒮).fr.pull (𝟙 N) j f ∈ boundary₂ 𝒮.fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr N j := by
  cases j with
  | zero =>
    have h0 : f = 0 := hf
    rw [h0, map_zero]; exact (boundary₂ _ _ N 0).zero_mem
  | succ j =>
    obtain ⟨h, rfl⟩ := hf
    exact ⟨(restrictionToDownsetMor 𝒮).fr.pull (𝟙 N) j h, Mor.pull_d _ _ _ _⟩

theorem kilC_of_smul_interiorCohomology_eq_zero [Nonempty Y] (𝒮 : InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) (b : T)
    (h : ∀ y ∈ InteriorCohomology 𝒮 N j, b • y = 0) : KillsRelativeCocycles 𝒮 N j (b • ·) := by
  intro f hf
  have hf' : dCo _ _ N j ((relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f) = 0 :=
    (Mor.pull_d (relativeToAbsoluteMor 𝒮).fr (𝟙 N) j f).trans (by rw [hf, map_zero])
  obtain ⟨x, hx⟩ := (CocycleClassesInCohomology.cyc_cls _).1 hf'
  obtain ⟨c, hc⟩ := (IntegralDuality.cmp Γ Y T InvariantDownwardFamily.all InvariantDownwardFamily.all N inferInstance j).2 x
  induction c using groupCohomology_induction_on with
  | h z =>
  have h1 := CocycleClassesInCohomology.toBd_cls (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) N j z
  rw [hc] at h1
  have h2 := (CocycleClassesInCohomology.cls_eq_iff h1 hx).1 rfl
  have hI : groupCohomology.π N j z ∈ InteriorCohomology 𝒮 N j := by
    rw [pi_mem_interiorCohomology_iff_mem_bdy IntegralDuality.elem 𝒮 z]
    have e1 : (restrictionToDownsetMor 𝒮).fr.pull (𝟙 N) j (homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) N j (groupCohomology.iCocycles N j z) - (relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f) =
        homog 𝒮 N j (groupCohomology.iCocycles N j z) := Subtype.ext (funext fun y => by
      by_cases hy : 𝒮.fr.mem (Set.range y)
      · show (if _ then _ else _) = (if _ then _ else _)
        rw [if_pos hy, if_pos hy]
        show (homog InvariantDownwardFamily.all N j _).1 y - ((relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f).1 y = _
        rw [relativeToAbsoluteMor_pull_val, f.2.2 y (Or.inr hy), sub_zero, homog_val]
        exact if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem (Set.range y) from trivial)
      · show (if _ then _ else _) = (if _ then _ else _)
        rw [if_neg hy, if_neg hy])
    rw [← e1]
    exact pull_mem_bdy_of_mem_bdy 𝒮 N j _ h2
  have h3 := h _ hI
  have h4 := CocycleClassesInCohomology.toBd_cls (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) N j (b • z)
  rw [(groupCohomology.π N j).hom.map_smul, h3, map_zero] at h4
  have h5 := (CocycleClassesInCohomology.cls_eq_iff h4 (CocycleClassesInCohomology.cls_zero)).1 rfl
  rw [sub_zero, (groupCohomology.iCocycles N j).hom.map_smul, map_smul] at h5
  refine ⟨b • (relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f, ?_, fun y => ?_⟩
  · have := Submodule.sub_mem _ h5 (Submodule.smul_mem _ b h2)
    rwa [smul_sub, sub_sub_cancel] at this
  · show b • ((relativeToAbsoluteMor 𝒮).fr.pull (𝟙 N) j f).1 y = _
    rw [relativeToAbsoluteMor_pull_val]
end
end BoundaryAnnihilation
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace PointwiseInducedEquivalence
open Classicality KernelConvolutionAlgebra KernelFunctoriality KernelPolynomialAction
section
variable {A₁ R₁ A₂ R₂ Γ 𝒢 σ : Type} [CommRing A₁] [CommRing R₁] [CommRing A₂] [CommRing R₂] [Group Γ] [Group 𝒢]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (F₁ : ModuleCat.{0} A₁ ⥤ Rep.{0} R₁ Γ) (F₂ : ModuleCat.{0} A₂ ⥤ Rep.{0} R₂ Γ)
  (M₁ : FiniteCoefficientModule A₁ P.Δ) (M₂ : FiniteCoefficientModule A₂ P.Δ) (μ : Module.End A₁ M₁.X →+* Module.End A₂ M₂.X) (p : FX P F₁ M₁ ≃+ FX P F₂ M₂)

structure IntertwiningHypotheses : Prop where
  hfm : ∀ φ v, p (Classicality.fm F₁ φ v) = Classicality.fm F₂ (μ φ) (p v)
  act : ∀ δ, μ (M₁.act δ) = M₂.act δ
  rho : ∀ γ v, p ((F₁.obj (ModuleCat.of A₁ M₁.X)).ρ γ v) = (F₂.obj (ModuleCat.of A₂ M₂.X)).ρ γ (p v)

variable {P F₁ F₂ M₁ M₂ μ p}
theorem IntertwiningHypotheses.symm_fm_of_intertwining (h : IntertwiningHypotheses P F₁ F₂ M₁ M₂ μ p) (φ : Module.End A₁ M₁.X) (v : FX P F₂ M₂) :
    p.symm (Classicality.fm F₂ (μ φ) v) = Classicality.fm F₁ φ (p.symm v) :=
  p.injective (by rw [p.apply_symm_apply, h.hfm, p.apply_symm_apply])

def inducedModuleEquiv (h : IntertwiningHypotheses P F₁ F₂ M₁ M₂ μ p) : IndS P F₁ M₁ ≃+ IndS P F₂ M₂ where
  toFun f := ⟨fun g => p (f.1 g), fun k hk g => by
    show fm F₂ (M₂.act ⟨k, P.le k hk⟩) (p (f.1 (g * k))) = p (f.1 g)
    rw [← h.act, ← h.hfm, f.2 k hk g]⟩
  invFun f := ⟨fun g => p.symm (f.1 g), fun k hk g => by
    show fm F₁ (M₁.act ⟨k, P.le k hk⟩) (p.symm (f.1 (g * k))) = p.symm (f.1 g)
    rw [← h.symm_fm_of_intertwining, h.act, f.2 k hk g]⟩
  left_inv f := Subtype.ext (funext fun g => p.symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun g => p.apply_symm_apply _)
  map_add' f f' := Subtype.ext (funext fun g => map_add p _ _)

theorem inducedModuleEquiv_val (h : IntertwiningHypotheses P F₁ F₂ M₁ M₂ μ p) (f : IndS P F₁ M₁) (g : 𝒢) : (inducedModuleEquiv h f).1 g = p (f.1 g) := rfl

def inducedCoefEquiv (h : IntertwiningHypotheses P F₁ F₂ M₁ M₂ μ p) : IntegralDuality.CoefficientEquivalenceCochains.CoefEqv (indRep P F₁ M₁) (indRep P F₂ M₂) where
  toEq := inducedModuleEquiv h
  comm γ v := Subtype.ext (funext fun g => h.rho γ _)
end
end PointwiseInducedEquivalence
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelScalarExtension
open Classicality Classicality.InteriorCohomologyKernel KernelConvolutionAlgebra KernelFunctoriality KernelPolynomialAction PointwiseInducedEquivalence
section
variable {O B Γ 𝒢 σ : Type} [CommRing O] [CommRing B] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (f : O →+* B) (a : FiniteCoefficientModule B P.Δ)
theorem kernelRestrictScalars_kernelListProduct {ι : Type} (K : ι → 𝒢 →₀ Module.End B a.X) : ∀ l,
    RestrictedKernelMap.kernelRestrictScalars P f a (kernelListProduct P a K l) = kernelListProduct P (restrictScalarsModule₃ f a) (fun k => RestrictedKernelMap.kernelRestrictScalars P f a (K k)) l
  | [] => by
    show RestrictedKernelMap.kernelRestrictScalars P f a (Finsupp.single 1 1) = Finsupp.single 1 1
    rw [RestrictedKernelMap.kernelRestrictScalars_single, map_one]
  | k :: l => by
    show RestrictedKernelMap.kernelRestrictScalars P f a (endConvolution P a (K k) (kernelListProduct P a K l)) = endConvolution P (restrictScalarsModule₃ f a) _ (kernelListProduct P (restrictScalarsModule₃ f a) _ l)
    rw [RestrictedKernelMap.kernelRestrictScalars_endConvolution, kernelRestrictScalars_kernelListProduct K l]
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} [IsLocalRing (PS E 2)] {Z : TwistedFamilyData F} {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (D : ClassicalWeightData F) (n i : ℕ)
omit [IsLocalRing (PS E 2)] in
theorem kO_eq_kmO (K : EndValuedKernel D i) : kO D i K = RestrictedKernelMap.kernelRestrictScalars F.Pt (algebraMap (OE E) (PS E 2)) (D.V.q i) K := by
  unfold kO RestrictedKernelMap.kernelRestrictScalars; rfl
omit [IsLocalRing (PS E 2)] in
theorem kernelListProduct_kO_eq_restrictScalars (K : Option ℕ → EndValuedKernel D i) (l' : List (Option ℕ)) :
    kernelListProduct F.Pt (aO D i) (fun x => kO D i (K x)) l' =
      RestrictedKernelMap.kernelRestrictScalars F.Pt (algebraMap (OE E) (PS E 2)) (D.V.q i) (kernelListProduct F.Pt (D.V.q i) K l') := by
  rw [kernelRestrictScalars_kernelListProduct]
  congr 1
def pE (hΦ : Φ.Ok) : FX F.Pt (Φ.𝒳t.F n) (D.V.q i) ≃+ FX F.Pt (Z.Pkt.𝒟.F n) (aO D i) :=
  AddEquiv.ofBijective (Φ.et n (ModuleCat.of (PS E 2) (D.V.q i).X)) (hΦ.ext.2.1 n _)
theorem intertwiningHypotheses_ext (hΦ : Φ.Ok) : IntertwiningHypotheses F.Pt (Φ.𝒳t.F n) (Z.Pkt.𝒟.F n) (D.V.q i) (aO D i)
    (RestrictedKernelMap.endRestrictScalarsRingHom F.Pt (algebraMap (OE E) (PS E 2)) (D.V.q i)) (pE Φ D n i hΦ) where
  hfm φ v := hΦ.ext.1.nat n (ModuleCat.ofHom φ) v
  act δ := rfl
  rho γ v := hΦ.ext.1.act n _ γ v
theorem pE_inl_smul (hΦ : Φ.Ok) (r : F.𝒬t.WeylInvariantLevelRing F.I n) (v : FX F.Pt (Φ.𝒳t.F n) (D.V.q i)) :
    pE Φ D n i hΦ (TensorExtensionRing.inl (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) r • v) = r • pE Φ D n i hΦ v :=
  hΦ.ext.1.lin n _ r v
end
end KernelScalarExtension
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelMapDecomposition
open Classicality Classicality.InteriorCohomologyKernel KernelConvolutionAlgebra KernelFunctoriality KernelPolynomialAction PointwiseInducedEquivalence KernelScalarExtension

theorem map_decomp {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (d : S) (ls : List (S × List ι)) :
    MvPolynomial.map f (MvPolynomial.C d * (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum) =
      ((ls.map fun cl => (d * cl.1, cl.2)).map fun cl => MvPolynomial.C (f cl.1) * (cl.2.map MvPolynomial.X).prod).sum := by
  induction ls with
  | nil => simp
  | cons cl ls ih =>
    rw [List.map_cons, List.sum_cons, mul_add, map_add, ih, List.map_cons, List.map_cons, List.sum_cons, ← mul_assoc,
      map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, map_list_prod, List.map_map]
    congr 1
    simp only [map_mul]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun k _ => MvPolynomial.map_X f k)

theorem smul_bot {O B M : Type} [CommRing O] [CommRing B] [Algebra O B] [AddCommGroup M] [Module B M]
    (I : Ideal O) (J : Ideal B) (k : ℕ) (hIJ : I.map (algebraMap O B) ≤ J) (h : (J ^ k • ⊤ : Submodule B M) = ⊥) :
    ∀ r ∈ I ^ k, ∀ v : M, algebraMap O B r • v = 0 := by
  intro r hr v
  have h1 : algebraMap O B r ∈ J ^ k := by
    have := Ideal.mem_map_of_mem (algebraMap O B) hr
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hIJ k this
  have h2 : algebraMap O B r • v ∈ (J ^ k • ⊤ : Submodule B M) := Submodule.smul_mem_smul h1 Submodule.mem_top
  rw [h] at h2
  exact h2
end KernelMapDecomposition
end NearbyCycles
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelTwoSides
open Classicality KernelConvolutionAlgebra KernelFunctoriality KernelPolynomialAction PointwiseInducedEquivalence

theorem map_decomp {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (d : S) (ls : List (S × List ι)) :
    MvPolynomial.map f (MvPolynomial.C d * (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum) =
      ((ls.map fun cl => (d * cl.1, cl.2)).map fun cl => MvPolynomial.C (f cl.1) * (cl.2.map MvPolynomial.X).prod).sum := by
  induction ls with
  | nil => simp
  | cons cl ls ih =>
    rw [List.map_cons, List.sum_cons, mul_add, map_add, ih, List.map_cons, List.map_cons, List.sum_cons, ← mul_assoc,
      map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, map_list_prod, List.map_map]
    congr 1
    simp only [map_mul]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun k _ => MvPolynomial.map_X f k)

section
variable {A R Γ 𝒢 σ ι S Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [CommRing S] [MulAction Γ Y]
  (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive] (a : FiniteCoefficientModule A P.Δ)

theorem kernel_module_side [Nonempty Y] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (q : ℕ) (𝓜 : Rep.{0} (MvPolynomial ι S) Γ) (e : 𝓜.V ≃+ IndS P F a) (alg : S →+* R)
    (Kz : ι → 𝒢 →₀ Module.End A a.X)
    (hrho : ∀ γ x, e (𝓜.ρ γ x) = (show IndS P F a from (indRep P F a).ρ γ (e x)))
    (hcon : ∀ t x, e ((MvPolynomial.C t : MvPolynomial ι S) • x) = alg t • e x)
    (hvar : ∀ k x, (e ((MvPolynomial.X k : MvPolynomial ι S) • x)).1 = kernelConvolution P F a (Kz k) (e x).1)
    (ls : List (S × List ι)) (b : MvPolynomial ι S)
    (hls : b = (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum)
    (τ : Fin ls.length → R) (hτ : ∀ j, τ j = alg (ls.get j).1)
    (βC : Fin ls.length → (indRep P F a ⟶ indRep P F a)) (hβ : ∀ j, IsKer P F a (kernelListProduct P a Kz (ls.get j).2) (βC j))
    (hb : ∀ y ∈ IntegralDuality.InteriorCohomology 𝒮 𝓜 q, b • y = 0) :
    KillsInteriorClasses 𝒮 q (∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R) • βC j) := by
  have h1 := BoundaryAnnihilation.kilC_of_smul_interiorCohomology_eq_zero 𝒮 𝓜 q b hb
  have hc1 : ∀ x, e (b • x) = (∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R) • βC j).hom (e x) := by
    intro x
    apply Subtype.ext
    have h := act_poly P F a (RingHom.id _) 𝓜 e alg Kz hcon hvar ls x
    simp only [RingHom.id_apply] at h
    rw [← hls] at h
    refine h.trans ?_
    refine Eq.trans ?_ (toS_sum_smul_eq_sum_smul_kerF P F a _ _ βC hβ (e x)).symm
    simp only [hτ]
    exact (Fin.sum_univ_fun_getElem ls (fun cl => alg cl.1 • kernelConvolution P F a (kernelListProduct P a Kz cl.2) (e x).1)).symm
  exact BoundaryAnnihilation.killsInteriorClasses_of_kilC _ (BoundaryAnnihilation.kilC_of_coefEqv (N' := indRep P F a) ⟨e, hrho⟩ hc1 h1)
end

section
variable {A₁ R₁ A₂ R₂ Γ 𝒢 σ ι S Y : Type} [CommRing A₁] [CommRing R₁] [CommRing A₂] [CommRing R₂] [Group Γ] [Group 𝒢]
  [CommRing S] [MulAction Γ Y]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F₁ : ModuleCat.{0} A₁ ⥤ Rep.{0} R₁ Γ} {F₂ : ModuleCat.{0} A₂ ⥤ Rep.{0} R₂ Γ} [F₁.Additive] [F₂.Additive]
  {M₁ : FiniteCoefficientModule A₁ P.Δ} {M₂ : FiniteCoefficientModule A₂ P.Δ} {μ : Module.End A₁ M₁.X →+* Module.End A₂ M₂.X} {p : FX P F₁ M₁ ≃+ FX P F₂ M₂}

theorem kernel_list_combination_tW (h : IntertwiningHypotheses P F₁ F₂ M₁ M₂ μ p) (inl : R₂ →+* R₁) (hlin : ∀ r v, p (inl r • v) = r • p v) (tW : S →+* R₂)
    (tU : S →+* MvPolynomial σ R₁) (htU : ∀ t, tU t = MvPolynomial.C (inl (tW t)))
    (N : Rep.{0} (MvPolynomial ι (MvPolynomial σ R₁)) Γ) (ε : N.V ≃+ (indRep P F₁ M₁).V)
    (β : ι → (indRep P F₁ M₁ ⟶ indRep P F₁ M₁))
    (hrho : ∀ γ x, ε (N.ρ γ x) = (indRep P F₁ M₁).ρ γ (ε x))
    (hcon : ∀ (r : MvPolynomial σ R₁) x, ε ((MvPolynomial.C r : MvPolynomial ι (MvPolynomial σ R₁)) • x) = r • ε x)
    (hvar : ∀ k x, ε ((MvPolynomial.X k : MvPolynomial ι (MvPolynomial σ R₁)) • x) = (β k).hom (ε x))
    (K : ι → 𝒢 →₀ Module.End A₁ M₁.X) (hK : ∀ k, IsKer P F₁ M₁ (K k) (β k))
    (ls : List (S × List ι)) (c₀ : S) (τ : Fin ls.length → R₂) (hτ : ∀ j, τ j = tW (c₀ * (ls.get j).1))
    (Zf : Fin ls.length → 𝒢 →₀ Module.End A₂ M₂.X)
    (hZf : ∀ j, Zf j = (kernelListProduct P M₁ K (ls.get j).2).mapRange μ.toAddMonoidHom (map_zero _))
    (βD : Fin ls.length → (indRep P F₂ M₂ ⟶ indRep P F₂ M₂)) (hβD : ∀ j, IsKer P F₂ M₂ (Zf j) (βD j))
    (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (q : ℕ) (h4 : KillsInteriorClasses 𝒮 q (∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R₂) • βD j))
    (b : MvPolynomial ι S) (hls : b = (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum) :
    ∀ v ∈ interiorCohomology₂ 𝒮 N q, MvPolynomial.map tU (MvPolynomial.C c₀ * b) • v = 0 := by
  have h5 := BoundaryAnnihilation.kilC_of_killsInteriorClasses _ h4
  let EA : IntegralDuality.CoefficientEquivalenceCochains.CoefEqv N (indRep P F₁ M₁) := ⟨ε, hrho⟩
  let E1 : IntegralDuality.CoefficientEquivalenceCochains.CoefEqv N (indRep P F₂ M₂) :=
    ⟨ε.trans (inducedModuleEquiv h), fun γ w => (congrArg (inducedModuleEquiv h) (hrho γ w)).trans ((inducedCoefEquiv h).comm γ _)⟩
  have hcon2 : ∀ t x, toS P F₁ M₁ (ε ((MvPolynomial.C (tU t) : MvPolynomial ι _) • x)) =
      (inl.comp tW) t • toS P F₁ M₁ (ε x) := fun t x => Subtype.ext (by
    rw [hcon, htU]; exact ind_C P F₁ M₁ _ _)
  have hvar2 : ∀ k x, (toS P F₁ M₁ (ε ((MvPolynomial.X k : MvPolynomial ι _) • x))).1 =
      kernelConvolution P F₁ M₁ (K k) (toS P F₁ M₁ (ε x)).1 := fun k x => by
    rw [hvar]; exact hK k (ε x)
  have hact := act_poly P F₁ M₁ tU N ε (inl.comp tW) K hcon2 hvar2 (ls.map fun cl => (c₀ * cl.1, cl.2))
  rw [← map_decomp, ← hls] at hact
  have key : ∀ x, E1.toEq (MvPolynomial.map tU (MvPolynomial.C c₀ * b) • x) =
      (∑ j, (MvPolynomial.C (τ j) : MvPolynomial σ R₂) • βD j).hom (E1.toEq x) := by
    intro x
    apply Subtype.ext
    refine Eq.trans ?_ (toS_sum_smul_eq_sum_smul_kerF P F₂ M₂ τ Zf βD hβD (E1.toEq x)).symm
    funext g
    have h6 := congrArg p (congrFun (hact x) g)
    refine Eq.trans h6 ?_
    rw [List.map_map, ← Fin.sum_univ_fun_getElem, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hτ, hZf]
    refine (hlin _ _).trans ?_
    exact congrArg (tW (c₀ * (ls.get j).1) • ·) (map_kerF_eq_kerF_mapRange P M₁ F₁ F₂ M₂ μ.toAddMonoidHom p h.hfm _ _ g)
  refine BoundaryAnnihilation.smul_intH_eq_zero_of_kilC _ (BoundaryAnnihilation.kilC_of_coefEqv E1.symm (fun w => ?_) h5)
  apply E1.toEq.injective
  rw [key]
  exact (E1.toEq.apply_symm_apply _).trans (congrArg _ (E1.toEq.apply_symm_apply w).symm)
end
end KernelTwoSides
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace KernelIdealSides
open Classicality Classicality.InteriorCohomologyKernel KernelConvolutionAlgebra KernelFunctoriality KernelPolynomialAction PointwiseInducedEquivalence KernelScalarExtension
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} [IsLocalRing (PS E 2)] {Z : TwistedFamilyData F} {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (D : ClassicalWeightData F) (n i : ℕ)

theorem ideal_pow_smul_top_eq_bot_of_powerSeries (hΦ : Φ.Ok) (hI : (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥) :
    (Z.Pkt.𝒞.I ^ Z.Pkt.𝒞.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥ := by
  have hI' := KernelMapDecomposition.smul_bot Z.Pkt.𝒟.I Φ.𝒳t.I (Φ.𝒳t.κ n) hΦ.ext.1.le hI
  have eI : Z.Pkt.𝒞.I = Z.Pkt.𝒟.I := Z.Pkt.hE.I.symm.trans Z.Pkt.hD.I.symm
  have eκ : Z.Pkt.𝒞.κ = Φ.𝒳t.κ := by rw [hΦ.ext.1.kap, Z.Pkt.hD.κ, Z.Pkt.hE.κ]
  rw [eI, eκ, eq_bot_iff]
  intro x hx
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun a b ha hb => ?_)
  · exact (Submodule.mem_bot _).2 (hI' r hr m)
  · rw [Submodule.mem_bot] at ha hb ⊢
    rw [ha, hb, add_zero]

def zF (K : Option ℕ → EndValuedKernel D i) (l' : List (Option ℕ)) : F.Lc.G (2 * Rank.r) →₀ Module.End (OE E) (aO D i).X :=
  kernelListProduct F.Pt (aO D i) (fun x => kO D i (K x)) l'

omit [IsLocalRing (PS E 2)] in
theorem isHk_zF (K : Option ℕ → EndValuedKernel D i) (hK : ∀ x, IsCommutingHeckeKernel F.Pt (D.V.q i) (K x)) (l' : List (Option ℕ)) :
    IsCommutingHeckeKernel F.Pt (aO D i) (zF D i K l') :=
  isHk_kernelListProduct F.Pt (aO D i) _ (fun x => (kO_eq_kmO D i (K x)).symm ▸
    RestrictedKernelMap.isHk_kernelRestrictScalars F.Pt (algebraMap (OE E) (PS E 2)) (D.V.q i) (hK x)) l'

def Dec (b : PolynomialHeckeRing F n) (ls : List (F.𝒬t.T F.I n × List (Option ℕ))) : Prop :=
  (show MvPolynomial (Option ℕ) (F.𝒬t.T F.I n) from b) =
    (ls.map fun cl => MvPolynomial.C cl.1 * (cl.2.map MvPolynomial.X).prod).sum

omit [IsLocalRing (PS E 2)] in
theorem dec_ex (b : PolynomialHeckeRing F n) : ∃ ls, Dec n b ls := decomp _

omit [IsLocalRing (PS E 2)] in
theorem sideM (K : Option ℕ → EndValuedKernel D i) (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L)) (e) (hM : IsKernelLevelModule Z D n i K 𝓜 e) (b : PolynomialHeckeRing F n)
    (ls : List (F.𝒬t.T F.I n × List (Option ℕ))) (hls : Dec n b ls)
    (βC : Fin ls.length → (indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i) ⟶ indRep F.Pt (Z.Pkt.𝒞.F n) (aO D i)))
    (hβ : ∀ j, IsKer F.Pt (Z.Pkt.𝒞.F n) (aO D i) (zF D i K (ls.get j).2) (βC j))
    (hb : ∀ y ∈ IntegralDuality.InteriorCohomology (bdU L) 𝓜 (AutomorphicCohomology.middleDegree L), b • y = 0) :
    KillsInteriorClasses (bdU L) (AutomorphicCohomology.middleDegree L) (∑ j, (MvPolynomial.C (InvariantRing.val _ (NormFunctor.WQ q (2 * Rank.r)) (F.𝒬t.tW F.I n (ls.get j).1)) :
      MvPolynomial (IxU Rank.r) (F.𝒬t.R F.I n)) • βC j) := by
  haveI hne : Nonempty (UnitaryLines L) := ⟨Projectivization.mk L (Pi.single (Sum.inl ⟨0, Rank.pos⟩) 1) (by simp)⟩
  have := Z.Pkt.𝒞.add n
  exact KernelTwoSides.kernel_module_side F.Pt (Z.Pkt.𝒞.F n) (aO D i) (bdU L) (AutomorphicCohomology.middleDegree L) 𝓜 e (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n))
    (fun x => kO D i (K x)) hM.rho hM.con hM.var ls b hls _ (fun _ => rfl) βC hβ hb

theorem smul_eq_zero_of_mem_intH (hΦ : Φ.Ok) (K : Option ℕ → EndValuedKernel D i) (β)
    (𝒩' : RepTower (fun n => MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)))) (UUq L)) (ε)
    (hK : ∀ x, IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) (K x) (β x n i)) (hA : IsAdj (ClassicalModuleTower D Φ) β 𝒩' ε) (b : PolynomialHeckeRing F n)
    (ls : List (F.𝒬t.T F.I n × List (Option ℕ))) (hls : Dec n b ls) (c₀ : F.𝒬t.T F.I n)
    (τ : Fin ls.length → F.𝒬t.WeylInvariantLevelRing F.I n) (hτ : ∀ j, τ j = F.𝒬t.tW F.I n (c₀ * (ls.get j).1))
    (βD : Fin ls.length → (indRep F.Pt (Z.Pkt.𝒟.F n) (aO D i) ⟶ indRep F.Pt (Z.Pkt.𝒟.F n) (aO D i)))
    (hβ : ∀ j, IsKer F.Pt (Z.Pkt.𝒟.F n) (aO D i) (zF D i K (ls.get j).2) (βD j))
    (h4 : KillsInteriorClasses (bdU L) (AutomorphicCohomology.middleDegree L) (∑ j, (MvPolynomial.C (τ j) : MvPolynomial (IxU Rank.r) (F.𝒬t.WeylInvariantLevelRing F.I n)) • βD j)) :
    ∀ v ∈ interiorCohomology₂ (bdU L) (𝒩'.N n i) (AutomorphicCohomology.middleDegree L), PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n c₀ * b) • v = 0 := by
  have := Z.Pkt.𝒟.add n
  have := Φ.𝒳t.add n
  exact KernelTwoSides.kernel_list_combination_tW (intertwiningHypotheses_ext Φ D n i hΦ) (TensorExtensionRing.inl (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)) (pE_inl_smul Φ D n i hΦ) (F.𝒬t.tW F.I n)
    (F.tU n) (fun _ => rfl) (𝒩'.N n i) (ε n i) (fun x => β x n i) (hA.rho n i) (hA.con n i) (hA.var n i) K hK ls c₀ τ hτ
    (fun j => zF D i K (ls.get j).2) (fun j => kernelListProduct_kO_eq_restrictScalars D i K _) βD hβ (bdU L) (AutomorphicCohomology.middleDegree L) h4 b hls
end KernelIdealSides
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
open NearbyCycles.KernelIdealSides

theorem interiorClassKillingTransfer_holds : InteriorClassKillingTransfer := by
  intro hKL hIS _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢' h𝒢 o Φ D n i K 𝓜 e β 𝒩' ε g hΦ hM hK hC hA hI hKil b hb
  have := Z.Pkt.𝒞.add n
  have := Z.Pkt.𝒟.add n
  have hd := dec_ex n b
  obtain ⟨ls, hls⟩ := hd
  have hZf : ∀ j : Fin ls.length, IsCommutingHeckeKernel F.Pt (aO D i) (zF D i K (ls.get j).2) := fun j => isHk_zF D i K (fun x => (hK x).1) _
  have hC' := fun j => (hKL _ _ _ _ _ F.Pt (Z.Pkt.𝒞.F n) (aO D i)).1 _ (hZf j)
  have hD' := fun j => (hKL _ _ _ _ _ F.Pt (Z.Pkt.𝒟.F n) (aO D i)).1 _ (hZf j)
  have hβC := fun j => Classical.choose_spec (hC' j)
  have hβD := fun j => Classical.choose_spec (hD' j)
  have h3 := sideM D n i K 𝓜 e hM b ls hls _ hβC hb
  have h4 := hIS _ _ _ _ _ _ _ _ U _ Z.Pkt.𝒞 Z.Pkt.ℰ Z.Pkt.𝒟 _ _ _ Z.Pkt.s Z.Pkt.i F.Pt (bdU L) n (AutomorphicCohomology.middleDegree L)
    (F.𝒬t.tW F.I n g) (aO D i) (fun j => F.𝒬t.tW F.I n (ls.get j).1) (fun j => zF D i K (ls.get j).2) _ _ Z.Pkt.hE Z.Pkt.hD
    (ideal_pow_smul_top_eq_bot_of_powerSeries Φ D n i hΦ hI) hKil (fun j => ⟨hZf j, hβC j, hβD j⟩) h3
  refine smul_eq_zero_of_mem_intH Φ D n i hΦ K β 𝒩' ε (fun x => (hK x).2) hA b ls hls _ _ (fun j => ?_) _ hβD h4
  simp only [map_mul, map_pow, map_natCast]
end InteriorCohomologyKernel
end Classicality
end
end
