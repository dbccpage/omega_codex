import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Determinant
import Gln.Reciprocity.RegularWeight.Families.Classicality.UnipotentSubgroups
section

namespace PhiModuleTheory.MonomialModuleExistenceStatements
open Classicality

def DecUniq : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (N : ℕ) (δ : L.G N) (y ya yb : L.Var N → O) (ua ub : L.Emb → Fin N → Oˣ),
  Function.Injective (algebraMap O E) → LocalDataAtPrime.Dec δ y ya ua → LocalDataAtPrime.Dec δ y yb ub → ya = yb ∧ ua = ub

def Red : Prop := T.PtsId → T.ModEx

end PhiModuleTheory.MonomialModuleExistenceStatements
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LeviHomCells
section
variable {Γ 𝒢 𝔓 σ σ' : Type} [Group Γ] [Group 𝒢] [Group 𝔓]

def levHom (P : Classicality.HeckeMonoidDatum Γ 𝒢 σ) (Q : Classicality.HeckeMonoidDatum Γ 𝔓 σ') (j : 𝔓 →* 𝒢) (w : 𝒢)
    (h : ∀ x, x ∈ Q.K ↔ w⁻¹ * j x * w ∈ P.K) : Q.bare.Δ →* P.bare.Δ where
  toFun δ := ⟨w⁻¹ * j δ * w, (h δ).1 δ.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

theorem levHom_val (P : Classicality.HeckeMonoidDatum Γ 𝒢 σ) (Q : Classicality.HeckeMonoidDatum Γ 𝔓 σ') (j : 𝔓 →* 𝒢) (w : 𝒢)
    (h : ∀ x, x ∈ Q.K ↔ w⁻¹ * j x * w ∈ P.K) (δ : Q.bare.Δ) :
    (levHom P Q j w h δ : 𝒢) = w⁻¹ * j δ * w := rfl

theorem cells_bare {P : Classicality.HeckeMonoidDatum Γ 𝒢 σ} {j : 𝔓 →* 𝒢} {r : ℕ} {ℓ : 𝒢 → Fin r} {w : Fin r → 𝒢}
    {Q : Fin r → Classicality.HeckeMonoidDatum Γ 𝔓 σ} {φ : ∀ c, (Q c).Δ →* P.Δ} (H : Classicality.Cells P j ℓ w Q φ) :
    Classicality.Cells P.bare j ℓ w (fun c => (Q c).bare) (fun c => levHom P (Q c) j (w c) (H.lev c)) where
  inj := H.inj
  iot := H.iot
  cell := H.cell
  down g x hx := H.down g x (P.le x hx)
  conj c δ := rfl
  lev := H.lev
  tt c a := a.elim
  stay c a := a.elim
end
end PhiModuleTheory.LeviHomCells
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem iwahoriLevelBoundsOfInputs_holds : T.IwahoriLevelBoundsOfInputs := by
  intro hC hU p _ B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V Y Y' _ _ _ _ _ _ _ _ _ _ _ _ π s Pt PG ϖ deg deg' C 𝔞 𝔟 a₀ r ρ d U R _
    𝒳 𝒜' ℬ' 𝒜 ℬ D hp hI hF M hM
  have key : ∀ c, FinAll (𝒳.inf π) (d.Q c) 𝒜' ℬ' (D + ρ) := fun c =>
    hU p B Γ Γ' 𝔓 𝒢 σ σt Y Y' U R 𝒳 π s (d.Q c) PG d.pr d.sc ρ (d.y c) (d.Ad c) 𝒜' ℬ' 𝒜 ℬ D (d.un c) hI hF hp
  have H := hC B Γ 𝒢t PEmpty Y' U R (𝒳.inf π) Pt.bare 𝒜' ℬ' 𝔓 d.j r d.ℓ d.w (fun c => (d.Q c).bare)
    (fun c => PhiModuleTheory.LeviHomCells.levHom Pt (d.Q c) d.j (d.w c) (d.cells.lev c)) M (PhiModuleTheory.LeviHomCells.cells_bare d.cells)
  have hc : ∀ c, _ := fun c => key c (resP (PhiModuleTheory.LeviHomCells.levHom Pt (d.Q c) d.j (d.w c) (d.cells.lev c)) M) hM
  exact ⟨(H fun c => (hc c).1).1, (H fun c => (hc c).1).2.1 (D + ρ) fun c => (hc c).2⟩
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.LowerSetSubquotientModule
open Classicality
section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}

def lowS (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (L : Set Mo) : Prop := ∀ δ j l, 𝔞.a δ j l ≠ 0 → l ∈ L → j ∈ L

def vanishesOutside (L : Set Mo) (ν : Mo → B) : Prop := ∀ j, j ∉ L → ν j = 0

structure CoordinateModuleHypotheses (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (M : ProfiniteCoefficientModule B Δ) (E : M.X ≃ₗ[B] (Mo → B)) : Prop where
  fil : ∀ i μ, μ ∈ M.F i ↔ ∀ j, E μ j ∈ maximalIdeal B ^ ((i - deg j) / C)
  app : ∀ δ μ j (r : ℕ) (T : Finset Mo), (∀ l, deg l ≤ deg j + C * r → l ∈ T) →
    f ϖ ^ r ∣ E (M.act δ μ) j - ∑ l ∈ T, f (𝔞.a δ j l) * E μ l
  zer : ∀ x : B, (∀ r : ℕ, f ϖ ^ r ∣ x) → x = 0

def aMat (M : ProfiniteCoefficientModule B Δ) (E : M.X ≃ₗ[B] (Mo → B)) (δ : Δ) : Module.End B (Mo → B) :=
  E.toLinearMap ∘ₗ M.act δ ∘ₗ E.symm.toLinearMap

theorem aMat_apply (M : ProfiniteCoefficientModule B Δ) (E : M.X ≃ₗ[B] (Mo → B)) (δ : Δ) (ν : Mo → B) :
    aMat M E δ ν = E (M.act δ (E.symm ν)) := rfl

def extendByZeroOffSet (S : Set Mo) : (S → B) →ₗ[B] (Mo → B) where
  toFun μ j := if h : j ∈ S then μ ⟨j, h⟩ else 0
  map_add' μ ν := funext fun j => by by_cases h : j ∈ S <;> simp [h]
  map_smul' b μ := funext fun j => by by_cases h : j ∈ S <;> simp [h]

def resT (S : Set Mo) : (Mo → B) →ₗ[B] (S → B) := LinearMap.funLeft B B Subtype.val

theorem extendByZeroOffSet_of_mem {S : Set Mo} (μ : S → B) {j : Mo} (h : j ∈ S) : extendByZeroOffSet S μ j = μ ⟨j, h⟩ := dif_pos h
theorem extendByZeroOffSet_of_not_mem {S : Set Mo} (μ : S → B) {j : Mo} (h : j ∉ S) : extendByZeroOffSet S μ j = 0 := dif_neg h
theorem resT_apply {S : Set Mo} (ν : Mo → B) (s : S) : resT S ν s = ν s.1 := rfl
theorem restrict_extendByZeroOffSet {S : Set Mo} (μ : S → B) : resT S (extendByZeroOffSet S μ) = μ := funext fun s => extendByZeroOffSet_of_mem μ s.2

end

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem aMat_one : aMat M E 1 = 1 := LinearMap.ext fun ν => by simp [aMat]
theorem aMat_mul (δ δ' : Δ) : aMat M E (δ * δ') = aMat M E δ * aMat M E δ' :=
  LinearMap.ext fun ν => by simp [aMat, map_mul]

theorem van_aMat (h : CoordinateModuleHypotheses 𝔞 f M E) {L : Set Mo} (hL : lowS 𝔞 L) {ν : Mo → B} (hν : vanishesOutside L ν) (δ : Δ) :
    vanishesOutside L (aMat M E δ ν) := by
  intro j hj
  apply h.zer
  intro r
  have h1 := h.app δ (E.symm ν) j r (𝔞.fin (deg j + C * r)).toFinset (fun l hl => by simpa using hl)
  have h2 : ∑ l ∈ (𝔞.fin (deg j + C * r)).toFinset, f (𝔞.a δ j l) * E (E.symm ν) l = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases ha : 𝔞.a δ j l = 0
    · simp [ha]
    · rw [LinearEquiv.apply_symm_apply, hν l (fun hl => hj (hL δ j l ha hl)), mul_zero]
  rw [h2, sub_zero] at h1
  exact h1

theorem resT_van {L L' : Set Mo} {ν : Mo → B} (hν : vanishesOutside L ν) : resT (L' \ L) ν = 0 :=
  funext fun s => hν s.1 s.2.2

theorem vanishesOutside_extendByZeroOffSet {L L' : Set Mo} (μ : ↥(L' \ L) → B) : vanishesOutside L' (extendByZeroOffSet (L' \ L) μ) :=
  fun _ hj => extendByZeroOffSet_of_not_mem μ (fun h => hj h.1)

def subquotientAction (M : ProfiniteCoefficientModule B Δ) (E : M.X ≃ₗ[B] (Mo → B)) (L L' : Set Mo) (δ : Δ) : Module.End B (↥(L' \ L) → B) :=
  resT (L' \ L) ∘ₗ aMat M E δ ∘ₗ extendByZeroOffSet (L' \ L)

theorem subquotientAction_apply (L L' : Set Mo) (δ : Δ) (μ : ↥(L' \ L) → B) :
    subquotientAction M E L L' δ μ = resT (L' \ L) (aMat M E δ (extendByZeroOffSet (L' \ L) μ)) := rfl

theorem key_res (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) {ν : Mo → B} (hν : vanishesOutside L' ν) (δ : Δ) :
    resT (L' \ L) (aMat M E δ ν) = subquotientAction M E L L' δ (resT (L' \ L) ν) := by
  have hd : vanishesOutside L (ν - extendByZeroOffSet (L' \ L) (resT (L' \ L) ν)) := by
    intro j hj
    by_cases h' : j ∈ L'
    · have hm : j ∈ L' \ L := ⟨h', hj⟩
      simp [extendByZeroOffSet_of_mem _ hm, resT_apply]
    · simp [hν j h', extendByZeroOffSet_of_not_mem _ (fun hm : j ∈ L' \ L => h' hm.1)]
  have h0 := resT_van (L' := L') (van_aMat h hL hd δ)
  rw [map_sub, map_sub] at h0
  rw [subquotientAction_apply]
  exact sub_eq_zero.1 h0

end

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

def filT (B : Type) [CommRing B] [IsLocalRing B] (deg : Mo → ℕ) (C : ℕ) (T : Set Mo) (i : ℕ) : Submodule B (T → B) :=
  Submodule.pi Set.univ fun t : T => maximalIdeal B ^ ((i - deg t.1) / C)

theorem mem_degreeFiltration_iff {T : Set Mo} {i : ℕ} {μ : T → B} :
    μ ∈ filT B deg C T i ↔ ∀ t : T, μ t ∈ maximalIdeal B ^ ((i - deg t.1) / C) := by
  simp [filT, Submodule.mem_pi]

theorem symm_mem_filtration_iff (h : CoordinateModuleHypotheses 𝔞 f M E) (i : ℕ) (ν : Mo → B) :
    E.symm ν ∈ M.F i ↔ ∀ j, ν j ∈ maximalIdeal B ^ ((i - deg j) / C) := by
  rw [h.fil]; simp

theorem extendByZeroOffSet_mem_maximalIdeal_pow {T : Set Mo} {i : ℕ} {μ : T → B} (hμ : μ ∈ filT B deg C T i) (j : Mo) :
    extendByZeroOffSet T μ j ∈ maximalIdeal B ^ ((i - deg j) / C) := by
  by_cases hj : j ∈ T
  · rw [extendByZeroOffSet_of_mem _ hj]; exact mem_degreeFiltration_iff.1 hμ ⟨j, hj⟩
  · rw [extendByZeroOffSet_of_not_mem _ hj]; exact zero_mem _

theorem degreeFiltration_antitone (T : Set Mo) : Antitone (filT B deg C T) := fun _ _ hii' _ hμ =>
  mem_degreeFiltration_iff.2 fun t => Ideal.pow_le_pow_right (Nat.div_le_div_right (Nat.sub_le_sub_right hii' _)) (mem_degreeFiltration_iff.1 hμ t)

theorem subquotientAction_one (L L' : Set Mo) : subquotientAction M E L L' 1 = 1 :=
  LinearMap.ext fun μ => by rw [subquotientAction_apply, aMat_one]; exact restrict_extendByZeroOffSet μ

theorem subquotientAction_mul (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (δ δ' : Δ) :
    subquotientAction M E L L' (δ * δ') = subquotientAction M E L L' δ * subquotientAction M E L L' δ' :=
  LinearMap.ext fun μ => by
    rw [subquotientAction_apply, aMat_mul, Module.End.mul_apply, key_res h hL (van_aMat h hL' (vanishesOutside_extendByZeroOffSet μ) δ') δ]; rfl

theorem subquotientAction_stab (h : CoordinateModuleHypotheses 𝔞 f M E) (L L' : Set Mo) (i : ℕ) (δ : Δ) (μ : ↥(L' \ L) → B)
    (hμ : μ ∈ filT B deg C (L' \ L) i) : subquotientAction M E L L' δ μ ∈ filT B deg C (L' \ L) i :=
  mem_degreeFiltration_iff.2 fun t => (h.fil i _).1 (M.stab i δ _ ((symm_mem_filtration_iff h i _).2 (extendByZeroOffSet_mem_maximalIdeal_pow hμ))) t.1

theorem finite_quotient_degreeFiltration (h : CoordinateModuleHypotheses 𝔞 f M E) (T : Set Mo) (i : ℕ) : Finite ((T → B) ⧸ filT B deg C T i) := by
  have := M.fin i
  have hle : filT B deg C T i ≤ (M.F i).comap (E.symm.toLinearMap ∘ₗ extendByZeroOffSet T) :=
    fun μ hμ => (symm_mem_filtration_iff h i _).2 (extendByZeroOffSet_mem_maximalIdeal_pow hμ)
  refine Finite.of_injective (Submodule.mapQ _ _ _ hle) fun a b hab => ?_
  induction a using Submodule.Quotient.induction_on with
  | H x =>
  induction b using Submodule.Quotient.induction_on with
  | H y =>
  rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hab
  rw [Submodule.Quotient.eq]
  rw [← map_sub, LinearMap.comp_apply, LinearEquiv.coe_coe, symm_mem_filtration_iff h] at hab
  refine mem_degreeFiltration_iff.2 fun t => ?_
  have := hab t.1
  rwa [extendByZeroOffSet_of_mem _ t.2] at this

def subquotientModule (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') : ProfiniteCoefficientModule B Δ where
  X := ↥(L' \ L) → B
  act := { toFun := subquotientAction M E L L', map_one' := subquotientAction_one L L', map_mul' := subquotientAction_mul h hL hL' }
  F := filT B deg C (L' \ L)
  anti := degreeFiltration_antitone _
  stab i δ μ hμ := subquotientAction_stab h L L' i δ μ hμ
  fin i := finite_quotient_degreeFiltration h _ i

theorem subquotientModule_act (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (δ : Δ) (μ : ↥(L' \ L) → B) :
    (subquotientModule h hL hL').act δ μ = resT (L' \ L) (aMat M E δ (extendByZeroOffSet (L' \ L) μ)) := rfl

end
end PhiModuleTheory.LowerSetSubquotientModule
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.LowerSetSubquotientModule
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.SubquotientExactSequence
open Classicality
section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem extendByZeroOffSet_restrict {S : Set Mo} {ν : Mo → B} (hν : ∀ j, j ∉ S → ν j = 0) : extendByZeroOffSet S (resT S ν) = ν :=
  funext fun j => by
    by_cases hj : j ∈ S
    · rw [extendByZeroOffSet_of_mem _ hj]; rfl
    · rw [extendByZeroOffSet_of_not_mem _ hj, hν j hj]

theorem van_diff {L L' : Set Mo} {ν : Mo → B} (hν : vanishesOutside L' ν) :
    vanishesOutside L (ν - extendByZeroOffSet (L' \ L) (resT (L' \ L) ν)) := by
  intro j hj
  by_cases h' : j ∈ L'
  · have hm : j ∈ L' \ L := ⟨h', hj⟩
    simp [extendByZeroOffSet_of_mem _ hm, resT_apply]
  · simp [hν j h', extendByZeroOffSet_of_not_mem _ (fun hm : j ∈ L' \ L => h' hm.1)]

theorem vanishesOutside_mono {L L₁ : Set Mo} (h : L ⊆ L₁) {ν : Mo → B} (hν : vanishesOutside L ν) : vanishesOutside L₁ ν :=
  fun j hj => hν j (fun hl => hj (h hl))

theorem res_cut {L L₁ L₂ : Set Mo} {ν : Mo → B} (hν : vanishesOutside L₁ ν) :
    resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) (resT (L₁ \ L) ν)) = resT (L₂ \ L) ν := by
  have h0 := resT_van (L' := L₂) (van_diff (L := L) hν)
  rw [map_sub] at h0
  exact (sub_eq_zero.1 h0).symm

theorem restrict_mem_degreeFiltration {S : Set Mo} {i : ℕ} {ν : Mo → B} (hν : ∀ j, ν j ∈ maximalIdeal B ^ ((i - deg j) / C)) :
    resT S ν ∈ filT B deg C S i := mem_degreeFiltration_iff.2 fun t => hν t.1

def boundedDegreeFinset (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (S : Set Mo) (d : ℕ) : Finset S :=
  ((𝔞.fin d).preimage Subtype.val_injective.injOn).toFinset

theorem mem_boundedDegreeFinset {S : Set Mo} {d : ℕ} {l : S} (hl : deg l.1 ≤ d) : l ∈ boundedDegreeFinset 𝔞 S d := by
  simp [boundedDegreeFinset, hl]

theorem subquotientModule_act_sub_sum_mem (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (δ : Δ) (μ : ↥(L' \ L) → B)
    (s : ↥(L' \ L)) (r : ℕ) (T : Finset ↥(L' \ L)) (hT : ∀ l : ↥(L' \ L), deg l.1 ≤ deg s.1 + C * r → l ∈ T) :
    f ϖ ^ r ∣ (subquotientModule h hL hL').act δ μ s - ∑ l ∈ T, f (𝔞.a δ s.1 l.1) * μ l := by
  let T' : Finset Mo := T.map (Function.Embedding.subtype _) ∪ (𝔞.fin (deg s.1 + C * r)).toFinset
  have h1 := h.app δ (E.symm (extendByZeroOffSet _ μ)) s.1 r T' (fun l hl => Finset.mem_union_right _ (by simpa using hl))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : ∑ l ∈ T', f (𝔞.a δ s.1 l) * extendByZeroOffSet _ μ l = ∑ l ∈ T, f (𝔞.a δ s.1 l.1) * μ l := by
    rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_map]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Function.Embedding.coe_subtype, extendByZeroOffSet_of_mem _ l.2]
    · intro l hl hl'
      by_cases hm : l ∈ L' \ L
      · exfalso
        rcases Finset.mem_union.1 hl with h3 | h3
        · exact hl' h3
        · have h4 : (⟨l, hm⟩ : ↥(L' \ L)) ∈ T := hT _ (by simpa using h3)
          exact hl' (Finset.mem_map.2 ⟨_, h4, rfl⟩)
      · rw [extendByZeroOffSet_of_not_mem _ hm, mul_zero]
  rw [h2] at h1
  exact h1

theorem eq_of_dvd (h : CoordinateModuleHypotheses 𝔞 f M E) {x y : B} (hxy : ∀ r : ℕ, f ϖ ^ r ∣ x - y) : x = y :=
  sub_eq_zero.1 (h.zer _ hxy)

end

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem filteredShortExact_of_three_lowerSets (h : CoordinateModuleHypotheses 𝔞 f M E) {L L₁ L₂ : Set Mo} (hL : lowS 𝔞 L) (hL₁ : lowS 𝔞 L₁) (hL₂ : lowS 𝔞 L₂)
    (h01 : L ⊆ L₁) (h12 : L₁ ⊆ L₂) : FilteredShortExact (subquotientModule h hL hL₁) (subquotientModule h hL hL₂) (subquotientModule h hL₁ hL₂) := by
  have s12 : L₁ \ L ⊆ L₂ \ L := Set.sdiff_subset_sdiff_left h12
  have s23 : L₂ \ L₁ ⊆ L₂ \ L := Set.sdiff_subset_sdiff_right h01
  have hfe : ∀ μ : ↥(L₁ \ L) → B, extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) μ)) = extendByZeroOffSet (L₁ \ L) μ :=
    fun μ => extendByZeroOffSet_restrict fun j hj => extendByZeroOffSet_of_not_mem μ (fun hm => hj (s12 hm))
  refine ⟨resT (L₂ \ L) ∘ₗ extendByZeroOffSet (L₁ \ L), resT (L₂ \ L₁) ∘ₗ extendByZeroOffSet (L₂ \ L), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ (μ : ↥(L₁ \ L) → B)
    change resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) (resT (L₁ \ L) (aMat M E δ (extendByZeroOffSet (L₁ \ L) μ)))) =
      resT (L₂ \ L) (aMat M E δ (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) μ))))
    rw [hfe, res_cut (van_aMat h hL₁ (vanishesOutside_extendByZeroOffSet μ) δ)]
  · intro δ (μ : ↥(L₂ \ L) → B)
    change resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (aMat M E δ (extendByZeroOffSet (L₂ \ L) μ)))) =
      resT (L₂ \ L₁) (aMat M E δ (extendByZeroOffSet (L₂ \ L₁) (resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) μ))))
    have hv : vanishesOutside L₂ (extendByZeroOffSet (L₂ \ L) μ) := vanishesOutside_extendByZeroOffSet μ
    rw [show resT (L₂ \ L₁) (aMat M E δ (extendByZeroOffSet (L₂ \ L₁) (resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) μ)))) =
      resT (L₂ \ L₁) (aMat M E δ (extendByZeroOffSet (L₂ \ L) μ)) from (key_res h hL₁ hv δ).symm]
    have h0 := resT_van (L' := L₂) (vanishesOutside_mono h01 (van_diff (L := L) (van_aMat h hL₂ hv δ)))
    rw [map_sub] at h0
    exact (sub_eq_zero.1 h0).symm
  · intro (μ : ↥(L₁ \ L) → B) (μ' : ↥(L₁ \ L) → B) hμ
    have := congrArg (fun y => resT (L₁ \ L) (extendByZeroOffSet (L₂ \ L) y)) hμ
    change resT (L₁ \ L) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) μ))) =
      resT (L₁ \ L) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) μ'))) at this
    rwa [hfe, hfe, restrict_extendByZeroOffSet, restrict_extendByZeroOffSet] at this
  · intro (ν : ↥(L₂ \ L₁) → B)
    refine ⟨resT (L₂ \ L) (extendByZeroOffSet (L₂ \ L₁) ν), ?_⟩
    change resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₂ \ L₁) ν))) = ν
    rw [extendByZeroOffSet_restrict (fun j hj => extendByZeroOffSet_of_not_mem ν (fun hm => hj (s23 hm))), restrict_extendByZeroOffSet]
  · intro (y : ↥(L₂ \ L) → B)
    constructor
    · intro hy
      refine ⟨resT (L₁ \ L) (extendByZeroOffSet (L₂ \ L) y), ?_⟩
      have hv : ∀ j, j ∉ L₁ \ L → extendByZeroOffSet (L₂ \ L) y j = 0 := by
        intro j hj
        by_cases hm : j ∈ L₂ \ L
        · have hm3 : j ∈ L₂ \ L₁ := ⟨hm.1, fun h1 => hj ⟨h1, hm.2⟩⟩
          exact (congrFun hy ⟨j, hm3⟩ : _)
        · exact extendByZeroOffSet_of_not_mem y hm
      change resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) (resT (L₁ \ L) (extendByZeroOffSet (L₂ \ L) y))) = y
      rw [extendByZeroOffSet_restrict hv, restrict_extendByZeroOffSet]
    · rintro ⟨(x : ↥(L₁ \ L) → B), rfl⟩
      change resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₁ \ L) x))) = 0
      rw [hfe]
      exact resT_van (fun j hj => extendByZeroOffSet_of_not_mem x (fun hm => hj hm.1))
  · intro i
    constructor
    · refine le_antisymm ?_ ?_
      · intro (μ : ↥(L₁ \ L) → B) hμ
        refine mem_degreeFiltration_iff.2 fun t => ?_
        have := mem_degreeFiltration_iff.1 (Submodule.mem_comap.1 hμ) ⟨t.1, s12 t.2⟩
        have h5 : ((resT (L₂ \ L) ∘ₗ extendByZeroOffSet (L₁ \ L)) μ ⟨t.1, s12 t.2⟩ : B) = μ t := extendByZeroOffSet_of_mem μ t.2
        exact (congrArg (· ∈ maximalIdeal B ^ ((i - deg t.1) / C)) h5).mp this
      · intro (μ : ↥(L₁ \ L) → B) hμ
        exact Submodule.mem_comap.2 (restrict_mem_degreeFiltration (extendByZeroOffSet_mem_maximalIdeal_pow hμ))
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨μ, hμ, rfl⟩
        exact restrict_mem_degreeFiltration (extendByZeroOffSet_mem_maximalIdeal_pow hμ)
      · intro (ν : ↥(L₂ \ L₁) → B) hν
        refine ⟨resT (L₂ \ L) (extendByZeroOffSet (L₂ \ L₁) ν), restrict_mem_degreeFiltration (extendByZeroOffSet_mem_maximalIdeal_pow hν), ?_⟩
        change resT (L₂ \ L₁) (extendByZeroOffSet (L₂ \ L) (resT (L₂ \ L) (extendByZeroOffSet (L₂ \ L₁) ν))) = ν
        rw [extendByZeroOffSet_restrict (fun j hj => extendByZeroOffSet_of_not_mem ν (fun hm => hj (s23 hm))), restrict_extendByZeroOffSet]

end
end PhiModuleTheory.SubquotientExactSequence
end
end
section

open ChangeOfWeight Filter IsLocalRing PhiModuleTheory.LowerSetSubquotientModule PhiModuleTheory.SubquotientExactSequence
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.SubquotientTrivialScalar
open Classicality

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
theorem filteredShortExact_zero_of_iso (Z M N : ProfiniteCoefficientModule A Δ) [Subsingleton Z.X] (g : M.X →ₗ[A] N.X) (hg : Function.Bijective g)
    (hact : ∀ δ v, g (M.act δ v) = N.act δ (g v)) (hF : ∀ i, (M.F i).map g = N.F i) : FilteredShortExact Z M N := by
  refine ⟨0, g, fun δ v => by simp [Subsingleton.elim v 0], hact, fun a b _ => Subsingleton.elim a b, hg.2, ?_,
    fun i => ⟨?_, hF i⟩⟩
  · intro y
    constructor
    · intro hy
      refine ⟨0, ?_⟩
      have : y = 0 := hg.1 (by rw [hy, map_zero])
      simp [this]
    · rintro ⟨x, rfl⟩
      simp
  · ext v
    simp [Subsingleton.elim v 0]
end

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem low_empty : lowS 𝔞 (∅ : Set Mo) := fun _ _ _ _ h => h.elim
theorem low_univ : lowS 𝔞 (Set.univ : Set Mo) := fun _ _ _ _ _ => trivial

instance subobjects_trivial_case (h : CoordinateModuleHypotheses 𝔞 f M E) {L : Set Mo} (hL : lowS 𝔞 L) : Subsingleton (subquotientModule h hL hL).X :=
  ⟨fun _ _ => funext fun s => (s.2.2 s.2.1).elim⟩

theorem filteredShortExact_top (h : CoordinateModuleHypotheses 𝔞 f M E) :
    FilteredShortExact (subquotientModule h (low_empty (𝔞 := 𝔞)) low_empty) M (subquotientModule h (low_empty (𝔞 := 𝔞)) low_univ) := by
  have hfull : ∀ ν : Mo → B, extendByZeroOffSet (Set.univ \ (∅ : Set Mo)) (resT (Set.univ \ (∅ : Set Mo)) ν) = ν :=
    fun ν => extendByZeroOffSet_restrict fun j hj => (hj ⟨trivial, fun h0 => h0⟩).elim
  refine filteredShortExact_zero_of_iso _ _ _ (resT (Set.univ \ (∅ : Set Mo)) ∘ₗ E.toLinearMap) ⟨fun a b hab => ?_, fun (μ : ↥(Set.univ \ (∅ : Set Mo)) → B) => ?_⟩ ?_ ?_
  · change resT _ (E a) = resT _ (E b) at hab
    have := congrArg (extendByZeroOffSet (Set.univ \ (∅ : Set Mo))) hab
    rw [hfull, hfull] at this
    exact E.injective this
  · refine ⟨E.symm (extendByZeroOffSet _ μ), ?_⟩
    change resT _ (E (E.symm (extendByZeroOffSet _ μ))) = μ
    rw [LinearEquiv.apply_symm_apply, restrict_extendByZeroOffSet]
  · intro δ v
    change resT _ (E (M.act δ v)) = resT _ (aMat M E δ (extendByZeroOffSet _ (resT _ (E v))))
    rw [hfull, aMat_apply, LinearEquiv.symm_apply_apply]
  · intro i
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact restrict_mem_degreeFiltration ((h.fil i v).1 hv)
    · intro (μ : ↥(Set.univ \ (∅ : Set Mo)) → B) hμ
      refine ⟨E.symm (extendByZeroOffSet _ μ), (symm_mem_filtration_iff h i _).2 (extendByZeroOffSet_mem_maximalIdeal_pow hμ), ?_⟩
      change resT _ (E (E.symm (extendByZeroOffSet _ μ))) = μ
      rw [LinearEquiv.apply_symm_apply, restrict_extendByZeroOffSet]

theorem subquotientModule_pnil (h : CoordinateModuleHypotheses 𝔞 f M E) (hm : f ϖ ∈ maximalIdeal B) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') :
    NilpotentOnQuotients (f ϖ) (subquotientModule h hL hL') := fun i => ⟨i, fun v => mem_degreeFiltration_iff.2 fun s => by
  change f ϖ ^ i * v s ∈ _
  exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm i))⟩

end

section
variable {B₀ B Γ 𝔓 𝒢 σ Mo V : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝔓] [Group 𝒢] [Fintype V]
  {Q : HeckeMonoidDatum Γ 𝔓 σ} {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  {𝔞 : MonoidActionMatrices B₀ Q.Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Q.Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem subquotientModule_act_of_diagonal (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (t : Q.Δ)
    (hdiag : ∀ j l, j ≠ l → 𝔞.a t j l = 0) (μ : ↥(L' \ L) → B) (s : ↥(L' \ L)) :
    (subquotientModule h hL hL').act t μ s = f (𝔞.a t s.1 s.1) * μ s :=
  eq_of_dvd h fun r => by
    have := subquotientModule_act_sub_sum_mem h hL hL' t μ s r (boundedDegreeFinset 𝔞 _ (deg s.1 + C * r)) (fun l hl => mem_boundedDegreeFinset hl)
    rwa [Finset.sum_eq_single s (fun l _ hls => by
      rw [hdiag _ _ (fun e => hls (Subtype.ext e).symm), map_zero, zero_mul])
      (fun hs => (hs (mem_boundedDegreeFinset (Nat.le_add_right _ _))).elim)] at this

theorem smallSlope_subquotientModule (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (a₀ : σ) (k : ℕ)
    (hdiag : ∀ j l, j ≠ l → 𝔞.a (Q.t a₀) j l = 0) (hdiv : ∀ j, ϖ ^ deg j ∣ 𝔞.a (Q.t a₀) j j)
    (hnz : f ϖ ∈ nonZeroDivisors B) (hk : ∀ s : ↥(L' \ L), k ≤ deg s.1) : SmP Q a₀ (f ϖ) k (subquotientModule h hL hL') := by
  choose b hb using hdiv
  let c : ↥(L' \ L) → B := fun s => f ϖ ^ (deg s.1 - k) * f (b s.1)
  let ψ : Module.End B (subquotientModule h hL hL').X :=
    { toFun := fun μ s => c s * μ s
      map_add' := fun μ ν => funext fun s => (mul_add (c s) (μ s) (ν s) : _)
      map_smul' := fun a μ => funext fun s => by
        change c s * (a * μ s) = a * (c s * μ s)
        ring }
  have ht : ∀ μ : (subquotientModule h hL hL').X, (subquotientModule h hL hL').act (Q.t a₀) μ = f ϖ ^ k • ψ μ := fun μ => funext fun s => by
    refine (subquotientModule_act_of_diagonal h hL hL' _ hdiag μ s).trans ?_
    change f (𝔞.a (Q.t a₀) s.1 s.1) * μ s = f ϖ ^ k * (f ϖ ^ (deg s.1 - k) * f (b s.1) * μ s)
    rw [hb, map_mul, map_pow, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hk s)]
  refine ⟨ψ, ht, fun i v hv => mem_degreeFiltration_iff.2 fun s => Ideal.mul_mem_left _ _ (mem_degreeFiltration_iff.1 hv s), ?_⟩
  intro x y hx hy hxy v
  have hXY : (⟨x, Q.le x hx⟩ : Q.Δ) * Q.t a₀ = Q.t a₀ * ⟨y, Q.le y hy⟩ := Subtype.ext hxy
  have e1 := congrArg (fun g : Q.Δ => (subquotientModule h hL hL').act g v) hXY
  simp only [map_mul, Module.End.mul_apply, ht, map_smul] at e1
  funext s
  have e2 := congrFun e1 s
  change f ϖ ^ k * _ = f ϖ ^ k * _ at e2
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hnz k)).1 e2

theorem subquotientModule_unipotent_trivial (pr : 𝔓 →* 𝒢) (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L')
    (wt : Mo → V → ℤ) (e : V → ℤ) (hwt : ∀ s : ↥(L' \ L), wt s.1 = e)
    (hU : ∀ x (hx : x ∈ Q.K), pr x = 1 → ∀ j l, ∑ v, wt j v = ∑ v, wt l v →
      𝔞.a ⟨x, Q.le x hx⟩ j l = if j = l then 1 else 0) : Triv Q pr (subquotientModule h hL hL') := by
  intro x hx hpr μ
  funext s
  refine eq_of_dvd h fun r => ?_
  have := subquotientModule_act_sub_sum_mem h hL hL' ⟨x, Q.le x hx⟩ μ s r (boundedDegreeFinset 𝔞 _ (deg s.1 + C * r)) (fun l hl => mem_boundedDegreeFinset hl)
  rwa [Finset.sum_eq_single s (fun l _ hls => by
      rw [hU x hx hpr _ _ (by rw [hwt s, hwt l]), if_neg (fun e => hls (Subtype.ext e).symm), map_zero, zero_mul])
      (fun hs => (hs (mem_boundedDegreeFinset (Nat.le_add_right _ _))).elim), hU x hx hpr _ _ rfl, if_pos rfl, map_one,
    one_mul] at this


theorem subquotientModule_act_scalar (h : CoordinateModuleHypotheses 𝔞 f M E) {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') (hm : f ϖ ∈ maximalIdeal B)
    (U : Ultrafilter ℕ) (g : ℕ → Q.Δ) (wt : Mo → V → ℤ) (ε : (V → ℤ) → B₀) (e : V → ℤ)
    (hwt : ∀ s : ↥(L' \ L), wt s.1 = e) (hS : ActsByWeightInLimit 𝔞 U g wt ε) :
    Scal Q U (fun n => (g n : 𝔓)) (f (ε e)) (subquotientModule h hL hL') := by
  intro i
  filter_upwards [hS i] with n hn
  intro hmem μ
  refine mem_degreeFiltration_iff.2 fun s => ?_
  have h1 := subquotientModule_act_sub_sum_mem h hL hL' (g n) μ s i (boundedDegreeFinset 𝔞 _ (deg s.1 + C * i)) (fun l hl => mem_boundedDegreeFinset hl)
  have hsT : s ∈ boundedDegreeFinset 𝔞 _ (deg s.1 + C * i) := mem_boundedDegreeFinset (Nat.le_add_right _ _)
  have h2 : f ϖ ^ i ∣ ∑ l ∈ boundedDegreeFinset 𝔞 _ (deg s.1 + C * i), f (𝔞.a (g n) s.1 l.1) * μ l - f (ε e) * μ s := by
    have : ∑ l ∈ boundedDegreeFinset 𝔞 _ (deg s.1 + C * i), f (𝔞.a (g n) s.1 l.1) * μ l - f (ε e) * μ s =
        ∑ l ∈ boundedDegreeFinset 𝔞 _ (deg s.1 + C * i), (f (𝔞.a (g n) s.1 l.1) - if s = l then f (ε e) else 0) * μ l := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hsT]
    rw [this]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left ?_ _
    have h3 := map_dvd f (hn s.1 l.1 (by rw [hwt s, hwt l]))
    rw [map_pow, map_sub, apply_ite f, map_zero, hwt s] at h3
    by_cases hsl : s = l
    · subst hsl
      simpa using h3
    · rw [if_neg hsl]
      rw [if_neg (fun e => hsl (Subtype.ext e))] at h3
      exact h3
  have h4 := dvd_add h1 h2
  rw [sub_add_sub_cancel] at h4
  obtain ⟨c, hc⟩ := h4
  change (subquotientModule h hL hL').act (g n) μ s - f (ε e) * μ s ∈ _
  rw [hc]
  exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm i))

end
end PhiModuleTheory.SubquotientTrivialScalar
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.LowerSetSubquotientModule PhiModuleTheory.SubquotientExactSequence
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.LowerSetChain
open Classicality
section
variable {B₀ B Δ Mo V : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] [Fintype V] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem low_union {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') : lowS 𝔞 (L ∪ L') :=
  fun δ j l ha hl => hl.elim (fun h => Or.inl (hL δ j l ha h)) (fun h => Or.inr (hL' δ j l ha h))
theorem low_inter {L L' : Set Mo} (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') : lowS 𝔞 (L ∩ L') :=
  fun δ j l ha hl => ⟨hL δ j l ha hl.1, hL' δ j l ha hl.2⟩

def monomialTotalWeight (wt : Mo → V → ℤ) (j : Mo) : ℤ := ∑ v, wt j v

def totalWeightLeExcept (wt : Mo → V → ℤ) (c : ℤ) (e : V → ℤ) : Set Mo := {j | monomialTotalWeight wt j < c ∨ (monomialTotalWeight wt j = c ∧ wt j ≠ e)}
def totalWeightAtMost (wt : Mo → V → ℤ) (c : ℤ) : Set Mo := {j | monomialTotalWeight wt j ≤ c}

variable (wt : Mo → V → ℤ)
  (hup : ∀ δ j l, 𝔞.a δ j l ≠ 0 → monomialTotalWeight wt j ≤ monomialTotalWeight wt l)
  (hlevi : ∀ δ j l, monomialTotalWeight wt j = monomialTotalWeight wt l → wt j ≠ wt l → 𝔞.a δ j l = 0)
include hup hlevi

theorem lowerSet_totalWeightLeExcept (c : ℤ) (e : V → ℤ) : lowS 𝔞 (totalWeightLeExcept wt c e) := by
  intro δ j l ha hl
  have h1 := hup δ j l ha
  simp only [totalWeightLeExcept, Set.mem_ofPred_eq] at hl ⊢
  rcases lt_or_eq_of_le h1 with h2 | h2
  · left; omega
  · rcases hl with h3 | ⟨h3, h4⟩
    · left; omega
    · right
      refine ⟨h2.trans h3, fun h5 => ?_⟩
      by_cases h6 : wt j = wt l
      · exact h4 (h6 ▸ h5)
      · exact ha (hlevi δ j l h2 h6)

theorem lowerSet_totalWeightAtMost (c : ℤ) : lowS 𝔞 (totalWeightAtMost wt c) := by
  intro δ j l ha hl
  have h1 := hup δ j l ha
  simp only [totalWeightAtMost, Set.mem_ofPred_eq] at hl ⊢
  omega

end

section
variable {B₀ B Δ Mo V : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] [Fintype V] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} {E : M.X ≃ₗ[B] (Mo → B)}

theorem chain (wt : Mo → V → ℤ)
    (hup : ∀ δ j l, 𝔞.a δ j l ≠ 0 → monomialTotalWeight wt j ≤ monomialTotalWeight wt l)
    (hlevi : ∀ δ j l, monomialTotalWeight wt j = monomialTotalWeight wt l → wt j ≠ wt l → 𝔞.a δ j l = 0)
    (h : CoordinateModuleHypotheses 𝔞 f M E) (box W : Finset (V → ℤ)) (P : ProfiniteCoefficientModule B Δ → Prop)
    (hout : ∀ L L' (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L'), (∀ s : ↥(L' \ L), wt s.1 ∉ box) → P (subquotientModule h hL hL'))
    (hone : ∀ L L' (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') e, e ∈ W → (∀ s : ↥(L' \ L), wt s.1 = e) → P (subquotientModule h hL hL'))
    (D : Finset (V → ℤ)) : D ⊆ W → ∀ L L' (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L'), L ⊆ L' →
      (∀ j ∈ L' \ L, wt j ∈ box → wt j ∈ D) → SuccessiveExtension P (subquotientModule h hL hL') := by
  induction D using Finset.induction_on with
  | empty =>
    intro _ L L' hL hL' _ hD
    exact SuccessiveExtension.base (hout L L' hL hL' fun s hs => by simpa using hD s.1 s.2 hs)
  | insert e D he ih =>
    intro hDW L L' hL hL' hLL' hD
    let c : ℤ := ∑ v, e v
    have hK₁ : lowS 𝔞 (L ∪ (L' ∩ totalWeightLeExcept wt c e)) := low_union hL (low_inter hL' (lowerSet_totalWeightLeExcept wt hup hlevi c e))
    have hK₂ : lowS 𝔞 (L ∪ (L' ∩ totalWeightAtMost wt c)) := low_union hL (low_inter hL' (lowerSet_totalWeightAtMost wt hup hlevi c))
    have hKL : totalWeightLeExcept wt c e ⊆ totalWeightAtMost wt c := fun j hj => by
      simp only [totalWeightLeExcept, totalWeightAtMost, Set.mem_ofPred_eq] at hj ⊢
      rcases hj with hj | hj
      · omega
      · omega
    have s1 : L ⊆ L ∪ (L' ∩ totalWeightLeExcept wt c e) := Set.subset_union_left
    have s2 : L ∪ (L' ∩ totalWeightLeExcept wt c e) ⊆ L' := Set.union_subset hLL' Set.inter_subset_left
    have s3 : L ∪ (L' ∩ totalWeightLeExcept wt c e) ⊆ L ∪ (L' ∩ totalWeightAtMost wt c) :=
      Set.union_subset_union_right _ (Set.inter_subset_inter_right _ hKL)
    have s4 : L ∪ (L' ∩ totalWeightAtMost wt c) ⊆ L' := Set.union_subset hLL' Set.inter_subset_left
    have htot : ∀ j, wt j = e → monomialTotalWeight wt j = c := fun j hj => by rw [monomialTotalWeight, hj]
    have hDW' : D ⊆ W := fun x hx => hDW (Finset.mem_insert_of_mem hx)
    refine SuccessiveExtension.mid (filteredShortExact_of_three_lowerSets h hL hK₁ hL' s1 s2) (ih hDW' _ _ hL hK₁ s1 ?_)
      (SuccessiveExtension.mid (filteredShortExact_of_three_lowerSets h hK₁ hK₂ hL' s3 s4) (SuccessiveExtension.base (hone _ _ hK₁ hK₂ e (hDW (Finset.mem_insert_self e D)) ?_))
        (ih hDW' _ _ hK₂ hL' s4 ?_))
    · rintro j ⟨hj1, hj2⟩ hb
      have hjK : j ∈ L' ∩ totalWeightLeExcept wt c e := hj1.resolve_left hj2
      rcases Finset.mem_insert.1 (hD j ⟨hjK.1, hj2⟩ hb) with h5 | h5
      · exfalso
        have h6 := hjK.2
        simp only [totalWeightLeExcept, Set.mem_ofPred_eq] at h6
        rw [htot j h5] at h6
        rcases h6 with h6 | h6
        · exact lt_irrefl _ h6
        · exact h6.2 h5
      · exact h5
    · rintro ⟨j, hj1, hj2⟩
      have hjL : j ∉ L := fun h' => hj2 (Or.inl h')
      have h5 := hj1.resolve_left hjL
      have h6 : j ∉ totalWeightLeExcept wt c e := fun h' => hj2 (Or.inr ⟨h5.1, h'⟩)
      have h7 := h5.2
      simp only [totalWeightLeExcept, totalWeightAtMost, Set.mem_ofPred_eq, not_or, not_and, not_not] at h6 h7
      exact h6.2 (by omega)
    · rintro j ⟨hj1, hj2⟩ hb
      have hjL : j ∉ L := fun h' => hj2 (Or.inl h')
      have h6 : j ∉ totalWeightAtMost wt c := fun h' => hj2 (Or.inr ⟨hj1, h'⟩)
      rcases Finset.mem_insert.1 (hD j ⟨hj1, hjL⟩ hb) with h5 | h5
      · exfalso
        apply h6
        simp only [totalWeightAtMost, Set.mem_ofPred_eq]
        rw [htot j h5]
      · exact h5

end
end PhiModuleTheory.LowerSetChain
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.LowerSetSubquotientModule PhiModuleTheory.SubquotientExactSequence PhiModuleTheory.SubquotientTrivialScalar PhiModuleTheory.LowerSetChain
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.MonomialFiltrationDegree
open Classicality
section
variable {B₀ B Δ Mo V : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] [Fintype V] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ}

theorem hyp_of (hB : CompleteLocalCoefficient B (f ϖ)) (hM : IsMono 𝔞 f Set.univ M) : ∃ E : M.X ≃ₗ[B] (Mo → B), CoordinateModuleHypotheses 𝔞 f M E := by
  obtain ⟨e, hF, hA⟩ := hM
  refine ⟨e.trans (LinearEquiv.funCongrLeft B B (Equiv.Set.univ Mo).symm), ⟨?_, ?_, ?_⟩⟩
  · intro i μ
    rw [hF]
    exact ⟨fun H j => H ⟨j, trivial⟩, fun H j => H j.1⟩
  · intro δ μ j r T hT
    have := hA δ μ ⟨j, trivial⟩ r (T.map (Equiv.Set.univ Mo).symm.toEmbedding)
      (fun l hl => Finset.mem_map.2 ⟨l.1, hT l.1 hl, rfl⟩)
    rw [Finset.sum_map] at this
    exact this
  · intro x hx
    refine hB.cpl.toIsHausdorff.haus x fun n => ?_
    rw [SModEq.zero]
    obtain ⟨c, rfl⟩ := hx n
    rw [← smul_eq_mul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hB.mem n) Submodule.mem_top

theorem deg_out (wt : Mo → V → ℤ) (k : ℕ) (hsz : ∀ j, ∑ v, |wt j v| ≤ deg j) (j : Mo) (hj : wt j ∉ weightBox V k) :
    k ≤ deg j := by
  simp only [weightBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or, not_le] at hj
  obtain ⟨v, hv⟩ := hj
  have h1 : |wt j v| ≤ ∑ v, |wt j v| :=
    Finset.single_le_sum (f := fun v => |wt j v|) (fun v _ => abs_nonneg _) (Finset.mem_univ v)
  have h2 := hsz j
  have h3 : (k : ℤ) < |wt j v| := by
    rcases hv with hv | hv
    · rw [lt_abs]; right; omega
    · rw [lt_abs]; left; omega
  omega

theorem isMono_subquotientModule_weight_zero {E : M.X ≃ₗ[B] (Mo → B)} (h : CoordinateModuleHypotheses 𝔞 f M E) (wt : Mo → V → ℤ) (hK₁ : lowS 𝔞 (totalWeightLeExcept wt 0 0))
    (hK₂ : lowS 𝔞 (totalWeightAtMost wt 0)) : IsMono 𝔞 f {j | wt j = 0} (subquotientModule h hK₁ hK₂) := by
  have hiff : ∀ j, j ∈ {j | wt j = 0} ↔ j ∈ totalWeightAtMost wt 0 \ totalWeightLeExcept wt 0 0 := by
    intro j
    simp only [totalWeightLeExcept, totalWeightAtMost, monomialTotalWeight, Set.mem_sdiff, Set.mem_ofPred_eq, not_or, not_and, not_not]
    constructor
    · intro hj; simp [hj]
    · rintro ⟨h1, h2, h3⟩; exact h3 (by omega)
  let eS : ↥{j | wt j = 0} ≃ ↥(totalWeightAtMost wt 0 \ totalWeightLeExcept wt 0 0) := Equiv.subtypeEquivRight hiff
  refine ⟨LinearEquiv.funCongrLeft B B eS, ?_, ?_⟩
  · intro i μ
    constructor
    · intro hμ j
      exact mem_degreeFiltration_iff.1 hμ (eS j)
    · intro H
      refine mem_degreeFiltration_iff.2 fun t => ?_
      have := H (eS.symm t)
      change μ (eS (eS.symm t)) ∈ maximalIdeal B ^ ((i - deg t.1) / C) at this
      rwa [Equiv.apply_symm_apply] at this
  · intro δ μ j r T hT
    have := subquotientModule_act_sub_sum_mem h hK₁ hK₂ δ μ (eS j) r (T.map eS.toEmbedding)
      (fun l hl => Finset.mem_map.2 ⟨eS.symm l, hT _ hl, by simp⟩)
    rw [Finset.sum_map] at this
    exact this

end
end PhiModuleTheory.MonomialFiltrationDegree

namespace Classicality
open PhiModuleTheory.MonomialFiltrationDegree

theorem wtFil_holds : T.WtFil := by
  intro B₀ B Γ 𝔓 𝒢 σ Mo V _ _ _ _ _ _ _ Q pr ϖ deg C 𝔞 f wt a₀ U g ε k M hB hW hS hM S
  obtain ⟨E, h⟩ := hyp_of hB hM
  have hup : ∀ δ j l, 𝔞.a δ j l ≠ 0 → monomialTotalWeight wt j ≤ monomialTotalWeight wt l := fun δ j l ha => hW.up δ j l ha
  have hlevi : ∀ δ j l, monomialTotalWeight wt j = monomialTotalWeight wt l → wt j ≠ wt l → 𝔞.a δ j l = 0 :=
    fun δ j l h1 h2 => hW.levi δ j l h1 h2
  have hU : ∀ x (hx : x ∈ Q.K), pr x = 1 → ∀ j l, ∑ v, wt j v = ∑ v, wt l v →
      𝔞.a ⟨x, Q.le x hx⟩ j l = if j = l then 1 else 0 := fun x hx hpr j l hjl => hW.unip x hx hpr j l hjl
  have hout : ∀ (W : Finset (V → ℤ)) L L' (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L'),
      (∀ s : ↥(L' \ L), wt s.1 ∉ weightBox V k) → S W (subquotientModule h hL hL') := fun W L L' hL hL' hs =>
    Or.inl ⟨smallSlope_subquotientModule h hL hL' a₀ k hW.diag hW.div hB.nzd (fun s => deg_out wt k hW.sz s.1 (hs s)),
      subquotientModule_pnil h hB.mem hL hL'⟩
  have hone : ∀ (W : Finset (V → ℤ)) L L' (hL : lowS 𝔞 L) (hL' : lowS 𝔞 L') e, e ∈ W →
      (∀ s : ↥(L' \ L), wt s.1 = e) → S W (subquotientModule h hL hL') := fun W L L' hL hL' e he hs =>
    Or.inr ⟨e, he, subquotientModule_unipotent_trivial pr h hL hL' wt e hs hU, subquotientModule_act_scalar h hL hL' hB.mem U g wt ε e hs hS⟩
  have hZ : ∀ W, S W (subquotientModule h (low_empty (𝔞 := 𝔞)) low_empty) :=
    fun W => hout W _ _ _ _ (fun s => (s.2.2 s.2.1).elim)
  have hch := fun W => chain wt hup hlevi h (weightBox V k) W (S W) (hout W) (hone W)
  constructor
  · exact SuccessiveExtension.mid (filteredShortExact_top h) (SuccessiveExtension.base (hZ _))
      (hch _ _ subset_rfl ∅ Set.univ low_empty low_univ (Set.empty_subset _) (fun j _ hb => hb))
  · have hK₁ := lowerSet_totalWeightLeExcept wt hup hlevi 0 0
    have hK₂ := lowerSet_totalWeightAtMost wt hup hlevi 0
    have sK : totalWeightLeExcept wt 0 0 ⊆ totalWeightAtMost wt 0 := fun j hj => by
      simp only [totalWeightLeExcept, totalWeightAtMost, Set.mem_ofPred_eq] at hj ⊢
      rcases hj with hj | hj
      · omega
      · omega
    refine ⟨subquotientModule h hK₁ hK₂, isMono_subquotientModule_weight_zero h wt _ _, ?_⟩
    refine SubquotientModulo.sub (filteredShortExact_top h) (SuccessiveExtension.base (hZ _)) ?_
    refine SubquotientModulo.sub (filteredShortExact_of_three_lowerSets h low_empty hK₁ low_univ (Set.empty_subset _) (Set.subset_univ _))
      (hch _ _ subset_rfl ∅ _ low_empty hK₁ (Set.empty_subset _) ?_) ?_
    · rintro j ⟨hj, _⟩ hb
      refine Finset.mem_erase.2 ⟨fun h0 => ?_, hb⟩
      simp [totalWeightLeExcept, monomialTotalWeight, h0] at hj
    · refine SubquotientModulo.quo (filteredShortExact_of_three_lowerSets h hK₁ hK₂ low_univ sK (Set.subset_univ _))
        (SubquotientModulo.base ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun i => by simp⟩)
        (hch _ _ subset_rfl _ _ hK₂ low_univ (Set.subset_univ _) ?_)
      rintro j ⟨_, hj⟩ hb
      refine Finset.mem_erase.2 ⟨fun h0 => hj ?_, hb⟩
      simp [totalWeightAtMost, monomialTotalWeight, h0]

end Classicality
end
end
section

namespace PhiModuleTheory
namespace SmithNormalFormIndex

open Module Submodule

variable {p : ℕ} [Fact p.Prime]

theorem card_quot_span {x : ℤ_[p]} (hx : x ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {x}) = p ^ x.valuation := by
  have hs : Ideal.span {x} = Ideal.span {(p : ℤ_[p]) ^ x.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hx).isUnit _
  have hsurj : Function.Surjective (PadicInt.toZModPow x.valuation : ℤ_[p] →+* ZMod (p ^ x.valuation)) := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast _ n⟩
  rw [hs, ← PadicInt.ker_toZModPow, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv,
    Nat.card_zmod]

theorem val_unit (u : ℤ_[p]ˣ) : (u : ℤ_[p]).valuation = 0 := by
  have h := PadicInt.valuation_mul (p := p) (x := (u : ℤ_[p])) (y := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    u.ne_zero (u⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  omega

theorem val_prod {J : Type} [Fintype J] (a : J → ℤ_[p]) (ha : ∀ i, a i ≠ 0) :
    (∏ i, a i).valuation = ∑ i, (a i).valuation := by
  classical
  suffices ∀ s : Finset J, (∏ i ∈ s, a i).valuation = ∑ i ∈ s, (a i).valuation from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      PadicInt.valuation_mul (ha j) (Finset.prod_ne_zero_iff.2 fun i _ => ha i), ih]

theorem snf {J : Type} [Fintype J] [DecidableEq J] (D : Matrix J J ℤ_[p]) (hD : D.det ≠ 0) :
    ∃ a : J → ℤ_[p], (∀ i, a i ≠ 0) ∧ Associated D.det (∏ i, a i) ∧
      Nat.card ((J → ℤ_[p]) ⧸ LinearMap.range D.mulVecLin) = ∏ i, Nat.card (ℤ_[p] ⧸ Ideal.span {a i}) := by
  set N := LinearMap.range D.mulVecLin
  have inj : Function.Injective D.mulVecLin := by
    intro x y hxy
    by_contra hne
    apply hD
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x - y, sub_ne_zero.2 hne, ?_⟩
    rw [Matrix.mulVec_sub]
    simpa [sub_eq_zero] using hxy
  let eD : (J → ℤ_[p]) ≃ₗ[ℤ_[p]] N := LinearEquiv.ofInjective D.mulVecLin inj
  have h : Module.finrank ℤ_[p] N = Module.finrank ℤ_[p] (J → ℤ_[p]) := eD.finrank_eq.symm
  let b := Pi.basisFun ℤ_[p] J
  let a := smithNormalFormCoeffs b h
  let b' := smithNormalFormTopBasis b h
  let ab := smithNormalFormBotBasis b h
  have ab_eq := smithNormalFormBotBasis_def b h
  let e' : (J → ℤ_[p]) ≃ₗ[ℤ_[p]] N := b'.equiv ab (Equiv.refl _)
  let f : (J → ℤ_[p]) →ₗ[ℤ_[p]] (J → ℤ_[p]) := N.subtype.comp (e' : (J → ℤ_[p]) →ₗ[ℤ_[p]] N)
  have ha : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : J → ℤ_[p]) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdetf : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hdetD : LinearMap.det (N.subtype.comp (eD : (J → ℤ_[p]) →ₗ[ℤ_[p]] N)) = D.det := by
    have : N.subtype.comp (eD : (J → ℤ_[p]) →ₗ[ℤ_[p]] N) = D.mulVecLin := by
      ext x : 1
      rfl
    rw [this, ← Matrix.toLin'_apply', LinearMap.det_toLin']
  refine ⟨a, smithNormalFormCoeffs_ne_zero b h, ?_, ?_⟩
  · rw [← hdetD, ← hdetf]
    exact LinearMap.associated_det_comp_equiv _ _ _
  · rw [Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv, Nat.card_pi]

end SmithNormalFormIndex
end PhiModuleTheory
end
section

namespace Classicality
namespace UnipotentCohomologyStatements

theorem cardD_holds : T.LatticeIndexFormula := by
  intro p _ J _ _ D χ v hv
  have hpv : (p : ℤ_[p]) ^ v ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have hD : D.det ≠ 0 := by
    intro h0
    apply hpv
    rw [← hv, h0, mul_zero]
  obtain ⟨a, ha0, hass, hcard⟩ := PhiModuleTheory.SmithNormalFormIndex.snf D hD
  rw [hcard]
  simp_rw [PhiModuleTheory.SmithNormalFormIndex.card_quot_span (ha0 _)]
  rw [Finset.prod_pow_eq_pow_sum, ← PhiModuleTheory.SmithNormalFormIndex.val_prod a ha0]
  congr 1
  obtain ⟨u, hu⟩ := hass
  rw [← hu, PadicInt.valuation_mul hD u.ne_zero, PhiModuleTheory.SmithNormalFormIndex.val_unit, add_zero]
  have h1 := congrArg PadicInt.valuation hv
  rw [PadicInt.valuation_mul χ.ne_zero hD, PhiModuleTheory.SmithNormalFormIndex.val_unit, zero_add, PadicInt.valuation_pow,
    PadicInt.valuation_p, mul_one] at h1
  exact h1

end UnipotentCohomologyStatements
end Classicality
end
section

open ChangeOfWeight CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace HeckeEvaluationIntegrality
open Classicality Classicality.UnipotentCohomologyStatements
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

theorem eval_X_smul_eq_hecke_sum {b : ℕ} (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (a : σ) (h : 𝒢) (g : Fin (b + 1) → d.π.ker) :
    evalAtSection d 𝓕 N (((X a : MvPolynomial σ R) • c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)).1) h g =
      ∑ x ∈ d.Q.rep a, fm 𝓕.F (N.act x) ((c.1.1 g).1 (d.sc h * x)) := by
  show (indA d.Q _ N (X a) (c.1.1 g)).1 (d.sc h) = _
  rw [indA_X]
  rfl
end

section intg
variable {p : ℕ} [Fact p.Prime] {ρ : ℕ}
theorem integral_iff_mem_padicInt_subring (x : Fin ρ → ℚ_[p]) : HasIntegralCoordinates x ↔ ∀ i, x i ∈ PadicInt.subring p := Iff.rfl
theorem integral_vector_add {x x' : Fin ρ → ℚ_[p]} (h : HasIntegralCoordinates x) (h' : HasIntegralCoordinates x') : HasIntegralCoordinates (x + x') := fun i =>
  (PadicInt.subring p).add_mem (h i) (h' i)
theorem integral_vector_neg {x : Fin ρ → ℚ_[p]} (h : HasIntegralCoordinates x) : HasIntegralCoordinates (-x) := fun i => (PadicInt.subring p).neg_mem (h i)
theorem integral_vec_sub {x x' : Fin ρ → ℚ_[p]} (h : HasIntegralCoordinates x) (h' : HasIntegralCoordinates x') : HasIntegralCoordinates (x - x') := fun i =>
  (PadicInt.subring p).sub_mem (h i) (h' i)
theorem integral_vector_zero : HasIntegralCoordinates (0 : Fin ρ → ℚ_[p]) := fun i => (PadicInt.subring p).zero_mem
theorem integral_vector_mulVec {M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]} {x : Fin ρ → ℚ_[p]} (hM : ∀ i j, ‖M i j‖ ≤ 1) (h : HasIntegralCoordinates x) :
    HasIntegralCoordinates (M *ᵥ x) := fun i => show (M *ᵥ x) i ∈ PadicInt.subring p by
    simp only [mulVec, dotProduct]
    exact (PadicInt.subring p).sum_mem fun j _ => (PadicInt.subring p).mul_mem (hM i j) (h j)
theorem scale (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) : ∃ K : ℕ, ∀ i j, ‖(p : ℚ_[p]) ^ K * M i j‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖M i j‖) hp
  refine ⟨K, fun i j => ?_⟩
  have hle : ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ :=
    (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  have hpos : (0 : ℝ) < (p : ℝ) ^ K := pow_pos (by linarith) K
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
  rw [inv_mul_le_iff₀ hpos, mul_one]
  linarith
theorem integral_smul_mulVec {c : ℚ_[p]} {M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]} {x : Fin ρ → ℚ_[p]} (hM : ∀ i j, ‖c * M i j‖ ≤ 1)
    (h : HasIntegralCoordinates x) : HasIntegralCoordinates (c • (M *ᵥ x)) := by
  rw [← smul_mulVec]
  exact integral_vector_mulVec (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hM i j) h
theorem mono_le {K K' : ℕ} (hK : K ≤ K') {q : ℚ_[p]} (h : ‖(p : ℚ_[p]) ^ K * q‖ ≤ 1) : ‖(p : ℚ_[p]) ^ K' * q‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [pow_add, mul_comm ((p : ℚ_[p]) ^ K), mul_assoc, norm_mul]
  have hp : ‖(p : ℚ_[p]) ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  exact (mul_le_mul hp h (norm_nonneg _) zero_le_one).trans (by norm_num)
end intg

section coord
variable {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ}
  (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ)
def yPt (x : Fin ρ → ℚ_[p]) : 𝔓 := d.y (Multiplicative.ofAdd x)
theorem yPt_add (x x' : Fin ρ → ℚ_[p]) : yPt d (x + x') = yPt d x * yPt d x' := by
  unfold yPt; rw [← map_mul]; rfl
theorem yPt_zero : yPt d 0 = 1 := by unfold yPt; rw [ofAdd_zero, map_one]
theorem yPt_neg (x : Fin ρ → ℚ_[p]) : yPt d (-x) = (yPt d x)⁻¹ := by unfold yPt; rw [← map_inv]; rfl
theorem yPt_sub (x x' : Fin ρ → ℚ_[p]) : yPt d (x - x') = yPt d x * (yPt d x')⁻¹ := by
  rw [sub_eq_add_neg, yPt_add, yPt_neg]
theorem pr_yPt_eq_one (x : Fin ρ → ℚ_[p]) : d.pr (yPt d x) = 1 := by
  have : yPt d x ∈ d.y.range := ⟨_, rfl⟩
  rw [d.un.ker] at this; exact this
theorem yPt_inj {x x' : Fin ρ → ℚ_[p]} (h : yPt d x = yPt d x') : x = x' :=
  Multiplicative.ofAdd.injective (d.un.y_injective h)
theorem exists_yPt_eq_of_proj_eq_one (m : 𝔓) (hm : d.pr m = 1) : ∃ x, yPt d x = m := by
  have : m ∈ d.pr.ker := hm
  rw [← d.un.ker] at this
  obtain ⟨x, hx⟩ := this
  exact ⟨Multiplicative.toAdd x, hx⟩
theorem decomp (m : 𝔓) : ∃ x, m = yPt d x * d.sc (d.pr m) := by
  obtain ⟨x, hx⟩ := exists_yPt_eq_of_proj_eq_one d (m * (d.sc (d.pr m))⁻¹) (by simp [d.un.sec])
  exact ⟨x, by rw [hx]; group⟩
theorem section_mul_yPt (g : 𝒢) (x : Fin ρ → ℚ_[p]) : d.sc g * yPt d x = yPt d (d.Ad g *ᵥ x) * d.sc g := by
  rw [yPt, yPt, ← d.un.ad g x]; group
theorem Ad_inv_cancel (g : 𝒢) (x : Fin ρ → ℚ_[p]) : d.Ad g *ᵥ (d.Ad g⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
theorem Ad_inv_cancel' (g : 𝒢) (x : Fin ρ → ℚ_[p]) : d.Ad g⁻¹ *ᵥ (d.Ad g *ᵥ x) = x := by
  rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
theorem proj_iota_ker (γ : d.π.ker) : d.pr (d.Q.ι γ) = 1 := by
  rw [d.un.iot, γ.2, map_one]
def kernelCoordinate (γ : d.π.ker) : Fin ρ → ℚ_[p] := Multiplicative.toAdd (Function.invFun d.y (d.Q.ι γ))
theorem yPt_kernelCoordinate (γ : d.π.ker) : yPt d (kernelCoordinate d γ) = d.Q.ι γ := by
  obtain ⟨x, hx⟩ := exists_yPt_eq_of_proj_eq_one d _ (proj_iota_ker d γ)
  exact Function.invFun_eq (f := d.y) ⟨_, hx⟩
theorem yCo_mul (γ γ' : d.π.ker) : kernelCoordinate d (γ * γ') = kernelCoordinate d γ + kernelCoordinate d γ' :=
  yPt_inj d (by rw [yPt_add, yPt_kernelCoordinate, yPt_kernelCoordinate, yPt_kernelCoordinate, Subgroup.coe_mul, map_mul])
theorem Yh_eq_Ad_inv_mulVec_kernelCoordinate (h : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ h γ = d.Ad h⁻¹ *ᵥ kernelCoordinate d γ := rfl
theorem Yh_map_mul (h : 𝒢) (γ γ' : d.π.ker) : d.AdjointCoordinates₂ h (γ * γ') = d.AdjointCoordinates₂ h γ + d.AdjointCoordinates₂ h γ' := by
  rw [Yh_eq_Ad_inv_mulVec_kernelCoordinate, yCo_mul, mulVec_add]; rfl
theorem Yh_map_one (h : 𝒢) : d.AdjointCoordinates₂ h 1 = 0 := by
  have := Yh_map_mul d h 1 1
  rw [mul_one] at this
  exact (add_eq_left.1 this.symm)
theorem Yh_map_inv (h : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ h γ⁻¹ = - d.AdjointCoordinates₂ h γ := by
  have := Yh_map_mul d h γ⁻¹ γ
  rw [inv_mul_cancel, Yh_map_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem Yh_inv_mul_eq_sub (h : 𝒢) (γ γ' : d.π.ker) : d.AdjointCoordinates₂ h (γ⁻¹ * γ') = d.AdjointCoordinates₂ h γ' - d.AdjointCoordinates₂ h γ := by
  rw [Yh_map_mul, Yh_map_inv]; abel
theorem Yh_mul_left_eq_Ad_mulVec (h δ : 𝒢) (γ : d.π.ker) : d.AdjointCoordinates₂ (h * δ) γ = d.Ad δ⁻¹ *ᵥ d.AdjointCoordinates₂ h γ := by
  rw [Yh_eq_Ad_inv_mulVec_kernelCoordinate, Yh_eq_Ad_inv_mulVec_kernelCoordinate, _root_.mul_inv_rev, map_mul, mulVec_mulVec]
theorem iota_eq_section_conj_yPt (h : 𝒢) (γ : d.π.ker) : d.Q.ι γ = d.sc h * yPt d (d.AdjointCoordinates₂ h γ) * (d.sc h)⁻¹ := by
  rw [section_mul_yPt, Yh_eq_Ad_inv_mulVec_kernelCoordinate, Ad_inv_cancel, yPt_kernelCoordinate]; group
theorem yPt_mem_K {x : Fin ρ → ℚ_[p]} : yPt d x ∈ d.Q.K ↔ HasIntegralCoordinates x := by
  have := d.un.lev x 1
  rw [map_one, mul_one] at this
  unfold yPt; rw [this]; exact ⟨fun h => h.1, fun h => ⟨h, d.P.K.one_mem⟩⟩
theorem yPt_mul_section_mem_iff {x : Fin ρ → ℚ_[p]} {g : 𝒢} : yPt d x * d.sc g ∈ d.Q.K ↔ HasIntegralCoordinates x ∧ g ∈ d.P.K := d.un.lev x g
theorem pr_mem_K_of_mem {k : 𝔓} (hk : k ∈ d.Q.K) : d.pr k ∈ d.P.K := by
  obtain ⟨x, hx⟩ := decomp d k
  rw [hx] at hk
  exact ((yPt_mul_section_mem_iff d).1 hk).2
theorem integral_Ad_mulVec {g : 𝒢} (hg : g ∈ d.P.K) {x : Fin ρ → ℚ_[p]} (hx : HasIntegralCoordinates x) : HasIntegralCoordinates (d.Ad g *ᵥ x) := by
  have h1 : d.sc g * yPt d x * (d.sc g)⁻¹ ∈ d.Q.K :=
    mul_mem (mul_mem (d.scK hg) ((yPt_mem_K d).2 hx)) (inv_mem (d.scK hg))
  rw [section_mul_yPt, mul_inv_cancel_right] at h1
  exact (yPt_mem_K d).1 h1
theorem approx (h : 𝒢) (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (z : Fin ρ → ℚ_[p]) :
    ∃ u : d.π.ker, HasIntegralCoordinates (d.AdjointCoordinates₂ h u - z) ∧ HasIntegralCoordinates (M *ᵥ (d.AdjointCoordinates₂ h u - z)) := by
  obtain ⟨K₁, hK₁⟩ := scale (d.Ad h⁻¹)
  obtain ⟨K₂, hK₂⟩ := scale (M * d.Ad h⁻¹)
  obtain ⟨γ, hγ, w, hw⟩ := d.un.dense (d.Ad h *ᵥ z) (K₁ + K₂)
  refine ⟨⟨γ, hγ⟩, ?_⟩
  have e : kernelCoordinate d ⟨γ, hγ⟩ = d.Ad h *ᵥ z + (p : ℚ_[p]) ^ (K₁ + K₂) • fun i => (w i : ℚ_[p]) :=
    yPt_inj d ((yPt_kernelCoordinate d _).trans hw)
  have e2 : d.AdjointCoordinates₂ h ⟨γ, hγ⟩ - z = (p : ℚ_[p]) ^ (K₁ + K₂) • (d.Ad h⁻¹ *ᵥ fun i => (w i : ℚ_[p])) := by
    rw [Yh_eq_Ad_inv_mulVec_kernelCoordinate, e, mulVec_add, Ad_inv_cancel', add_sub_cancel_left, mulVec_smul]
  have hw' : HasIntegralCoordinates fun i => (w i : ℚ_[p]) := fun i => (w i).2
  rw [e2, mulVec_smul, mulVec_mulVec]
  exact ⟨integral_smul_mulVec (fun i j => mono_le (Nat.le_add_right _ _) (hK₁ i j)) hw',
    integral_smul_mulVec (fun i j => mono_le (Nat.le_add_left _ _) (hK₂ i j)) hw'⟩
end coord
end HeckeEvaluationIntegrality
end PhiModuleTheory
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace HeckeFiberRepresentatives
open Classicality Classicality.UnipotentCohomologyStatements PhiModuleTheory.HeckeEvaluationIntegrality
def representativeBelow {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ}
    (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (a : σ) (x : d.Q.Δ) : d.P.Δ :=
  if h : ∃ δ, δ ∈ d.P.rep a ∧ (δ : 𝒢)⁻¹ * d.pr x ∈ d.P.K then h.choose else 1
section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {ρ : ℕ}
  (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) {I₀ : Finset (Fin ρ)} {φ : d.Q.Δ →* d.P.Δ} {χ : d.P.Δ →* ℤ_[p]ˣ}
  (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ)

theorem yPt_conj (δ : 𝒢) (w : Fin ρ → ℚ_[p]) : yPt d (d.Ad δ⁻¹ *ᵥ w) = (d.sc δ)⁻¹ * yPt d w * d.sc δ := by
  have := section_mul_yPt d δ⁻¹ w
  rw [map_inv] at this
  rw [← mul_inv_cancel_right (yPt d (d.Ad δ⁻¹ *ᵥ w)) (d.sc δ)⁻¹, ← this]; group
theorem shift_eq (x : 𝔓) (δ : 𝒢) (v v' : Fin ρ → ℚ_[p]) :
    x⁻¹ * (yPt d v * d.sc δ) * yPt d (d.Ad δ⁻¹ *ᵥ (v' - v)) = x⁻¹ * (yPt d v' * d.sc δ) := by
  rw [yPt_conj, sub_eq_neg_add, yPt_add, yPt_neg]; group
theorem shift {x : 𝔓} {δ : 𝒢} {v : Fin ρ → ℚ_[p]} (hv : x⁻¹ * (yPt d v * d.sc δ) ∈ d.Q.K) (v' : Fin ρ → ℚ_[p]) :
    x⁻¹ * (yPt d v' * d.sc δ) ∈ d.Q.K ↔ HasIntegralCoordinates (d.Ad δ⁻¹ *ᵥ (v' - v)) := by
  rw [← shift_eq d x δ v v', Subgroup.mul_mem_cancel_left _ hv, yPt_mem_K]

variable {d}
include hU
theorem existsUnique_rep_yPt_mul_sc (a : σ) {δ : d.P.Δ} (hδ : δ ∈ d.P.rep a) {v : Fin ρ → ℚ_[p]} (hv : HasIntegralCoordinates v) :
    ∃! x, x ∈ d.Q.rep a ∧ (x : 𝔓)⁻¹ * (yPt d v * d.sc δ) ∈ d.Q.K := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := d.P.dc a δ hδ
  have := d.Q.uniq a (yPt d v * d.sc k₁) ((yPt_mul_section_mem_iff d).2 ⟨hv, h₁⟩)
  refine (existsUnique_congr fun x => and_congr_right fun _ => ?_).1 this
  rw [e, hU.tt, map_mul, map_mul,
    show (x : 𝔓)⁻¹ * (yPt d v * (d.sc k₁ * d.sc (d.P.t a) * d.sc k₂)) =
      (x : 𝔓)⁻¹ * (yPt d v * d.sc k₁ * d.sc (d.P.t a)) * d.sc k₂ by group]
  exact (Subgroup.mul_mem_cancel_right _ (d.scK h₂)).symm

theorem proj_t_eq_t (a : σ) : d.pr (d.Q.t a) = d.P.t a := by rw [hU.tt, d.un.sec]
theorem over_uniq (a : σ) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) :
    ∃! δ, δ ∈ d.P.rep a ∧ (δ : 𝒢)⁻¹ * d.pr x ∈ d.P.K := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := d.Q.dc a x hx
  have := d.P.uniq a (d.pr k₁) (pr_mem_K_of_mem d h₁)
  refine (existsUnique_congr fun δ => and_congr_right fun _ => ?_).1 this
  rw [e, map_mul, map_mul, proj_t_eq_t hU, show (δ : 𝒢)⁻¹ * (d.pr k₁ * d.P.t a * d.pr k₂) =
      (δ : 𝒢)⁻¹ * (d.pr k₁ * d.P.t a) * d.pr k₂ by group]
  exact (Subgroup.mul_mem_cancel_right _ (pr_mem_K_of_mem d h₂)).symm

theorem dlow_mem_rep_and_inv_mul_mem (a : σ) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) :
    representativeBelow d a x ∈ d.P.rep a ∧ ((representativeBelow d a x : d.P.Δ) : 𝒢)⁻¹ * d.pr x ∈ d.P.K := by
  have h := (over_uniq hU a hx).exists
  unfold representativeBelow; rw [dif_pos h]; exact h.choose_spec
theorem dlow_eq_of_inv_mul_mem (a : σ) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) {δ : d.P.Δ} (hδ : δ ∈ d.P.rep a)
    (h : (δ : 𝒢)⁻¹ * d.pr x ∈ d.P.K) : representativeBelow d a x = δ :=
  (over_uniq hU a hx).unique (dlow_mem_rep_and_inv_mul_mem hU a hx) ⟨hδ, h⟩

theorem ex_z (a : σ) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) :
    ∃ z, HasIntegralCoordinates z ∧ (x : 𝔓)⁻¹ * (yPt d z * d.sc (representativeBelow d a x)) ∈ d.Q.K := by
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := d.Q.dc a x hx
  obtain ⟨z, hz⟩ := decomp d k₁
  have hz' := h₁; rw [hz] at hz'
  refine ⟨z, ((yPt_mul_section_mem_iff d).1 hz').1, ?_⟩
  have hd := (dlow_mem_rep_and_inv_mul_mem hU a hx).2
  rw [e, map_mul, map_mul, proj_t_eq_t hU] at hd
  have h3 : ((d.P.t a : 𝒢))⁻¹ * (d.pr k₁)⁻¹ * (representativeBelow d a x : 𝒢) ∈ d.P.K := by
    have := inv_mem hd; rwa [show ((↑(representativeBelow d a x) : 𝒢)⁻¹ * (d.pr k₁ * d.P.t a * d.pr k₂))⁻¹ =
      (d.pr k₂)⁻¹ * (((d.P.t a : 𝒢))⁻¹ * (d.pr k₁)⁻¹ * (representativeBelow d a x : 𝒢)) by group,
      Subgroup.mul_mem_cancel_left _ (inv_mem (pr_mem_K_of_mem d h₂))] at this
  have h4 := mul_mem (inv_mem h₂) (d.scK h3)
  rw [e, hU.tt, hz]
  convert h4 using 1
  simp only [map_mul, map_inv]; group

variable (d) in
def GdU (h : 𝒢) (δ : 𝒢) (x : 𝔓) (u : d.π.ker) : Prop :=
  HasIntegralCoordinates (d.AdjointCoordinates₂ h u) ∧ x⁻¹ * (yPt d (d.AdjointCoordinates₂ h u) * d.sc δ) ∈ d.Q.K
theorem ex_u (a : σ) (h : 𝒢) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) : ∃ u, GdU d h (representativeBelow d a x) x u := by
  obtain ⟨z, hz, hK⟩ := ex_z hU a hx
  obtain ⟨u, h1, h2⟩ := approx d h (d.Ad (representativeBelow d a x : 𝒢)⁻¹) z
  refine ⟨u, ?_, (shift d hK _).2 h2⟩
  have := integral_vector_add h1 hz
  rwa [sub_add_cancel] at this
omit hU in
variable (d) in
def chosenKernelCoordinate (a : σ) (h : 𝒢) (x : d.Q.Δ) : d.π.ker := if h' : ∃ u, GdU d h (representativeBelow d a x) x u then h'.choose else 1
theorem GdU_dlow_ufib (a : σ) (h : 𝒢) {x : d.Q.Δ} (hx : x ∈ d.Q.rep a) : GdU d h (representativeBelow d a x) x (chosenKernelCoordinate d a h x) := by
  have h' := ex_u hU a h hx
  unfold chosenKernelCoordinate; rw [dif_pos h']; exact h'.choose_spec
omit hU in
variable (d) in
def RepresentativeFiber (a : σ) (δ : d.P.Δ) : Finset d.Q.Δ := (d.Q.rep a).filter fun x => representativeBelow d a x = δ
omit hU in
variable (d) in
def FiberCoordinates (a : σ) (h : 𝒢) (δ : d.P.Δ) : Finset d.π.ker := (RepresentativeFiber d a δ).image (chosenKernelCoordinate d a h)
omit hU in
theorem mem_representativeFiber {a : σ} {δ : d.P.Δ} {x : d.Q.Δ} : x ∈ RepresentativeFiber d a δ ↔ x ∈ d.Q.rep a ∧ representativeBelow d a x = δ := Finset.mem_filter
theorem ufib_injOn_Fibr (a : σ) (h : 𝒢) (δ : d.P.Δ) {x x' : d.Q.Δ} (hx : x ∈ RepresentativeFiber d a δ) (hx' : x' ∈ RepresentativeFiber d a δ)
    (e : chosenKernelCoordinate d a h x = chosenKernelCoordinate d a h x') : x = x' := by
  obtain ⟨hx1, hx2⟩ := mem_representativeFiber.1 hx
  obtain ⟨hx1', hx2'⟩ := mem_representativeFiber.1 hx'
  have g1 := GdU_dlow_ufib hU a h hx1
  have g2 := GdU_dlow_ufib hU a h hx1'
  rw [hx2] at g1; rw [hx2', ← e] at g2
  have hδ : δ ∈ d.P.rep a := hx2 ▸ (dlow_mem_rep_and_inv_mul_mem hU a hx1).1
  exact (existsUnique_rep_yPt_mul_sc hU a hδ g1.1).unique ⟨hx1, g1.2⟩ ⟨hx1', g2.2⟩
theorem integral_Yh_of_mem_fiberCoordinates {a : σ} {h : 𝒢} {δ : d.P.Δ} {u : d.π.ker} (hu : u ∈ FiberCoordinates d a h δ) : HasIntegralCoordinates (d.AdjointCoordinates₂ h u) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  exact (GdU_dlow_ufib hU a h (mem_representativeFiber.1 hx).1).1
theorem fiberCoordinates_rep (a : σ) (h : 𝒢) {δ : d.P.Δ} (hδ : δ ∈ d.P.rep a) (v : d.π.ker) (hv : HasIntegralCoordinates (d.AdjointCoordinates₂ h v)) :
    ∃! u, u ∈ FiberCoordinates d a h δ ∧ HasIntegralCoordinates (d.Ad (δ : 𝒢)⁻¹ *ᵥ d.AdjointCoordinates₂ h (u⁻¹ * v)) := by
  simp only [Yh_inv_mul_eq_sub]
  obtain ⟨x, ⟨hx, hxK⟩, huniq⟩ := existsUnique_rep_yPt_mul_sc hU a hδ hv
  have hdl : representativeBelow d a x = δ := by
    refine dlow_eq_of_inv_mul_mem hU a hx hδ ?_
    have := pr_mem_K_of_mem d hxK
    rw [map_mul, map_mul, map_inv, pr_yPt_eq_one, d.un.sec, one_mul] at this
    have := inv_mem this; rwa [_root_.mul_inv_rev, inv_inv] at this
  have hxF : x ∈ RepresentativeFiber d a δ := mem_representativeFiber.2 ⟨hx, hdl⟩
  refine ⟨chosenKernelCoordinate d a h x, ⟨Finset.mem_image_of_mem _ hxF, ?_⟩, ?_⟩
  · have g := GdU_dlow_ufib hU a h hx
    rw [hdl] at g
    exact (shift d g.2 _).1 hxK
  · rintro u' ⟨hu', hI⟩
    obtain ⟨x', hx'F, rfl⟩ := Finset.mem_image.1 hu'
    obtain ⟨hx'1, hx'2⟩ := mem_representativeFiber.1 hx'F
    have g := GdU_dlow_ufib hU a h hx'1
    rw [hx'2] at g
    rw [huniq x' ⟨hx'1, (shift d g.2 _).2 hI⟩]
end
end HeckeFiberRepresentatives
end PhiModuleTheory
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace HeckeSumEvaluation
open Classicality Classicality.UnipotentCohomologyStatements PhiModuleTheory.HeckeEvaluationIntegrality PhiModuleTheory.HeckeFiberRepresentatives
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

theorem ev_trans {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (g : Fin (b + 1) → d.π.ker) (u : d.π.ker) (m : 𝔓) :
    (c.1 g).1 (d.Q.ι u * m) = (c.1 fun i => u⁻¹ * g i).1 m := by
  have := c.2.1 u⁻¹ g
  have e : (u⁻¹ • g) = fun i => u⁻¹ * g i := rfl
  rw [e] at this
  rw [this]
  show _ = (𝓕.F.obj (ModuleCat.of A N.X)).ρ (d.π (u⁻¹ : d.π.ker)) ((c.1 g).1 (d.Q.ι ((u⁻¹ : d.π.ker) : Γ)⁻¹ * m))
  rw [show d.π ((u⁻¹ : d.π.ker) : Γ) = 1 from (u⁻¹).2, map_one]
  simp

variable {I₀ : Finset (Fin ρ)} {φ : d.Q.Δ →* d.P.Δ} {χ : d.P.Δ →* ℤ_[p]ˣ} (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ)
  {act : d.P.Δ →* Module.End A N.X} (hN : ∀ δ, N.act δ = act (φ δ))
include hU hN
theorem term {b : ℕ} (c : (uC d.π (inflatedInducedRep d 𝓕 N)).X b) (g : Fin (b + 1) → d.π.ker) (h : 𝒢) (x : d.Q.Δ) (δ : d.P.Δ)
    (u : d.π.ker) (hu : GdU d h δ x u) :
    fm 𝓕.F (N.act x) ((c.1 g).1 (d.sc h * x)) = fm 𝓕.F (act δ) (evalAtSection d 𝓕 N c (h * δ) fun i => u⁻¹ * g i) := by
  unfold evalAtSection
  rw [← ev_trans]
  have hq := hu.2
  have e1 : d.sc h * x * ((x : 𝔓)⁻¹ * (yPt d (d.AdjointCoordinates₂ h u) * d.sc δ)) = d.Q.ι u * d.sc (h * δ) := by
    rw [iota_eq_section_conj_yPt d h u, map_mul]; group
  have e2 := (c.1 g).2 _ hq (d.sc h * x)
  rw [e1] at e2
  rw [← e2]
  show fm 𝓕.F (N.act x) (fm 𝓕.F (N.act _) _) = _
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, hN]
  congr 3
  apply Subtype.ext
  rw [hU.phi]
  show d.pr (x * ((x : 𝔓)⁻¹ * (yPt d (d.AdjointCoordinates₂ h u) * d.sc δ))) = δ
  rw [mul_inv_cancel_left, map_mul, pr_yPt_eq_one, d.un.sec, one_mul]

theorem hecke_sum {b : ℕ} (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (a : σ) (h : 𝒢) (g : Fin (b + 1) → d.π.ker) :
    evalAtSection d 𝓕 N (((X a : MvPolynomial σ R) • c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)).1) h g =
      ∑ δ ∈ d.P.rep a, fm 𝓕.F (act δ) (∑ u ∈ FiberCoordinates d a h δ, evalAtSection d 𝓕 N c.1 (h * δ) fun i => u⁻¹ * g i) := by
  rw [eval_X_smul_eq_hecke_sum, ← Finset.sum_fiberwise_of_maps_to (g := representativeBelow d a) (t := d.P.rep a) (fun x hx => (dlow_mem_rep_and_inv_mul_mem hU a hx).1)]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [map_sum, FiberCoordinates, Finset.sum_image (fun x hx x' hx' e => ufib_injOn_Fibr hU a h δ hx hx' e)]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := mem_representativeFiber.1 hx
  have := GdU_dlow_ufib hU a h hx1
  rw [hx2] at this
  exact term d 𝓕 N hU hN c.1 g h x δ _ this
end
end HeckeSumEvaluation
end PhiModuleTheory
end
end
section

open ChangeOfWeight Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace CorestrictionSumInvariance
open Classicality Classicality.UnipotentCohomologyStatements PhiModuleTheory.HeckeEvaluationIntegrality
section
variable {p : ℕ} [Fact p.Prime] {G T X ι : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X] {ρ : ℕ}

theorem char_sum (a : ℤ_[p] →+* T) (Y : G → Fin ρ → ℚ_[p]) {b : ℕ} (s : Finset ι) (L : ι → X →ₗ[T] X)
    (W : ι → (Fin (b + 1) → G) → X) (f : ι → Subs ρ b → X) (h : ∀ i ∈ s, Char a Y (W i) (f i)) :
    Char a Y (fun g => ∑ i ∈ s, L i (W i g)) (fun I => ∑ i ∈ s, L i (f i I)) := by
  intro γ z hz
  have e1 : antisymmetrise (fun g => ∑ i ∈ s, L i (W i g)) γ = ∑ i ∈ s, L i (antisymmetrise (W i) γ) := by
    unfold antisymmetrise
    simp only [Finset.smul_sum, map_sum, map_zsmul]
    exact Finset.sum_comm
  have e2 : alternatingFormOfCoeffs a (fun I => ∑ i ∈ s, L i (f i I)) z = ∑ i ∈ s, L i (alternatingFormOfCoeffs a (f i) z) := by
    unfold alternatingFormOfCoeffs
    simp only [Finset.smul_sum, map_sum, map_smul]
    exact Finset.sum_comm
  rw [e1, e2]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi γ z hz]

section add
variable (Z : G → Fin ρ → ℚ_[p]) (hZ : ∀ x y, Z (x * y) = Z x + Z y)
include hZ
theorem Z_one : Z 1 = 0 := by
  have := hZ 1 1; rw [mul_one] at this; exact add_eq_left.1 this.symm
theorem Z_inv (x : G) : Z x⁻¹ = -Z x := by
  have := hZ x⁻¹ x; rw [inv_mul_cancel, Z_one Z hZ] at this; exact eq_neg_of_add_eq_zero_left this.symm
theorem integral_coordinates_mul {x y : G} (hx : HasIntegralCoordinates (Z x)) (hy : HasIntegralCoordinates (Z y)) : HasIntegralCoordinates (Z (x * y)) := by
  rw [hZ]; exact integral_vector_add hx hy
theorem integral_coordinates_inv {x : G} (hx : HasIntegralCoordinates (Z x)) : HasIntegralCoordinates (Z x⁻¹) := by
  rw [Z_inv Z hZ]; exact integral_vector_neg hx
theorem integral_inv_mul {x y : G} (hx : HasIntegralCoordinates (Z x)) (hy : HasIntegralCoordinates (Z y)) : HasIntegralCoordinates (Z (x⁻¹ * y)) :=
  integral_coordinates_mul Z hZ (integral_coordinates_inv Z hZ hx) hy
end add

theorem invt_sum (Y Y₁ : G → Fin ρ → ℚ_[p]) (hY : ∀ x y, Y (x * y) = Y x + Y y) (hY₁ : ∀ x y, Y₁ (x * y) = Y₁ x + Y₁ y)
    (S : Finset G) (hS : ∀ x, HasIntegralCoordinates (Y x) → ∃! u, u ∈ S ∧ HasIntegralCoordinates (Y₁ (u⁻¹ * x))) (hSH : ∀ u ∈ S, HasIntegralCoordinates (Y u)) {n : ℕ}
    (w : (Fin n → G) → X) (hw : Invt Y₁ w) : Invt Y (fun g => ∑ u ∈ S, w fun i => u⁻¹ * g i) := by
  intro v hv g
  have hm : ∀ u ∈ S, HasIntegralCoordinates (Y (v⁻¹ * u)) := fun u hu => integral_inv_mul Y hY hv (hSH u hu)
  refine Finset.sum_bij (fun u hu => (hS _ (hm u hu)).exists.choose) (fun u hu => (hS _ (hm u hu)).exists.choose_spec.1)
    ?_ ?_ ?_
  · intro u₁ h₁ u₂ h₂ e
    have s₁ := (hS _ (hm u₁ h₁)).exists.choose_spec.2
    have s₂ := (hS _ (hm u₂ h₂)).exists.choose_spec.2
    rw [e] at s₁
    have k := integral_inv_mul Y₁ hY₁ s₁ s₂
    rw [show ((hS _ (hm u₂ h₂)).exists.choose⁻¹ * (v⁻¹ * u₁))⁻¹ * ((hS _ (hm u₂ h₂)).exists.choose⁻¹ * (v⁻¹ * u₂)) =
      u₁⁻¹ * u₂ by group] at k
    refine (hS u₂ (hSH u₂ h₂)).unique ⟨h₁, k⟩ ⟨h₂, ?_⟩
    rw [inv_mul_cancel, Z_one Y₁ hY₁]; exact integral_vector_zero
  · intro u' hu'
    have hx : HasIntegralCoordinates (Y (v * u')) := integral_coordinates_mul Y hY hv (hSH u' hu')
    obtain ⟨u, ⟨hu, hI⟩, -⟩ := hS _ hx
    refine ⟨u, hu, (hS _ (hm u hu)).unique (hS _ (hm u hu)).exists.choose_spec ⟨hu', ?_⟩⟩
    have := integral_coordinates_inv Y₁ hY₁ hI
    rwa [show (u⁻¹ * (v * u'))⁻¹ = u'⁻¹ * (v⁻¹ * u) by group] at this
  · intro u hu
    have s := (hS _ (hm u hu)).exists.choose_spec.2
    have := hw _ (integral_coordinates_inv Y₁ hY₁ s) fun i => (hS _ (hm u hu)).exists.choose⁻¹ * g i
    rw [← this]
    congr 1; funext i; group

theorem corestriction_sum_cocycle (S : Finset G) {n : ℕ} (w : (Fin n → G) → X) (hw : IntegralDuality.alternatingFaceSum n w = 0) :
    IntegralDuality.alternatingFaceSum n (fun g => ∑ u ∈ S, w fun i => u⁻¹ * g i) = 0 := by
  funext x
  simp only [IntegralDuality.alternatingFaceSum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  have := congrFun hw fun i => u⁻¹ * x i
  simpa [IntegralDuality.alternatingFaceSum] using this
end
end CorestrictionSumInvariance
end PhiModuleTheory
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial Matrix
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace AlternatingEvaluationVanishing
open Classicality Classicality.UnipotentCohomologyStatements PhiModuleTheory.HeckeEvaluationIntegrality PhiModuleTheory.HeckeFiberRepresentatives PhiModuleTheory.HeckeSumEvaluation PhiModuleTheory.CorestrictionSumInvariance
section
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ)

def evAt (m : 𝔓) : (Rep.res d.π.ker.subtype (inflatedInducedRep d 𝓕 N)).V →+ 𝓕.V N.X where
  toFun f := (f : IndS d.Q (𝓕.F ⋙ Rep.resFunctor d.π) N).1 m
  map_zero' := rfl
  map_add' _ _ := rfl

theorem alternatingSum_evh_eq_zero {b : ℕ} (c : LinearMap.ker ((uC d.π (inflatedInducedRep d 𝓕 N)).d b)) (h : 𝒢) :
    IntegralDuality.alternatingFaceSum (b + 1) (evalAtSection d 𝓕 N c.1 h) = 0 := by
  funext x
  have h0 : ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c.1).1 x = 0 := by rw [LinearMap.mem_ker.1 c.2]; rfl
  have h1 : ((uC d.π (inflatedInducedRep d 𝓕 N)).d b c.1).1 x = IntegralDuality.alternatingFaceSum (b + 1) c.1.1 x := if_pos trivial
  rw [h1] at h0
  have h2 := congrArg (evAt d 𝓕 N (d.sc h)) h0
  rw [map_zero] at h2
  refine Eq.trans ?_ h2
  simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
  rfl
end
end AlternatingEvaluationVanishing
end PhiModuleTheory

namespace Classicality.UnipotentCohomologyStatements
open PhiModuleTheory.HeckeEvaluationIntegrality PhiModuleTheory.HeckeFiberRepresentatives PhiModuleTheory.HeckeSumEvaluation PhiModuleTheory.CorestrictionSumInvariance PhiModuleTheory.AlternatingEvaluationVanishing
theorem heckeOnMainCoefficient_holds (hSp : T.CoSpec) (hCr : T.CoresL) (hAL : T.ShapiroLatticeCohomology) : T.HeckeOnMainCoefficient := by
  intro p _ A R Γ Γ' 𝔓 𝒢 σ _ _ _ _ _ _ _ ρ d 𝓕 I₀ φ χ N act k hU hG hN a h x
  induction x using Submodule.Quotient.induction_on with
  | H c => ?_
  obtain ⟨hQL, hkill, hInv, hChar, -, -, -⟩ := hSp p A Γ Γ' 𝔓 𝒢 σ σ ρ d N k I₀.card hG R 𝓕
  have hAL' := (hAL p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (hQL h) hkill I₀.card).1
  have hYeq : ∀ δ : 𝒢, d.AdjointCoordinates₂ (h * δ) = fun x => d.Ad δ⁻¹ *ᵥ d.AdjointCoordinates₂ h x := fun δ => funext fun x => Yh_mul_left_eq_Ad_mulVec d h δ x
  have hex : ∀ δ ∈ d.P.rep a, ∃ g, Char (𝓕.az p) (d.AdjointCoordinates₂ h)
      (fun g => ∑ u ∈ FiberCoordinates d a h δ, evalAtSection d 𝓕 N c.1 (h * δ) fun i => u⁻¹ * g i) g := fun δ hδ => by
    refine (hAL' _ ?_ (corestriction_sum_cocycle _ _ (alternatingSum_evh_eq_zero d 𝓕 N c _))).1
    refine invt_sum _ _ (Yh_map_mul d h) (Yh_map_mul d (h * δ)) _ ?_ (fun u hu => integral_Yh_of_mem_fiberCoordinates hU hu) _ (hInv c.1 _)
    intro v hv
    rw [hYeq]
    exact fiberCoordinates_rep hU a h hδ v hv
  choose! gg hgg using hex
  have hcor : ∀ δ ∈ d.P.rep a, gg δ ⟨I₀, rfl⟩ =
      𝓕.az p (χ δ) • coef d 𝓕 N I₀.card (h * δ) (Submodule.Quotient.mk c) ⟨I₀, rfl⟩ := fun δ hδ => by
    obtain ⟨v, hv⟩ := hU.chi δ
    have hw := hInv c.1 (h * δ)
    have hc := (hChar c (h * δ) _).2 rfl
    rw [hYeq] at hw hc
    exact hCr p d.π.ker R (𝓕.V N.X) ρ (𝓕.az p) (d.AdjointCoordinates₂ h) k (hQL h) hkill I₀ (d.Ad δ) (d.Ad (δ : 𝒢)⁻¹) (χ δ) v
      (FiberCoordinates d a h δ) _ _ (gg δ) (by rw [← map_mul, mul_inv_cancel, map_one]) (hU.blk δ δ.2) (hU.con δ δ.2)
      (hU.exp δ δ.2) hv (fun u hu => integral_Yh_of_mem_fiberCoordinates hU hu) (fiberCoordinates_rep hU a h hδ) hw (alternatingSum_evh_eq_zero d 𝓕 N c _) hc (hgg δ hδ)
  have htot : Char (𝓕.az p) (d.AdjointCoordinates₂ h) (evalAtSection d 𝓕 N (((X a : MvPolynomial σ R) • c : LinearMap.ker _).1) h)
      (fun I => ∑ δ ∈ d.P.rep a, fm 𝓕.F (act δ) (gg δ I)) := by
    have e : evalAtSection d 𝓕 N (((X a : MvPolynomial σ R) • c : LinearMap.ker _).1) h =
        fun g => ∑ δ ∈ d.P.rep a, fm 𝓕.F (act δ) (∑ u ∈ FiberCoordinates d a h δ, evalAtSection d 𝓕 N c.1 (h * δ) fun i => u⁻¹ * g i) :=
      funext fun g => hecke_sum d 𝓕 N hU hN c a h g
    rw [e]
    exact char_sum _ _ _ (fun δ => fm 𝓕.F (act δ)) _ gg hgg
  have hcoef := (hChar ((X a : MvPolynomial σ R) • c) h _).1 htot
  show coef d 𝓕 N I₀.card h (Submodule.Quotient.mk ((X a : MvPolynomial σ R) • c)) ⟨I₀, rfl⟩ = _
  rw [hcoef]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [hcor δ hδ, map_smul]
end Classicality.UnipotentCohomologyStatements
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace SubsetMinorChangeOfBasis
open Classicality.UnipotentCohomologyStatements

section mat
variable {R : Type} [CommRing R] {m k : ℕ}

def increasingEnumeration (s : Subs m k) : Fin k → Fin m := fun a => s.1.orderEmbOfFin s.2 a

def enumMinor (s u : Subs m k) (M : Matrix (Fin m) (Fin m) R) : R := (M.submatrix (increasingEnumeration s) (increasingEnumeration u)).det

theorem increasingEnumeration_injective (s : Subs m k) : Function.Injective (increasingEnumeration s) :=
  (s.1.orderEmbOfFin s.2).injective

theorem increasingEnumeration_mem (s : Subs m k) (i : Fin k) : increasingEnumeration s i ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _

theorem exists_increasingEnumeration_eq (s : Subs m k) {x : Fin m} (hx : x ∈ s.1) : ∃ i, increasingEnumeration s i = x := by
  have : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi⟩

theorem exists_mem_not (s u : Subs m k) (h : s ≠ u) : ∃ x ∈ s.1, x ∉ u.1 := by
  by_contra hc
  push Not at hc
  exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [s.2, u.2])))

theorem det_mul_expand (X : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (X * B).det = ∑ f : Fin k → Fin m, (∏ j, B (f j) j) * (X.submatrix id f).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem det_sub_noninj (X : Matrix (Fin k) (Fin m) R) (f : Fin k → Fin m)
    (hf : ¬ Function.Injective f) : (X.submatrix id f).det = 0 := by
  obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 hf
  exact det_zero_of_column_eq ab (fun j => by simp [e])

theorem image_comp_perm (t : Subs m k) (σ : Equiv.Perm (Fin k)) :
    univ.image (increasingEnumeration t ∘ σ) = t.1 := by
  rw [← image_image, image_univ_equiv]
  exact image_orderEmbOfFin_univ t.1 t.2

theorem sum_regroup {M : Type} [AddCommMonoid M] (T : (Fin k → Fin m) → M)
    (hT : ∀ f, ¬ Function.Injective f → T f = 0) :
    ∑ f, T f = ∑ t : Subs m k, ∑ σ : Equiv.Perm (Fin k), T (increasingEnumeration t ∘ σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => increasingEnumeration x.1 ∘ x.2) (fun _ _ _ => mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · rintro ⟨t, σ⟩ _ _ ⟨t', σ'⟩ _ _ h
    have ht : t = t' := Subtype.ext (by
      rw [← image_comp_perm t σ, ← image_comp_perm t' σ']
      exact congrArg (fun g => univ.image g) h)
    subst ht
    exact Prod.ext rfl (Equiv.ext fun j => increasingEnumeration_injective t (congrFun h j))
  · intro f _ hf
    have hinj : Function.Injective f := by
      by_contra h; exact hf (hT f h)
    let t : Subs m k := ⟨univ.image f, by rw [card_image_of_injective _ hinj]; simp⟩
    have hm : ∀ j, ∃ a, increasingEnumeration t a = f j := fun j => exists_increasingEnumeration_eq t (by simp [t])
    choose g hg using hm
    have gi : Function.Injective g := fun a b h => hinj (by rw [← hg a, ← hg b, h])
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
    have e : increasingEnumeration t ∘ σ = f := funext fun j => hg j
    exact ⟨(t, σ), mem_univ _, by show T (increasingEnumeration t ∘ σ) ≠ 0; rw [e]; exact hf, e⟩

theorem minor_mul (Z : Matrix (Fin k) (Fin m) R) (N : Matrix (Fin m) (Fin m) R) (u : Subs m k) :
    ((Z * N).submatrix id (increasingEnumeration u)).det = ∑ t, (Z.submatrix id (increasingEnumeration t)).det * enumMinor t u N := by
  rw [submatrix_mul Z N id id (increasingEnumeration u) Function.bijective_id, submatrix_id_id, det_mul_expand]
  rw [sum_regroup _ (fun f hf => by rw [det_sub_noninj _ f hf, mul_zero])]
  refine sum_congr rfl fun t _ => ?_
  have e1 : ∀ σ : Equiv.Perm (Fin k),
      (Z.submatrix id (increasingEnumeration t ∘ σ)).det = Equiv.Perm.sign σ * (Z.submatrix id (increasingEnumeration t)).det :=
    fun σ => by rw [← det_permute']; rfl
  simp only [e1]
  rw [enumMinor, det_apply' (N.submatrix (increasingEnumeration t) (increasingEnumeration u)), Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Function.comp_apply, id]
  ring

theorem enumMinor_mul (M N : Matrix (Fin m) (Fin m) R) (s u : Subs m k) :
    enumMinor s u (M * N) = ∑ t, enumMinor s t M * enumMinor t u N := by
  have e : (M * N).submatrix (increasingEnumeration s) (increasingEnumeration u) = (M.submatrix (increasingEnumeration s) id * N).submatrix id (increasingEnumeration u) := by
    ext i j; simp [mul_apply]
  rw [enumMinor, e, minor_mul]
  rfl

theorem enumMinor_smul_one (c : R) (s u : Subs m k) :
    enumMinor s u (c • (1 : Matrix (Fin m) (Fin m) R)) = if s = u then c ^ k else 0 := by
  split_ifs with h
  · subst h
    have e : (c • (1 : Matrix (Fin m) (Fin m) R)).submatrix (increasingEnumeration s) (increasingEnumeration s) = c • (1 : Matrix (Fin k) (Fin k) R) := by
      ext i j; simp [one_apply, (increasingEnumeration_injective s).eq_iff]
    rw [enumMinor, e, det_smul, det_one, mul_one, Fintype.card_fin]
  · obtain ⟨x, hx, hxu⟩ := exists_mem_not s u h
    obtain ⟨i, rfl⟩ := exists_increasingEnumeration_eq s hx
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    have : increasingEnumeration s i ≠ increasingEnumeration u j := fun e => hxu (e ▸ increasingEnumeration_mem u j)
    simp [one_apply, this]

theorem enumMinor_row_ne (M : Matrix (Fin m) (Fin m) R) (I t : Subs m k) (hM : ∀ i ∈ I.1, ∀ j ∉ I.1, M i j = 0)
    (h : t ≠ I) : enumMinor I t M = 0 := by
  obtain ⟨x, hx, hxI⟩ := exists_mem_not t I h
  obtain ⟨j, rfl⟩ := exists_increasingEnumeration_eq t hx
  exact det_eq_zero_of_column_eq_zero j fun i => hM _ (increasingEnumeration_mem I i) _ hxI

theorem enumMinor_self (M : Matrix (Fin m) (Fin m) R) (I : Subs m k) :
    enumMinor I I M = (M.submatrix ((↑) : I.1 → Fin m) (↑)).det := by
  let e : Fin k ≃ I.1 := (I.1.orderIsoOfFin I.2).toEquiv
  have : M.submatrix (increasingEnumeration I) (increasingEnumeration I) = (M.submatrix ((↑) : I.1 → Fin m) (↑)).submatrix e e := by
    ext i j; simp [e, increasingEnumeration]
  rw [enumMinor, this, det_submatrix_equiv_self]

theorem det_block (M : Matrix (Fin m) (Fin m) R) (I : Finset (Fin m)) (h : ∀ i, i ∉ I → ∀ j, j ∈ I → M i j = 0)
    (h1 : ∀ i, i ∉ I → ∀ j, j ∉ I → M i j = if i = j then 1 else 0) :
    M.det = (M.submatrix ((↑) : I → Fin m) (↑)).det := by
  rw [twoBlockTriangular_det M (· ∈ I) h]
  have e2 : toSquareBlockProp M (fun i => ¬ i ∈ I) = 1 := by
    ext i j
    simp only [toSquareBlockProp, toBlock_apply, one_apply, Subtype.ext_iff]
    exact h1 i i.2 j j.2
  rw [e2, det_one, mul_one]
  have hm : toSquareBlockProp M (· ∈ I) = M.submatrix ((↑) : I → Fin m) (↑) := by ext i j; rfl
  rw [hm]
  exact congrArg (fun (q : Fintype I) => @det I _ q R _ (M.submatrix ((↑) : I → Fin m) (↑))) (Subsingleton.elim _ _)

end mat

section ds
variable {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}

theorem minor_eq_det_submatrix (z : Fin b → Fin ρ → ℤ_[p]) (I : Subs ρ b) :
    columnMinor₂ z I = ((Matrix.of z).submatrix id (increasingEnumeration I)).det := rfl

def changeCoordinatesCoeff (a : ℤ_[p] →+* T) (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (F : Subs ρ b → X) : Subs ρ b → X :=
  fun t => ∑ I, a (enumMinor t I Nᵀ) • F I

theorem dsum_mulVec_eq_chgC (a : ℤ_[p] →+* T) (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (F : Subs ρ b → X)
    (z : Fin b → Fin ρ → ℤ_[p]) : alternatingFormOfCoeffs a F (fun j => N *ᵥ z j) = alternatingFormOfCoeffs a (changeCoordinatesCoeff a N F) z := by
  have hm : ∀ I : Subs ρ b, columnMinor₂ (fun j => N *ᵥ z j) I = ∑ t, columnMinor₂ z t * enumMinor t I Nᵀ := by
    intro I
    have : (Matrix.of fun j => N *ᵥ z j) = Matrix.of z * Nᵀ := by
      ext j c; simp [mulVec, dotProduct, mul_apply, mul_comm]
    rw [minor_eq_det_submatrix, this, minor_mul]
    rfl
  simp only [alternatingFormOfCoeffs, changeCoordinatesCoeff, hm, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

end ds

end SubsetMinorChangeOfBasis
end PhiModuleTheory
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace LatticeCoboundaryCorestriction
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.SubsetMinorChangeOfBasis

section grp
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ}

theorem rationalLattice_map_mul {Y : G → Fin ρ → ℚ_[p]} (h : IsRationalLattice Y) (x y : G) : Y (x * y) = Y x + Y y := by
  obtain ⟨e, B, -, hY⟩ := h
  have hx : x = e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm x))) := by simp
  have hy : y = e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm y))) := by simp
  have hxy : x * y = e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm x) + Multiplicative.toAdd (e.symm y))) := by
    rw [ofAdd_add, map_mul, ← hx, ← hy]
  rw [hxy, hY]
  conv_rhs => rw [hx, hy, hY, hY]
  rw [← mulVec_add]
  congr 1

theorem rationalLattice_mul_comm {Y : G → Fin ρ → ℚ_[p]} (h : IsRationalLattice Y) (x y : G) : x * y = y * x := by
  obtain ⟨e, B, -, -⟩ := h
  have hx : x = e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm x))) := by simp
  have hy : y = e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm y))) := by simp
  have := mul_comm (e.symm x) (e.symm y)
  rw [← map_mul, ← map_mul] at this
  exact e.symm.injective this

theorem add_one {Y : G → Fin ρ → ℚ_[p]} (h : ∀ x y, Y (x * y) = Y x + Y y) : Y 1 = 0 := by
  have := h 1 1
  simp only [mul_one] at this
  exact left_eq_add.mp this |>.symm ▸ rfl

theorem add_inv {Y : G → Fin ρ → ℚ_[p]} (h : ∀ x y, Y (x * y) = Y x + Y y) (x : G) : Y x⁻¹ = - Y x := by
  have := h x⁻¹ x
  rw [inv_mul_cancel, add_one h] at this
  exact (neg_eq_of_add_eq_zero_left this.symm).symm

theorem integral_zero_vector : HasIntegralCoordinates (0 : Fin ρ → ℚ_[p]) := fun i => by simp

theorem integral_add_of_integral {u v : Fin ρ → ℚ_[p]} (hu : HasIntegralCoordinates u) (hv : HasIntegralCoordinates v) : HasIntegralCoordinates (u + v) := fun i =>
  (Padic.nonarchimedean _ _).trans (max_le (hu i) (hv i))

theorem integral_neg_of_integral {u : Fin ρ → ℚ_[p]} (hu : HasIntegralCoordinates u) : HasIntegralCoordinates (-u) := fun i => by simpa using hu i

theorem norm_sum_le_one {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  Finset.sum_induction f (fun x => ‖x‖ ≤ 1)
    (fun x y hx hy => (Padic.nonarchimedean _ _).trans (max_le hx hy)) (by simp) h

theorem integral_mulVec_of_norm_le_one {P : Matrix (Fin ρ) (Fin ρ) ℚ_[p]} (hP : ∀ i k, ‖P i k‖ ≤ 1) {v : Fin ρ → ℚ_[p]}
    (hv : HasIntegralCoordinates v) : HasIntegralCoordinates (P *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]
  exact norm_sum_le_one _ _ fun k _ => by rw [norm_mul]; exact mul_le_one₀ (hP i k) (norm_nonneg _) (hv k)

theorem integral_mul_of_additive {Y : G → Fin ρ → ℚ_[p]} (h : ∀ x y, Y (x * y) = Y x + Y y) {x y : G} (hx : HasIntegralCoordinates (Y x))
    (hy : HasIntegralCoordinates (Y y)) : HasIntegralCoordinates (Y (x * y)) := by rw [h]; exact integral_add_of_integral hx hy

theorem integral_inv_of_additive {Y : G → Fin ρ → ℚ_[p]} (h : ∀ x y, Y (x * y) = Y x + Y y) {x : G} (hx : HasIntegralCoordinates (Y x)) :
    HasIntegralCoordinates (Y x⁻¹) := by rw [add_inv h]; exact integral_neg_of_integral hx

end grp

section corestrictionSum
variable {G X : Type} [Group G] [AddCommGroup X]

def IsLeftInvariantUnder (L : G → Prop) {n : ℕ} (w : (Fin n → G) → X) : Prop := ∀ u, L u → ∀ g, w (fun i => u * g i) = w g

def corestrictionSum (S : Finset G) {n : ℕ} (w : (Fin n → G) → X) : (Fin n → G) → X := fun x => ∑ u ∈ S, w fun i => u⁻¹ * x i

theorem corestrictionSum_alternatingSum (S : Finset G) (n : ℕ) (g : (Fin n → G) → X) : corestrictionSum S (IntegralDuality.alternatingFaceSum n g) = IntegralDuality.alternatingFaceSum n (corestrictionSum S g) := by
  funext x
  simp only [corestrictionSum, IntegralDuality.alternatingFaceSum, Finset.smul_sum]
  exact Finset.sum_comm

theorem cor_sub (S : Finset G) {n : ℕ} (w w' : (Fin n → G) → X) : corestrictionSum S (w - w') = corestrictionSum S w - corestrictionSum S w' := by
  funext x; simp [corestrictionSum, Finset.sum_sub_distrib]

theorem cor_map {X2 : Type} [AddCommGroup X2] (φ : X →+ X2) (S : Finset G) {n : ℕ} (w : (Fin n → G) → X) :
    corestrictionSum S (fun x => φ (w x)) = fun x => φ (corestrictionSum S w x) := by
  funext x; simp [corestrictionSum, map_sum]

theorem cor_smul {T : Type} [CommRing T] [Module T X] (r : T) (S : Finset G) {n : ℕ} (w : (Fin n → G) → X) :
    corestrictionSum S (r • w) = r • corestrictionSum S w := by
  funext x; simp [corestrictionSum, Finset.smul_sum]

theorem cor_const (L : G → Prop) (hL : ∀ u, L u → L u⁻¹) (S : Finset G) (hS : ∀ u ∈ S, L u) {n : ℕ}
    (w : (Fin n → G) → X) (hw : IsLeftInvariantUnder L w) : corestrictionSum S w = S.card • w := by
  funext x
  simp only [corestrictionSum, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun u hu => hw u⁻¹ (hL u (hS u hu)) x, Finset.sum_const]

theorem isLeftInvariantUnder_corestrictionSum (L L1 : G → Prop) (hLm : ∀ x y, L x → L y → L (x * y)) (hLi : ∀ u, L u → L u⁻¹)
    (hL1 : ∀ u, L1 u → L1 u⁻¹) (S : Finset G) (hS : ∀ u ∈ S, L u)
    (huq : ∀ x, L x → ∃! u, u ∈ S ∧ L1 (u⁻¹ * x)) {n : ℕ} (g : (Fin n → G) → X) (hg : IsLeftInvariantUnder L1 g) :
    IsLeftInvariantUnder L (corestrictionSum S g) := by
  intro h hh x
  let pick : G → G := fun y => Classical.epsilon fun s => s ∈ S ∧ L1 (s⁻¹ * y)
  have ps : ∀ y, L y → pick y ∈ S ∧ L1 ((pick y)⁻¹ * y) := fun y hy =>
    Classical.epsilon_spec (huq y hy).exists
  have pu : ∀ y u, L y → u ∈ S → L1 (u⁻¹ * y) → pick y = u := fun y u hy hu h1 =>
    (huq y hy).unique (ps y hy) ⟨hu, h1⟩
  simp only [corestrictionSum]
  refine Finset.sum_nbij' (fun u => pick (h⁻¹ * u)) (fun s => pick (h * s))
    (fun u hu => (ps _ (hLm _ _ (hLi _ hh) (hS u hu))).1) (fun s hs => (ps _ (hLm _ _ hh (hS s hs))).1) ?_ ?_ ?_
  · intro u hu
    have hs := ps _ (hLm _ _ (hLi _ hh) (hS u hu))
    refine pu _ _ (hLm _ _ hh (hS _ hs.1)) hu ?_
    have e : u⁻¹ * (h * pick (h⁻¹ * u)) = ((pick (h⁻¹ * u))⁻¹ * (h⁻¹ * u))⁻¹ := by group
    rw [e]; exact hL1 _ hs.2
  · intro s hs
    have hu := ps _ (hLm _ _ hh (hS s hs))
    refine pu _ _ (hLm _ _ (hLi _ hh) (hS _ hu.1)) hs ?_
    have e : s⁻¹ * (h⁻¹ * pick (h * s)) = ((pick (h * s))⁻¹ * (h * s))⁻¹ := by group
    rw [e]; exact hL1 _ hu.2
  · intro u hu
    have hs := ps _ (hLm _ _ (hLi _ hh) (hS u hu))
    have ht := hL1 _ hs.2
    show g (fun i => u⁻¹ * (h * x i)) = g (fun i => (pick (h⁻¹ * u))⁻¹ * x i)
    rw [← hg _ ht (fun i => (pick (h⁻¹ * u))⁻¹ * x i)]
    congr 1
    funext i
    group

end corestrictionSum


section alg
variable {p : ℕ} [Fact p.Prime] {G T X : Type} [Group G] [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}

theorem antisymmetrise_sub (w w' : (Fin (b + 1) → G) → X) (γ : Fin b → G) : antisymmetrise (w - w') γ = antisymmetrise w γ - antisymmetrise w' γ := by
  simp [antisymmetrise, smul_sub, Finset.sum_sub_distrib]

theorem antisymmetrise_smul (r : T) (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) : antisymmetrise (r • w) γ = r • antisymmetrise w γ := by
  simp only [antisymmetrise, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _

theorem antisymmetrise_nsmul (n : ℕ) (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) : antisymmetrise (n • w) γ = n • antisymmetrise w γ := by
  simp only [antisymmetrise, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _

theorem antisymmetrise_map {X2 : Type} [AddCommGroup X2] (φ : X →+ X2) (w : (Fin (b + 1) → G) → X) (γ : Fin b → G) :
    antisymmetrise (fun x => φ (w x)) γ = φ (antisymmetrise w γ) := by
  simp [antisymmetrise, map_sum, map_zsmul]

theorem minorSum_sub (a : ℤ_[p] →+* T) (f f' : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (f - f') z = alternatingFormOfCoeffs a f z - alternatingFormOfCoeffs a f' z := by
  simp [alternatingFormOfCoeffs, smul_sub, Finset.sum_sub_distrib]

theorem minorSum_smul₂ (a : ℤ_[p] →+* T) (r : T) (f : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (r • f) z = r • alternatingFormOfCoeffs a f z := by
  simp only [alternatingFormOfCoeffs, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _

theorem dsum_map_nsmul (a : ℤ_[p] →+* T) (n : ℕ) (f : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (n • f) z = n • alternatingFormOfCoeffs a f z := by
  simp only [alternatingFormOfCoeffs, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _

theorem minorSum_zero (a : ℤ_[p] →+* T) (z : Fin b → Fin ρ → ℤ_[p]) : alternatingFormOfCoeffs a (0 : Subs ρ b → X) z = 0 := by
  simp [alternatingFormOfCoeffs]

theorem minorSum_map {T2 X2 : Type} [CommRing T2] [AddCommGroup X2] [Module T2 X2] (a : ℤ_[p] →+* T)
    (a2 : ℤ_[p] →+* T2) (φ : X →+ X2) (hφ : ∀ r x, φ (a r • x) = a2 r • φ x) (f : Subs ρ b → X)
    (z : Fin b → Fin ρ → ℤ_[p]) : alternatingFormOfCoeffs a2 (fun I => φ (f I)) z = φ (alternatingFormOfCoeffs a f z) := by
  simp [alternatingFormOfCoeffs, map_sum, hφ]

variable {a : ℤ_[p] →+* T} {Y : G → Fin ρ → ℚ_[p]}

theorem char_sub {w w' : (Fin (b + 1) → G) → X} {f f' : Subs ρ b → X} (h : Char a Y w f) (h' : Char a Y w' f') :
    Char a Y (w - w') (f - f') := fun γ z hz => by rw [antisymmetrise_sub, minorSum_sub, h γ z hz, h' γ z hz]

theorem char_smul (r : T) {w : (Fin (b + 1) → G) → X} {f : Subs ρ b → X} (h : Char a Y w f) :
    Char a Y (r • w) (r • f) := fun γ z hz => by rw [antisymmetrise_smul, minorSum_smul₂, h γ z hz]

theorem char_nsmul (n : ℕ) {w : (Fin (b + 1) → G) → X} {f : Subs ρ b → X} (h : Char a Y w f) :
    Char a Y (n • w) (n • f) := fun γ z hz => by rw [antisymmetrise_nsmul, dsum_map_nsmul, h γ z hz]

theorem char_map {T2 X2 : Type} [CommRing T2] [AddCommGroup X2] [Module T2 X2] (a2 : ℤ_[p] →+* T2)
    (φ : X →+ X2) (hφ : ∀ r x, φ (a r • x) = a2 r • φ x) {w : (Fin (b + 1) → G) → X} {f : Subs ρ b → X}
    (h : Char a Y w f) : Char a2 Y (fun x => φ (w x)) (fun I => φ (f I)) := fun γ z hz => by
  rw [antisymmetrise_map, minorSum_map a a2 φ hφ, h γ z hz]

theorem char_unique (hU : (∀ f : Subs ρ b → X, (∀ z, alternatingFormOfCoeffs a f z = 0) → f = 0) ∧
    ∀ (z : Fin b → Fin ρ → ℤ_[p]) (m : ℕ), ∃ (γ : Fin b → G) (z' : Fin b → Fin ρ → ℤ_[p]), (∀ j i, Y (γ j) i = z' j i) ∧
      (∀ j i, (p : ℤ_[p]) ^ m ∣ z' j i - z j i) ∧ ∀ f : Subs ρ b → X, alternatingFormOfCoeffs a f z' = alternatingFormOfCoeffs a f z)
    {w : (Fin (b + 1) → G) → X} {f f' : Subs ρ b → X} (h : Char a Y w f) (h' : Char a Y w f') : f = f' := by
  have := hU.1 (f - f') fun z => by
    obtain ⟨γ, z', hz, -, he⟩ := hU.2 z 0
    rw [← he, minorSum_sub, ← h γ z' hz, ← h' γ z' hz, sub_self]
  exact sub_eq_zero.mp this

theorem integral_coe_padicInt (v : Fin ρ → ℤ_[p]) : HasIntegralCoordinates (fun i => (v i : ℚ_[p])) := fun i => PadicInt.norm_le_one _

theorem char_chg {Y2 : G → Fin ρ → ℚ_[p]} (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p])
    (hN : ∀ x, HasIntegralCoordinates (Y2 x) → Y x = N.map PadicInt.Coe.ringHom *ᵥ Y2 x)
    {w : (Fin (b + 1) → G) → X} {F : Subs ρ b → X} (h : Char a Y w F) : Char a Y2 w (changeCoordinatesCoeff a N F) := by
  intro γ z hz
  rw [← dsum_mulVec_eq_chgC]
  refine h γ _ fun j k => ?_
  have e : Y2 (γ j) = fun i => (z j i : ℚ_[p]) := funext fun i => hz j i
  rw [hN _ (by rw [e]; exact integral_coe_padicInt _), e]
  exact (RingHom.map_mulVec PadicInt.Coe.ringHom N (z j) k).symm

theorem invt_of {Y2 : G → Fin ρ → ℚ_[p]} (hsub : ∀ u, HasIntegralCoordinates (Y2 u) → HasIntegralCoordinates (Y u)) {n : ℕ}
    {w : (Fin n → G) → X} (hw : Invt Y w) : Invt Y2 w := fun u hu g => hw u (hsub u hu) g

theorem cobd_cor {Y2 : G → Fin ρ → ℚ_[p]} (S : Finset G)
    (hinv : ∀ (n : ℕ) (g : (Fin n → G) → X), Invt Y2 g → Invt Y (corestrictionSum S g)) :
    ∀ (b : ℕ) (w : (Fin (b + 1) → G) → X), Cobd Y2 b w → Cobd Y b (corestrictionSum S w)
  | 0, w, hc => by
    have hc' : w = 0 := hc
    show corestrictionSum S w = 0
    subst hc'
    funext x; simp [corestrictionSum]
  | b + 1, w, hc => by
    obtain ⟨g, hg, rfl⟩ := hc
    exact ⟨corestrictionSum S g, hinv _ g hg, (corestrictionSum_alternatingSum S _ g).symm⟩

end alg


end LatticeCoboundaryCorestriction
end PhiModuleTheory
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace PadicIntMatrixDeterminant
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.SubsetMinorChangeOfBasis

section blk
variable {p : ℕ} [Fact p.Prime] {ρ : ℕ} (I₀ : Finset (Fin ρ)) (D D' : Matrix (Fin ρ) (Fin ρ) ℚ_[p])

def matM : Matrix (Fin ρ) (Fin ρ) ℚ_[p] := fun i k => if i ∈ I₀ then D' i k else if i = k then 1 else 0
def identityOffRows : Matrix (Fin ρ) (Fin ρ) ℚ_[p] := fun i k => if i ∈ I₀ then D i k else if i = k then 1 else 0
def identityOnRows : Matrix (Fin ρ) (Fin ρ) ℚ_[p] := fun i k => if i ∈ I₀ then (if i = k then 1 else 0) else D' i k

variable {I₀ D D'}

theorem blk_inv (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) :
    ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D' i k = 0 := by
  let Pr : Matrix (Fin ρ) (Fin ρ) ℚ_[p] := diagonal fun i => if i ∈ I₀ then 1 else 0
  have hc : Pr * D = D * Pr := by
    ext i k
    simp only [Pr, diagonal_mul, mul_diagonal]
    by_cases hi : i ∈ I₀ <;> by_cases hk : k ∈ I₀
    · simp [hi, hk]
    · simp [hi, hk, hb i k (by simp [hi, hk])]
    · simp [hi, hk, hb i k (by simp [hi, hk])]
    · simp [hi, hk]
  have hD'D : D' * D = 1 := mul_eq_one_comm.mp hDD
  have key : D' * Pr = Pr * D' := by
    calc D' * Pr = D' * Pr * (D * D') := by rw [hDD, Matrix.mul_one]
      _ = D' * (Pr * D) * D' := by simp only [Matrix.mul_assoc]
      _ = D' * (D * Pr) * D' := by rw [hc]
      _ = Pr * D' := by rw [← Matrix.mul_assoc D' D Pr, hD'D, Matrix.one_mul]
  intro i k hik
  have e := congrFun (congrFun key i) k
  simp only [Pr, diagonal_mul, mul_diagonal] at e
  by_cases hi : i ∈ I₀ <;> by_cases hk : k ∈ I₀ <;> simp_all

theorem matP_mul_matM (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) :
    identityOffRows I₀ D * matM I₀ D' = 1 := by
  ext i k
  simp only [mul_apply, identityOffRows, matM]
  by_cases hi : i ∈ I₀
  · simp only [hi, if_true]
    have : ∀ j, D i j * (if j ∈ I₀ then D' j k else if j = k then 1 else 0) = D i j * D' j k := by
      intro j
      by_cases hj : j ∈ I₀
      · simp [hj]
      · rw [hb i j (by simp [hi, hj])]; simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← mul_apply, hDD]
  · simp only [hi, if_false]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), zero_mul]) (by simp)]
    simp [hi, one_apply]

theorem matQ_mul_matM (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) :
    identityOnRows I₀ D' * matM I₀ D' = D' := by
  have hb' := blk_inv hDD hb
  ext i k
  simp only [mul_apply, identityOnRows, matM]
  by_cases hi : i ∈ I₀
  · simp only [hi, if_true]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), zero_mul]) (by simp)]
    simp [hi]
  · simp only [hi, if_false]
    have : ∀ j, D' i j * (if j ∈ I₀ then D' j k else if j = k then 1 else 0) = D' i j * (if j = k then 1 else 0) := by
      intro j
      by_cases hj : j ∈ I₀
      · rw [hb' i j (by simp [hi, hj])]; simp
      · simp [hj]
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp

theorem norm_identityOffRows_le_one (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) (i k : Fin ρ) : ‖identityOffRows I₀ D i k‖ ≤ 1 := by
  simp only [identityOffRows]
  split_ifs with h1 h2
  · exact hDi i h1 k
  · simp
  · simp

theorem norm_identityOnRows_le_one (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) (i k : Fin ρ) : ‖identityOnRows I₀ D' i k‖ ≤ 1 := by
  simp only [identityOnRows]
  split_ifs with h1 h2
  · simp
  · simp
  · exact hD'i i h1 k

def integralIdentityOffRows (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) : Matrix (Fin ρ) (Fin ρ) ℤ_[p] := fun i k => ⟨identityOffRows I₀ D i k, norm_identityOffRows_le_one hDi i k⟩
def integralIdentityOnRows (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) : Matrix (Fin ρ) (Fin ρ) ℤ_[p] := fun i k => ⟨identityOnRows I₀ D' i k, norm_identityOnRows_le_one hD'i i k⟩

theorem integralIdentityOffRows_map (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) : (integralIdentityOffRows hDi).map PadicInt.Coe.ringHom = identityOffRows I₀ D := by
  ext i k; rfl

theorem integralIdentityOnRows_map (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) : (integralIdentityOnRows hD'i).map PadicInt.Coe.ringHom = identityOnRows I₀ D' := by
  ext i k; rfl

theorem integralIdentityOffRows_transpose_eq_zero (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) : ∀ i ∈ I₀, ∀ j ∉ I₀, (integralIdentityOffRows hDi)ᵀ i j = 0 := by
  intro i hi j hj
  apply Subtype.ext
  show identityOffRows I₀ D j i = 0
  simp only [identityOffRows, hj, if_false]
  rw [if_neg]; rintro rfl; exact hj hi

theorem integralIdentityOnRows_transpose_eq_zero (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0)
    (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) : ∀ i ∈ I₀, ∀ j ∉ I₀, (integralIdentityOnRows hD'i)ᵀ i j = 0 := by
  intro i hi j hj
  apply Subtype.ext
  show identityOnRows I₀ D' j i = 0
  simp only [identityOnRows, hj, if_false]
  exact blk_inv hDD hb j i (by simp [hi, hj])

theorem enumMinor_integralIdentityOnRows (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) :
    enumMinor (⟨I₀, rfl⟩ : Subs ρ I₀.card) ⟨I₀, rfl⟩ (integralIdentityOnRows hD'i)ᵀ = 1 := by
  rw [enumMinor_self]
  have : ((integralIdentityOnRows hD'i)ᵀ.submatrix (Subtype.val : {x // x ∈ I₀} → Fin ρ) (Subtype.val : {x // x ∈ I₀} → Fin ρ)) = 1 := by
    ext i j
    rw [one_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; apply Subtype.ext; show identityOnRows I₀ D' i i = 1; simp [identityOnRows, i.2]
    · rw [if_neg h]; apply Subtype.ext; show identityOnRows I₀ D' j i = 0
      have h' : (j : Fin ρ) ≠ i := fun e => h (Subtype.ext e.symm)
      simp [identityOnRows, j.2, h']
  rw [this, det_one]

theorem enumMinor_integralIdentityOffRows (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) :
    enumMinor (⟨I₀, rfl⟩ : Subs ρ I₀.card) ⟨I₀, rfl⟩ (integralIdentityOffRows hDi)ᵀ = ((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑)).det := by
  rw [enumMinor_self, ← det_transpose]
  rfl

theorem det_integralIdentityOffRows (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) :
    (integralIdentityOffRows hDi).det = ((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑)).det := by
  refine det_block _ I₀ (fun i hi j hj => ?_) (fun i hi j hj => ?_)
  · apply Subtype.ext
    show identityOffRows I₀ D i j = ((0 : ℤ_[p]) : ℚ_[p])
    simp only [identityOffRows, hi, if_false]
    rw [if_neg]; · rfl
    rintro rfl; exact hi hj
  · apply Subtype.ext
    show identityOffRows I₀ D i j = ((if i = j then (1 : ℤ_[p]) else 0 : ℤ_[p]) : ℚ_[p])
    simp only [identityOffRows, hi, if_false]
    split_ifs <;> rfl

theorem coe_det_submatrix_integralIdentityOffRows (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) :
    (((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑)).det : ℚ_[p]) = (D.submatrix ((↑) : I₀ → Fin ρ) (↑)).det := by
  have := RingHom.map_det (PadicInt.Coe.ringHom (p := p)) ((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑))
  rw [show (PadicInt.Coe.ringHom (p := p)) (((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑)).det) =
    (((integralIdentityOffRows hDi).submatrix ((↑) : I₀ → Fin ρ) (↑)).det : ℚ_[p]) from rfl] at this
  rw [this]
  congr 1
  ext i j
  show identityOffRows I₀ D i j = D i j
  simp [identityOffRows, i.2]

end blk


end PadicIntMatrixDeterminant
end PhiModuleTheory
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace LatticeIndexCharacter
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.SubsetMinorChangeOfBasis PhiModuleTheory.LatticeCoboundaryCorestriction PhiModuleTheory.PadicIntMatrixDeterminant

section mid
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ} {I₀ : Finset (Fin ρ)} {D D' : Matrix (Fin ρ) (Fin ρ) ℚ_[p]}

theorem matM_mulVec_apply (y : Fin ρ → ℚ_[p]) (i : Fin ρ) :
    (matM I₀ D' *ᵥ y) i = if i ∈ I₀ then (D' *ᵥ y) i else y i := by
  by_cases hi : i ∈ I₀
  · simp [matM, mulVec, dotProduct, hi]
  · simp [matM, mulVec, dotProduct, hi]

theorem rel_p (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) (y : Fin ρ → ℚ_[p]) :
    y = identityOffRows I₀ D *ᵥ (matM I₀ D' *ᵥ y) := by
  rw [mulVec_mulVec, matP_mul_matM hDD hb, one_mulVec]

theorem rel_q (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) (y : Fin ρ → ℚ_[p]) :
    D' *ᵥ y = identityOnRows I₀ D' *ᵥ (matM I₀ D' *ᵥ y) := by
  rw [mulVec_mulVec, matQ_mul_matM hDD hb]

theorem matM_mulVec_matP_mulVec (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) (y : Fin ρ → ℚ_[p]) :
    matM I₀ D' *ᵥ (identityOffRows I₀ D *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_eq_one_comm.mp (matP_mul_matM hDD hb), one_mulVec]

theorem rationalLattice_matM_mulVec (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) {Y : G → Fin ρ → ℚ_[p]}
    (hQ : IsRationalLattice Y) : IsRationalLattice fun x => matM I₀ D' *ᵥ Y x := by
  obtain ⟨e, B, hB, hY⟩ := hQ
  refine ⟨e, matM I₀ D' * B, ?_, fun x => by show matM I₀ D' *ᵥ Y _ = _; rw [hY, mulVec_mulVec]⟩
  rw [det_mul]
  have h1 : (matM I₀ D').det * (identityOffRows I₀ D).det = 1 := by
    rw [← det_mul, mul_eq_one_comm.mp (matP_mul_matM hDD hb), det_one]
  exact (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)).mul hB

theorem integral_matM_mulVec {y : Fin ρ → ℚ_[p]} (hy : HasIntegralCoordinates y) (hy' : HasIntegralCoordinates (D' *ᵥ y)) : HasIntegralCoordinates (matM I₀ D' *ᵥ y) := by
  intro i
  rw [matM_mulVec_apply]
  split_ifs
  · exact hy' i
  · exact hy i

theorem integral_of_integral_matM_mulVec (hDD : D * D' = 1) (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0)
    (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) {y : Fin ρ → ℚ_[p]}
    (hm : HasIntegralCoordinates (matM I₀ D' *ᵥ y)) : HasIntegralCoordinates y ∧ HasIntegralCoordinates (D' *ᵥ y) := by
  constructor
  · rw [rel_p hDD hb y]; exact integral_mulVec_of_norm_le_one (norm_identityOffRows_le_one hDi) hm
  · rw [rel_q hDD hb y]; exact integral_mulVec_of_norm_le_one (norm_identityOnRows_le_one hD'i) hm

end mid

section card
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ : ℕ} {I₀ : Finset (Fin ρ)} {D D' : Matrix (Fin ρ) (Fin ρ) ℚ_[p]}

def toPadicIntVector (y : Fin ρ → ℚ_[p]) (h : HasIntegralCoordinates y) : Fin ρ → ℤ_[p] := fun i => ⟨y i, h i⟩

theorem coe_toPadicIntVector (y : Fin ρ → ℚ_[p]) (h : HasIntegralCoordinates y) : (fun i => (toPadicIntVector y h i : ℚ_[p])) = y := rfl

theorem coe_mulVec (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (c : Fin ρ → ℤ_[p]) :
    (fun i => ((N *ᵥ c) i : ℚ_[p])) = N.map PadicInt.Coe.ringHom *ᵥ fun i => (c i : ℚ_[p]) :=
  funext fun i => RingHom.map_mulVec PadicInt.Coe.ringHom N c i

theorem chi_int (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1) (χ : ℤ_[p]ˣ) (v : ℕ)
    (hχ : ((χ : ℤ_[p]) : ℚ_[p]) * (D.submatrix ((↑) : I₀ → Fin ρ) (↑)).det = (p : ℚ_[p]) ^ v) :
    (χ : ℤ_[p]) * (integralIdentityOffRows hDi).det = (p : ℤ_[p]) ^ v := by
  apply Subtype.ext
  show ((((χ : ℤ_[p]) * (integralIdentityOffRows hDi).det : ℤ_[p])) : ℚ_[p]) = (((p : ℤ_[p]) ^ v : ℤ_[p]) : ℚ_[p])
  rw [PadicInt.coe_mul, det_integralIdentityOffRows, coe_det_submatrix_integralIdentityOffRows, hχ, PadicInt.coe_pow, PadicInt.coe_natCast]

theorem card_S (hCD : T.LatticeIndexFormula) {Y : G → Fin ρ → ℚ_[p]} (hQ : IsRationalLattice Y) (hDD : D * D' = 1)
    (hb : ∀ i k, ¬ (i ∈ I₀ ↔ k ∈ I₀) → D i k = 0) (hDi : ∀ i ∈ I₀, ∀ k, ‖D i k‖ ≤ 1)
    (hD'i : ∀ i ∉ I₀, ∀ k, ‖D' i k‖ ≤ 1) (χ : ℤ_[p]ˣ) (v : ℕ)
    (hχ : ((χ : ℤ_[p]) : ℚ_[p]) * (D.submatrix ((↑) : I₀ → Fin ρ) (↑)).det = (p : ℚ_[p]) ^ v)
    (S : Finset G) (hS : ∀ u ∈ S, HasIntegralCoordinates (Y u))
    (huq : ∀ x, HasIntegralCoordinates (Y x) → ∃! u, u ∈ S ∧ HasIntegralCoordinates (D' *ᵥ Y (u⁻¹ * x)))
    (hA : ∀ c : Fin ρ → ℤ_[p], ∃ (x : G) (c' : Fin ρ → ℤ_[p]), (∀ i, Y x i = c' i) ∧ ∀ i, (p : ℤ_[p]) ^ v ∣ c' i - c i) :
    S.card = p ^ v := by
  have hadd := rationalLattice_map_mul hQ
  set P := integralIdentityOffRows hDi with hP
  have hcard := hCD p (Fin ρ) P χ v (chi_int hDi χ v hχ)
  rw [← hcard]
  let Φ : S → (Fin ρ → ℤ_[p]) ⧸ LinearMap.range P.mulVecLin := fun u => Submodule.Quotient.mk (toPadicIntVector _ (hS u.1 u.2))
  have key : ∀ x, HasIntegralCoordinates (Y x) → HasIntegralCoordinates (matM I₀ D' *ᵥ Y x) → ∃ e : Fin ρ → ℤ_[p], Y x = fun i => ((P *ᵥ e) i : ℚ_[p]) := by
    intro x hx hm
    refine ⟨toPadicIntVector _ hm, ?_⟩
    rw [coe_mulVec, coe_toPadicIntVector, hP, integralIdentityOffRows_map]
    exact rel_p hDD hb _
  have hbij : Function.Bijective Φ := by
    constructor
    · rintro ⟨u1, h1⟩ ⟨u2, h2⟩ he
      rw [Submodule.Quotient.eq] at he
      obtain ⟨c, hc⟩ := he
      have hc' : Y (u2⁻¹ * u1) = identityOffRows I₀ D *ᵥ fun i => (c i : ℚ_[p]) := by
        rw [hadd, add_inv hadd, ← integralIdentityOffRows_map hDi, ← coe_mulVec]
        funext i
        have := congrFun hc i
        simp only [mulVecLin_apply] at this
        rw [← hP, this, Pi.sub_apply, PadicInt.coe_sub]
        simp only [Pi.add_apply, Pi.neg_apply]
        show -Y u2 i + Y u1 i = Y u1 i - Y u2 i
        ring
      have hm : HasIntegralCoordinates (matM I₀ D' *ᵥ Y (u2⁻¹ * u1)) := by
        rw [hc', matM_mulVec_matP_mulVec hDD hb]; exact fun i => PadicInt.norm_le_one _
      have hx := hS u1 h1
      have q1 : u1 ∈ S ∧ HasIntegralCoordinates (D' *ᵥ Y (u1⁻¹ * u1)) := ⟨h1, by rw [inv_mul_cancel, add_one hadd, mulVec_zero]; exact integral_zero_vector⟩
      have q2 : u2 ∈ S ∧ HasIntegralCoordinates (D' *ᵥ Y (u2⁻¹ * u1)) := ⟨h2, (integral_of_integral_matM_mulVec hDD hb hDi hD'i hm).2⟩
      exact Subtype.ext ((huq u1 hx).unique q1 q2)
    · intro q
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, c', hx, hdiv⟩ := hA c
      choose t ht using hdiv
      have hxi : HasIntegralCoordinates (Y x) := by
        have : Y x = fun i => (c' i : ℚ_[p]) := funext hx
        rw [this]; exact fun i => PadicInt.norm_le_one _
      obtain ⟨u, ⟨huS, hu1⟩, -⟩ := huq x hxi
      have hux : HasIntegralCoordinates (Y (u⁻¹ * x)) := integral_mul_of_additive hadd (integral_inv_of_additive hadd (hS u huS)) hxi
      obtain ⟨e, he⟩ := key _ hux (integral_matM_mulVec hux hu1)
      refine ⟨⟨u, huS⟩, ?_⟩
      rw [Submodule.Quotient.eq]
      refine ⟨(χ : ℤ_[p]) • (P.adjugate *ᵥ t) - e, ?_⟩
      rw [mulVecLin_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        smul_smul, chi_int hDi χ v hχ]
      funext i
      have h1 := congrFun he i
      rw [hadd, add_inv hadd, Pi.add_apply, Pi.neg_apply, hx] at h1
      have h2 := congrArg (fun r : ℤ_[p] => (r : ℚ_[p])) (ht i)
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h2
      apply PadicInt.ext
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, Pi.sub_apply, PadicInt.coe_sub]
      show (p : ℚ_[p]) ^ v * (t i : ℚ_[p]) - ((P *ᵥ e) i : ℚ_[p]) = Y u i - (c i : ℚ_[p])
      linear_combination h1 - h2
  rw [← Nat.card_eq_of_bijective Φ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

end card


end LatticeIndexCharacter
end PhiModuleTheory
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace AlternatingSumPushforward
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.SubsetMinorChangeOfBasis PhiModuleTheory.LatticeCoboundaryCorestriction

section aux
variable {G X : Type} [Group G] [AddCommGroup X] {ρ : ℕ} {p : ℕ} [Fact p.Prime]

theorem alternatingSum_smul {T : Type} [CommRing T] [Module T X] (r : T) (n : ℕ) (g : (Fin n → G) → X) :
    IntegralDuality.alternatingFaceSum n (r • g) = r • IntegralDuality.alternatingFaceSum n g := by
  funext x
  simp only [IntegralDuality.alternatingFaceSum, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem alternatingSum_map {X2 : Type} [AddCommGroup X2] (φ : X →+ X2) (n : ℕ) (g : (Fin n → G) → X) :
    IntegralDuality.alternatingFaceSum n (fun x => φ (g x)) = fun x => φ (IntegralDuality.alternatingFaceSum n g x) := by
  funext x
  simp [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]

theorem invt_sub {Y : G → Fin ρ → ℚ_[p]} {n : ℕ} {w w' : (Fin n → G) → X} (h : Invt Y w) (h' : Invt Y w') :
    Invt Y (w - w') := fun u hu g => by simp [h u hu g, h' u hu g]

theorem invt_smul {T : Type} [CommRing T] [Module T X] (r : T) {Y : G → Fin ρ → ℚ_[p]} {n : ℕ}
    {w : (Fin n → G) → X} (h : Invt Y w) : Invt Y (r • w) := fun u hu g => by simp [h u hu g]

theorem invt_map {X2 : Type} [AddCommGroup X2] (φ : X →+ X2) {Y : G → Fin ρ → ℚ_[p]} {n : ℕ}
    {w : (Fin n → G) → X} (h : Invt Y w) : Invt Y (fun x => φ (w x)) := fun u hu g => by simp [h u hu g]

end aux

section univ
variable {p : ℕ} [Fact p.Prime] {ρ b : ℕ}

abbrev PadicIntModPow (p K : ℕ) [Fact p.Prime] : Type := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ K}

theorem padicIntModPow_smul (K : ℕ) (r : ℤ_[p]) (q : PadicIntModPow p K) : r • q = Ideal.Quotient.mk _ r * q := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

theorem torsion_padicIntModPow_pow_smul_eq_zero (K : ℕ) (y : Subs ρ b → PadicIntModPow p K) : (p : ℤ_[p]) ^ K • y = 0 := by
  funext J
  rw [Pi.smul_apply, padicIntModPow_smul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
  rfl

theorem row_adj (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (I₀ : Subs ρ b) (hrow : ∀ i ∈ I₀.1, ∀ j ∉ I₀.1, Nᵀ i j = 0)
    (J : Subs ρ b) : enumMinor I₀ I₀ Nᵀ * enumMinor I₀ J (adjugate Nᵀ) = if I₀ = J then Nᵀ.det ^ b else 0 := by
  have h := enumMinor_mul Nᵀ (adjugate Nᵀ) I₀ J
  rw [mul_adjugate, enumMinor_smul_one] at h
  rw [h, Finset.sum_eq_single I₀ (fun t _ ht => by rw [enumMinor_row_ne _ _ _ hrow ht, zero_mul]) (by simp)]

theorem chg_adj (K : ℕ) (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) :
    changeCoordinatesCoeff (RingHom.id ℤ_[p]) N (fun I J => (Ideal.Quotient.mk _ (enumMinor I J (adjugate Nᵀ)) : PadicIntModPow p K)) =
      (Nᵀ.det ^ b) • fun (J : Subs ρ b) => (Pi.single J 1 : Subs ρ b → PadicIntModPow p K) := by
  funext t J
  have h := enumMinor_mul Nᵀ (adjugate Nᵀ) t J
  rw [mul_adjugate, enumMinor_smul_one] at h
  simp only [changeCoordinatesCoeff, Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, padicIntModPow_smul, ← map_mul, ← map_sum, ← h]
  by_cases htJ : t = J
  · subst htJ; simp
  · rw [if_neg htJ, Pi.single_apply, if_neg (Ne.symm htJ)]; simp

theorem dvd_extract (χ : ℤ_[p]ˣ) (δ y : ℤ_[p]) (v n k : ℕ) (hχ : (χ : ℤ_[p]) * δ = (p : ℤ_[p]) ^ v)
    (h : (p : ℤ_[p]) ^ (k + v * n) ∣ δ ^ n * y) : (p : ℤ_[p]) ^ k ∣ y := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hδ : δ = ((χ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ v := by
    rw [← hχ, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hδ, mul_pow, ← pow_mul, pow_add, mul_comm (((χ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ n), mul_assoc,
    mul_comm ((p : ℤ_[p]) ^ k)] at h
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).mp h
  have h3 := h2.mul_left ((χ : ℤ_[p]) ^ n)
  rwa [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at h3

end univ


section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ρ b : ℕ}

theorem univ_cor (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) {Y Ym : G → Fin ρ → ℚ_[p]} (hQ : IsRationalLattice Y)
    (hQm : IsRationalLattice Ym) (hsub : ∀ u, HasIntegralCoordinates (Ym u) → HasIntegralCoordinates (Y u)) (N : Matrix (Fin ρ) (Fin ρ) ℤ_[p])
    (hN : ∀ x, HasIntegralCoordinates (Ym x) → Y x = N.map PadicInt.Coe.ringHom *ᵥ Ym x) (I₀ : Subs ρ b)
    (hrow : ∀ i ∈ I₀.1, ∀ j ∉ I₀.1, Nᵀ i j = 0) (χ : ℤ_[p]ˣ) (v : ℕ)
    (hχ : (χ : ℤ_[p]) * enumMinor I₀ I₀ Nᵀ = (p : ℤ_[p]) ^ v) (hdet : Nᵀ.det = enumMinor I₀ I₀ Nᵀ) (S : Finset G)
    (hS : ∀ u ∈ S, HasIntegralCoordinates (Y u)) (hcard : S.card = p ^ v)
    (huq : ∀ x, HasIntegralCoordinates (Y x) → ∃! u, u ∈ S ∧ HasIntegralCoordinates (Ym (u⁻¹ * x))) (k : ℕ) :
    ∃ (w₀ : (Fin (b + 1) → G) → (Subs ρ b → PadicIntModPow p (k + v * (b + 1))))
      (G₀ : Subs ρ b → Subs ρ b → PadicIntModPow p (k + v * (b + 1))),
      Invt Ym w₀ ∧ IntegralDuality.alternatingFaceSum _ w₀ = 0 ∧ Char (RingHom.id ℤ_[p]) Ym w₀ (fun J => Pi.single J 1) ∧
      Char (RingHom.id ℤ_[p]) Y (corestrictionSum S w₀) G₀ ∧
      ∀ J, ∃ r : ℤ_[p], G₀ I₀ J = Ideal.Quotient.mk _ ((if J = I₀ then (χ : ℤ_[p]) else 0) + (p : ℤ_[p]) ^ k * r) := by
  set K := k + v * (b + 1) with hK
  have hX : ∀ y : Subs ρ b → PadicIntModPow p K, (p : ℤ_[p]) ^ K • y = 0 := torsion_padicIntModPow_pow_smul_eq_zero K
  have haY := rationalLattice_map_mul hQ
  have haM := rationalLattice_map_mul hQm
  have hinv : ∀ (n : ℕ) (g : (Fin n → G) → (Subs ρ b → PadicIntModPow p K)), Invt Ym g → Invt Y (corestrictionSum S g) := fun n g hg =>
    isLeftInvariantUnder_corestrictionSum (fun u => HasIntegralCoordinates (Y u)) (fun u => HasIntegralCoordinates (Ym u)) (fun x y hx hy => integral_mul_of_additive haY hx hy)
      (fun u hu => integral_inv_of_additive haY hu) (fun u hu => integral_inv_of_additive haM hu) S hS huq g hg
  obtain ⟨hLm1, hLm2⟩ := hL p G ℤ_[p] (Subs ρ b → PadicIntModPow p K) ρ (RingHom.id _) Ym K hQm hX b
  obtain ⟨hL1, hL2⟩ := hL p G ℤ_[p] (Subs ρ b → PadicIntModPow p K) ρ (RingHom.id _) Y K hQ hX b
  have hUY := hU p G ℤ_[p] (Subs ρ b → PadicIntModPow p K) ρ (RingHom.id _) Y K hQ hX b
  obtain ⟨w₀, hw₀i, hw₀c, hw₀⟩ := hLm2 fun J => Pi.single J 1
  obtain ⟨W₀, hWi, hWc, hW⟩ := hL2 fun I J => (Ideal.Quotient.mk _ (enumMinor I J (adjugate Nᵀ)) : PadicIntModPow p K)
  set c := Nᵀ.det ^ b with hc
  have hWm : Char (RingHom.id ℤ_[p]) Ym W₀ (c • fun J => Pi.single J 1) := by
    rw [hc, ← chg_adj]; exact char_chg N hN hW
  have hdiff : Char (RingHom.id ℤ_[p]) Ym (c • w₀ - W₀) 0 := by
    have := char_sub (char_smul c hw₀) hWm
    rwa [sub_self] at this
  have hcob : Cobd Ym b (c • w₀ - W₀) := (hLm1 _ (invt_sub (invt_smul c hw₀i) (invt_of hsub hWi))
    (by rw [IntegralDuality.alternatingFaceSum_sub, alternatingSum_smul, hw₀c, hWc, smul_zero, sub_zero])).2 hdiff
  have hcor0 : Char (RingHom.id ℤ_[p]) Y (corestrictionSum S (c • w₀ - W₀)) 0 :=
    hZ p G ℤ_[p] (Subs ρ b → PadicIntModPow p K) ρ (RingHom.id _) Y K hQ hX b _ (cobd_cor S hinv b _ hcob)
  obtain ⟨G₀, hG₀⟩ := (hL1 (corestrictionSum S w₀) (hinv _ w₀ hw₀i) (by rw [← corestrictionSum_alternatingSum, hw₀c]; funext x; simp [corestrictionSum])).1
  have hWc' : corestrictionSum S W₀ = S.card • W₀ :=
    cor_const (fun u => HasIntegralCoordinates (Y u)) (fun u hu => integral_inv_of_additive haY hu) S hS W₀ hWi
  have hsum : Char (RingHom.id ℤ_[p]) Y (corestrictionSum S (c • w₀ - W₀))
      (c • G₀ - S.card • fun I J => (Ideal.Quotient.mk _ (enumMinor I J (adjugate Nᵀ)) : PadicIntModPow p K)) := by
    rw [cor_sub, cor_smul, hWc']
    exact char_sub (char_smul c hG₀) (char_nsmul _ hW)
  have heq := char_unique hUY hsum hcor0
  refine ⟨w₀, G₀, hw₀i, hw₀c, hw₀, hG₀, fun J => ?_⟩
  have hJ := congrFun (congrFun (sub_eq_zero.mp heq) I₀) J
  simp only [Pi.smul_apply, padicIntModPow_smul, hcard] at hJ
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (G₀ I₀ J)
  rw [← hg, ← map_mul, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hJ
  have hr := row_adj N I₀ hrow J
  set δ := enumMinor I₀ I₀ Nᵀ with hδ
  have key : (p : ℤ_[p]) ^ K ∣ δ ^ (b + 1) * (g - if J = I₀ then (χ : ℤ_[p]) else 0) := by
    have h2 := hJ.mul_left δ
    convert h2 using 1
    rw [hdet] at hr
    rw [hc, hdet]
    push_cast
    by_cases hIJ : J = I₀
    · subst hIJ
      rw [if_pos rfl] at hr ⊢
      linear_combination ((p : ℤ_[p]) ^ v) * hr - δ ^ b * hχ
    · rw [if_neg (Ne.symm hIJ)] at hr
      rw [if_neg hIJ]
      linear_combination ((p : ℤ_[p]) ^ v) * hr
  obtain ⟨r, hr'⟩ := dvd_extract χ δ _ v (b + 1) k hχ key
  refine ⟨r, ?_⟩
  rw [← hg]
  congr 1
  linear_combination hr'

end


section push
variable {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}
  (a : ℤ_[p] →+* T) {k K : ℕ}

def padicIntModPowSMul (q : PadicIntModPow p K) (x : X) : X := a (Function.surjInv Ideal.Quotient.mk_surjective q) • x

variable {a}

theorem kill_pow (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (s : ℤ_[p]) (x : X) :
    a ((p : ℤ_[p]) ^ K * s) • x = 0 := by
  rw [map_mul, map_pow, map_natCast, mul_comm, mul_smul, ← Nat.sub_add_cancel hkK, pow_add, mul_smul, hX, smul_zero,
    smul_zero]

theorem padicIntModPowSMul_mk (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (r : ℤ_[p]) (x : X) :
    padicIntModPowSMul a (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ K}) r) x = a r • x := by
  have h := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ K}))
    (Ideal.Quotient.mk _ r)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨s, hs⟩ := h
  rw [padicIntModPowSMul, ← sub_eq_zero, ← sub_smul, ← map_sub, hs, kill_pow hkK hX]

theorem padicIntModPowSMul_mk_add (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (c r : ℤ_[p]) (x : X) :
    padicIntModPowSMul a (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ K}) (c + (p : ℤ_[p]) ^ k * r)) x = a c • x := by
  rw [padicIntModPowSMul_mk hkK hX, map_add, add_smul, map_mul, map_pow, map_natCast, mul_comm, mul_smul, hX, smul_zero, add_zero]

def push (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (f₁ : Subs ρ b → X) : (Subs ρ b → PadicIntModPow p K) →+ X where
  toFun y := ∑ J, padicIntModPowSMul a (y J) (f₁ J)
  map_zero' := by
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [Pi.zero_apply, ← map_zero (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ K})), padicIntModPowSMul_mk hkK hX, map_zero, zero_smul]
  map_add' y y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y J)
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (y' J)
    rw [Pi.add_apply, ← hr, ← hr', ← map_add, padicIntModPowSMul_mk hkK hX, padicIntModPowSMul_mk hkK hX, padicIntModPowSMul_mk hkK hX, map_add, add_smul]

theorem push_apply (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (f₁ : Subs ρ b → X) (y : Subs ρ b → PadicIntModPow p K) :
    push (a := a) hkK hX f₁ y = ∑ J, padicIntModPowSMul a (y J) (f₁ J) := rfl

theorem push_smul (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (f₁ : Subs ρ b → X) (r : ℤ_[p])
    (y : Subs ρ b → PadicIntModPow p K) : push (a := a) hkK hX f₁ (RingHom.id ℤ_[p] r • y) = a r • push (a := a) hkK hX f₁ y := by
  rw [push_apply, push_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y J)
  rw [Pi.smul_apply, RingHom.id_apply, padicIntModPow_smul, ← hs, ← map_mul, padicIntModPowSMul_mk hkK hX, padicIntModPowSMul_mk hkK hX, map_mul, mul_smul]

theorem push_single (hkK : k ≤ K) (hX : ∀ x : X, (p : T) ^ k • x = 0) (f₁ : Subs ρ b → X) :
    (fun J => push (a := a) hkK hX f₁ (Pi.single J 1)) = f₁ := by
  funext J
  rw [push_apply, Finset.sum_eq_single J]
  · rw [Pi.single_eq_same, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ K})), padicIntModPowSMul_mk hkK hX, map_one, one_smul]
  · intro J' _ hJ'
    rw [Pi.single_eq_of_ne hJ', ← map_zero (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ K})), padicIntModPowSMul_mk hkK hX, map_zero,
      zero_smul]
  · simp

end push


end AlternatingSumPushforward
end PhiModuleTheory
end
end
section

open Matrix Finset
open scoped Classical

noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements
open PhiModuleTheory.SubsetMinorChangeOfBasis PhiModuleTheory.LatticeCoboundaryCorestriction PhiModuleTheory.PadicIntMatrixDeterminant PhiModuleTheory.LatticeIndexCharacter PhiModuleTheory.AlternatingSumPushforward

theorem coresL_holds (hZ : T.AntisymmetrizationKillsCoboundaries) (hU : T.AlternatingCoefficientsUnique) (hL : T.ShapiroLatticeCohomology) (hCD : T.LatticeIndexFormula) : T.CoresL := by
  intro p _ G Tr X _ _ _ _ ρ a Y k hQ hX I₀ D D' χ v S w f g hDD hb hDi hD'i hχ hS huq hw hwc hf hg
  set I₀s : Subs ρ I₀.card := ⟨I₀, rfl⟩ with hI₀s
  have haY := rationalLattice_map_mul hQ
  set Ym : G → Fin ρ → ℚ_[p] := fun x => matM I₀ D' *ᵥ Y x with hYm
  have hQm : IsRationalLattice Ym := rationalLattice_matM_mulVec hDD hb hQ
  have hmid : ∀ x, HasIntegralCoordinates (Ym x) → HasIntegralCoordinates (Y x) ∧ HasIntegralCoordinates (D' *ᵥ Y x) := fun x h => integral_of_integral_matM_mulVec hDD hb hDi hD'i h
  have hN : ∀ x, HasIntegralCoordinates (Ym x) → Y x = (integralIdentityOffRows hDi).map PadicInt.Coe.ringHom *ᵥ Ym x := fun x _ => by
    rw [integralIdentityOffRows_map]; exact rel_p hDD hb (Y x)
  have hNq : ∀ x, HasIntegralCoordinates (Ym x) → D' *ᵥ Y x = (integralIdentityOnRows hD'i).map PadicInt.Coe.ringHom *ᵥ Ym x := fun x _ => by
    rw [integralIdentityOnRows_map]; exact rel_q hDD hb (Y x)
  have hχz : (χ : ℤ_[p]) * enumMinor I₀s I₀s (integralIdentityOffRows hDi)ᵀ = (p : ℤ_[p]) ^ v := by
    rw [enumMinor_integralIdentityOffRows, ← det_integralIdentityOffRows]; exact chi_int hDi χ v hχ
  have hdet : (integralIdentityOffRows hDi)ᵀ.det = enumMinor I₀s I₀s (integralIdentityOffRows hDi)ᵀ := by rw [det_transpose, enumMinor_integralIdentityOffRows, det_integralIdentityOffRows]
  have hA : ∀ c : Fin ρ → ℤ_[p], ∃ (x : G) (c' : Fin ρ → ℤ_[p]), (∀ i, Y x i = c' i) ∧
      ∀ i, (p : ℤ_[p]) ^ v ∣ c' i - c i := by
    intro c
    obtain ⟨γ, z', h1, h2, -⟩ := (hU p G Tr X ρ a Y k hQ hX 1).2 (fun _ => c) v
    exact ⟨γ 0, z' 0, h1 0, h2 0⟩
  have hcard := card_S hCD hQ hDD hb hDi hD'i χ v hχ S hS huq hA
  have huq' : ∀ x, HasIntegralCoordinates (Y x) → ∃! u, u ∈ S ∧ HasIntegralCoordinates (Ym (u⁻¹ * x)) := by
    intro x hx
    obtain ⟨u, ⟨hu, h1⟩, hun⟩ := huq x hx
    have hux : ∀ u, u ∈ S → HasIntegralCoordinates (Y (u⁻¹ * x)) := fun u hu => integral_mul_of_additive haY (integral_inv_of_additive haY (hS u hu)) hx
    exact ⟨u, ⟨hu, integral_matM_mulVec (hux u hu) h1⟩, fun u' ⟨hu', h1'⟩ => hun u' ⟨hu', (hmid _ h1').2⟩⟩
  obtain ⟨w₀, G₀, hw0i, hw0c, hw0, hG0, hG0v⟩ := univ_cor hZ hU hL hQ hQm (fun u h => (hmid u h).1) (integralIdentityOffRows hDi) hN
    I₀s (integralIdentityOffRows_transpose_eq_zero hDi) χ v hχz hdet S hS hcard huq' k
  have hw1 : Char a Ym w (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f) := char_chg (integralIdentityOnRows hD'i) hNq hf
  have hwm : Invt Ym w := invt_of (fun u h => (hmid u h).2) hw
  have hf1 : changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f I₀s = f I₀s := by
    simp only [changeCoordinatesCoeff]
    rw [Finset.sum_eq_single I₀s (fun t _ ht => by rw [enumMinor_row_ne _ _ _ (integralIdentityOnRows_transpose_eq_zero hDD hb hD'i) ht, map_zero, zero_smul])
      (by simp), enumMinor_integralIdentityOnRows, map_one, one_smul]
  have hkK : k ≤ k + v * (I₀.card + 1) := Nat.le_add_right _ _
  have hps := push_single (a := a) hkK hX (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f)
  have hφ := push_smul (a := a) hkK hX (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f)
  have hpa := push_apply (a := a) hkK hX (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f)
  set φ := push (a := a) hkK hX (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f) with hφdef
  have hPw : Char a Ym (fun x => φ (w₀ x)) (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f) := by
    have := char_map a φ hφ hw0
    rwa [hps] at this
  have hdiff : Char a Ym (w - fun x => φ (w₀ x)) 0 := by
    have := char_sub hw1 hPw
    rwa [sub_self] at this
  have hLm := (hL p G Tr X ρ a Ym k hQm hX I₀.card).1
  have hcob : Cobd Ym I₀.card (w - fun x => φ (w₀ x)) :=
    (hLm _ (invt_sub hwm (invt_map φ hw0i)) (by rw [IntegralDuality.alternatingFaceSum_sub, alternatingSum_map, hw0c, hwc]; funext x; simp)).2 hdiff
  have hinv : ∀ (n : ℕ) (g : (Fin n → G) → X), Invt Ym g → Invt Y (corestrictionSum S g) := fun n g hg =>
    isLeftInvariantUnder_corestrictionSum (fun u => HasIntegralCoordinates (Y u)) (fun u => HasIntegralCoordinates (Ym u)) (fun x y hx hy => integral_mul_of_additive haY hx hy)
      (fun u hu => integral_inv_of_additive haY hu) (fun u hu => integral_inv_of_additive (rationalLattice_map_mul hQm) hu) S hS huq' g hg
  have hcor0 : Char a Y (corestrictionSum S (w - fun x => φ (w₀ x))) 0 :=
    hZ p G Tr X ρ a Y k hQ hX I₀.card _ (cobd_cor S hinv _ _ hcob)
  have hφG : Char a Y (corestrictionSum S fun x => φ (w₀ x)) fun I => φ (G₀ I) := by
    rw [cor_map]; exact char_map a φ hφ hG0
  have hg' : Char a Y (corestrictionSum S w) g := hg
  have hgg : Char a Y (corestrictionSum S fun x => φ (w₀ x)) g := by
    have := char_sub hg' hcor0
    rwa [cor_sub, sub_sub_cancel, sub_zero] at this
  have hgeq := char_unique (hU p G Tr X ρ a Y k hQ hX I₀.card) hgg hφG
  show g I₀s = a χ • f I₀s
  rw [hgeq]
  show φ (G₀ I₀s) = a χ • f I₀s
  rw [hpa]
  have he : ∀ J, padicIntModPowSMul a (G₀ I₀s J) (changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f J) = a (if J = I₀s then (χ : ℤ_[p]) else 0) • changeCoordinatesCoeff a (integralIdentityOnRows hD'i) f J :=
    fun J => by obtain ⟨r, hr⟩ := hG0v J; rw [hr, padicIntModPowSMul_mk_add hkK hX]
  rw [Finset.sum_congr rfl fun J _ => he J, Finset.sum_eq_single I₀s
    (fun J _ hJ => by rw [if_neg hJ, map_zero, zero_smul]) (by simp), if_pos rfl, hf1]

end UnipotentCohomologyStatements
end Classicality
end
end
section

open Matrix
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace RowMinorVanishing
variable {p : ℕ} [Fact p.Prime] {ρ : ℕ}

theorem sub_mul (I₀ : Finset (Fin ρ)) (M M' : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (hM : ∀ i ∈ I₀, ∀ l ∉ I₀, M i l = 0) :
    (M * M').submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ) = M.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ) * M'.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ I₀) (fun l _ hl => by rw [hM i i.2 l hl, zero_mul]),
    ← Finset.sum_coe_sort I₀]

theorem sum_emb (I₀ : Finset (Fin ρ)) (g : Fin ρ → ℚ_[p]) (hg : ∀ l ∉ I₀, g l = 0) :
    ∑ l, g l = ∑ l : Fin I₀.card, g (I₀.orderEmbOfFin rfl l) := by
  rw [← Finset.sum_subset (Finset.subset_univ I₀) (fun l _ hl => hg l hl)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ I₀ rfl]
  rw [Finset.sum_map]
  rfl

theorem det_emb (I₀ : Finset (Fin ρ)) (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) :
    (Matrix.of fun i l : Fin I₀.card => M (I₀.orderEmbOfFin rfl i) (I₀.orderEmbOfFin rfl l)).det =
      (M.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det := by
  rw [← Matrix.det_submatrix_equiv_self (I₀.orderIsoOfFin rfl).toEquiv]
  congr 1

theorem minor_eq_mul_det_submatrix (I₀ : Finset (Fin ρ)) (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (hM : ∀ i ∈ I₀, ∀ l ∉ I₀, M i l = 0)
    (z z' : Fin I₀.card → Fin ρ → ℤ_[p]) (h : ∀ j, (fun i => (z j i : ℚ_[p])) = M *ᵥ fun i => (z' j i : ℚ_[p])) :
    ((Classicality.UnipotentCohomologyStatements.columnMinor₂ z ⟨I₀, rfl⟩ : ℤ_[p]) : ℚ_[p]) =
      (Classicality.UnipotentCohomologyStatements.columnMinor₂ z' ⟨I₀, rfl⟩ : ℚ_[p]) * (M.submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det := by
  have hc : ∀ A : Matrix (Fin I₀.card) (Fin I₀.card) ℤ_[p], ((A.det : ℤ_[p]) : ℚ_[p]) = (A.map (fun x => (x : ℚ_[p]))).det :=
    fun A => (PadicInt.Coe.ringHom (p := p)).map_det A
  unfold Classicality.UnipotentCohomologyStatements.columnMinor₂
  rw [hc, hc, ← det_emb, ← Matrix.det_transpose (Matrix.of fun i l : Fin I₀.card => _), ← Matrix.det_mul]
  congr 1
  ext j i
  have e1 := congrFun (h j) (I₀.orderEmbOfFin rfl i)
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply] at e1 ⊢
  rw [e1, Matrix.mulVec, dotProduct, sum_emb I₀ _ (fun l hl => by
    rw [hM _ (Finset.orderEmbOfFin_mem I₀ rfl i) l hl, zero_mul])]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem minor_eq_zero_of_ne (I₀ : Finset (Fin ρ)) (z : Fin I₀.card → Fin ρ → ℤ_[p]) (hz : ∀ j, ∀ i ∉ I₀, z j i = 0)
    (I : Classicality.UnipotentCohomologyStatements.Subs ρ I₀.card) (hI : I ≠ ⟨I₀, rfl⟩) : Classicality.UnipotentCohomologyStatements.columnMinor₂ z I = 0 := by
  have hs : ¬ I.1 ⊆ I₀ := fun hs => hI (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [I.2])))
  obtain ⟨i, hi, hi₀⟩ := Finset.not_subset.1 hs
  have hr : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨c, hc⟩ := hr
  exact Matrix.det_eq_zero_of_column_eq_zero c fun j => by simp [hc, hz j i hi₀]

theorem minorSum_eq_main_coeff {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] (a : ℤ_[p] →+* T) (I₀ : Finset (Fin ρ))
    (f : Classicality.UnipotentCohomologyStatements.Subs ρ I₀.card → X) (z : Fin I₀.card → Fin ρ → ℤ_[p]) (hz : ∀ j, ∀ i ∉ I₀, z j i = 0) :
    Classicality.UnipotentCohomologyStatements.alternatingFormOfCoeffs a f z = a (Classicality.UnipotentCohomologyStatements.columnMinor₂ z ⟨I₀, rfl⟩) • f ⟨I₀, rfl⟩ := by
  unfold Classicality.UnipotentCohomologyStatements.alternatingFormOfCoeffs
  refine Finset.sum_eq_single _ (fun I _ hI => ?_) (fun h => absurd (Finset.mem_univ _) h)
  rw [minor_eq_zero_of_ne I₀ z hz I hI, map_zero, zero_smul]

theorem dsum_ite_eq_minor_smul {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] (a : ℤ_[p] →+* T) (I₀ : Finset (Fin ρ))
    (v : X) (z : Fin I₀.card → Fin ρ → ℤ_[p]) :
    Classicality.UnipotentCohomologyStatements.alternatingFormOfCoeffs a (fun I => if I = ⟨I₀, rfl⟩ then v else 0) z = a (Classicality.UnipotentCohomologyStatements.columnMinor₂ z ⟨I₀, rfl⟩) • v := by
  unfold Classicality.UnipotentCohomologyStatements.alternatingFormOfCoeffs
  rw [Finset.sum_eq_single (⟨I₀, rfl⟩ : Classicality.UnipotentCohomologyStatements.Subs ρ I₀.card) (fun I _ hI => by simp only [if_neg hI, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_true]

def rows (I₀ : Finset (Fin ρ)) : Fin I₀.card → Fin ρ → ℤ_[p] := fun j => Pi.single (I₀.orderEmbOfFin rfl j) 1

theorem minor_rows (I₀ : Finset (Fin ρ)) : Classicality.UnipotentCohomologyStatements.columnMinor₂ (rows (p := p) I₀) ⟨I₀, rfl⟩ = 1 := by
  unfold Classicality.UnipotentCohomologyStatements.columnMinor₂ rows
  convert Matrix.det_one (R := ℤ_[p]) (n := Fin I₀.card)
  ext j i
  simp only [Matrix.of_apply, Matrix.one_apply, Pi.single_apply, (I₀.orderEmbOfFin rfl).injective.eq_iff, eq_comm]

theorem rows_off (I₀ : Finset (Fin ρ)) : ∀ j, ∀ i ∉ I₀, rows (p := p) I₀ j i = 0 := fun j i hi => by
  unfold rows
  rw [Pi.single_apply, if_neg fun (e : i = _) => hi (e ▸ Finset.orderEmbOfFin_mem I₀ rfl j)]

end RowMinorVanishing
end PhiModuleTheory
end
end
section

open Matrix
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace BlockIntegralDeterminant
variable {p : ℕ} [Fact p.Prime] {Γ Γ' 𝔓 𝒢 σ : Type} [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {Q : Classicality.HeckeMonoidDatum Γ 𝔓 σ}
  {P : Classicality.HeckeMonoidDatum Γ' 𝒢 σ} {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓} {ρ : ℕ} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]} {I₀ : Finset (Fin ρ)}
  {φ : Q.Δ →* P.Δ} {χ : P.Δ →* ℤ_[p]ˣ}

theorem Ad_apply_eq_zero_of_mem_of_not_mem (hU : Classicality.Unip p Q P pr sc Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ P.K) : ∀ i ∈ I₀, ∀ l ∉ I₀, Ad k i l = 0 :=
  fun i hi l hl => hU.blk k (P.le k hk) i l (by simp [hi, hl])

theorem Ad_apply_eq_zero_of_not_mem_of_mem (hU : Classicality.Unip p Q P pr sc Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ P.K) : ∀ i ∉ I₀, ∀ l ∈ I₀, Ad k i l = 0 :=
  fun i hi l hl => hU.blk k (P.le k hk) i l (by simp [hi, hl])

theorem norm_Ad_apply_le_one (hU : Classicality.Unip p Q P pr sc Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ P.K) : ∀ i, ∀ l ∈ I₀, ‖Ad k i l‖ ≤ 1 := fun i l hl => by
  by_cases hi : i ∈ I₀
  · exact hU.con k (P.le k hk) i hi l
  · rw [Ad_apply_eq_zero_of_not_mem_of_mem hU hk i hi l hl, norm_zero]; exact zero_le_one

theorem chi_det (hU : Classicality.Unip p Q P pr sc Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ P.K) :
    ((χ ⟨k, P.le k hk⟩ : ℤ_[p]) : ℚ_[p]) * ((Ad k).submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det = 1 := by
  obtain ⟨v, hv⟩ := hU.chi ⟨k, P.le k hk⟩
  obtain ⟨v', hv'⟩ := hU.chi ⟨k⁻¹, P.le _ (inv_mem hk)⟩
  have hd : ((Ad k).submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det *
      ((Ad k⁻¹).submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det = 1 := by
    rw [← Matrix.det_mul, ← RowMinorVanishing.sub_mul I₀ _ _ (Ad_apply_eq_zero_of_mem_of_not_mem hU hk), ← map_mul, mul_inv_cancel, map_one,
      Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  have he : (⟨k, P.le k hk⟩ : P.Δ) * ⟨k⁻¹, P.le _ (inv_mem hk)⟩ = 1 := Subtype.ext (mul_inv_cancel k)
  have hx : ((χ ⟨k, P.le k hk⟩ : ℤ_[p]) : ℚ_[p]) * ((χ ⟨k⁻¹, P.le _ (inv_mem hk)⟩ : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, he, map_one, Units.val_one, PadicInt.coe_one]
  have hp : ((p ^ (v + v') : ℕ) : ℚ_[p]) = 1 := by
    rw [Nat.cast_pow, pow_add, ← hv, ← hv']
    linear_combination (((Ad k).submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det *
      ((Ad k⁻¹).submatrix ((↑) : I₀ → Fin ρ) ((↑) : I₀ → Fin ρ)).det) * hx + hd
  have hv0 : v = 0 := by
    have h1 : p ^ (v + v') = 1 := by exact_mod_cast hp
    rcases Nat.pow_eq_one.1 h1 with h | h
    · exact absurd h (Fact.out : p.Prime).one_lt.ne'
    · omega
  rw [hv, hv0, pow_zero]

end BlockIntegralDeterminant
end PhiModuleTheory
end
end
section

open Matrix Classicality Classicality.UnipotentCohomologyStatements
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace TopDegreeInducedAction
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ ρ) (𝓕 : LevelFunctorData A R Γ') {I₀ : Finset (Fin ρ)}
  {φ : d.Q.Δ →* d.P.Δ} {χ : d.P.Δ →* ℤ_[p]ˣ} (N : ChangeOfWeight.FiniteCoefficientModule A d.Q.Δ) (act : d.P.Δ →* Module.End A N.X)

theorem act_section_eq_act (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) (hN : ∀ δ, N.act δ = act (φ δ)) {k : 𝒢} (hk : k ∈ d.P.K) :
    N.act ⟨d.sc k, d.Q.le _ (d.scK hk)⟩ = act ⟨k, d.P.le k hk⟩ := by
  rw [hN]
  congr 1
  exact Subtype.ext ((hU.phi _).trans (d.un.sec k))

theorem functorMap_smul_end (c : A) (L : Module.End A N.X) (v : 𝓕.V N.X) :
    fm 𝓕.F (c • L) v = 𝓕.sR c • fm 𝓕.F L v := by
  rw [← 𝓕.smul N.X c (fm 𝓕.F L v), functorMap_comp₂]
  congr 2

theorem chiA_eq_algebraMap (δ : d.P.Δ) : characterToAlgebra A χ δ = algebraMap ℤ_[p] A (χ δ : ℤ_[p]) := rfl

def adjointIntegralColumns (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ d.P.K) : Fin I₀.card → Fin ρ → ℤ_[p] :=
  fun j i => ⟨d.Ad k i (I₀.orderEmbOfFin rfl j), BlockIntegralDeterminant.norm_Ad_apply_le_one hU hk i _ (Finset.orderEmbOfFin_mem I₀ rfl j)⟩

theorem adjointIntegralColumns_eq (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ d.P.K) (j : Fin I₀.card) :
    (fun i => (adjointIntegralColumns d hU hk j i : ℚ_[p])) = d.Ad k *ᵥ fun i => (RowMinorVanishing.rows (p := p) I₀ j i : ℚ_[p]) := by
  funext i
  simp [adjointIntegralColumns, RowMinorVanishing.rows, Pi.single_apply, Matrix.mulVec, dotProduct, apply_ite (fun x : ℤ_[p] => (x : ℚ_[p]))]

theorem adjointIntegralColumns_off (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ d.P.K) :
    ∀ j, ∀ i ∉ I₀, adjointIntegralColumns d hU hk j i = 0 := fun j i hi =>
  Subtype.ext (BlockIntegralDeterminant.Ad_apply_eq_zero_of_not_mem_of_mem hU hk i hi _ (Finset.orderEmbOfFin_mem I₀ rfl j))

theorem minor_mul_character_eq (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) {k : 𝒢} (hk : k ∈ d.P.K) (z z' : Fin I₀.card → Fin ρ → ℤ_[p])
    (hz : ∀ j, (fun i => (z j i : ℚ_[p])) = d.Ad k *ᵥ fun i => (z' j i : ℚ_[p])) :
    columnMinor₂ z ⟨I₀, rfl⟩ * (χ ⟨k, d.P.le k hk⟩ : ℤ_[p]) = columnMinor₂ z' ⟨I₀, rfl⟩ := by
  apply Subtype.ext
  show ((columnMinor₂ z ⟨I₀, rfl⟩ : ℤ_[p]) : ℚ_[p]) * ((χ ⟨k, d.P.le k hk⟩ : ℤ_[p]) : ℚ_[p]) = (columnMinor₂ z' ⟨I₀, rfl⟩ : ℚ_[p])
  rw [RowMinorVanishing.minor_eq_mul_det_submatrix I₀ (d.Ad k) (BlockIntegralDeterminant.Ad_apply_eq_zero_of_mem_of_not_mem hU hk) z z' hz, mul_assoc, mul_comm (Matrix.det _), BlockIntegralDeterminant.chi_det hU hk, mul_one]

theorem top_ind (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) (hN : ∀ δ, N.act δ = act (φ δ)) (act' : d.P.Δ →* Module.End A N.X)
    (hact' : ∀ δ, act' δ = characterToAlgebra A χ δ • act δ) (f : 𝒢 → Subs ρ I₀.card → 𝓕.V N.X) (hf : IsLevelEquivariant d 𝓕 N f)
    (k : 𝒢) (hk : k ∈ d.P.K) (g : 𝒢) : fm 𝓕.F (act' ⟨k, d.P.le k hk⟩) (f (g * k) ⟨I₀, rfl⟩) = f g ⟨I₀, rfl⟩ := by
  have e := hf g k hk (adjointIntegralColumns d hU hk) (RowMinorVanishing.rows I₀) (adjointIntegralColumns_eq d hU hk)
  rw [RowMinorVanishing.minorSum_eq_main_coeff _ I₀ _ _ (adjointIntegralColumns_off d hU hk), RowMinorVanishing.minorSum_eq_main_coeff _ I₀ _ _ (RowMinorVanishing.rows_off I₀), RowMinorVanishing.minor_rows, map_one,
    one_smul, act_section_eq_act d N act hU hN hk] at e
  have hm := minor_mul_character_eq d hU hk (adjointIntegralColumns d hU hk) (RowMinorVanishing.rows I₀) (adjointIntegralColumns_eq d hU hk)
  rw [RowMinorVanishing.minor_rows] at hm
  rw [hact', functorMap_smul_end, ← e, smul_smul, chiA_eq_algebraMap]
  show (𝓕.sR _ * 𝓕.sR (algebraMap ℤ_[p] A _)) • _ = _
  rw [← map_mul, ← map_mul, mul_comm, hm, map_one, map_one, one_smul]

theorem equivariant_single_coeff (hU : Unip p d.Q d.P d.pr d.sc d.Ad I₀ φ χ) (hN : ∀ δ, N.act δ = act (φ δ))
    (act' : d.P.Δ →* Module.End A N.X) (hact' : ∀ δ, act' δ = characterToAlgebra A χ δ • act δ) (f : 𝒢 → 𝓕.V N.X)
    (hf : ∀ k (hk : k ∈ d.P.K) g, fm 𝓕.F (act' ⟨k, d.P.le k hk⟩) (f (g * k)) = f g) :
    IsLevelEquivariant d 𝓕 N fun h (I : Subs ρ I₀.card) => if I = ⟨I₀, rfl⟩ then f h else 0 := by
  intro h k hk z z' hz
  beta_reduce
  rw [RowMinorVanishing.dsum_ite_eq_minor_smul, RowMinorVanishing.dsum_ite_eq_minor_smul, act_section_eq_act d N act hU hN hk, LinearMap.map_smul, ← hf k hk h, hact', functorMap_smul_end,
    smul_smul, ← minor_mul_character_eq d hU hk z z' hz, chiA_eq_algebraMap]
  show (𝓕.sR (algebraMap ℤ_[p] A _) * 𝓕.sR (algebraMap ℤ_[p] A _)) • _ = 𝓕.sR (algebraMap ℤ_[p] A _) • _
  rw [← map_mul, ← map_mul]

end TopDegreeInducedAction
end PhiModuleTheory
end
end
section

open CategoryTheory MvPolynomial Classicality
open scoped Classical

noncomputable section
namespace Classicality
namespace UnipotentCohomologyStatements

theorem topM_holds (hS : T.CoSpec) (hB : T.CoBij) (hNt : T.CoNat) (hH : T.HeckeOnMainCoefficient) : T.MainCoefficientSurjection := by
  intro p _ A R Γ Γ' 𝔓 𝒢 σ _ _ _ _ _ _ _ ρ d 𝓕 I₀ φ χ N act k hU hG hN act' hact'
  obtain ⟨-, -, -, -, hadd, hsm, hK⟩ := hS p A Γ Γ' 𝔓 𝒢 σ σ ρ d N k I₀.card hG R 𝓕
  have hBij := (hB p A Γ Γ' 𝔓 𝒢 σ σ ρ d N k I₀.card hG R 𝓕).2
  have hNat := (hNt p A Γ Γ' 𝔓 𝒢 σ σ ρ d N k I₀.card hG R 𝓕).1
  have hHk := hH p A R Γ Γ' 𝔓 𝒢 σ ρ d 𝓕 I₀ φ χ N act k hU hG hN
  let N' : ChangeOfWeight.FiniteCoefficientModule A d.P.Δ := { X := N.X, fin := N.fin, act := act' }
  let tf : (kernelCohomologyInduced d 𝓕 N I₀.card).V → Ind d.P 𝓕.F N' := fun x =>
    (⟨fun h => coef d 𝓕 N I₀.card h x ⟨I₀, rfl⟩, fun k' hk' g =>
      PhiModuleTheory.TopDegreeInducedAction.top_ind d 𝓕 N act hU hN act' hact' (fun h => coef d 𝓕 N I₀.card h x) (hK x) k' hk' g⟩ : IndS d.P 𝓕.F N')
  have tadd : ∀ x x', tf (x + x') = tf x + tf x' := fun x x' =>
    Subtype.ext (funext fun h => by
      show coef d 𝓕 N I₀.card h (x + x') ⟨I₀, rfl⟩ = coef d 𝓕 N I₀.card h x ⟨I₀, rfl⟩ + coef d 𝓕 N I₀.card h x' ⟨I₀, rfl⟩
      rw [hadd]; rfl)
  have tX : ∀ (a : σ) x, tf ((X a : MvPolynomial σ R) • x) = (X a : MvPolynomial σ R) • tf x := fun a x =>
    Subtype.ext (funext fun h => by
      show coef d 𝓕 N I₀.card h ((X a : MvPolynomial σ R) • x) ⟨I₀, rfl⟩ = (indA d.P 𝓕.F N' (X a) (tf x)).1 h
      rw [indA_X, hHk a h x]
      show _ = ∑ y ∈ d.P.rep a, fm 𝓕.F (act' y) (coef d 𝓕 N I₀.card (h * y) x ⟨I₀, rfl⟩)
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hact', PhiModuleTheory.TopDegreeInducedAction.functorMap_smul_end, PhiModuleTheory.TopDegreeInducedAction.chiA_eq_algebraMap]
      rfl)
  have tC : ∀ (r : R) x, tf ((C r : MvPolynomial σ R) • x) = (C r : MvPolynomial σ R) • tf x := fun r x =>
    Subtype.ext (funext fun h => by
      show coef d 𝓕 N I₀.card h ((C r : MvPolynomial σ R) • x) ⟨I₀, rfl⟩ = (indA d.P 𝓕.F N' (C r) (tf x)).1 h
      rw [hsm, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      rfl)
  have tsm : ∀ (c : MvPolynomial σ R) x, tf (c • x) = c • tf x := fun c => by
    induction c using MvPolynomial.induction_on with
    | C r => exact tC r
    | add c c' hc hc' => intro x; rw [add_smul, tadd, hc, hc', add_smul]
    | mul_X c a hc => intro x; rw [mul_smul, hc, tX, mul_smul]
  let lin : (kernelCohomologyInduced d 𝓕 N I₀.card).V →ₗ[MvPolynomial σ R] Ind d.P 𝓕.F N' :=
    { toFun := tf, map_add' := tadd, map_smul' := tsm }
  refine ⟨ConcreteCategory.ofHom (C := Rep (MvPolynomial σ R) Γ') ⟨lin, fun g => LinearMap.ext fun x =>
    Subtype.ext (funext fun h => hNat g h x ⟨I₀, rfl⟩)⟩, fun f => ?_, fun x h => rfl⟩
  obtain ⟨x, hx⟩ := hBij _ (PhiModuleTheory.TopDegreeInducedAction.equivariant_single_coeff d 𝓕 N act hU hN act' hact' f.1 f.2)
  refine ⟨x, Subtype.ext (funext fun h => ?_)⟩
  show coef d 𝓕 N I₀.card h x ⟨I₀, rfl⟩ = f.1 h
  rw [hx h]
  exact if_pos rfl

end UnipotentCohomologyStatements
end Classicality
end
end
section

open Matrix Finset

noncomputable section
namespace PhiModuleTheory
namespace OrderedSubsetIntegralMatrix
open Classicality.UnipotentCohomologyStatements

section cb
variable {R : Type} [CommRing R] {ρ b : ℕ}

abbrev orderedEnumeration (s : Subs ρ b) : Fin b → Fin ρ := fun a => s.1.orderEmbOfFin s.2 a

theorem orderedEnumeration_injective (s : Subs ρ b) : Function.Injective (orderedEnumeration s) := (s.1.orderEmbOfFin s.2).injective

theorem image_orderedEnumeration (s : Subs ρ b) : univ.image (orderedEnumeration s) = s.1 := image_orderEmbOfFin_univ s.1 s.2

theorem det_mul_expand (X : Matrix (Fin b) (Fin ρ) R) (B : Matrix (Fin ρ) (Fin b) R) :
    (X * B).det = ∑ f : Fin b → Fin ρ, (∏ j, B (f j) j) * (X.submatrix id f).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem det_sub_noninj (X : Matrix (Fin b) (Fin ρ) R) (f : Fin b → Fin ρ)
    (hf : ¬ Function.Injective f) : (X.submatrix id f).det = 0 := by
  obtain ⟨a, c, e, ac⟩ := Function.not_injective_iff.1 hf
  exact det_zero_of_column_eq ac (fun k => by simp [e])

theorem image_comp_perm (t : Subs ρ b) (σ : Equiv.Perm (Fin b)) :
    univ.image (orderedEnumeration t ∘ σ) = t.1 := by
  rw [← image_image, image_univ_equiv, image_orderedEnumeration]

theorem sum_regroup (T : (Fin b → Fin ρ) → R) (hT : ∀ f, ¬ Function.Injective f → T f = 0) :
    ∑ f, T f = ∑ t : Subs ρ b, ∑ σ : Equiv.Perm (Fin b), T (orderedEnumeration t ∘ σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => orderedEnumeration x.1 ∘ x.2) (fun _ _ _ => mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · rintro ⟨t, σ⟩ _ _ ⟨t', σ'⟩ _ _ h
    have ht : t = t' := Subtype.ext (by
      rw [← image_comp_perm t σ, ← image_comp_perm t' σ']
      exact congrArg (fun g => univ.image g) h)
    subst ht
    exact Prod.ext rfl (Equiv.ext fun j => orderedEnumeration_injective t (congrFun h j))
  · intro f _ hf
    have hinj : Function.Injective f := by
      by_contra h; exact hf (hT f h)
    let t : Subs ρ b := ⟨univ.image f, by rw [card_image_of_injective _ hinj]; simp⟩
    have hm : ∀ j, ∃ k, orderedEnumeration t k = f j := fun j => by
      have : f j ∈ (t.1 : Set (Fin ρ)) := by simp [t]
      rw [← range_orderEmbOfFin t.1 t.2] at this
      exact this
    choose g hg using hm
    have gi : Function.Injective g := fun a c h => hinj (by rw [← hg a, ← hg c, h])
    let σ : Equiv.Perm (Fin b) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
    have e : orderedEnumeration t ∘ σ = f := funext fun j => hg j
    exact ⟨(t, σ), mem_univ _, by show T (orderedEnumeration t ∘ σ) ≠ 0; rw [e]; exact hf, e⟩

def orderedMinor (M : Matrix (Fin ρ) (Fin ρ) R) (I J : Subs ρ b) : R := (M.submatrix (orderedEnumeration I) (orderedEnumeration J)).det

theorem cauchy_binet_det_mul_transpose (Z : Matrix (Fin b) (Fin ρ) R) (M : Matrix (Fin ρ) (Fin ρ) R) (I : Subs ρ b) :
    ((Z * Mᵀ).submatrix id (orderedEnumeration I)).det = ∑ J : Subs ρ b, (Z.submatrix id (orderedEnumeration J)).det * orderedMinor M I J := by
  rw [submatrix_mul Z Mᵀ id id (orderedEnumeration I) Function.bijective_id, det_mul_expand]
  rw [sum_regroup _ (fun f hf => by rw [submatrix_id_id, det_sub_noninj _ f hf, mul_zero])]
  refine sum_congr rfl fun t _ => ?_
  have e1 : ∀ σ : Equiv.Perm (Fin b),
      ((Z.submatrix id id).submatrix id (orderedEnumeration t ∘ σ)).det = Equiv.Perm.sign σ * (Z.submatrix id (orderedEnumeration t)).det :=
    fun σ => by rw [submatrix_id_id, ← det_permute']; rfl
  simp only [e1]
  have e2 : orderedMinor M I t = ∑ σ : Equiv.Perm (Fin b),
      (Equiv.Perm.sign σ : R) * ∏ j, M (orderedEnumeration I j) (orderedEnumeration t (σ j)) := by
    rw [orderedMinor, ← det_transpose, det_apply']; rfl
  rw [e2, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, transpose_apply, Function.comp_apply, id]
  ring
end cb

section frm
variable {p : ℕ} [Fact p.Prime] {T X : Type} [CommRing T] [AddCommGroup X] [Module T X] {ρ b : ℕ}

theorem minor_mulVec_eq_sum (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (z : Fin b → Fin ρ → ℤ_[p]) (I : Subs ρ b) :
    columnMinor₂ (fun j => M *ᵥ z j) I = ∑ J, columnMinor₂ z J * orderedMinor M I J := by
  have e : (Matrix.of fun j i => (M *ᵥ z j) i) = Matrix.of z * Mᵀ := by
    ext j i; simp [mulVec, dotProduct, mul_apply, mul_comm]
  have := cauchy_binet_det_mul_transpose (Matrix.of z) M I
  rw [← e] at this
  exact this

def pullbackFormCoeff (a : ℤ_[p] →+* T) (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (f : Subs ρ b → X) : Subs ρ b → X :=
  fun J => ∑ I, a (orderedMinor M I J) • f I

theorem dsum_mulVec_eq_lamF (a : ℤ_[p] →+* T) (M : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (f : Subs ρ b → X)
    (z : Fin b → Fin ρ → ℤ_[p]) : alternatingFormOfCoeffs a f (fun j => M *ᵥ z j) = alternatingFormOfCoeffs a (pullbackFormCoeff a M f) z := by
  unfold alternatingFormOfCoeffs pullbackFormCoeff
  simp_rw [minor_mulVec_eq_sum, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem minorSum_sub_eq (a : ℤ_[p] →+* T) (f g : Subs ρ b → X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs a (f - g) z = alternatingFormOfCoeffs a f z - alternatingFormOfCoeffs a g z := by
  simp [alternatingFormOfCoeffs, smul_sub, Finset.sum_sub_distrib]

theorem dsum_linearMap_comm {X' : Type} [AddCommGroup X'] [Module T X'] (a : ℤ_[p] →+* T) (u : X →ₗ[T] X') (f : Subs ρ b → X)
    (z : Fin b → Fin ρ → ℤ_[p]) : alternatingFormOfCoeffs a (fun I => u (f I)) z = u (alternatingFormOfCoeffs a f z) := by
  simp [alternatingFormOfCoeffs, map_sum]

def standardRationalCoordinates (p : ℕ) [Fact p.Prime] (ρ : ℕ) : Multiplicative (Fin ρ → ℚ) → Fin ρ → ℚ_[p] := fun x i => ((Multiplicative.toAdd x i : ℚ) : ℚ_[p])

theorem standardRationalCoordinates_lattice : IsRationalLattice (standardRationalCoordinates p ρ) :=
  ⟨MulEquiv.refl _, 1, by simp, fun x => by rw [one_mulVec]; rfl⟩

theorem uniq (hU : Classicality.UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) (a : ℤ_[p] →+* T) (k : ℕ) (hk : ∀ v : X, (p : T) ^ k • v = 0)
    (f g : Subs ρ b → X) (h : ∀ z, alternatingFormOfCoeffs a f z = alternatingFormOfCoeffs a g z) : f = g :=
  sub_eq_zero.1 ((hU p (Multiplicative (Fin ρ → ℚ)) T X ρ a (standardRationalCoordinates p ρ) k standardRationalCoordinates_lattice hk b).1 (f - g)
    fun z => by rw [minorSum_sub_eq, h, sub_self])

def toPadicIntMatrix (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) : Matrix (Fin ρ) (Fin ρ) ℤ_[p] :=
  fun i j => if h : ‖M i j‖ ≤ 1 then ⟨M i j, h⟩ else 0

theorem coe_toPadicIntMatrix (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : Fin ρ) :
    ((toPadicIntMatrix M i j : ℤ_[p]) : ℚ_[p]) = M i j := by
  simp [toPadicIntMatrix, h i j]

theorem coe_toPadicIntMatrix_mulVec (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (h : ∀ i j, ‖M i j‖ ≤ 1) (z : Fin ρ → ℤ_[p]) :
    (fun i => ((toPadicIntMatrix M *ᵥ z) i : ℚ_[p])) = M *ᵥ fun i => (z i : ℚ_[p]) := by
  ext i
  simp only [mulVec, dotProduct, PadicInt.coe_sum, PadicInt.coe_mul, coe_toPadicIntMatrix M h]
end frm
end OrderedSubsetIntegralMatrix
end PhiModuleTheory
end
end
section

open CategoryTheory Classicality

noncomputable section
namespace PhiModuleTheory
namespace CoefficientFunctorMap
open Classicality.UnipotentCohomologyStatements

section fun1
variable {A R Γ' : Type} [CommRing A] [CommRing R] [Group Γ'] (𝓕 : LevelFunctorData A R Γ') {X Z : Type} [AddCommGroup X] [Module A X]
  [AddCommGroup Z] [Module A Z]

theorem functorMap_add₂ (f g : X →ₗ[A] Z) (v) : fm 𝓕.F (f + g) v = fm 𝓕.F f v + fm 𝓕.F g v := by
  have := 𝓕.add
  unfold fm
  rw [ModuleCat.ofHom_add, Functor.map_add]
  rfl

theorem functorMap_zero₃ (v) : fm 𝓕.F (0 : X →ₗ[A] Z) v = 0 := by
  have := 𝓕.add
  unfold fm
  rw [ModuleCat.ofHom_zero, Functor.map_zero]
  rfl

theorem functorMap_id₃ (v) : fm 𝓕.F (LinearMap.id : X →ₗ[A] X) v = v := by
  unfold fm
  rw [ModuleCat.ofHom_id, 𝓕.F.map_id]
  rfl

theorem functorMap_sum {ι : Type} (t : Finset ι) (f : ι → X →ₗ[A] Z) (v) : fm 𝓕.F (∑ i ∈ t, f i) v = ∑ i ∈ t, fm 𝓕.F (f i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact functorMap_zero₃ 𝓕 v
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, functorMap_add₂, ih]

theorem functorMap_smul (a : A) (f : X →ₗ[A] Z) (v) : fm 𝓕.F (a • f) v = 𝓕.sR a • fm 𝓕.F f v := by
  have e : a • f = (a • LinearMap.id : Z →ₗ[A] Z) ∘ₗ f := by ext; simp
  rw [e, ← functorMap_comp₂, 𝓕.smul]
end fun1

section pi
variable {A R Γ' : Type} [CommRing A] [CommRing R] [Group Γ'] (𝓕 : LevelFunctorData A R Γ') {S X : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup X] [Module A X]

def functorPiComponent (v : 𝓕.V (S → X)) (I : S) : 𝓕.V X := fm 𝓕.F (LinearMap.proj I : (S → X) →ₗ[A] X) v
def functorPiOfComponents (w : S → 𝓕.V X) : 𝓕.V (S → X) := ∑ I, fm 𝓕.F (LinearMap.single A (fun _ : S => X) I) (w I)

theorem psi_phi (v : 𝓕.V (S → X)) : functorPiOfComponents 𝓕 (functorPiComponent 𝓕 v) = v := by
  unfold functorPiOfComponents functorPiComponent
  simp_rw [functorMap_comp₂]
  rw [← functorMap_sum]
  have e : ∑ I : S, (LinearMap.single A (fun _ : S => X) I) ∘ₗ (LinearMap.proj I : (S → X) →ₗ[A] X) = LinearMap.id := by
    ext φ J
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, functorMap_id₃]

theorem phi_psi (w : S → 𝓕.V X) : functorPiComponent 𝓕 (functorPiOfComponents 𝓕 w) = w := by
  funext J
  unfold functorPiOfComponents functorPiComponent
  rw [map_sum]
  simp_rw [functorMap_comp₂]
  rw [Finset.sum_eq_single J]
  · have e : (LinearMap.proj J : (S → X) →ₗ[A] X) ∘ₗ LinearMap.single A (fun _ : S => X) J = LinearMap.id := by
      ext x; simp
    rw [e, functorMap_id₃]
  · intro I _ hI
    have e : (LinearMap.proj J : (S → X) →ₗ[A] X) ∘ₗ LinearMap.single A (fun _ : S => X) I = 0 := by
      ext x; simp [Pi.single_apply, Ne.symm hI]
    rw [e, functorMap_zero₃]
  · intro h; exact absurd (Finset.mem_univ J) h

theorem phi_rho (g : Γ') (v : 𝓕.V (S → X)) (I : S) :
    functorPiComponent 𝓕 ((𝓕.F.obj (ModuleCat.of A (S → X))).ρ g v) I = (𝓕.F.obj (ModuleCat.of A X)).ρ g (functorPiComponent 𝓕 v I) :=
  functorMap_rho _ _ _ _

theorem phi_add (v v' : 𝓕.V (S → X)) : functorPiComponent 𝓕 (v + v') = functorPiComponent 𝓕 v + functorPiComponent 𝓕 v' := by
  funext I; simp [functorPiComponent]

def mapL (c : S → S → A) (u : X →ₗ[A] X) : (S → X) →ₗ[A] (S → X) where
  toFun φ J := ∑ I, c I J • u (φ I)
  map_add' φ ψ := by funext J; simp [Finset.sum_add_distrib]
  map_smul' r φ := by funext J; simp [Finset.smul_sum, smul_comm r]

theorem phi_mapL (c : S → S → A) (u : X →ₗ[A] X) (v : 𝓕.V (S → X)) (J : S) :
    functorPiComponent 𝓕 (fm 𝓕.F (mapL c u) v) J = ∑ I, 𝓕.sR (c I J) • fm 𝓕.F u (functorPiComponent 𝓕 v I) := by
  unfold functorPiComponent
  rw [functorMap_comp₂]
  have e : (LinearMap.proj J : (S → X) →ₗ[A] X) ∘ₗ mapL c u = ∑ I, c I J • (u ∘ₗ (LinearMap.proj I : (S → X) →ₗ[A] X)) := by
    ext φ; simp [mapL]
  rw [e, functorMap_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [functorMap_smul, ← functorMap_comp₂]
end pi
end CoefficientFunctorMap
end PhiModuleTheory
end
end
section

open Matrix Classicality ChangeOfWeight

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace AdjointExteriorModule
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.OrderedSubsetIntegralMatrix PhiModuleTheory.CoefficientFunctorMap

section glob
variable {p : ℕ} [Fact p.Prime] {A Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [Group Γ] [Group Γ'] [Group 𝔓]
  [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ)

theorem ad_int {q : 𝒢} (hq : q ∈ d.P.K) (i j : Fin ρ) : ‖d.Ad q i j‖ ≤ 1 := by
  have hx : d.y (Multiplicative.ofAdd (Pi.single j 1)) ∈ d.Q.K := by
    have := (d.un.lev (Pi.single j 1) 1).2 ⟨fun i => by by_cases h : i = j <;> simp [h], one_mem _⟩
    simpa using this
  have h2 : d.sc q * d.y (Multiplicative.ofAdd (Pi.single j 1)) * (d.sc q)⁻¹ ∈ d.Q.K :=
    mul_mem (mul_mem (d.scK hq) hx) (inv_mem (d.scK hq))
  rw [d.un.ad] at h2
  have := ((d.un.lev _ 1).1 (by simpa using h2)).1 i
  simpa [mulVec_single] using this

theorem toPadicIntMatrix_mulVec_eq (M : Matrix (Fin ρ) (Fin ρ) ℚ_[p]) (h : ∀ i j, ‖M i j‖ ≤ 1) (z w : Fin ρ → ℤ_[p])
    (e : (M *ᵥ fun i => (z i : ℚ_[p])) = fun i => (w i : ℚ_[p])) : toPadicIntMatrix M *ᵥ z = w :=
  funext fun i => PadicInt.ext (congrFun ((coe_toPadicIntMatrix_mulVec M h z).trans e) i)

def adjointInvIntegralMatrix (q : 𝒢) : Matrix (Fin ρ) (Fin ρ) ℤ_[p] := toPadicIntMatrix (d.Ad q⁻¹)

theorem adjointInvIntegralMatrix_mulVec_eq {q : 𝒢} (hq : q ∈ d.P.K) (z z' : Fin ρ → ℤ_[p])
    (e : (fun i => (z i : ℚ_[p])) = d.Ad q *ᵥ fun i => (z' i : ℚ_[p])) : adjointInvIntegralMatrix d q *ᵥ z = z' := by
  refine toPadicIntMatrix_mulVec_eq _ (ad_int d (inv_mem hq)) z z' ?_
  rw [e, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

theorem Ad_mulVec_adjointInvIntegralMatrix {q : 𝒢} (hq : q ∈ d.P.K) (z : Fin ρ → ℤ_[p]) :
    (d.Ad q *ᵥ fun i => ((adjointInvIntegralMatrix d q *ᵥ z) i : ℚ_[p])) = fun i => (z i : ℚ_[p]) := by
  rw [adjointInvIntegralMatrix, coe_toPadicIntMatrix_mulVec _ (ad_int d (inv_mem hq)), mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]

variable (N : FiniteCoefficientModule A d.Q.Δ) {b : ℕ}

def sectionInMonoid (q : d.P.bare.Δ) : d.Q.Δ := ⟨d.sc q, d.Q.le _ (d.scK q.2)⟩

theorem sectionInMonoid_one : sectionInMonoid d 1 = 1 := Subtype.ext (map_one d.sc)

theorem sectionInMonoid_mul (q q' : d.P.bare.Δ) : sectionInMonoid d (q * q') = sectionInMonoid d q * sectionInMonoid d q' := Subtype.ext (map_mul d.sc _ _)

def actF (q : d.P.bare.Δ) : Module.End A (Subs ρ b → N.X) :=
  mapL (fun I J => algebraMap ℤ_[p] A (orderedMinor (adjointInvIntegralMatrix d (q : 𝒢)) I J)) (N.act (sectionInMonoid d q))

theorem dsum_actF_eq_act (q : d.P.bare.Δ) (φ : Subs ρ b → N.X) (z : Fin b → Fin ρ → ℤ_[p]) :
    alternatingFormOfCoeffs (algebraMap ℤ_[p] A) (actF d N q φ) z =
      N.act (sectionInMonoid d q) (alternatingFormOfCoeffs (algebraMap ℤ_[p] A) φ fun j => adjointInvIntegralMatrix d (q : 𝒢) *ᵥ z j) := by
  show alternatingFormOfCoeffs (algebraMap ℤ_[p] A) (pullbackFormCoeff (algebraMap ℤ_[p] A) (adjointInvIntegralMatrix d (q : 𝒢)) fun I => N.act (sectionInMonoid d q) (φ I)) z = _
  rw [← dsum_mulVec_eq_lamF, dsum_linearMap_comm]


def alternatingFormActionHom {k : ℕ} (hk : ∀ v : N.X, (p : A) ^ k • v = 0) (hU : Classicality.UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) : d.P.bare.Δ →* Module.End A (Subs ρ b → N.X) where
  toFun := actF d N
  map_one' := LinearMap.ext fun φ => uniq hU (algebraMap ℤ_[p] A) k hk (actF d N 1 φ) φ fun z => by
    rw [dsum_actF_eq_act, sectionInMonoid_one, map_one, Module.End.one_apply]
    congr 1
    funext j
    exact adjointInvIntegralMatrix_mulVec_eq d (one_mem _) _ _ (by rw [map_one, one_mulVec])
  map_mul' q q' := LinearMap.ext fun φ => uniq hU (algebraMap ℤ_[p] A) k hk (actF d N (q * q') φ) (actF d N q (actF d N q' φ)) fun z => by
    rw [dsum_actF_eq_act, dsum_actF_eq_act, dsum_actF_eq_act, sectionInMonoid_mul, map_mul, Module.End.mul_apply]
    have e : (fun j => adjointInvIntegralMatrix d ((q * q' : d.P.bare.Δ) : 𝒢) *ᵥ z j) = fun j => adjointInvIntegralMatrix d (q' : 𝒢) *ᵥ (adjointInvIntegralMatrix d (q : 𝒢) *ᵥ z j) :=
      funext fun j => adjointInvIntegralMatrix_mulVec_eq d (q * q').2 _ _ (by
        rw [Submonoid.coe_mul, map_mul, ← mulVec_mulVec, Ad_mulVec_adjointInvIntegralMatrix d q'.2, Ad_mulVec_adjointInvIntegralMatrix d q.2])
    rw [e]

def alternatingFormModule {k : ℕ} (hk : ∀ v : N.X, (p : A) ^ k • v = 0) (hU : Classicality.UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique) : FiniteCoefficientModule A d.P.bare.Δ where
  X := Subs ρ b → N.X
  fin := by have := N.fin; infer_instance
  act := alternatingFormActionHom d N hk hU
end glob
end AdjointExteriorModule
end PhiModuleTheory
end
end
section

open Matrix Classicality ChangeOfWeight CategoryTheory

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace InducedFamilyCorrespondence
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.OrderedSubsetIntegralMatrix PhiModuleTheory.CoefficientFunctorMap PhiModuleTheory.AdjointExteriorModule

section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ) {b k : ℕ}
  (hk : ∀ v : N.X, (p : A) ^ k • v = 0) (hU : Classicality.UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique)

theorem phi_act (q : d.P.bare.Δ) (v : 𝓕.V (Subs ρ b → N.X)) :
    functorPiComponent 𝓕 (fm 𝓕.F ((alternatingFormModule d N hk hU).act q) v) =
      pullbackFormCoeff (𝓕.az p) (adjointInvIntegralMatrix d (q : 𝒢)) (fun I => fm 𝓕.F (N.act (sectionInMonoid d q)) (functorPiComponent 𝓕 v I)) := by
  funext J
  exact phi_mapL 𝓕 _ _ v J

theorem phi_inj {v w : 𝓕.V (Subs ρ b → N.X)} (h : functorPiComponent 𝓕 v = functorPiComponent 𝓕 w) : v = w := by
  rw [← psi_phi 𝓕 v, h, psi_phi]

def IsInvariantCoeffFamily (c : 𝒢 → Subs ρ b → 𝓕.V N.X) : Prop := ∀ h (q : d.P.bare.Δ),
  pullbackFormCoeff (𝓕.az p) (adjointInvIntegralMatrix d (q : 𝒢)) (fun I => fm 𝓕.F (N.act (sectionInMonoid d q)) (c (h * q) I)) = c h

include hU in
theorem isInvariantCoeffFamily_of_equivariant (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (c : 𝒢 → Subs ρ b → 𝓕.V N.X) (hc : IsLevelEquivariant d 𝓕 N c) :
    IsInvariantCoeffFamily d 𝓕 N c := by
  intro h q
  refine uniq hU (𝓕.az p) k hR _ _ fun z => ?_
  rw [← dsum_mulVec_eq_lamF, dsum_linearMap_comm (𝓕.az p) (fm 𝓕.F (N.act (sectionInMonoid d q)))]
  exact (hc h q q.2 z _ fun j => (Ad_mulVec_adjointInvIntegralMatrix d q.2 (z j)).symm).symm

theorem equivariant_of_isInvariantCoeffFamily (c : 𝒢 → Subs ρ b → 𝓕.V N.X) (hc : IsInvariantCoeffFamily d 𝓕 N c) : IsLevelEquivariant d 𝓕 N c := by
  intro h q hq z z' e
  rw [← hc h ⟨q, hq⟩, ← dsum_mulVec_eq_lamF, dsum_linearMap_comm (𝓕.az p) (fm 𝓕.F (N.act (sectionInMonoid d ⟨q, hq⟩)))]
  have e2 : (fun j => adjointInvIntegralMatrix d q *ᵥ z j) = z' := funext fun j => adjointInvIntegralMatrix_mulVec_eq d hq _ _ (e j)
  rw [e2]
  rfl

theorem ind_of_fam (c : 𝒢 → Subs ρ b → 𝓕.V N.X) (hc : IsInvariantCoeffFamily d 𝓕 N c) :
    (fun g => functorPiOfComponents 𝓕 (c g)) ∈ IndS d.P.bare 𝓕.F (alternatingFormModule d N hk hU) := by
  intro q hq g
  refine phi_inj d 𝓕 N ?_
  show functorPiComponent 𝓕 (fm 𝓕.F ((alternatingFormModule d N hk hU).act ⟨q, _⟩) (functorPiOfComponents 𝓕 (c (g * q)))) = functorPiComponent 𝓕 (functorPiOfComponents 𝓕 (c g))
  rw [phi_act, phi_psi, phi_psi]
  exact hc g ⟨q, hq⟩

theorem fam_of_ind (f : IndS d.P.bare 𝓕.F (alternatingFormModule (b := b) d N hk hU)) : IsInvariantCoeffFamily d 𝓕 N fun g => functorPiComponent 𝓕 (f.1 g) := by
  intro h q
  have e : fm 𝓕.F ((alternatingFormModule d N hk hU).act q) (f.1 (h * q)) = f.1 h := f.2 q.1 q.2 h
  show _ = functorPiComponent 𝓕 (f.1 h)
  rw [← e]
  exact (phi_act d 𝓕 N hk hU q (f.1 (h * q))).symm
end glob
end InducedFamilyCorrespondence
end PhiModuleTheory
end
end
section

open Matrix Classicality ChangeOfWeight CategoryTheory

set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory
namespace UnipotentCohomologyInduced
open Classicality.UnipotentCohomologyStatements PhiModuleTheory.OrderedSubsetIntegralMatrix PhiModuleTheory.CoefficientFunctorMap PhiModuleTheory.AdjointExteriorModule PhiModuleTheory.InducedFamilyCorrespondence

section glob
variable {p : ℕ} [Fact p.Prime] {A R Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Group Γ] [Group Γ']
  [Group 𝔓] [Group 𝒢] {ρ : ℕ} (d : UnipotentGroupData p Γ Γ' 𝔓 𝒢 σ σ' ρ) (𝓕 : LevelFunctorData A R Γ') (N : FiniteCoefficientModule A d.Q.Δ) {b k : ℕ}
  (hk : ∀ v : N.X, (p : A) ^ k • v = 0) (hU : Classicality.UnipotentCohomologyStatements.T.AlternatingCoefficientsUnique)

theorem psi_add (w w' : Subs ρ b → 𝓕.V N.X) : _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (w + w') = _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 w + _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 w' := by
  simp [_root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents, Finset.sum_add_distrib]

def toInducedModule (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (hK : ∀ x, IsLevelEquivariant d 𝓕 N fun h => _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x)
    (x : (kernelCohomologyInduced d 𝓕 N b).V) : (indRep d.P.bare 𝓕.F (alternatingFormModule (b := b) d N hk hU)).V :=
  ⟨fun g => _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g x), ind_of_fam d 𝓕 N hk hU _ (isInvariantCoeffFamily_of_equivariant d 𝓕 N hU hR _ (hK x))⟩

def toInducedModuleAddHom (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (hK : ∀ x, IsLevelEquivariant d 𝓕 N fun h => _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x)
    (hadd : ∀ h x x', _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h (x + x') = _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x + _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x') :
    (kernelCohomologyInduced d 𝓕 N b).V →+ (indRep d.P.bare 𝓕.F (alternatingFormModule (b := b) d N hk hU)).V where
  toFun := toInducedModule d 𝓕 N hk hU hR hK
  map_zero' := _root_.Subtype.ext (funext fun g => by
    have e : _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g 0 = 0 := by
      have := hadd g 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    show _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g 0) = 0
    rw [e]
    simp [_root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents])
  map_add' x x' := _root_.Subtype.ext (funext fun g => by
    show _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g (x + x')) = _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g x) + _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g x')
    rw [hadd, psi_add])

theorem toInducedModuleAddHom_injective (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (hK : ∀ x, IsLevelEquivariant d 𝓕 N fun h => _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x)
    (hadd : ∀ h x x', _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h (x + x') = _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x + _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x')
    (hI : ∀ x, (∀ h, _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x = 0) → x = 0) : Function.Injective (toInducedModuleAddHom d 𝓕 N hk hU hR hK hadd) := by
  intro x x' e
  have hc : ∀ h, coef d 𝓕 N b h x = _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x' := fun h => by
    have e1 : _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x) = _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x') := congrFun (congrArg _root_.Subtype.val e) h
    rw [← phi_psi 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x), e1, phi_psi]
  refine sub_eq_zero.1 (hI _ fun h => ?_)
  have := hadd h (x - x') x'
  rw [sub_add_cancel, hc h] at this
  exact right_eq_add.1 this

theorem toInducedModuleAddHom_surjective (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (hK : ∀ x, IsLevelEquivariant d 𝓕 N fun h => _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x)
    (hadd : ∀ h x x', _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h (x + x') = _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x + _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x')
    (hS : ∀ f, IsLevelEquivariant d 𝓕 N f → ∃ x, ∀ h, _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x = f h) :
    Function.Surjective (toInducedModuleAddHom d 𝓕 N hk hU hR hK hadd) := by
  intro y
  obtain ⟨x, hx⟩ := hS _ (equivariant_of_isInvariantCoeffFamily d 𝓕 N _ (fam_of_ind d 𝓕 N hk hU y))
  refine ⟨x, _root_.Subtype.ext (funext fun g => ?_)⟩
  show _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b g x) = y.1 g
  rw [hx g]
  exact psi_phi 𝓕 (y.1 g)

theorem toInducedModuleAddHom_equivariant (hR : ∀ v : 𝓕.V N.X, (p : R) ^ k • v = 0) (hK : ∀ x, IsLevelEquivariant d 𝓕 N fun h => _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x)
    (hadd : ∀ h x x', _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h (x + x') = _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x + _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h x')
    (hN : ∀ g h x I, _root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x) I =
      (𝓕.F.obj (_root_.ModuleCat.of A N.X)).ρ g (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b (d.P.ι g⁻¹ * h) x I)) (g : Γ') (x : (kernelCohomologyInduced d 𝓕 N b).V) :
    toInducedModuleAddHom d 𝓕 N hk hU hR hK hadd ((kernelCohomologyInduced d 𝓕 N b).ρ g x) =
      (indRep d.P.bare 𝓕.F (alternatingFormModule (b := b) d N hk hU)).ρ g (toInducedModuleAddHom d 𝓕 N hk hU hR hK hadd x) := by
  refine _root_.Subtype.ext (funext fun h => ?_)
  show _root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b h ((kernelCohomologyInduced d 𝓕 N b).ρ g x)) =
    (𝓕.F.obj (_root_.ModuleCat.of A (Subs ρ b → N.X))).ρ g (_root_.PhiModuleTheory.CoefficientFunctorMap.functorPiOfComponents 𝓕 (_root_.Classicality.UnipotentCohomologyStatements.coef d 𝓕 N b (d.P.ι g⁻¹ * h) x))
  refine _root_.PhiModuleTheory.InducedFamilyCorrespondence.phi_inj d 𝓕 N (funext fun I => ?_)
  rw [phi_rho, phi_psi, phi_psi, hN]
end glob
end UnipotentCohomologyInduced
end PhiModuleTheory

namespace Classicality
namespace UnipotentCohomologyStatements
open PhiModuleTheory.AdjointExteriorModule PhiModuleTheory.UnipotentCohomologyInduced

theorem uInd_holds (hSp : T.CoSpec) (hBi : T.CoBij) (hNa : T.CoNat) (hAU : T.AlternatingCoefficientsUnique) : T.UnipotentCohomologyInduced₂ := by
  intro p _ A Γ Γ' 𝔓 𝒢 σ σ' _ _ _ _ _ _ ρ d N k b hG
  refine ⟨alternatingFormModule (b := b) d N hG.2 hAU, fun a ha v => funext fun I => ha (v I), fun R _ 𝓕 => ?_⟩
  obtain ⟨-, hR, -, -, hadd, -, hK⟩ := hSp p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hG R 𝓕
  obtain ⟨hI, hS⟩ := hBi p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hG R 𝓕
  obtain ⟨hN, -⟩ := hNa p A Γ Γ' 𝔓 𝒢 σ σ' ρ d N k b hG R 𝓕
  exact ⟨AddEquiv.ofBijective (toInducedModuleAddHom d 𝓕 N hG.2 hAU hR hK hadd)
    ⟨toInducedModuleAddHom_injective d 𝓕 N hG.2 hAU hR hK hadd hI, toInducedModuleAddHom_surjective d 𝓕 N hG.2 hAU hR hK hadd hS⟩,
    fun g x => toInducedModuleAddHom_equivariant d 𝓕 N hG.2 hAU hR hK hadd hN g x⟩
end UnipotentCohomologyStatements
end Classicality
end
end
