import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
section

open ChangeOfWeight

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeKilledByAutomorphism
variable {S : Type} [CommRing S] (C : NonnegCochainComplex S) (θ β : S) (h : ℕ) (W : ∀ j, C.X j ≃+ C.X j)
  (hW : ∀ j v, θ • v = β ^ h • W j v) (hWd : ∀ j v, W (j + 1) (C.d j v) = C.d j (W j v))
  (hWb : ∀ j v, W j (β • v) = β • W j v)
include hW hWd hWb
set_option linter.unusedSectionVars false

theorem inv_d (j : ℕ) (v) : (W (j + 1)).symm (C.d j v) = C.d j ((W j).symm v) := by
  apply (W (j + 1)).injective
  rw [AddEquiv.apply_symm_apply, hWd, AddEquiv.apply_symm_apply]

theorem pow_W (j : ℕ) (e : ℕ) (v) : W j (β ^ e • v) = β ^ e • W j v := by
  induction e generalizing v with
  | zero => simp
  | succ e ih => rw [pow_succ, mul_smul, mul_smul, ih, hWb]

theorem inv_b (j : ℕ) (e : ℕ) (v) : (W j).symm (β ^ e • v) = β ^ e • (W j).symm v := by
  apply (W j).injective
  rw [AddEquiv.apply_symm_apply, pow_W C θ β h W hW hWd hWb, AddEquiv.apply_symm_apply]

theorem succ_case (k : ℕ) (a : C.X (k + 1)) (b : C.X k) (h2 : β ^ h • W (k + 1) a = C.d k b) :
    ∃ z : C.X k × C.shX k, (C.cone (mulC C θ)).d k z =
      ((β ^ (2 * h) • a, β ^ (2 * h) • b) : C.X (k + 1) × C.X k) := by
  refine ⟨(β ^ h • (W k).symm b, 0), Prod.ext ?_ ?_⟩
  · show C.d k (β ^ h • (W k).symm b) = β ^ (2 * h) • a
    rw [map_smul, ← inv_d C θ β h W hW hWd hWb, ← h2, inv_b C θ β h W hW hWd hWb, AddEquiv.symm_apply_apply,
      ← mul_smul, ← pow_add, two_mul]
  · show C.shPhi (mulC C θ) k (β ^ h • (W k).symm b) + C.shD k 0 = β ^ (2 * h) • b
    rw [map_zero, add_zero]
    show θ • (β ^ h • (W k).symm b) = β ^ (2 * h) • b
    rw [hW, pow_W C θ β h W hW hWd hWb, AddEquiv.apply_symm_apply, ← mul_smul, ← pow_add, two_mul]

theorem pow_smul_cone_cohomology_eq_zero (j : ℕ) (x : ComplexCohomology (C.cone (mulC C θ)) j) : β ^ (2 * h) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (Submodule.Quotient.mk (β ^ (2 * h) • v) : (C.cone (mulC C θ)).H j) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨⟨a, b⟩, hv⟩ := v
    have hd : (C.cone (mulC C θ)).d j (a, b) = 0 := hv
    cases j with
    | zero =>
      have h0 : C.shD 0 b = 0 := rfl
      have h2' : (C.shPhi (mulC C θ) 0 a + C.shD 0 b : C.shX 1) = 0 := congrArg Prod.snd hd
      rw [h0, add_zero] at h2'
      have h2 : θ • a = 0 := h2'
      rw [hW] at h2
      have h3 : β ^ h • a = 0 := by
        apply (W 0).injective
        rw [pow_W C θ β h W hW hWd hWb, h2, map_zero]
      have h4 : β ^ (2 * h) • a = 0 := by rw [two_mul, pow_add, mul_smul, h3, smul_zero]
      exact (Submodule.mem_bot S (M := (C.cone (mulC C θ)).X 0)).2 (Prod.ext h4 rfl)
    | succ k =>
      have h1 : θ • a + -(C.d k b) = 0 := congrArg Prod.snd hd
      have h2 : θ • a = C.d k b := by rw [← sub_eq_zero, sub_eq_add_neg]; exact h1
      rw [hW] at h2
      obtain ⟨z, hz⟩ := succ_case C θ β h W hW hWd hWb k a b h2
      exact ⟨z, hz⟩
end ConeKilledByAutomorphism
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointwiseCochainEquiv
open IntegralDuality
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ}

def pw (φ : N.V →+ N.V) (hφ : ∀ γ v, φ (N.ρ γ v) = N.ρ γ (φ v)) (j : ℕ) : coch 𝒜.fr ℬ.fr N j →+ coch 𝒜.fr ℬ.fr N j where
  toFun c := ⟨fun y => φ (c.1 y), fun γ y => by beta_reduce; rw [c.2.1, hφ], fun y h => by beta_reduce; rw [c.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero φ)
  map_add' c c' := Subtype.ext (funext fun y => map_add φ _ _)

theorem pointwiseCochainMap_val (φ : N.V →+ N.V) (hφ : ∀ γ v, φ (N.ρ γ v) = N.ρ γ (φ v)) (j : ℕ) (c : coch 𝒜.fr ℬ.fr N j) (y) :
    (pw 𝒜 ℬ φ hφ j c).1 y = φ (c.1 y) := rfl

theorem pointwise_comm_differential (φ : N.V →+ N.V) (hφ : ∀ γ v, φ (N.ρ γ v) = N.ρ γ (φ v)) (j : ℕ) (c : coch 𝒜.fr ℬ.fr N j) :
    pw 𝒜 ℬ φ hφ (j + 1) ((cyC 𝒜 ℬ N).d j c) = (cyC 𝒜 ℬ N).d j (pw 𝒜 ℬ φ hφ j c) := Subtype.ext (funext fun y => by
  show φ (if 𝒜.fr.mem (Set.range y) then alternatingFaceSum (j + 1) c.1 y else 0) =
    if 𝒜.fr.mem (Set.range y) then alternatingFaceSum (j + 1) (fun z => φ (c.1 z)) y else 0
  split_ifs
  · simp only [alternatingFaceSum, map_sum, map_zsmul]
  · exact map_zero φ)

theorem pointwiseCochainMap_smul (φ : N.V →+ N.V) (hφ : ∀ γ v, φ (N.ρ γ v) = N.ρ γ (φ v)) (t : T) (ht : ∀ v, φ (t • v) = t • φ v)
    (j : ℕ) (c : coch 𝒜.fr ℬ.fr N j) : pw 𝒜 ℬ φ hφ j (t • c) = t • pw 𝒜 ℬ φ hφ j c :=
  Subtype.ext (funext fun y => ht (c.1 y))

def pointwiseCochainEquiv₂ (e : N.V ≃+ N.V) (he : ∀ γ v, e (N.ρ γ v) = N.ρ γ (e v)) (j : ℕ) : coch 𝒜.fr ℬ.fr N j ≃+ coch 𝒜.fr ℬ.fr N j :=
  have he' : ∀ γ v, e.symm (N.ρ γ v) = N.ρ γ (e.symm v) := fun γ v => e.injective (by
    rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply])
  { toFun := pw 𝒜 ℬ e.toAddMonoidHom he j
    invFun := pw 𝒜 ℬ e.symm.toAddMonoidHom he' j
    left_inv := fun c => Subtype.ext (funext fun y => e.symm_apply_apply (c.1 y))
    right_inv := fun c => Subtype.ext (funext fun y => e.apply_symm_apply (c.1 y))
    map_add' := map_add _ }

theorem pointwiseCochainEquiv_val (e : N.V ≃+ N.V) (he : ∀ γ v, e (N.ρ γ v) = N.ρ γ (e v)) (j : ℕ) (c : coch 𝒜.fr ℬ.fr N j) (y) :
    (pointwiseCochainEquiv₂ 𝒜 ℬ e he j c).1 y = e (c.1 y) := rfl
end PointwiseCochainEquiv
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CosetDecompositionShift
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ) (a : σ)

def dec (x : P.rep a) : P.K × P.K :=
  let h := P.dc a x.1 x.2
  (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
theorem dec_spec (x : P.rep a) : ((x.1 : P.Δ) : 𝒢) = ((dec P a x).1 : 𝒢) * P.t a * (dec P a x).2 :=
  (P.dc a x.1 x.2).choose_spec.2.choose_spec.2

variable {P} in
def acK (g : 𝒢) (hg : g ∈ P.K) : Module.End A N.X := N.act ⟨g, P.le g hg⟩
theorem levelAction_mul (g g' : 𝒢) (hg : g ∈ P.K) (hg' : g' ∈ P.K) (v) :
    acK N g hg (acK N g' hg' v) = acK N (g * g') (mul_mem hg hg') v := by
  unfold acK; rw [← Module.End.mul_apply, ← map_mul]; rfl
theorem levelAction_congr (g g' : 𝒢) (hg : g ∈ P.K) (hg' : g' ∈ P.K) (e : g = g') (v) : acK N g hg v = acK N g' hg' v := by
  subst e; rfl

variable (ψ : Module.End A N.X)
def doubleCosetOperator₂ (x : P.rep a) : Module.End A N.X := acK N _ (dec P a x).1.2 * ψ * acK N _ (dec P a x).2.2
def doubleCosetSum (f : IndS P F N) (g : 𝒢) : FX P F N := ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (g * ((x.1 : P.Δ) : 𝒢)))

variable (hψ : ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ v,
  N.act ⟨x, P.le x hx⟩ (ψ v) = ψ (N.act ⟨y, P.le y hy⟩ v))
include hψ

theorem doubleCosetOperator_shift (k : 𝒢) (hk : k ∈ P.K) (x x' : P.rep a) (hκ : ((x'.1 : P.Δ) : 𝒢)⁻¹ * (k * (x.1 : P.Δ)) ∈ P.K) (v) :
    acK N k hk (doubleCosetOperator₂ P N a ψ x v) = doubleCosetOperator₂ P N a ψ x' (acK N _ hκ v) := by
  have e1 := dec_spec P a x
  have e2 := dec_spec P a x'
  set l₁ := (dec P a x).1 with hl₁
  set l₂ := (dec P a x).2 with hl₂
  set m₁ := (dec P a x').1 with hm₁
  set m₂ := (dec P a x').2 with hm₂
  have hX : (m₁ : 𝒢)⁻¹ * k * l₁ ∈ P.K := mul_mem (mul_mem (inv_mem m₁.2) hk) l₁.2
  have hY : (m₂ : 𝒢) * (((x'.1 : P.Δ) : 𝒢)⁻¹ * (k * (x.1 : P.Δ))) * (l₂ : 𝒢)⁻¹ ∈ P.K :=
    mul_mem (mul_mem m₂.2 hκ) (inv_mem l₂.2)
  have hXY : (m₁ : 𝒢)⁻¹ * k * l₁ * P.t a = P.t a * ((m₂ : 𝒢) * (((x'.1 : P.Δ) : 𝒢)⁻¹ * (k * (x.1 : P.Δ))) * (l₂ : 𝒢)⁻¹) := by
    rw [e1, e2]; group
  show acK N k hk (acK N _ l₁.2 (ψ (acK N _ l₂.2 v))) = acK N _ m₁.2 (ψ (acK N _ m₂.2 (acK N _ hκ v)))
  rw [levelAction_mul P, levelAction_congr P N _ ((m₁ : 𝒢) * ((m₁ : 𝒢)⁻¹ * k * l₁)) _ (mul_mem m₁.2 hX) (by group), ← levelAction_mul P N _ _ m₁.2 hX]
  congr 1
  have := hψ _ _ hX hY hXY (acK N _ l₂.2 v)
  unfold acK at this ⊢
  rw [this]
  congr 1
  rw [← acK, ← acK, ← acK, ← acK, levelAction_mul P, levelAction_mul P]
  exact levelAction_congr P N _ _ _ _ (by group) v
  all_goals first | exact l₂.2 | exact m₂.2 | exact hY | exact hκ

theorem psi_mem (f : IndS P F N) : doubleCosetSum P F N a ψ f ∈ IndS P F N := by
  intro k hk g
  have key : ∀ x : P.rep a, ∃ y : P.rep a, ((y.1 : P.Δ) : 𝒢)⁻¹ * (k * (x.1 : P.Δ)) ∈ P.K := fun x => by
    obtain ⟨y, ⟨hy, hy'⟩, _⟩ := P.uniq a (k * (dec P a x).1) (mul_mem hk (dec P a x).1.2)
    refine ⟨⟨y, hy⟩, ?_⟩
    show (y : 𝒢)⁻¹ * (k * ((x.1 : P.Δ) : 𝒢)) ∈ P.K
    rw [dec_spec P a x, show (y : 𝒢)⁻¹ * (k * ((dec P a x).1 * P.t a * (dec P a x).2)) =
      (y : 𝒢)⁻¹ * (k * (dec P a x).1 * P.t a) * (dec P a x).2 by group]
    exact mul_mem hy' (dec P a x).2.2
  choose s hs using key
  have sinj : Function.Injective s := fun x x' e => by
    have h1 := hs x
    have h2 := hs x'
    rw [e] at h1
    have h3 : ((x'.1 : P.Δ) : 𝒢)⁻¹ * (x.1 : P.Δ) ∈ P.K := by
      have := mul_mem (inv_mem h2) h1
      convert this using 1
      group
    have u := P.uniq a (dec P a x).1 (dec P a x).1.2
    refine Subtype.ext (u.unique ⟨x.2, ?_⟩ ⟨x'.2, ?_⟩)
    · rw [dec_spec P a x, show ((dec P a x).1 * P.t a * (dec P a x).2 : 𝒢)⁻¹ * ((dec P a x).1 * P.t a) =
        ((dec P a x).2 : 𝒢)⁻¹ by group]
      exact inv_mem (dec P a x).2.2
    · have h4 : ((x'.1 : P.Δ) : 𝒢)⁻¹ * ((dec P a x).1 * P.t a) =
          ((x'.1 : P.Δ) : 𝒢)⁻¹ * (x.1 : P.Δ) * ((dec P a x).2 : 𝒢)⁻¹ := by
        rw [dec_spec P a x]; group
      rw [h4]
      exact mul_mem h3 (inv_mem (dec P a x).2.2)
  have sbij : Function.Bijective s := Finite.injective_iff_bijective.1 sinj
  show fm F (N.act ⟨k, _⟩) (∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (g * k * ((x.1 : P.Δ) : 𝒢)))) =
    ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (g * ((x.1 : P.Δ) : 𝒢)))
  rw [map_sum]
  refine Fintype.sum_bijective s sbij _ _ fun x => ?_
  rw [← f.2 _ (hs x) (g * (((s x).1 : P.Δ) : 𝒢)), functorMap_comp₂, functorMap_comp₂]
  rw [show g * (((s x).1 : P.Δ) : 𝒢) * ((((s x).1 : P.Δ) : 𝒢)⁻¹ * (k * (x.1 : P.Δ))) = g * k * (x.1 : P.Δ) by group]
  congr 2
  exact LinearMap.ext fun v => doubleCosetOperator_shift P N a ψ hψ k hk x (s x) (hs x) v
end CosetDecompositionShift
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedLinearOperator
open CosetDecompositionShift
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ) (a : σ) (ψ : Module.End A N.X)
  (hψ : ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ v,
    N.act ⟨x, P.le x hx⟩ (ψ v) = ψ (N.act ⟨y, P.le y hy⟩ v))

def psiL : IndS P F N →ₗ[R] IndS P F N where
  toFun f := ⟨doubleCosetSum P F N a ψ f, psi_mem P F N a ψ hψ f⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    show ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) ((f + f').1 _) = ∑ x : P.rep a, _ + ∑ x : P.rep a, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => map_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => by
    show ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) ((c • f).1 _) = c • ∑ x : P.rep a, _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => map_smul _ _ _)

theorem doubleCosetSumMap_val (f : IndS P F N) (g : 𝒢) :
    (psiL P F N a ψ hψ f).1 g = ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (g * ((x.1 : P.Δ) : 𝒢))) := rfl

theorem doubleCosetSumMap_comm_action (γ : Γ) (f : IndS P F N) : psiL P F N a ψ hψ (inducedLeftTranslation P F N γ f) = inducedLeftTranslation P F N γ (psiL P F N a ψ hψ f) :=
  Subtype.ext (funext fun g => by
    show ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) ((F.obj _).ρ γ (f.1 (P.ι γ⁻¹ * (g * _)))) =
      (F.obj _).ρ γ (∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (P.ι γ⁻¹ * g * _)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [functorMap_rho, mul_assoc])

theorem heckeOperator_eq_smul_doubleCosetSumMap (ϖ : A) (k : ℕ) (hT : ∀ v, N.act (P.t a) v = ϖ ^ k • ψ v) (s : A →+* R)
    (hsm : ∀ (c : A) (w : FX P F N), fm F (c • LinearMap.id : N.X →ₗ[A] N.X) w = s c • w) (f : IndS P F N) :
    indU P F N a f = s ϖ ^ k • psiL P F N a ψ hψ f := Subtype.ext (funext fun g => by
  show ∑ x ∈ P.rep a, fm F (N.act x) (f.1 (g * x)) = s ϖ ^ k • ∑ x : P.rep a, fm F (doubleCosetOperator₂ P N a ψ x) (f.1 (g * ((x.1 : P.Δ) : 𝒢)))
  rw [← Finset.sum_coe_sort, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : N.act x.1 = (ϖ ^ k • LinearMap.id : N.X →ₗ[A] N.X) ∘ₗ doubleCosetOperator₂ P N a ψ x := by
    have hx : x.1 = ⟨(dec P a x).1, P.le _ (dec P a x).1.2⟩ * P.t a * ⟨(dec P a x).2, P.le _ (dec P a x).2.2⟩ :=
      Subtype.ext (dec_spec P a x)
    refine LinearMap.ext fun v => ?_
    rw [hx, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hT, map_smul]
    rfl
  rw [e, ← functorMap_comp₂, hsm, map_pow])
end InducedLinearOperator
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedAdditiveAutomorphism
open CosetDecompositionShift InducedLinearOperator
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ)

theorem indA_C (r : R) (w : IndS P F N) : indA P F N (MvPolynomial.C r) w = r • w := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]

variable (a : σ) (ψ : Module.End A N.X)
  (hψ : ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ v,
    N.act ⟨x, P.le x hx⟩ (ψ v) = ψ (N.act ⟨y, P.le y hy⟩ v)) (s : A →+* R)

def wOp (ϖ : A) (v : Aˣ) (k h : ℕ) : Module.End R (IndS P F N) :=
  s ϖ ^ (k - h) • psiL P F N a ψ hψ - s v • LinearMap.id

theorem theta_eq (ϖ : A) (v : Aˣ) (k h : ℕ) (hhk : h < k) (hT : ∀ w, N.act (P.t a) w = ϖ ^ k • ψ w)
    (hsm : ∀ (c : A) (w : FX P F N), fm F (c • LinearMap.id : N.X →ₗ[A] N.X) w = s c • w) (w : IndS P F N) :
    indA P F N (MvPolynomial.X a - MvPolynomial.C (s (ϖ ^ h * v))) w = s ϖ ^ h • wOp P F N a ψ hψ s ϖ v k h w := by
  rw [map_sub, LinearMap.sub_apply, indA_X, indA_C, heckeOperator_eq_smul_doubleCosetSumMap P F N a ψ hψ ϖ k hT s hsm]
  simp only [wOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_sub, smul_smul, map_mul, map_pow]
  rw [← pow_add, Nat.add_sub_cancel' hhk.le]

theorem wOp_bij (ϖ : A) (v : Aˣ) (k h : ℕ) (hhk : h < k) (e : ℕ) (he : ∀ w : IndS P F N, s ϖ ^ e • w = 0) :
    Function.Bijective (wOp P F N a ψ hψ s ϖ v k h) := by
  have hu : s (v⁻¹ : Aˣ) * s v = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  set nl : Module.End R (IndS P F N) := (s (v⁻¹ : Aˣ) * s ϖ ^ (k - h)) • psiL P F N a ψ hψ with hnl
  have hnil : IsNilpotent nl := by
    refine ⟨e, LinearMap.ext fun w => ?_⟩
    rw [hnl, smul_pow, LinearMap.smul_apply, mul_pow, mul_smul, ← pow_mul, LinearMap.zero_apply]
    obtain ⟨d, hd⟩ : ∃ d, (k - h) * e = e + d := ⟨(k - h) * e - e, by
      have : e ≤ (k - h) * e := Nat.le_mul_of_pos_left e (by omega)
      omega⟩
    rw [hd, pow_add, mul_comm, mul_smul, he, smul_zero, smul_zero]
  have hw : wOp P F N a ψ hψ s ϖ v k h = (s v • LinearMap.id : Module.End R (IndS P F N)) * (nl - 1) := by
    refine LinearMap.ext fun w => ?_
    simp only [wOp, hnl, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply,
      Module.End.one_apply, smul_sub, smul_smul]
    rw [← mul_assoc, mul_comm (s v), hu, one_mul]
  have hunit : IsUnit (wOp P F N a ψ hψ s ϖ v k h) := by
    rw [hw]
    refine IsUnit.mul ?_ (IsNilpotent.isUnit_sub_one (R := Module.End R (IndS P F N)) (r := nl) hnil)
    refine ⟨⟨s v • LinearMap.id, s (v⁻¹ : Aˣ) • LinearMap.id, ?_, ?_⟩, rfl⟩
    · refine LinearMap.ext fun w => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, Module.End.one_apply]
      rw [mul_comm, hu, one_smul]
    · refine LinearMap.ext fun w => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, Module.End.one_apply]
      rw [hu, one_smul]
  exact (Module.End.isUnit_iff _).1 hunit

theorem wOp_G (ϖ : A) (v : Aˣ) (k h : ℕ) (γ : Γ) (w : IndS P F N) :
    wOp P F N a ψ hψ s ϖ v k h (inducedLeftTranslation P F N γ w) = inducedLeftTranslation P F N γ (wOp P F N a ψ hψ s ϖ v k h w) := by
  simp only [wOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, doubleCosetSumMap_comm_action, map_sub, map_smul]
end InducedAdditiveAutomorphism
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeKillingLevelwise
open CosetDecompositionShift InducedLinearOperator InducedAdditiveAutomorphism
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ) (a : σ) (ψ : Module.End A N.X)
  (hψ : ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ v,
    N.act ⟨x, P.le x hx⟩ (ψ v) = ψ (N.act ⟨y, P.le y hy⟩ v)) (s : A →+* R)
include hψ

theorem lvl (ϖ : A) (v : Aˣ) (k h : ℕ) (hhk : h < k) (hT : ∀ w, N.act (P.t a) w = ϖ ^ k • ψ w)
    (hsm : ∀ (c : A) (w : FX P F N), fm F (c • LinearMap.id : N.X →ₗ[A] N.X) w = s c • w)
    (e : ℕ) (he : ∀ w : IndS P F N, s ϖ ^ e • w = 0) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ)
    (x : ComplexCohomology ((cyC 𝒜 ℬ (indRep P F N)).cone (mulC _ (MvPolynomial.X a - MvPolynomial.C (s (ϖ ^ h * v))))) j) :
    (MvPolynomial.C (s ϖ) : MvPolynomial σ R) ^ (2 * h) • x = 0 := by
  let w0 := wOp P F N a ψ hψ s ϖ v k h
  let eq0 : (indRep P F N).V ≃+ (indRep P F N).V := AddEquiv.ofBijective w0 (wOp_bij P F N a ψ hψ s ϖ v k h hhk e he)
  have heq : ∀ γ w, eq0 ((indRep P F N).ρ γ w) = (indRep P F N).ρ γ (eq0 w) := fun γ w =>
    wOp_G P F N a ψ hψ s ϖ v k h γ w
  refine ConeKilledByAutomorphism.pow_smul_cone_cohomology_eq_zero (cyC 𝒜 ℬ (indRep P F N)) _ (MvPolynomial.C (s ϖ)) h (PointwiseCochainEquiv.pointwiseCochainEquiv₂ 𝒜 ℬ eq0 heq) ?_ ?_ ?_ j x
  · intro i (c : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F N) i)
    refine Subtype.ext (funext fun y => ?_)
    show indA P F N (MvPolynomial.X a - MvPolynomial.C (s (ϖ ^ h * v))) (c.1 y) =
      indA P F N (MvPolynomial.C (s ϖ) ^ h) (w0 (c.1 y))
    have key : ∀ w : IndS P F N, indA P F N (MvPolynomial.X a - MvPolynomial.C (s (ϖ ^ h * v))) w =
        indA P F N (MvPolynomial.C (s ϖ) ^ h) (w0 w) := fun w => by
      rw [theta_eq P F N a ψ hψ s ϖ v k h hhk hT hsm, ← MvPolynomial.C_pow, indA_C]
    exact key (c.1 y)
  · intro i (c : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F N) i)
    exact PointwiseCochainEquiv.pointwise_comm_differential 𝒜 ℬ _ heq i c
  · intro i (c : IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P F N) i)
    refine Subtype.ext (funext fun y => ?_)
    show w0 (indA P F N (MvPolynomial.C (s ϖ)) (c.1 y)) = indA P F N (MvPolynomial.C (s ϖ)) (w0 (c.1 y))
    have key : ∀ w : IndS P F N, w0 (indA P F N (MvPolynomial.C (s ϖ)) w) =
        indA P F N (MvPolynomial.C (s ϖ)) (w0 w) := fun w => by rw [indA_C, indA_C, map_smul]
    exact key (c.1 y)
end ConeKillingLevelwise
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeKillingCoefficient

theorem c3 : CoefficientClauses.C3 := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M a ϖ v k h hhk ⟨ψ, hT, hF, hK⟩ hnil j i
  obtain ⟨e, he⟩ := hnil i
  refine Filter.Eventually.of_forall fun n x => ?_
  let ψq : Module.End A (M.q i).X := Submodule.mapQ (M.F i) (M.F i) ψ (fun w hw => hF i w hw)
  have hψq : ∀ x y (hx : x ∈ P.K) (hy : y ∈ P.K), x * P.t a = P.t a * y → ∀ w,
      (M.q i).act ⟨x, P.le x hx⟩ (ψq w) = ψq ((M.q i).act ⟨y, P.le y hy⟩ w) := by
    intro x y hx hy hxy w
    induction w using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (hK x y hx hy hxy w)
  have hTq : ∀ w, (M.q i).act (P.t a) w = ϖ ^ k • ψq w := by
    intro w
    induction w using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (hT w)
  have hsm : ∀ (c : A) (w : FX P (𝒳.F n) (M.q i)),
      fm (𝒳.F n) (c • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X) w = 𝒳.s n c • w := fun c w => 𝒳.smul n (M.q i).X c w
  have hz : (ϖ ^ e • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X) = (0 : A) • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    induction w using Submodule.Quotient.induction_on with
    | H w =>
      change (Submodule.Quotient.mk (ϖ ^ e • w) : M.X ⧸ M.F i) = (0 : A) • (Submodule.Quotient.mk w : M.X ⧸ M.F i)
      rw [zero_smul, Submodule.Quotient.mk_eq_zero]
      exact he w
  have hnil' : ∀ w : IndS P (𝒳.F n) (M.q i), 𝒳.s n ϖ ^ e • w = 0 := fun w => Subtype.ext (funext fun g => by
    show 𝒳.s n ϖ ^ e • w.1 g = 0
    rw [← map_pow, ← hsm, hz, hsm, map_zero, zero_smul])
  exact ConeKillingLevelwise.lvl P (𝒳.F n) (M.q i) a ψq hψq (𝒳.s n) ϖ v k h hhk hTq hsm e hnil' 𝒜 ℬ j x
end ConeKillingCoefficient
end Classicality
end
end
section

namespace Classicality
theorem coef_holds : T.Coef := CoefficientClauses.coef_of CochainExactnessCoefficient.c1 CoefficientQuotientIsomorphism.c2 ConeKillingCoefficient.c3 CoefficientCohomologyEquiv.c4
end Classicality

end
